import EnforcementRing

/- Keep the original game. Give each player a forecast of the whole
   contingent plan, including their own choices. A player optimizes
   against that forecast from every depth, allowing arbitrary changes
   to all their own future turns. Forecasts need not agree off path. -/
namespace Forecast
open Enforcement Circle

abbrev Views := Person → Plan

def Best (a i : Person) (v : Plan) :=
  ∀ t q, Alone (game a) v q i → loss (game a) v t i ≤ loss (game a) q t i

-- The actor knows their own plan, including at unreached histories.
def KnowsOwn (a : Person) (p : Plan) (v : Views) :=
  ∀ t, v (next a t) t = p t

-- The first n decisions would be predicted correctly even if earlier
-- refusals were imposed to reach them. At n=1 only the ritual is tested.
def Match (p : Plan) (v : Views) (n : Nat) :=
  ∀ i t, t < n → v i t = p t

def Coherent (a : Person) (p : Plan) (v : Views) :=
  KnowsOwn a p v ∧ ∀ i, Best a i (v i)

-- Agreement everywhere, together with self-knowledge, recovers the
-- equilibrium assumption used by Circle.identify.
theorem shared (a : Person) (p : Plan) :
    SPE (game a) openEnded p ↔
    ∃ v, Coherent a p v ∧ ∀ i j, v i = v j := by
  constructor
  · intro eq
    exact ⟨fun _ => p, ⟨fun _ => rfl,fun i t q h => eq.2 t i q (fun _ _ => trivial) h⟩,
      fun _ _ => rfl⟩
  · rintro ⟨v,⟨self,best⟩,agree⟩
    refine ⟨fun _ _ => trivial, fun t i q _ solo => ?_⟩
    have same : v i = p := funext fun k => by rw [agree i (next a k), self]
    have opt := best i
    rw [same] at opt
    exact opt t q solo

-- The only claims built into the construction are predictions of
-- actions. No prediction is assigned a reward for being believed.
-- Player i expects the next person to punish a refusal by i exactly
-- at turns i intends to act. At all other people's remaining turns,
-- predict action. The cost proof below tests this choice of beliefs.
def imagine (a : Person) (p : Plan) (i : Person) (t : Nat) : Bool :=
  if next a t = i then p t
  else if 0 < t ∧ next a (t-1) = i then p (t-1)
  else true

theorem own (a : Person) (p : Plan) : KnowsOwn a p (imagine a p) := by
  intro t
  simp [imagine]

theorem expectation (a : Person) (p : Plan) (t : Nat) :
    imagine a p (next a t) (t+1) = p t := by
  have ne : next a (t+1) ≠ next a t := Ne.symm ((game a).distinct t)
  simp [imagine, ne]

theorem third (a : Person) (t : Nat) : next a (t+2) ≠ next a t := by
  intro h
  have z := congrArg Fin.val h
  simp [next] at z
  omega

-- If the forecast says "pass", either i passes and the next two
-- decisions are pass, act, or somebody else passes and the next
-- decision is act. In both cases i pays nothing.
theorem free (a i : Person) (p : Plan) (t : Nat)
    (pass : imagine a p i t = false) : loss (game a) (imagine a p i) t i = 0 := by
  by_cases mover : next a t = i
  · subst i
    have ne : next a (t+1) ≠ next a t := Ne.symm ((game a).distinct t)
    have skips : imagine a p (next a t) (t+1) = false :=
      (expectation a p t).trans ((own a p t).symm.trans pass)
    have first : First (imagine a p (next a t)) t (t+2) := by
      refine ⟨by omega,?_,?_⟩
      · simp [imagine,third a t,ne]
      · intro m lo hi
        rcases (show m = t ∨ m = t+1 by omega) with rfl | rfl <;> assumption
    rw [atFirst _ first]
    simp [bill,game, Ne.symm (third a t), Ne.symm ne]
  · have prev : 0 < t ∧ next a (t-1) = i := by
      apply Classical.byContradiction
      intro h
      simp [imagine,mover,h] at pass
    have after : next a (t+1) ≠ i := by
      rw [← prev.2, show t+1 = (t-1)+2 by omega]
      exact third _ _
    have first : First (imagine a p i) t (t+1) := by
      refine ⟨by omega,by simp [imagine,after,mover],?_⟩
      intro m lo hi
      rwa [show m = t by omega]
    rw [atFirst _ first]
    simp [bill,game,Ne.symm after,Ne.symm mover]

theorem rational (a : Person) (p : Plan) :
    Coherent a p (imagine a p) := by
  refine ⟨own a p, fun i t q alone => ?_⟩
  cases e : imagine a p i t with
  | false =>
    rw [free _ _ _ _ e]
    exact Nat.zero_le _
  | true =>
    cases d : q t with
    | true =>
      rw [now _ e,now _ d]
      exact Nat.le_refl _
    | false =>
      have mover : next a t = i := by
        apply Classical.byContradiction
        intro ne
        exact Bool.false_ne_true (d.symm.trans ((alone t ne).trans e))
      subst i
      have hits : q (t+1) = true := by
        rw [alone _ (Ne.symm ((game a).distinct t)),expectation]
        exact (own a p t).symm.trans e
      change loss (game a) _ t ((game a).turn t) ≤ loss (game a) _ t ((game a).turn t)
      rw [ownFee (game a) e, punished (game a) d hits]
      exact Nat.le_of_lt (strict a t)

-- In particular, whenever all tested depths show action, ANY continuation
-- is compatible with full personal optimization and accurate test data.
theorem arbitraryTail (a : Person) (n : Nat) (p : Plan)
    (tested : ∀ t, t < n → p t = true) :
    Coherent a p (imagine a p) ∧ Match p (imagine a p) n := by
  refine ⟨rational _ _, fun i t lt => ?_⟩
  simp [imagine, tested t lt, tested (t-1) (by omega)]

-- In each of the three independent cases the owner expects to be
-- punished. No owner intends to refuse. Nobody intends to punish.
def bluff : Plan := fun t => decide (t = 0)

theorem emptyThreat (a : Person) :
    Coherent a bluff (imagine a bluff) ∧ Match bluff (imagine a bluff) 1 ∧
    imagine a bluff a 1 = true ∧
    (∀ t, 0 < t → bluff t = false) ∧ ¬ SPE (game a) openEnded bluff := by
  have acts : ∀ t, t < 1 → bluff t = true := by simp [bluff]
  obtain ⟨r,m⟩ := arbitraryTail a 1 bluff acts
  refine ⟨r,m,?_,fun t h => by simp [bluff, Nat.ne_of_gt h],?_⟩
  · have eq : next a 0 = a := by
      apply Fin.ext
      simp [next,Nat.mod_eq_of_lt a.isLt]
    simpa [eq, bluff] using expectation a bluff 0
  · rw [twoPlans _ (strict a)]
    rintro (h|h)
    · have bad := congrFun h 0
      contradiction
    · have bad := congrFun h 1
      contradiction

-- No one can hold the false universal claim when "everyone" includes
-- the person who would have to carry out that very sanction.
theorem allExpect (a : Person) (p : Plan) (v : Views) (ownMoves : KnowsOwn a p v)
    (t : Nat) (h : ∀ i, v i t = true) : p t = true :=
  (ownMoves t).symm.trans (h _)

def through (n : Nat) : Plan := fun t => decide (t < n)

theorem finiteTests (a : Person) (n : Nat) (positive : 0 < n) :
    let p := through n
    Coherent a p (imagine a p) ∧ Match p (imagine a p) n ∧
    (∀ i t, t < n → imagine a p i t = comply t ∧ p t = comply t) ∧
    p n ≠ comply n ∧ ¬ SPE (game a) openEnded p := by
  have tested : ∀ t, t < n → through n t = true := fun t lt => by simp [through,lt]
  obtain ⟨r,m⟩ := arbitraryTail a n _ tested
  refine ⟨r,m,fun i t lt => ⟨(m i t lt).trans (tested t lt),tested t lt⟩,
    by simp [through,comply],?_⟩
  rw [twoPlans _ (strict a)]
  rintro (h|h)
  · have bad := congrFun h 0
    simp [through,refuse,positive] at bad
  · have bad := congrFun h n
    simp [through,comply] at bad

-- The local force of the expectation is testable even without assuming
-- equilibrium. Keep every forecast except the very next person's move.
-- Under the forecast of universal action, a refusal costs 3. If only
-- the next person is expected to pass, the same refusal costs zero.
theorem switch (a : Person) (t : Nat) :
    let g := game a
    let i := g.turn t
    let spare := changeAt comply (t+1) false
    loss g comply t i < loss g (changeAt comply t false) t i ∧
    loss g (changeAt spare t false) t i < loss g spare t i := by
  let spare := changeAt comply (t+1) false
  have first : First (changeAt spare t false) t (t+2) := by
    refine ⟨by omega, by simp [changeAt,spare,comply], ?_⟩
    intro m lo hi
    rcases (show m = t ∨ m = t+1 by omega) with rfl | rfl <;> simp [changeAt,spare]
  constructor
  · rw [ownFee (game a) (p := comply) (t := t) rfl,
        punished (game a) (p := changeAt comply t false) (t := t)
          (by simp [changeAt]) (by simp [changeAt,comply])]
    exact strict a t
  · have unhurt : bill (game a) (t+2) ((game a).turn t) = 0 := by
      have ne : next a t ≠ next a (t+1) := (game a).distinct t
      simp [bill,game, Ne.symm (third a t),ne]
    rw [atFirst (game a) first,unhurt,ownFee (game a) (p := spare) (t := t)
      (by simp [spare,changeAt,comply])]
    exact (game a).positive t

theorem sharedEntry (a : Person) (p : Plan) (v : Views) (co : Coherent a p v)
    (agree : ∀ i j, v i = v j) (entry : p 0 = true) : p = comply := by
  have eq := (shared a p).mpr ⟨v,co,agree⟩
  rcases (twoPlans _ (strict a) p).mp eq with h | h
  · rw [h] at entry
    contradiction
  · exact h

end Forecast

#print axioms Forecast.shared
#print axioms Forecast.own
#print axioms Forecast.expectation
#print axioms Forecast.third
#print axioms Forecast.free
#print axioms Forecast.rational
#print axioms Forecast.arbitraryTail
#print axioms Forecast.emptyThreat
#print axioms Forecast.allExpect
#print axioms Forecast.finiteTests
#print axioms Forecast.switch
#print axioms Forecast.sharedEntry
