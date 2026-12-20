/- One case, perfect information. At depth zero the owner may perform
   the ritual. At each later depth the next person may sanction the
   previous refusal, including a refusal to sanction. Acting closes the
   case. Passing merely hands it on. An infinite sequence of passes costs
   everyone zero. No player earns anything from a sanction. -/
namespace Enforcement

abbrev Plan := Nat → Bool
def comply : Plan := fun _ => true
def refuse : Plan := fun _ => false

structure Game (A : Type) where
  turn : Nat → A
  distinct : ∀ t, turn t ≠ turn (t+1)
  fee : Nat → Nat
  positive : ∀ t, 0 < fee t
  harm : Nat

variable {A : Type} [DecidableEq A]

-- The charge falls on the actor and (after depth zero) on the last
-- refuser. Nothing is collected by the actor or redistributed.
def bill (g : Game A) (t : Nat) (i : A) : Nat :=
  (if i = g.turn t then g.fee t else 0) +
  (if 0 < t ∧ i = g.turn (t-1) then g.harm else 0)

def First (p : Plan) (t k : Nat) :=
  t ≤ k ∧ p k = true ∧ ∀ m, t ≤ m → m < k → p m = false

theorem firstUnique {p : Plan} {t k j : Nat} (a : First p t k) (b : First p t j) :
    k = j := by
  by_cases e : k < j
  · exact absurd (a.2.1.symm.trans (b.2.2 k a.1 e)) (by decide)
  by_cases f : j < k
  · exact absurd (b.2.1.symm.trans (a.2.2 j b.1 f)) (by decide)
  omega

-- A later action always has a first occurrence in this subgame.
theorem hasFirst {p : Plan} {t k : Nat} (ht : t ≤ k) (h : p k = true) :
    ∃ j, First p t j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : ∃ j, t ≤ j ∧ j < k ∧ p j = true
    · obtain ⟨j,lo,hi,hj⟩ := b
      exact ih j hi lo hj
    · refine ⟨k,ht,h,fun m lo hi => ?_⟩
      cases e : p m
      · rfl
      · exact (b ⟨m,lo,hi,e⟩).elim

noncomputable def loss (g : Game A) (p : Plan) (t : Nat) (i : A) : Nat := by
  classical
  exact if h : ∃ k, First p t k then bill g h.choose i else 0

theorem atFirst (g : Game A) {p : Plan} {t k : Nat} (h : First p t k) (i : A) :
    loss g p t i = bill g k i := by
  have ex : ∃ j, First p t j := ⟨k,h⟩
  unfold loss
  rw [dite_eq_left ex, firstUnique ex.choose_spec h]

theorem noAction (g : Game A) (p : Plan) (t : Nat)
    (h : ∀ k, t ≤ k → p k = false) (i : A) : loss g p t i = 0 := by
  have never : ¬ ∃ k, First p t k := by
    rintro ⟨k,le,act,_⟩
    simp [h k le] at act
  unfold loss
  rw [dite_eq_right never]

theorem now (g : Game A) {p : Plan} {t : Nat} (h : p t = true) (i : A) :
    loss g p t i = bill g t i :=
  atFirst g ⟨Nat.le_refl _,h,fun _ lo hi => by omega⟩ i

theorem ownFee (g : Game A) {p : Plan} {t : Nat} (h : p t = true) :
    loss g p t (g.turn t) = g.fee t := by
  rw [now g h]
  cases t with
  | zero => simp [bill]
  | succ n => simp [bill, Ne.symm (g.distinct n)]

theorem punished (g : Game A) {p : Plan} {t : Nat}
    (pass : p t = false) (act : p (t+1) = true) :
    loss g p t (g.turn t) = g.harm := by
  have f : First p t (t+1) := by
    refine ⟨by omega,act,fun m lo hi => ?_⟩
    have : m = t := by omega
    exact this.symm ▸ pass
  rw [atFirst g f]
  simp [bill, g.distinct]

-- Permission only restricts actions. Refusal is always feasible.
abbrev Permission := Nat → Prop
def openEnded : Permission := fun _ => True
def untilDepth (n : Nat) : Permission := fun k => k < n
def Legal (can : Permission) (p : Plan) := ∀ k, p k = true → can k

-- A unilateral change may rewrite every future move by i. All histories
-- before termination consist only of passes, so depth indexes subgames.
def Alone (g : Game A) (p q : Plan) (i : A) :=
  ∀ k, g.turn k ≠ i → q k = p k

def SPE (g : Game A) (can : Permission) (p : Plan) :=
  Legal can p ∧ ∀ t i q, Legal can q → Alone g p q i → loss g p t i ≤ loss g q t i

theorem refusalStable (g : Game A) (can : Permission) : SPE g can refuse := by
  refine ⟨fun _ h => by contradiction, fun t i q _ _ => ?_⟩
  rw [noAction g refuse t (fun _ _ => rfl)]
  exact Nat.zero_le _

theorem complianceStable (g : Game A) (affordable : ∀ t, g.fee t ≤ g.harm) :
    SPE g openEnded comply := by
  refine ⟨fun _ _ => trivial,fun t i q _ solo => ?_⟩
  cases e : q t with
  | true =>
    rw [now g (p := comply) (t := t) rfl, now g e]
    exact Nat.le_refl _
  | false =>
    have eq : g.turn t = i := by
      apply Classical.byContradiction
      intro ne
      exact Bool.false_ne_true (e.symm.trans (solo t ne))
    subst i
    have act : q (t+1) = true := solo _ (Ne.symm (g.distinct t))
    rw [ownFee g (p := comply) (t := t) rfl, punished g e act]
    exact affordable t

variable {g : Game A} {can : Permission} {p : Plan}

-- Test an individual change at exactly one history. This is a necessary
-- condition only. Sufficiency above was checked against complete plans.
def changeAt (p : Plan) (t : Nat) (b : Bool) : Plan := fun k =>
  if k = t then b else p k

theorem single (eq : SPE g can p) (t : Nat) (b : Bool) (allowed : b = true → can t) :
    loss g p t (g.turn t) ≤ loss g (changeAt p t b) t (g.turn t) := by
  apply eq.2
  · intro k
    by_cases h : k = t
    · subst k
      simpa [changeAt] using allowed
    · simpa [changeAt,h] using eq.1 k
  · intro k ne
    have h : k ≠ t := fun e => ne (congrArg g.turn e)
    simp [changeAt,h]

theorem exactPrice (g : Game A) :
    SPE g openEnded comply ↔ ∀ t, g.fee t ≤ g.harm := by
  refine ⟨fun eq t => ?_, complianceStable g⟩
  have h := single eq t false (by simp)
  rw [ownFee g (t := t) (p := comply) rfl,
      punished g (p := changeAt comply t false) (t := t)
        (by simp [changeAt]) (by simp [changeAt, comply])] at h
  exact h

-- Nobody volunteers to be the last person to impose a cost.
theorem noLast (eq : SPE g can p) (t : Nat)
    (tail : ∀ k, t < k → p k = false) : p t = false := by
  cases e : p t with
  | false => rfl
  | true =>
    have rest : ∀ k, t ≤ k → changeAt p t false k = false := by
      intro k le
      by_cases h : k = t
      · simp [changeAt,h]
      · simp [changeAt,h,tail k (by omega)]
    have h := single eq t false (by simp)
    rw [ownFee g e, noAction g _ t rest] at h
    exact absurd (g.positive t) (Nat.not_lt.mpr h)

-- A last round, however distant, makes complete refusal the unique
-- pure subgame-perfect plan. This needs no upper bound on the harm.
theorem finiteOnly (g : Game A) (n : Nat) (p : Plan) :
    SPE g (untilDepth n) p ↔ p = refuse := by
  refine ⟨fun eq => ?_,fun h => h ▸ refusalStable g _⟩
  have tail : ∀ b, (∀ k, b ≤ k → p k = false) → p = refuse := by
    intro b
    induction b with
    | zero => exact fun h => funext fun k => h k (Nat.zero_le _)
    | succ b ih =>
      intro h
      apply ih
      intro k le
      exact noLast eq k (fun j hj => h j (by omega))
  apply tail n
  intro k le
  cases e : p k with
  | false => rfl
  | true => exact absurd (eq.1 k e) (Nat.not_lt.mpr le)

-- If passing would immediately be punished, the current player
-- strictly prefers to act. This rules out a pass followed by an act.
theorem noSwitch (eq : SPE g can p) (t : Nat) (ok : can t)
    (strict : g.fee t < g.harm) (pass : p t = false) : p (t+1) = false := by
  cases e : p (t+1) with
  | false => rfl
  | true =>
    have h := single eq t true (fun _ => ok)
    rw [punished g pass e, ownFee g (p := changeAt p t true) (t := t)
      (by simp [changeAt])] at h
    exact absurd strict (Nat.not_lt.mpr h)

-- With no final round and strict incentives these are the only two
-- pure equilibria. No continuity or one-shot-deviation principle is used.
theorem twoPlans (g : Game A) (strict : ∀ t, g.fee t < g.harm) (p : Plan) :
    SPE g openEnded p ↔ p = refuse ∨ p = comply := by
  constructor
  · intro eq
    by_cases h : ∃ t, p t = false
    · obtain ⟨t,stop⟩ := h
      have tail : ∀ k, t ≤ k → p k = false := by
        intro k le
        obtain ⟨b,rfl⟩ := Nat.le.dest le
        clear le
        induction b with
        | zero => exact stop
        | succ b ih => exact noSwitch eq _ trivial (strict _) ih
      left
      apply (finiteOnly g t p).mp
      refine ⟨?_,fun j i q _ solo => eq.2 j i q (fun _ _ => trivial) solo⟩
      intro k act
      exact Nat.lt_of_not_ge fun le => Bool.false_ne_true ((tail k le).symm.trans act)
    · right
      funext k
      cases e : p k with
      | false => exact (h ⟨k,e⟩).elim
      | true => rfl
  · rintro (rfl | rfl)
    · exact refusalStable _ _
    · exact complianceStable _ (fun t => Nat.le_of_lt (strict t))

end Enforcement

#print axioms Enforcement.firstUnique
#print axioms Enforcement.hasFirst
#print axioms Enforcement.atFirst
#print axioms Enforcement.noAction
#print axioms Enforcement.now
#print axioms Enforcement.ownFee
#print axioms Enforcement.punished
#print axioms Enforcement.refusalStable
#print axioms Enforcement.complianceStable
#print axioms Enforcement.single
#print axioms Enforcement.exactPrice
#print axioms Enforcement.noLast
#print axioms Enforcement.finiteOnly
#print axioms Enforcement.noSwitch
#print axioms Enforcement.twoPlans
