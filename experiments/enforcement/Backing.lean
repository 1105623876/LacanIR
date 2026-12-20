import Sanctions

/- Contrast with a publicly known, irrevocable commitment at selected
   depths. This is an intervention on available moves, not another rule
   which someone can disobey. All bills are the original ones. -/
namespace Backing
open Enforcement
variable {A : Type} [DecidableEq A]

abbrev Lock := Nat → Prop
def Fixed (l : Lock) (p : Plan) := ∀ t, l t → p t = true

def Stable (g : Game A) (l : Lock) (p : Plan) :=
  Fixed l p ∧ ∀ t i q, Fixed l q → Alone g p q i → loss g p t i ≤ loss g q t i

def voluntary : Lock := fun _ => False

theorem original (g : Game A) (p : Plan) :
    Stable g voluntary p ↔ SPE g openEnded p := by
  simp [Stable,Fixed,voluntary,SPE,Legal,openEnded]

-- One-step recursion derived from optimization over complete plans.
-- Even when a later act is not compulsory, expecting it is sufficient.
def Supported (l : Lock) (p : Plan) :=
  ∀ t, p t = true ↔ l t ∨ p (t+1) = true

variable {g : Game A} {p : Plan} {l : Lock}

theorem passTail (p : Plan) (step : ∀ t, p (t+1) = true → p t = true)
    (t : Nat) (pass : p t = false) : ∀ k, t ≤ k → p k = false := by
  intro k le
  obtain ⟨b,rfl⟩ := Nat.le.dest le
  clear le
  induction b with
  | zero => exact pass
  | succ b ih =>
    cases e : p (t+b+1) with
    | false => rfl
    | true => exact absurd (ih.symm.trans (step _ e)) Bool.false_ne_true

theorem backwards (strict : ∀ t, g.fee t < g.harm)
    (eq : Stable g l p) (t : Nat) (next : p (t+1) = true) : p t = true := by
  cases e : p t with
  | true => rfl
  | false =>
    have keep : Fixed l (changeAt p t true) := by
      intro k lock
      simp [changeAt, eq.1 k lock]
    have solo : Alone g p (changeAt p t true) (g.turn t) := by
      intro k ne
      simp [changeAt, show k ≠ t from fun h => ne (congrArg g.turn h)]
    have h := eq.2 t _ _ keep solo
    rw [punished g e next, ownFee g (p := changeAt p t true) (t := t)
        (by simp [changeAt])] at h
    exact absurd (strict _) (Nat.not_lt.mpr h)

theorem recursion (g : Game A) (strict : ∀ t, g.fee t < g.harm)
    (l : Lock) (p : Plan) : Stable g l p ↔ Supported l p := by
  constructor
  · intro eq t
    refine ⟨fun act => ?_,fun h => h.elim (eq.1 t) (backwards strict eq t)⟩
    by_cases lock : l t
    · exact .inl lock
    right
    cases e : p (t+1) with
    | true => rfl
    | false =>
      have keep : Fixed l (changeAt p t false) := by
        intro k hk
        have ne : k ≠ t := fun h => lock (h ▸ hk)
        simp [changeAt,ne,eq.1 _ hk]
      have solo : Alone g p (changeAt p t false) (g.turn t) := by
        intro k ne
        simp [changeAt, show k ≠ t from fun h => ne (congrArg g.turn h)]
      have quiet : ∀ k, t ≤ k → changeAt p t false k = false := by
        intro k le
        by_cases h : k = t
        · simp [changeAt,h]
        · simp [changeAt,h,passTail p (backwards strict eq) _ e k (by omega)]
      have h := eq.2 t _ _ keep solo
      rw [ownFee g act,noAction _ _ _ quiet] at h
      exact absurd (g.positive t) (Nat.not_lt.mpr h)
  · intro step
    refine ⟨fun t h => (step t).mpr (.inl h),fun t i q keep solo => ?_⟩
    cases e : p t with
    | false =>
      rw [noAction _ _ _ (passTail p (fun k h => (step k).mpr (.inr h)) _ e)]
      exact Nat.zero_le _
    | true =>
      cases f : q t with
      | true =>
        rw [now g e,now g f]
        exact Nat.le_refl _
      | false =>
        have mover : g.turn t = i := by
          apply Classical.byContradiction
          intro ne
          exact Bool.false_ne_true (f.symm.trans ((solo t ne).trans e))
        subst i
        have later := ((step t).mp e).resolve_left (fun h =>
          Bool.false_ne_true (f.symm.trans (keep t h)))
        have hit := (solo (t+1) (Ne.symm (g.distinct t))).trans later
        rw [ownFee g e,punished g f hit]
        exact Nat.le_of_lt (strict t)

-- Does execution at t survive every equilibrium selection?
def Required (g : Game A) (l : Lock) (t : Nat) :=
  ∀ p, Stable g l p → p t = true

-- The least plan supported by the game uses just the finite witnesses.
noncomputable def least (l : Lock) : Plan := by
  classical
  exact fun t => decide (∃ k, t ≤ k ∧ l k)

theorem finiteWitness (l : Lock) (t : Nat) :
    least l t = true ↔ ∃ k, t ≤ k ∧ l k := by
  simp [least]

theorem leastSupported (l : Lock) : Supported l (least l) := by
  intro t
  rw [finiteWitness,finiteWitness]
  constructor
  · rintro ⟨k,le,h⟩
    by_cases e : t = k
    · exact .inl (e.symm ▸ h)
    · exact .inr ⟨k,by omega,h⟩
  · rintro (h | ⟨k,le,h⟩)
    · exact ⟨t,Nat.le_refl _,h⟩
    · exact ⟨k,by omega,h⟩

theorem exactGround (g : Game A) (strict : ∀ t, g.fee t < g.harm) (l : Lock) (t : Nat) :
    Required g l t ↔ ∃ k, t ≤ k ∧ l k := by
  constructor
  · intro req
    exact (finiteWitness l t).mp (req _ ((recursion g strict l _).mpr (leastSupported l)))
  · rintro ⟨k,le,h⟩ p eq
    have forced := eq.1 k h
    cases e : p t with
    | true => rfl
    | false =>
      exact absurd ((passTail p (backwards strict eq) _ e _ le).symm.trans forced)
        Bool.false_ne_true

theorem greatest (g : Game A) (strict : ∀ t, g.fee t < g.harm) (l : Lock) :
    Stable g l comply :=
  (recursion g strict l comply).mpr (fun _ => ⟨fun _ => .inr rfl,fun _ => rfl⟩)

theorem uniqueIff (g : Game A) (strict : ∀ t, g.fee t < g.harm) (l : Lock) :
    (∀ p, Stable g l p → p = comply) ↔ ∀ t, ∃ k, t ≤ k ∧ l k := by
  constructor
  · intro u t
    exact (exactGround g strict l t).mp (fun p h => congrFun (u p h) t)
  · intro cofinal p eq
    exact funext fun t => (exactGround g strict l t).mpr (cofinal t) p eq

-- One commitment arbitrarily far away forces the prefix but does not
-- determine what happens beyond it. No commitment forces no prefix.
theorem oneLock (g : Game A) (strict : ∀ t, g.fee t < g.harm) (n t : Nat) :
    Required g (fun k => k = n) t ↔ t ≤ n := by
  simp [exactGround g strict]

-- A procedure may read the entire contingent plan, including choices
-- at unvisited depths. It still cannot detect a lock from this alone.
theorem noDetector (g : Game A) (strict : ∀ t, g.fee t < g.harm) (n : Nat) :
    ¬ ∃ detect : Plan → Prop, ∀ l p,
      (l = voluntary ∨ l = (fun k => k = n)) → Stable g l p → (detect p ↔ Required g l 0) := by
  rintro ⟨d,good⟩
  have forced := (oneLock g strict n 0).mpr (Nat.zero_le _)
  have yes := (good (fun k => k = n) _ (.inr rfl) (greatest g strict _) |>.mpr forced)
  have bad := (good voluntary _ (.inl rfl) (greatest g strict _)).mp yes
  simp [exactGround g strict,voluntary] at bad

theorem withoutLock (g : Game A) (strict : ∀ t, g.fee t < g.harm) :
    Stable g voluntary comply ∧ ∀ t, ¬ Required g voluntary t := by
  exact ⟨greatest g strict _,fun t => by simp [exactGround g strict,voluntary]⟩

end Backing

#print axioms Backing.original
#print axioms Backing.passTail
#print axioms Backing.backwards
#print axioms Backing.recursion
#print axioms Backing.finiteWitness
#print axioms Backing.leastSupported
#print axioms Backing.exactGround
#print axioms Backing.greatest
#print axioms Backing.uniqueIff
#print axioms Backing.oneLock
#print axioms Backing.noDetector
#print axioms Backing.withoutLock
