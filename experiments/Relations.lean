import Pairing

namespace Relations
open A03Pair

variable {X Y : Type}

def Stable (R : X → Y → Prop) : Prop :=
  ∀ s t, Admissible (fun _ : X => ()) (fun _ : Y => ()) s t →
    ∀ x y, R x y ↔ R (s x) (t y)

-- A transposition exists even when the underlying sets are infinite.
theorem move (a b : X) : ∃ s : X → X, Bij s ∧ s a = b := by
  classical
  let s := fun x => if x = a then b else if x = b then a else x
  have twice : ∀ x, s (s x) = x := by
    intro x
    by_cases ha : x = a
    · subst x
      by_cases eq : b = a <;> simp [s, eq]
    by_cases hb : x = b
    · subst x
      simp [s, ha]
    simp [s, ha, hb]
  exact ⟨s, inverseGivesBij s s twice twice, by simp [s]⟩

theorem spread {R : X → Y → Prop} (stable : Stable R)
    {a : X} {b : Y} (witness : R a b) (x : X) (y : Y) : R x y := by
  obtain ⟨s, bs, rfl⟩ := move a x
  obtain ⟨t, bt, rfl⟩ := move b y
  exact (stable s t ⟨bs, bt, id, bijId Unit, fun _ => rfl, fun _ => rfl⟩ a b).mp witness

theorem classify (R : X → Y → Prop) :
    Stable R ↔ (∀ x y, ¬ R x y) ∨ (∀ x y, R x y) := by
  constructor
  · intro stable
    by_cases any : ∃ x y, R x y
    · obtain ⟨x,y,h⟩ := any
      exact Or.inr (spread stable h)
    · exact Or.inl fun x y h => any ⟨x,y,h⟩
  · rintro (none | all) s t _ x y
    · exact ⟨fun h => (none x y h).elim, fun h => (none _ _ h).elim⟩
    · exact ⟨fun _ => all _ _, fun _ => all _ _⟩

-- Keep ALL permutations available on each side, but coordinate the two.
-- This assumes the sides already share an identification of their labels.
def Joint (R : X → X → Prop) : Prop :=
  ∀ s, Bij s → ∀ x y, R x y ↔ R (s x) (s y)

theorem jointEquality : Joint (fun x y : X => x = y) :=
  fun s bij x y => ⟨congrArg s, bij.1 x y⟩

theorem jointInequality : Joint (fun x y : X => x ≠ y) :=
  fun s bij x y => not_congr (jointEquality s bij x y)

-- For each side there is still no privileged point. Equality distinguishes
-- pairs only because of the shared identification across the two sides.
theorem couplingMatters (a b : X) (neq : a ≠ b) :
    Joint (fun x y : X => x = y) ∧ ¬ Stable (fun x y : X => x = y) :=
  ⟨jointEquality, fun stable => neq (spread stable (a := a) (b := a) rfl a b)⟩

end Relations

#print axioms Relations.move
#print axioms Relations.spread
#print axioms Relations.classify
#print axioms Relations.jointEquality
#print axioms Relations.jointInequality
#print axioms Relations.couplingMatters
