import Domain

/- A check on the A02 interpretation only. What extra information lets
   the positive extension of a partial predicate determine its gaps? -/
namespace FunctionGap
open A02

variable {X : Type} (f : X → Option Bool)

-- The proposed converse uses a fixed ambient type. It costs exactly the
-- exclusion of all defined negative values, which is A02's OnDomain.
theorem complementIff :
    (∀ x, f x = none ↔ f x ≠ some true) ↔ OnDomain f := by
  constructor
  · intro h
    rintro ⟨x,b,hb⟩
    change f x = some true
    cases b with
    | true => exact hb
    | false =>
      have gap := (h x).mpr (by rw [hb]; decide)
      rw [hb] at gap
      contradiction
  · intro all x
    constructor
    · intro gap
      rw [gap]
      decide
    · intro no
      cases eq : f x with
      | none => rfl
      | some b => exact False.elim (no (all ⟨x,b,eq⟩))

theorem positiveAlone :
    (∀ x, reciprocalPositive x = some true ↔ explicitlyNegative x = some true) ∧
    Gap reciprocalPositive ∧ ¬ Gap explicitlyNegative :=
  ⟨fun x => by cases x <;> decide,restrictedPair.2.2.1,erasedDifference.2.2.1⟩

end FunctionGap

#print axioms FunctionGap.complementIff
#print axioms FunctionGap.positiveAlone
