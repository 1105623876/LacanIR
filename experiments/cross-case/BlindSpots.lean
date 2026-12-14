import Signs
import Attribution

namespace BlindSpots

-- A07 proves that the first sign and the roster do not suffice.
-- Do the two attested rows actually require both signs?
open A07

def readSecond : Sign → Position
  | .absent => .recordedMissing
  | _ => .summoned

theorem secondSuffices {s t : Sign} {p : Position} (h : Represents s t p) :
    readSecond t = p := by
  cases h <;> rfl

theorem firstIsConstant {s t : Sign} {p : Position} (h : Represents s t p) :
    s = .seven := by
  cases h <;> rfl

-- Characterize exactly when the second sign can be used on its own.
-- The default on unobserved signs has no bearing on the test.
theorem secondOnlyIff (R : Sign → Sign → Position → Prop) :
    (∃ read : Sign → Position, ∀ s t p, R s t p → read t = p) ↔
    (∀ s s' t p q, R s t p → R s' t q → p = q) := by
  constructor
  · rintro ⟨read, rule⟩ s s' t p q hp hq
    exact (rule s t p hp).symm.trans (rule s' t q hq)
  · intro unique
    classical
    refine ⟨fun t => if ∃ s, R s t .summoned then .summoned else .recordedMissing, ?_⟩
    intro s t p hp
    change (if ∃ u, R u t .summoned then Position.summoned else .recordedMissing) = p
    by_cases h : ∃ u, R u t .summoned
    · simp [h]
      obtain ⟨s',hs⟩ := h
      exact unique _ _ _ _ _ hs hp
    · simp [h]
      cases p with
      | summoned => exact (h ⟨s,hp⟩).elim
      | recordedMissing => rfl

-- C01 as a control: the generic lemma knows nothing about signifiers.
theorem freeField {X Y : Type} (x : X) (target : Y → Prop) :
    (∃ read : X → Prop, ∀ y, read x ↔ target y) ↔
    (∀ y z, target y ↔ target z) := by
  constructor
  · rintro ⟨read, h⟩ y z
    exact (h y).symm.trans (h z)
  · intro const
    exact ⟨fun _ => ∃ z, target z, fun y =>
      ⟨fun ⟨z,hz⟩ => (const z y).mp hz, fun h => ⟨y,h⟩⟩⟩

-- Recover exactly the earlier result without opening the symbolic position.
theorem attribution (p : C01.Position) (answer : List Nat) :
    ¬ ∃ read : C01.Position → List Nat → Prop,
      ∀ n, read p answer ↔ C01.Endorsed ⟨n,answer⟩ := by
  rintro ⟨read, rule⟩
  have uniform := (freeField (p,answer) (fun n => C01.Endorsed ⟨n,answer⟩)).mp
    ⟨fun x => read x.1 x.2,rule⟩
  have absurd : (none : Option C01.Person) = some .present :=
    (uniform (some .present) none).mp rfl
  cases absurd

end BlindSpots

#print axioms BlindSpots.secondSuffices
#print axioms BlindSpots.firstIsConstant
#print axioms BlindSpots.secondOnlyIff
#print axioms BlindSpots.freeField
#print axioms BlindSpots.attribution
