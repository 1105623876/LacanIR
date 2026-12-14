import NotAll
import Domain

namespace ExceptionTest
open Kripke

-- Use the very same notion of negation and the same domain on both sides.
theorem noMalePair {W D : Type} {F : Frame W} (p : D → Fact F) (w : W) :
    ¬ ((forallF p).holds w ∧ (exception p).holds w) := by
  rintro ⟨all, x, never⟩
  exact never w (F.refl w) (all w (F.refl w) x)

-- On exactly the same frame and domain as the not-all witness, a control.
def constant (_ : Nat) : Fact Chain.frame where
  holds _ := True
  persist _ _ := True.intro

theorem coexistenceNotImplication (n : Nat) :
    ((noException Chain.atom).holds n ∧ (notAll Chain.atom).holds n) ∧
    ((noException constant).holds n ∧ ¬ (notAll constant).holds n) := by
  refine ⟨Chain.pair n, ?_, fun h => h n (Nat.le_refl _) (fun _ _ _ => True.intro)⟩
  rintro w _ ⟨x, never⟩
  exact never w (Nat.le_refl _) True.intro

open A02
variable {X : Type}

-- Delete every undefined input, keeping each remaining value unchanged.
def trim (f : X → Option Bool) (x : Admissible f) := f x.val

theorem deletion (f : X → Option Bool) :
    ¬ Gap (trim f) ∧ (OnDomain (trim f) ↔ OnDomain f) := by
  constructor
  · rintro ⟨⟨x, b, eq⟩, noneAt⟩
    change f x = none at noneAt
    rw [eq] at noneAt
    cases noneAt
  · exact ⟨fun h x => h ⟨x, x.property⟩, fun h x => h x.val⟩

-- Any notion of "whole" preserved by trimming, if it requires a gap,
-- must be empty of instances. This isolates a cost of the proposed reading.
theorem invarianceCost
    (whole : {Y : Type} → (Y → Option Bool) → Prop)
    (stable : ∀ {Y : Type} (f : Y → Option Bool), whole f → whole (trim f))
    (requiresGap : ∀ {Y : Type} (f : Y → Option Bool), whole f → Gap f)
    (f : X → Option Bool) : ¬ whole f :=
  fun h => (deletion f).1 (requiresGap (trim f) (stable f h))

end ExceptionTest

#print axioms ExceptionTest.noMalePair
#print axioms ExceptionTest.coexistenceNotImplication
#print axioms ExceptionTest.deletion
#print axioms ExceptionTest.invarianceCost
