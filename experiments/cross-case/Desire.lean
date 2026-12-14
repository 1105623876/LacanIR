import Records

/- Test what B05's feature-recovery theorem can identify. -/
namespace Desire
open SupportB05

abbrev Policy := Features → List Disc → Option Disc

-- Give the experimenter ALL observations in the original proof, including
-- the separate reissue-only test. The fourth possible trial is held out.
def trials (p : Policy) :=
  (p empty catalog, p (supplies .reissue) catalog, p empty [.reissue])

def decode (p : Policy) : Features :=
  ⟨(p empty [.reissue]).isSome, (p (supplies .reissue) catalog).isSome⟩

theorem oldDecoder (w : Features) : decode (seek w) = w := twoProbesRecover w

-- Under the original rule, having a first pressing exhausts every demand.
theorem saturation (w : Features) (xs : List Disc) :
    seek w (supplies .firstIssue) xs = none := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    unfold seek at *
    have stop : useful w (supplies .firstIssue) d = false := by simp [useful, supplies]
    rw [List.find?_cons, stop]
    exact ih

-- A general restriction on *all* fixed eligibility rules, even with
-- additional intrinsic features. Keeping only the chosen item preserves it.
theorem singleton {X : Type} (ok : X → Bool) {xs : List X} {x : X}
    (h : xs.find? ok = some x) : [x].find? ok = some x := by
  have accepts : ok x = true := List.find?_some h
  simp [accepts]

-- A rival reading: the original is only sought when it can be compared
-- with a reissue on display. The reissue need not be wanted or acquired.
def compareOnDisplay (owned : Features) (xs : List Disc) : Option Disc :=
  if xs.contains .reissue then seek collector owned xs else none

theorem observationalTie :
    trials compareOnDisplay = trials (seek collector) ∧
    decode compareOnDisplay = collector ∧
    compareOnDisplay empty [.firstIssue] = none ∧
    seek collector empty [.firstIssue] = some .firstIssue :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem beyondFixedFeatures :
    ¬ ∃ ok : Disc → Bool, ∀ xs : List Disc, xs.find? ok = compareOnDisplay empty xs := by
  rintro ⟨ok, fits⟩
  have chosen : catalog.find? ok = some .firstIssue := fits catalog
  have gone : [Disc.firstIssue].find? ok = none := fits [.firstIssue]
  have impossible := (singleton ok chosen).symm.trans gone
  cases impossible

end Desire

#print axioms Desire.oldDecoder
#print axioms Desire.saturation
#print axioms Desire.singleton
#print axioms Desire.observationalTie
#print axioms Desire.beyondFixedFeatures
