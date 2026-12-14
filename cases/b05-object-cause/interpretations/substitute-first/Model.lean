import Init

set_option autoImplicit false

namespace SupportB05

inductive Disc where
  | firstIssue
  | reissue
  deriving DecidableEq

/-- Two separable properties: the recording and the numbered original.
    The same type represents sought or already possessed properties. -/
structure Features where
  recording : Bool
  number : Bool
  deriving DecidableEq

def supplies : Disc → Features
  | .firstIssue => ⟨true, true⟩
  | .reissue => ⟨true, false⟩

def useful (wanted owned : Features) (d : Disc) : Bool :=
  (wanted.recording && !owned.recording && (supplies d).recording) ||
  (wanted.number && !owned.number && (supplies d).number)

/-- Fixed priority: the first useful disc on the shelf is sought. -/
def seek (wanted owned : Features) (shelf : List Disc) : Option Disc :=
  shelf.find? (useful wanted owned)

def empty : Features := ⟨false, false⟩
def listener : Features := ⟨true, false⟩
def collector : Features := ⟨false, true⟩
def both : Features := ⟨true, true⟩
def catalog : List Disc := [.firstIssue, .reissue]

/-- The original remains in stock throughout both observations. -/
def observations (w : Features) : Option Disc × Option Disc :=
  (seek w empty catalog, seek w (supplies .reissue) catalog)

theorem exactResponse (w : Features) :
    observations w =
      (if w.recording || w.number then some .firstIssue else none,
       if w.number then some .firstIssue else none) := by
  rcases w with ⟨t, n⟩
  cases t <;> cases n <;> rfl

theorem targetInsufficient :
    ¬ ∃ f : Option Disc → Option Disc, ∀ w,
       f (observations w).1 = (observations w).2 := by
  rintro ⟨f, h⟩
  have a : f (some .firstIssue) = none := h listener
  have b : f (some .firstIssue) = some .firstIssue := h collector
  cases a.symm.trans b

/-- With those two observations, stopping identifies one of the four
    profiles exactly, but continuing does not. -/
theorem stoppingIdentifies (w : Features) :
    observations w = (some .firstIssue, none) ↔ w = listener := by
  rcases w with ⟨t, n⟩
  cases t <;> cases n <;> rw [exactResponse] <;> simp [listener]

theorem persistingAmbiguous :
    observations both = observations collector ∧
    both ≠ collector ∧
    seek both empty [.reissue] ≠ seek collector empty [.reissue] := by
  exact ⟨rfl, by decide, by change (some Disc.reissue) ≠ none; decide⟩

theorem stableConditionNewTarget :
    seek listener empty catalog = some .firstIssue ∧
    seek listener empty [.reissue] = some .reissue := ⟨rfl, rfl⟩

/-- Use independent trials: reissue *offered alone* at baseline, and
    original still offered *after* supplying the reissue. -/
def readBack (w : Features) : Features :=
  ⟨(seek w empty [.reissue]).isSome, (observations w).2.isSome⟩

theorem twoProbesRecover (w : Features) : readBack w = w := by
  rcases w with ⟨t, n⟩
  cases t <;> cases n <;> rfl

end SupportB05

#print axioms SupportB05.exactResponse
#print axioms SupportB05.targetInsufficient
#print axioms SupportB05.stoppingIdentifies
#print axioms SupportB05.persistingAmbiguous
#print axioms SupportB05.stableConditionNewTarget
#print axioms SupportB05.twoProbesRecover
