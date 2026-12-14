import Init

set_option autoImplicit false

namespace CommitmentB02

inductive Role where
  | progressive
  | locative
  deriving DecidableEq

inductive ObjectWord where
  | allCases
  | physics

inductive Parse where
  | studies (obj : ObjectWord)
  | atInstitute (working : Bool)

def showObject : ObjectWord → List Char
  | .allCases => ['所', '有', '案', '例']
  | .physics => ['量', '子', '力', '学']

def spell : Parse → List Char
  | .studies obj => ['他', '在', '研', '究'] ++ showObject obj
  | .atInstitute work => ['他', '在', '研', '究', '所'] ++ (if work then ['工', '作'] else [])

def zai : Parse → Role
  | .studies _ => .progressive
  | .atInstitute _ => .locative

def grammar : List Parse :=
  [.studies .allCases, .studies .physics, .atInstitute true, .atInstitute false]

inductive Input where
  | reading (xs : List Char)
  | ended (xs : List Char)

def fits (i : Input) (p : Parse) : Bool :=
  match i with
  | .reading xs => xs.isPrefixOf (spell p)
  | .ended xs => xs == spell p

def possible (i : Input) (r : Role) : Bool :=
  grammar.any fun p => fits i p && decide (zai p = r)

def shared : List Char := ['他', '在', '研', '究', '所']
def casesText := Parse.studies .allCases
def workText := Parse.atInstitute true

theorem overlap :
    List.IsPrefix shared (spell casesText) ∧ List.IsPrefix shared (spell workText) ∧
    possible (.reading shared) .progressive = true ∧
    possible (.reading shared) .locative = true := by
  exact ⟨⟨['有', '案', '例'], rfl⟩, ⟨['工', '作'], rfl⟩, rfl, rfl⟩

/-- Candidate sets and reports are different objects. A public report
    need not be made even when the candidate set is nonempty. -/
abbrev Reader := Input → Option Role

def uniqueChoice (p : Role → Bool) : Option Role :=
  match p .progressive, p .locative with
  | true, false => some .progressive
  | false, true => some .locative
  | _, _ => none

def cautious : Reader := fun i => uniqueChoice (possible i)

theorem sixthOrEnd :
    cautious (.reading shared) = none ∧
    cautious (.ended shared) = some .locative ∧
    cautious (.reading ((spell casesText).take 6)) = some .progressive ∧
    cautious (.reading ((spell workText).take 6)) = some .locative :=
  ⟨rfl, rfl, rfl, rfl⟩

def correct (read : Reader) (p : Parse) : Prop :=
  read (.ended (spell p)) = some (zai p)

def revised (read : Reader) (p : Parse) : Prop :=
  ∃ xs initial final, List.IsPrefix xs (spell p) ∧
    read (.reading xs) = some initial ∧ read (.ended (spell p)) = some final ∧
    initial ≠ final

def mustAnswer (read : Reader) : Prop := ∃ r, read (.reading shared) = some r

/-- If the reader must answer on the common prefix, one specific continuation
    will expose either a wrong/missing final report or a public reversal. -/
theorem errorOrRevision (read : Reader) (forced : mustAnswer read) :
    (¬ correct read casesText ∨ revised read casesText) ∨
    (¬ correct read workText ∨ revised read workText) := by
  obtain ⟨r, h⟩ := forced
  cases r with
  | progressive =>
    right
    by_cases hw : read (.ended (spell workText)) = some (zai workText)
    · exact Or.inr ⟨shared, _, _, overlap.2.1, h, hw, by decide⟩
    · exact Or.inl hw
  | locative =>
    left
    by_cases hc : read (.ended (spell casesText)) = some (zai casesText)
    · exact Or.inr ⟨shared, _, _, overlap.1, h, hc, by decide⟩
    · exact Or.inl hc

theorem forcedCorrectRevises (read : Reader) (forced : mustAnswer read)
    (hc : correct read casesText) (hw : correct read workText) :
    revised read casesText ∨ revised read workText := by
  rcases errorOrRevision read forced with (e | r) | (e | r)
  · exact False.elim (e hc)
  · exact Or.inl r
  · exact False.elim (e hw)
  · exact Or.inr r

private theorem uniqueAgrees (p : Role → Bool) (a r : Role)
    (ha : p a = true) (hr : uniqueChoice p = some r) : r = a := by
  cases a <;> cases r <;> cases hx : p .progressive <;> cases hy : p .locative <;>
    simp_all [uniqueChoice]

private theorem included (p : Parse) (xs : List Char) (h : List.IsPrefix xs (spell p)) :
    possible (.reading xs) (zai p) = true := by
  apply List.any_eq_true.mpr
  refine ⟨p, ?_, ?_⟩
  · cases p with
    | studies obj => cases obj <;> simp [grammar]
    | atInstitute work => cases work <;> simp [grammar]
  · exact (Bool.and_eq_true _ _).mpr ⟨List.isPrefixOf_iff_prefix.mpr h, by simp⟩

theorem deferredCorrect (p : Parse) : correct cautious p := by
  cases p with
  | studies obj => cases obj <;> rfl
  | atInstitute work => cases work <;> rfl

/-- Stronger than withholding the single report at shared: for every parse,
    no report at *any* unfinished prefix is later contradicted. -/
theorem deferredNeverRevises (p : Parse) : ¬ revised cautious p := by
  rintro ⟨xs, a, b, h, hi, hf, hn⟩
  have ha := uniqueAgrees _ _ _ (included p xs h) hi
  have hb : b = zai p := Option.some.inj (hf.symm.trans (deferredCorrect p))
  exact hn (ha.trans hb.symm)

def eager : Reader
  | .reading xs => if xs = shared then some .progressive else cautious (.reading xs)
  | .ended xs => cautious (.ended xs)

theorem sameEndDifferentHistory :
    (∀ xs, eager (.ended xs) = cautious (.ended xs)) ∧
    revised eager workText ∧ ¬ revised cautious workText := by
  refine ⟨fun _ => rfl, ?_, deferredNeverRevises _⟩
  exact ⟨shared, .progressive, .locative, overlap.2.1, rfl, rfl, by decide⟩

end CommitmentB02

#print axioms CommitmentB02.overlap
#print axioms CommitmentB02.sixthOrEnd
#print axioms CommitmentB02.errorOrRevision
#print axioms CommitmentB02.forcedCorrectRevises
#print axioms CommitmentB02.deferredCorrect
#print axioms CommitmentB02.deferredNeverRevises
#print axioms CommitmentB02.sameEndDifferentHistory
