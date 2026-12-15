import Punctuation

/- Negative control. Later information can settle a question about a
   fixed past. Can it make a previously impossible answer possible? -/
namespace Earlier
open CommitmentB02

variable {W : Type} {before after : W → Prop} {claim : W → Prop}

def May (evidence claim : W → Prop) := ∃ w, evidence w ∧ claim w
def Must (evidence claim : W → Prop) := ∀ w, evidence w → claim w

theorem refinement (more : ∀ w, after w → before w) :
    (May after claim → May before claim) ∧
    (Must before claim → Must after claim) :=
  ⟨fun ⟨w,hw,h⟩ => ⟨w,more w hw,h⟩,fun known w hw => known w (more w hw)⟩

-- If both the evidence and the question change, a new positive
-- possibility under refinement needs a witness whose old test failed.
theorem changed {later : W → Prop} (more : ∀ w, after w → before w)
    (old : ¬ May before claim) (now : May after later) :
    ∃ w, after w ∧ later w ∧ ¬ claim w := by
  obtain ⟨w,hw,p⟩ := now
  exact ⟨w,hw,p,fun h => old ⟨w,more w hw,h⟩⟩

-- Apply the test to the actual second B02 grammar, including its end signal.
def evidence (i : Input) (p : Parse) := p ∈ grammar ∧ fits i p = true

theorem reading (i : Input) (r : Role) :
    possible i r = true ↔ May (evidence i) (fun p => zai p = r) := by
  unfold possible
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,m,h⟩
    obtain ⟨f,eq⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨p,⟨m,f⟩,of_decide_eq_true eq⟩
  · rintro ⟨p,⟨m,f⟩,eq⟩
    exact ⟨p,m,(Bool.and_eq_true _ _).mpr ⟨f,decide_eq_true eq⟩⟩

theorem noNewRole {xs ys : List Char} (h : List.IsPrefix xs ys) (r : Role) :
    possible (.ended ys) r = true → possible (.reading xs) r = true := by
  rw [reading,reading]
  apply (refinement _).1
  rintro p ⟨m,f⟩
  have eq : ys = spell p := eq_of_beq f
  exact ⟨m,List.isPrefixOf_iff_prefix.mpr (eq ▸ h)⟩

theorem b02 :
    possible (.reading shared) .progressive = true ∧
    possible (.reading shared) .locative = true ∧
    possible (.ended (spell workText)) .progressive = false ∧
    revised eager workText ∧ ¬ revised cautious workText :=
  ⟨overlap.2.2.1,overlap.2.2.2,rfl,sameEndDifferentHistory.2⟩

end Earlier

#print axioms Earlier.refinement
#print axioms Earlier.changed
#print axioms Earlier.reading
#print axioms Earlier.noNewRole
#print axioms Earlier.b02
