import Init

set_option autoImplicit false

namespace MirrorB01

/-- Three load units, for example, could be supplied by the body alone
    or jointly with a hidden support. The report is an independent datum. -/
structure Trial where
  load : Nat
  body : Nat
  brace : Nat
  claimsSelf : Bool

/-- A pose can reveal how much load is borne, up to the amount requested.
    Even this reading is more informative than a yes/no silhouette. -/
def pose (s : Trial) : Nat := min s.load (s.body + s.brace)

def record (s : Trial) : Nat × Nat × Bool := (s.load, pose s, s.claimsSelf)

def takenAsSelf (s : Trial) : Prop := s.claimsSelf = true ∧ pose s = s.load

def releaseBrace (s : Trial) : Trial := { s with brace := 0 }

def independent (s : Trial) : Prop := pose (releaseBrace s) = s.load

private theorem full {a b : Nat} : min a b = a ↔ a ≤ b := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.le_of_eq h.symm) (Nat.min_le_right a b)
  · exact Nat.min_eq_left

theorem exactGap (s : Trial) (h : s.claimsSelf = true) :
    (takenAsSelf s ∧ ¬ independent s) ↔
      s.body < s.load ∧ s.load ≤ s.body + s.brace := by
  constructor
  · rintro ⟨⟨_, hpose⟩, hn⟩
    exact ⟨Nat.not_le.mp (fun hb => hn (full.mpr hb)), full.mp hpose⟩
  · rintro ⟨hlt, hle⟩
    exact ⟨⟨h, full.mpr hle⟩, fun hi => Nat.not_le_of_lt hlt (full.mp hi)⟩

theorem noHiddenSupport (s : Trial) (hb : s.brace = 0) :
    takenAsSelf s → independent s := by
  intro h
  unfold independent pose releaseBrace
  have hm := h.2
  unfold pose at hm
  rw [hb] at hm
  exact hm

def aided : Trial := ⟨3, 1, 2, true⟩
def unaided : Trial := ⟨3, 3, 0, true⟩

/-- The failure occurs within the class that reports the complete pose as self. -/
theorem noOneFrameRule :
    ¬ ∃ decode : (Nat × Nat × Bool) → Prop,
      ∀ s, takenAsSelf s → (decode (record s) ↔ independent s) := by
  rintro ⟨decode, correct⟩
  have hy := (correct unaided ⟨rfl, rfl⟩).mpr rfl
  have hn : ¬ independent aided := by
    change ¬ (1 : Nat) = 3
    decide
  exact hn ((correct aided ⟨rfl, rfl⟩).mp hy)

/-- Two visits to the same postulated individual, with the same load.
    No transition law, learning mechanism or causal role of seeing is assumed. -/
def precedesControl (t : Nat → Trial) : Prop :=
  takenAsSelf (t 0) ∧ ¬ independent (t 0) ∧
  ∃ n : Nat, 0 < n ∧ (t n).load = (t 0).load ∧ independent (t n)

def progressing : Nat → Trial
  | 0 => aided
  | _ + 1 => unaided

theorem indistinguishableCourses :
    (∀ n, record (progressing n) = record aided) ∧
    precedesControl progressing ∧ ¬ precedesControl (fun _ => aided) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    cases n <;> rfl
  · refine ⟨⟨rfl, rfl⟩, ?_, 1, by decide, rfl, rfl⟩
    change ¬ (1 : Nat) = 3
    decide
  · rintro ⟨_, h, _, _, _, hi⟩
    exact h hi

end MirrorB01

#print axioms MirrorB01.exactGap
#print axioms MirrorB01.noHiddenSupport
#print axioms MirrorB01.noOneFrameRule
#print axioms MirrorB01.indistinguishableCourses
