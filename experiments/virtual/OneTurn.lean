import Third

/- A prior form allows a single transition, at any point and in either
   orientation. No enumeration of admissible works is required. -/
namespace OneTurn
open Disagreement
variable {S : Type} [LT S] {n f : Work S}

def Allowed (w : Work S) :=
  ∀ i j k, i < j → j < k → w i = w k → w i = w j

-- Two adjacent disputes force an isolated middle in EVERY binary answer.
theorem outside {i j k : S} (ij : i < j) (jk : j < k)
    (d : dispute n f i j) (e : dispute n f j k) {v : Work S} (ok : Answers n f v) :
    ¬ Allowed v := by
  intro old
  exact ok i j d (old i j k ij jk (collapse _ _ _ (ok i j d) (Ne.symm (ok j k e))))

-- Even a parameter chosen after seeing the film cannot select a valid
-- answer if every value of the old generator obeys the old form.
theorem noSelection {I : Type} {i j k : S} (ij : i < j) (jk : j < k)
    (d : dispute n f i j) (e : dispute n f j k)
    (menu : I → Work S) (old : ∀ t, Allowed (menu t)) :
    ¬ ∃ t, Answers n f (menu t) := by
  rintro ⟨t,ok⟩
  exact outside ij jk d e ok (old t)

-- The treatment changes just AFTER scene b.
def cut (b : Nat) : Work Nat := fun i => decide (b < i)

theorem legal (b : Nat) : Allowed (cut b) := by
  intro i j k ij jk eq
  by_cases hi : b < i
  · simp [cut,hi,Nat.lt_trans hi ij]
  · by_cases hj : b < j
    · simp [cut,hi,Nat.lt_trans hj jk] at eq
    · simp [cut,hi,hj]

theorem staggered {a b : Nat} (h : a < b) :
    Miss (cut b) (cut a) ∧ Miss (cut a) (cut b) ∧
    ¬ ∃ v, Allowed v ∧ Answers (cut b) (cut a) v := by
  have left : cut b a = cut b b ∧ cut a a ≠ cut a b := by
    simp [cut,h,Nat.not_lt_of_ge (Nat.le_of_lt h)]
  have right : cut a b = cut a (b+1) ∧ cut b b ≠ cut b (b+1) := by
    simp [cut,h,Nat.lt_succ_of_lt h]
  refine ⟨⟨_,_,left⟩,⟨_,_,right⟩,?_⟩
  rintro ⟨v,old,ok⟩
  exact outside h (Nat.lt_succ_self _) (.inl left) (.inr right) ok old

-- What the pair makes expressible: an interval, not another single cut.
theorem interval {a b : Nat} (h : a < b) (i : Nat) :
    trace (cut b) (cut a) i = true ↔ a < i ∧ i ≤ b := by
  by_cases hi : b < i
  · simp [trace,cut,hi,Nat.lt_trans h hi,Nat.not_le_of_lt hi]
  · simp [trace,cut,hi,Nat.le_of_not_lt hi]

-- Exact boundary. Coincident cuts leave no disagreement.
theorem representable (a b : Nat) :
    (∃ v, Allowed v ∧ Answers (cut b) (cut a) v) ↔ a = b := by
  constructor
  · intro ex
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact ((staggered h).2.2 ex).elim
    · exact h
    · obtain ⟨v,old,ok⟩ := ex
      exact ((staggered h).2.2 ⟨v,old,fun i j d => ok i j d.symm⟩).elim
  · rintro rfl
    exact ⟨_,legal a,repetition (fun _ _ => Iff.rfl) _⟩

-- For two staggered switches, even the weaker standard suffices.
-- There is no scene after the later switch but before the earlier one.
theorem weaker {a b : Nat} (h : a < b) {v : Work Nat}
    (candidate : Third.Candidate (cut b) (cut a) v) :
    Answers (cut b) (cut a) v ∧ ¬ Allowed v := by
  have hole : ¬ Third.Full (cut b) (cut a) := by
    intro full
    obtain ⟨i,late,early⟩ := full true false
    have lt : b < i := of_decide_eq_true late
    simp [cut,Nat.lt_trans h lt] at early
  have ok := Third.enough hole candidate
  exact ⟨ok,fun old => (staggered h).2.2 ⟨v,old,ok⟩⟩

-- Could a spectator already recover the answer from the film alone?
-- For the very same film, two legitimate source novels require
-- incompatible answers, even with a fixed scene correspondence.
theorem sameFilm {a b c : Nat} (ab : a < b) (bc : b < c) :
    ¬ ∃ v, Third.Candidate (cut b) (cut a) v ∧ Third.Candidate (cut c) (cut a) v := by
  rintro ⟨v,left,right⟩
  have first := (weaker ab left).1
  have second := (weaker (Nat.lt_trans ab bc) right).1
  have e : ∃ i j, dispute (cut b) (cut a) i j := by
    obtain ⟨i,j,m⟩ := (staggered ab).1
    exact ⟨i,j,.inl m⟩
  have ac := Nat.lt_trans ab bc
  have diff : cut a a ≠ cut a c := by simp [cut,ac]
  have also : cut b a ≠ cut b c := by simp [cut,bc,Nat.not_lt_of_ge (Nat.le_of_lt ab)]
  have same : cut c a = cut c c := by simp [cut,Nat.not_lt_of_ge (Nat.le_of_lt ac)]
  exact second a c (.inl ⟨same,diff⟩) (cost e first also diff)

end OneTurn

#print axioms OneTurn.outside
#print axioms OneTurn.noSelection
#print axioms OneTurn.legal
#print axioms OneTurn.staggered
#print axioms OneTurn.interval
#print axioms OneTurn.representable
#print axioms OneTurn.weaker
#print axioms OneTurn.sameFilm
