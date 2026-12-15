import OneTurn
import Third

/- Suppose one may *write* an answer and use it in another comparison.
   The old works may switch treatment at most once. Only a pair that
   exhibits a failure on EACH side can license a new work. -/
namespace Rewrites
open Disagreement OneTurn

inductive Generated : Work Nat → Prop where
  | old {w} : Allowed w → Generated w
  | rewrite {n f v} : Generated n → Generated f →
      Third.Candidate n f v → Generated v

def Settles (w : Work Nat) := ∃ b, ∀ i, b ≤ i → w i = w b

theorem oldSettles {w : Work Nat} (old : Allowed w) : Settles w := by
  by_cases h : ∃ b, w b ≠ w 0
  · obtain ⟨b,hb⟩ := h
    have pos : 0 < b := Nat.pos_of_ne_zero (fun eq => hb (congrArg w eq))
    refine ⟨b,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · rfl
    · exact collapse _ _ (w 0) (fun eq => hb (old 0 b i pos lt eq.symm).symm) hb
  · exact ⟨0,fun i _ => Decidable.byContradiction fun ne => h ⟨i,ne⟩⟩

-- Merely respecting jointly identical scenes preserves eventual constancy.
theorem settles {w} (h : Generated w) : Settles w := by
  induction h with
  | old x => exact oldSettles x
  | rewrite _ _ ok left right =>
    obtain ⟨a,ha⟩ := left
    obtain ⟨b,hb⟩ := right
    refine ⟨a+b,?_⟩
    intro i hi
    exact ok.1 i (a+b)
      ((ha i (by omega)).trans (ha (a+b) (by omega)).symm)
      ((hb i (by omega)).trans (hb (a+b) (by omega)).symm)

-- Either an initial segment is uniform or we can exhibit a disagreement.
theorem inspect (w : Work Nat) (b : Nat) (x : Bool) :
    (∀ i, i ≤ b → w i = x) ∨ ∃ i, i ≤ b ∧ w i ≠ x := by
  induction b with
  | zero =>
    by_cases h : w 0 = x
    · exact .inl fun i hi => (congrArg w (Nat.eq_zero_of_le_zero hi)).trans h
    · exact .inr ⟨0,Nat.le_refl _,h⟩
  | succ b ih =>
    by_cases h : w (b+1) = x
    · rcases ih with same | ⟨i,le,ne⟩
      · exact .inl fun i hi => (Nat.eq_or_lt_of_le hi).elim
          (fun eq => (congrArg w eq).trans h) (fun lt => same i (Nat.le_of_lt_succ lt))
      · exact .inr ⟨i,Nat.le_succ_of_le le,ne⟩
    · exact .inr ⟨b+1,Nat.le_refl _,h⟩

def stop (w : Work Nat) (b : Nat) : Work Nat := fun i => if i ≤ b then w i else w b

theorem stopped (w : Work Nat) (b i : Nat) (h : b ≤ i) : stop w b i = w b := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · simp [stop]
  · simp [stop,Nat.not_le_of_lt lt]

-- Peel off the last switch. A solitary switch is old. In the other
-- case the two inputs genuinely fail on different pairs of scenes.
theorem byBound (b : Nat) (w : Work Nat) (tail : ∀ i, b ≤ i → w i = w b) :
    Generated w := by
  induction b generalizing w with
  | zero =>
    exact .old (fun i j _ _ _ _ => (tail i (Nat.zero_le i)).trans (tail j (Nat.zero_le j)).symm)
  | succ b ih =>
    by_cases eq : w (b+1) = w b
    · apply ih
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · rfl
      · exact (tail i lt).trans eq
    rcases inspect w b (w b) with same | ⟨i,le,ne⟩
    · apply Generated.old
      intro x y z xy yz ends
      by_cases lo : y ≤ b
      · exact (same x (by omega)).trans (same y lo).symm
      · exact ends.trans ((tail z (by omega)).trans (tail y (by omega)).symm)
    · have gen := ih (stop w b) (fun j hj =>
        (stopped w b j hj).trans (stopped w b b (Nat.le_refl b)).symm)
      have fuse : trace (stop w b) (cut b) = w := by
        funext j
        by_cases hj : j ≤ b
        · simp [trace,cut,stop,hj,Nat.not_lt_of_ge hj]
        · have lt : b < j := Nat.lt_of_not_ge hj
          have flip : ∀ a d : Bool, d ≠ a → Bool.xor a true = d := by decide
          simp only [trace,cut,stopped w b j (by omega),decide_eq_true lt,flip _ _ eq,tail j lt]
      have ok := Third.existsThird (n := stop w b) (f := cut b)
        ⟨b,b+1,by simp [stop,Nat.not_succ_le_self],by simp [cut]⟩
        ⟨i,b,by simp [cut,Nat.not_lt_of_ge le],by simpa [stop,le] using ne⟩
      rw [fuse] at ok
      exact .rewrite gen (.old (legal b)) ok

theorem grammar (w : Work Nat) : Generated w ↔ Settles w :=
  ⟨settles,fun ⟨b,h⟩ => byBound b w h⟩

theorem anyPrefix (w : Work Nat) (b : Nat) :
    ∃ v, Generated v ∧ ∀ i, i ≤ b → v i = w i := by
  refine ⟨stop w b,byBound b _ (fun i hi =>
    (stopped w b i hi).trans (stopped w b b (Nat.le_refl b)).symm),?_⟩
  intro i hi
  simp [stop,hi]

def alternate : Work Nat
  | 0 => false
  | i+1 => !(alternate i)

theorem noLimit : ¬ Generated alternate := by
  intro h
  obtain ⟨b,tail⟩ := settles h
  have eq := tail (b+1) (Nat.le_succ _)
  change (!alternate b) = alternate b at eq
  cases hb : alternate b <;> simp [hb] at eq

end Rewrites

#print axioms Rewrites.oldSettles
#print axioms Rewrites.settles
#print axioms Rewrites.inspect
#print axioms Rewrites.stopped
#print axioms Rewrites.byBound
#print axioms Rewrites.grammar
#print axioms Rewrites.anyPrefix
#print axioms Rewrites.noLimit
