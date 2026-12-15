/- One shared set of scenes. A work partitions them by a repeatable
   treatment. Labels need not have a common meaning across media. -/
namespace Disagreement
variable {S A B C : Type}

def Same (n : S → A) (f : S → B) :=
  ∀ i j, n i = n j ↔ f i = f j

def Miss (n : S → A) (f : S → B) :=
  ∃ i j, n i = n j ∧ f i ≠ f j

def dispute (n : S → A) (f : S → B) (i j : S) :=
  (n i = n j ∧ f i ≠ f j) ∨ (f i = f j ∧ n i ≠ n j)

-- A normative choice made in this experiment: preserve every contrast
-- on which the two works disagree. No instruction on the other pairs.
def Answers (n : S → A) (f : S → B) (v : S → C) :=
  ∀ i j, dispute n f i j → v i ≠ v j

theorem invariant {D E : Type} {n : S → A} {f : S → B} {m : S → D} {g : S → E}
    (left : Same n m) (right : Same f g) (i j : S) :
    dispute n f i j ↔ dispute m g i j := by
  unfold dispute
  rw [ne_eq,ne_eq,left i j,right i j]

theorem noRecode {n : S → A} {f : S → B} (h : Miss n f) (read : A → C) :
    ¬ Answers n f (read ∘ n) := by
  obtain ⟨i,j,eq,ne⟩ := h
  exact fun ok => ok i j (.inl ⟨eq,ne⟩) (congrArg read eq)

theorem bothFail {n : S → A} {f : S → B} (hn : Miss n f) (hf : Miss f n) :
    ¬ Answers n f n ∧ ¬ Answers n f f := by
  obtain ⟨i,j,eq,ne⟩ := hf
  exact ⟨noRecode hn id,fun ok => ok i j (.inr ⟨eq,ne⟩) eq⟩

abbrev Work (S : Type) := S → Bool

-- A construction, not part of the definition of Answers.
def trace (n f : Work S) : Work S := fun i => Bool.xor (n i) (f i)

theorem contrast (n f : Work S) (i j : S) :
    dispute n f i j ↔ trace n f i ≠ trace n f j := by
  have table : ∀ a b c d : Bool,
      ((a = c ∧ b ≠ d) ∨ (b = d ∧ a ≠ c)) ↔ Bool.xor a b ≠ Bool.xor c d := by decide
  exact table _ _ _ _

theorem realizes (n f : Work S) : Answers n f (trace n f) :=
  fun i j => (contrast n f i j).mp

-- Two labels leave no room to distinguish two scenes that must
-- both differ from the same third scene.
theorem collapse : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide

variable {n f v : Work S}

theorem forced (h : ∃ i j, dispute n f i j) (ok : Answers n f v) :
    Same v (trace n f) := by
  obtain ⟨a,b,d⟩ := h
  intro i j
  have sep (x y : S) : trace n f x ≠ trace n f y → v x ≠ v y :=
    fun ne => ok x y ((contrast n f x y).mpr ne)
  constructor
  · exact fun eq => Decidable.byContradiction fun ne => sep i j ne eq
  · intro eq
    have other : ∃ k, trace n f i ≠ trace n f k := by
      by_cases e : trace n f i = trace n f a
      · exact ⟨b,fun same => (contrast n f a b).mp d (e.symm.trans same)⟩
      · exact ⟨a,e⟩
    obtain ⟨k,ne⟩ := other
    exact collapse _ _ _ (sep _ _ ne) (sep _ _ (eq ▸ ne))

-- A cost of the positive rule, not an added prohibition.
theorem cost (h : ∃ i j, dispute n f i j) (ok : Answers n f v)
    {i j : S} (dn : n i ≠ n j) (df : f i ≠ f j) : v i = v j := by
  apply (forced h ok i j).mpr
  apply Decidable.byContradiction
  intro ne
  exact ((contrast n f i j).mpr ne).elim (fun k => dn k.1) (fun k => df k.1)

-- If the works make precisely the same distinctions the test is empty.
theorem repetition (s : Same n f) (w : S → C) : Answers n f w := by
  rintro i j (⟨e,ne⟩ | ⟨e,ne⟩)
  · exact (ne ((s i j).mp e)).elim
  · exact (ne ((s i j).mpr e)).elim

-- Keep all distinctions by using joint descriptions. This solution can
-- be strictly finer than any two-label answer.
theorem together (a : S → A) (b : S → B) : Answers a b (fun i => (a i,b i)) := by
  rintro i j (⟨_,ne⟩ | ⟨_,ne⟩) eq
  · exact ne (congrArg Prod.snd eq)
  · exact ne (congrArg Prod.fst eq)

-- Each member of the triple can play the third role. This algebra
-- alone cannot recover production order or aesthetic superiority.
theorem rotation (n f : Work S) :
    Answers n f (trace n f) ∧ Answers f (trace n f) n ∧ Answers (trace n f) n f := by
  have table : ∀ a b : Bool, Bool.xor b (Bool.xor a b) = a ∧
      Bool.xor (Bool.xor a b) a = b := by decide
  have x : trace f (trace n f) = n := funext fun i => (table (n i) (f i)).1
  have y : trace (trace n f) n = f := funext fun i => (table (n i) (f i)).2
  have a := realizes f (trace n f)
  have b := realizes (trace n f) n
  rw [x] at a
  rw [y] at b
  exact ⟨realizes _ _,a,b⟩

end Disagreement

#print axioms Disagreement.invariant
#print axioms Disagreement.noRecode
#print axioms Disagreement.bothFail
#print axioms Disagreement.contrast
#print axioms Disagreement.realizes
#print axioms Disagreement.collapse
#print axioms Disagreement.forced
#print axioms Disagreement.cost
#print axioms Disagreement.repetition
#print axioms Disagreement.together
#print axioms Disagreement.rotation
