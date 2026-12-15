import Adaptation

/- Keep every comparison rule fixed. Only the actual works may be
   inputs. A candidate, published or not, can be the output.
   A score must respect renaming and all comparisons, at once. -/
namespace Publication
open Disagreement Third
variable {S : Type} {n f v : Work S}

def Rankable (actual : Work S → Prop) :=
  ∃ score : Work S → Nat,
    (∀ x y, Same x y → score x = score y) ∧
    ∀ x y z, actual x → actual y → Candidate x y z →
      score x < score z ∧ score y < score z

def pair (n f w : Work S) := w = n ∨ w = f
def shelf (n f v w : Work S) := w = n ∨ w = f ∨ w = v

theorem exchange (h : Candidate n f v) : Candidate f n v :=
  ⟨fun i j a b => h.1 i j b a,h.2.2,h.2.1⟩

theorem separate (h : Miss n v) : ¬ Same n v := by
  obtain ⟨i,j,e,d⟩ := h
  exact fun same => d ((same i j).mp e)

theorem reflects (h : Same n f) : Same n v ↔ Same f v :=
  ⟨fun s i j => (h i j).symm.trans (s i j),fun s i j => (h i j).trans (s i j)⟩

theorem reverseMiss (h : Candidate n f v) : Miss v n := by
  obtain ⟨i,j,e,d⟩ := h.2.1
  obtain ⟨a,b,g,k⟩ := h.2.2
  have diff : n a ≠ n b := fun eq => k (h.1 a b eq g)
  have witness (x : S) (hx : n x ≠ n i) : Miss v n := by
    rcases Third.two _ _ (v x) d with hi | hj
    · exact ⟨x,i,hi,hx⟩
    · exact ⟨x,j,hj,fun eq => hx (eq.trans e.symm)⟩
  by_cases eq : n a = n i
  · exact witness b (fun same => diff (eq.trans same.symm))
  · exact witness a eq

theorem split (h : Candidate n f v) : Miss n f := by
  obtain ⟨i,j,e,d⟩ := h.2.1
  exact ⟨i,j,e,fun eq => d (h.1 i j e eq)⟩

-- No answer can recycle an input, even under a change of labels.
theorem before (n f : Work S) : Rankable (pair n f) := by
  classical
  let score := fun w : Work S => if Same w n ∨ Same w f then 0 else 1
  refine ⟨score,fun x y h => ?_,?_⟩
  · simp only [score,reflects (v := n) h,reflects (v := f) h]
  have base (x : Work S) (hx : pair n f x) : score x = 0 := by
    apply ite_eq_left
    rcases hx with rfl | rfl
    · exact .inl (fun _ _ => Iff.rfl)
    · exact .inr (fun _ _ => Iff.rfl)
  have exclude (x y z : Work S) (hx : x = n ∨ x = f) (hy : y = n ∨ y = f)
      (ok : Candidate x y z) : ¬ (Same z n ∨ Same z f) := by
    have nx := separate (reverseMiss ok)
    have ny := separate (reverseMiss (exchange ok))
    have diff := separate (split ok)
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> subst_vars
    · exact (diff (fun _ _ => Iff.rfl)).elim
    · exact fun dis => dis.elim nx ny
    · exact fun dis => dis.elim ny nx
    · exact (diff (fun _ _ => Iff.rfl)).elim
  intro x y z hx hy ok
  rw [base x hx,base y hy,show score z = 1 from ite_eq_right (exclude x y z hx hy ok)]
  exact ⟨by decide,by decide⟩

-- If one old work can be reconstructed from the other two, it can
-- judge them in turn. No assumption about the numerical size of a gap.
theorem obstruction (h : Candidate n f v) {actual : Work S → Prop}
    (hn : actual n) (hf : actual f) (hv : actual v) (recovers : Joint f v n) :
    ¬ Rankable actual := by
  rintro ⟨_,_,better⟩
  have back : Candidate f v n := ⟨recovers,split (exchange h),reverseMiss h⟩
  exact Nat.lt_asymm (better _ _ _ hn hf h).1 (better _ _ _ hf hv back).2

-- With a missing corner, recovery follows from the weak criterion.
theorem publication (h : Candidate n f v) (hole : ¬ Full n f)
    {actual : Work S → Prop} (hn : actual n) (hf : actual f) (hv : actual v) :
    ¬ Rankable actual := by
  apply obstruction h hn hf hv
  intro i j ef ev
  exact Decidable.byContradiction fun ne => enough hole h i j (.inr ⟨ef,ne⟩) ev

-- Conversely, neither old work can be returned by *any* comparison
-- on the shelf if it is unrecoverable from the other two.
theorem unavailable {x y z : Work S} (hx : shelf n f v x) (hy : shelf n f v y)
    (ok : Candidate x y z) (lost : ¬ Joint f v n) : ¬ Same z n := by
  intro same
  have other (w : Work S) (hw : shelf n f v w) (miss : Miss w z) : w = f ∨ w = v := by
    rcases hw with rfl | rest
    · exact (separate miss (fun i j => (same i j).symm)).elim
    · exact rest
  apply lost
  intro i j ef ev
  have eq (w : Work S) (hw : w = f ∨ w = v) : w i = w j := by
    rcases hw with rfl | rfl
    · exact ef
    · exact ev
  exact (same i j).mp (ok.1 i j (eq x (other x hx ok.2.1)) (eq y (other y hy ok.2.2)))

theorem criterion (h : Candidate n f v) :
    Rankable (shelf n f v) ↔ ¬ Joint f v n ∧ ¬ Joint n v f := by
  have hn : shelf n f v n := .inl rfl
  have hf : shelf n f v f := .inr (.inl rfl)
  have hv : shelf n f v v := .inr (.inr rfl)
  constructor
  · exact fun order => ⟨fun recov => obstruction h hn hf hv recov order,
      fun recov => obstruction (exchange h) hf hn hv recov order⟩
  rintro ⟨lostN,lostF⟩
  classical
  let score := fun w : Work S =>
    if Same w n ∨ Same w f then 0 else if Same w v then 1 else 2
  refine ⟨score,fun x y same => ?_,?_⟩
  · simp only [score,reflects (v := n) same,reflects (v := f) same,reflects (v := v) same]
  intro x y z hx hy ok
  have swap (w : Work S) (hw : shelf n f v w) : shelf f n v w := by
    rcases hw with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)
  have fresh : ¬ (Same z n ∨ Same z f) := fun d =>
    d.elim (unavailable hx hy ok lostN) (unavailable (swap x hx) (swap y hy) ok lostF)
  have gt (w : Work S) (hw : shelf n f v w) (miss : Miss w z) : score w < score z := by
    simp only [score,ite_eq_right fresh]
    rcases hw with rfl | rfl | rfl
    · rw [ite_eq_left (Or.inl (show Same w w from fun _ _ => Iff.rfl) : Same w w ∨ Same w f)]
      split <;> decide
    · rw [ite_eq_left (Or.inr (show Same w w from fun _ _ => Iff.rfl) : Same w n ∨ Same w w)]
      split <;> decide
    · have diff : ¬ Same z w := fun s => separate miss (fun i j => (s i j).symm)
      rw [ite_eq_right diff,ite_eq_left (show Same w w from fun _ _ => Iff.rfl)]
      split <;> decide
  exact ⟨gt x hx ok.2.1,gt y hy ok.2.2⟩

-- Same two works and same archive policy. Only the choice of what
-- to publish changes. One realization breaks the order, the other does not.
abbrev Square := Bool × Bool
def left : Work Square := Prod.fst
def right : Work Square := Prod.snd
def corner : Work Square := fun p => p.1 || p.2

theorem fork :
    Candidate left right (trace left right) ∧ Candidate left right corner ∧
    ¬ Rankable (shelf left right (trace left right)) ∧ Rankable (shelf left right corner) := by
  have xorOK : Candidate left right (trace left right) :=
    existsThird ⟨(false,false),(false,true),rfl,by decide⟩
      ⟨(false,false),(true,false),rfl,by decide⟩
  have orOK : Candidate left right corner := by
    refine ⟨?_,⟨(false,false),(false,true),rfl,by decide⟩,
      ⟨(false,false),(true,false),rfl,by decide⟩⟩
    intro i j e d
    change (left i || right i) = (left j || right j)
    rw [e,d]
  refine ⟨xorOK,orOK,?_,(criterion orOK).mpr ⟨?_,?_⟩⟩
  · intro order
    have recover : ∀ i j, right i = right j →
        trace left right i = trace left right j → left i = left j := by
      intro i j e d
      exact Decidable.byContradiction fun ne => realizes left right i j (.inr ⟨e,ne⟩) d
    exact (criterion xorOK).mp order |>.1 recover
  · exact fun recov => Bool.false_ne_true (recov (false,true) (true,true) rfl rfl)
  · exact fun recov => Bool.false_ne_true (recov (true,false) (true,true) rfl rfl)

open Adaptation

theorem loss :
    Rankable (pair novel film) ∧ ¬ Rankable (shelf novel film middle) ∧
    Candidate novel film middle :=
  ⟨before _ _,publication weakGap.1
    (fun full => corners ((complete works.2.2.1 works.2.2.2).mpr full))
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)),weakGap.1⟩

-- Three scenes leave no fourth nonconstant grouping at all.
theorem exhausted (x y v : Work Scene) (ok : Candidate x y v) :
    Same v novel ∨ Same v film ∨ Same v middle := by
  have table : ∀ a b c : Bool, let w : Work Scene := fun i =>
      if i = 0 then a else if i = 1 then b else c
    (∀ i j, w i = w j) ∨
    (∀ i j, w i = w j ↔ novel i = novel j) ∨
    (∀ i j, w i = w j ↔ film i = film j) ∨
    (∀ i j, w i = w j ↔ middle i = middle j) := by decide
  have eq : (fun i : Scene => if i = 0 then v 0 else if i = 1 then v 1 else v 2) = v := by
    funext i
    have cases3 : ∀ j : Scene, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl <;> rfl
  have casesV := table (v 0) (v 1) (v 2)
  have atScene (i : Scene) : (if i = 0 then v 0 else if i = 1 then v 1 else v 2) = v i :=
    congrFun eq i
  simp only [atScene] at casesV
  obtain ⟨i,j,_,ne⟩ := ok.2.1
  exact casesV.resolve_left (fun same => ne (same i j))

end Publication

#print axioms Publication.exchange
#print axioms Publication.separate
#print axioms Publication.reflects
#print axioms Publication.reverseMiss
#print axioms Publication.split
#print axioms Publication.before
#print axioms Publication.obstruction
#print axioms Publication.publication
#print axioms Publication.unavailable
#print axioms Publication.criterion
#print axioms Publication.fork
#print axioms Publication.loss
#print axioms Publication.exhausted
