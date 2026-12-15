import OneTurn
import Pairing

/- Three recurring scenes. The novel changes late and the film early.
   A correspondence tells us which scene of the film repeats which scene
   of the novel. We test what the two unaligned works alone can determine. -/
namespace Adaptation
open Disagreement OneTurn Third

abbrev Scene := Fin 3
def novel : Work Scene := fun i => decide (i = 2)
def film : Work Scene := fun i => decide (i ≠ 0)
def middle : Work Scene := fun i => decide (i = 1)

theorem works : Allowed novel ∧ Allowed film ∧
    Miss novel film ∧ Miss film novel := by
  have old : ∀ i j k : Scene, i < j → j < k →
      (novel i = novel k → novel i = novel j) ∧
      (film i = film k → film i = film j) := by decide
  exact ⟨fun i j k ij jk => (old i j k ij jk).1,
    fun i j k ij jk => (old i j k ij jk).2,
    ⟨0,1,rfl,by decide⟩,⟨1,2,rfl,by decide⟩⟩

theorem answer : Answers novel film middle ∧
    ¬ Answers novel film novel ∧ ¬ Answers novel film film := by
  have eq : trace novel film = middle := funext (by decide)
  exact ⟨eq ▸ realizes novel film,bothFail works.2.2.1 works.2.2.2⟩

theorem sacrifice {v : Work Scene} (ok : Answers novel film v) :
    v 0 = v 2 ∧ ¬ Allowed v :=
  ⟨cost (n := novel) (f := film) ⟨0,1,.inl ⟨rfl,by decide⟩⟩ ok (by decide) (by decide),
   outside (i := 0) (j := 1) (k := 2) (by decide) (by decide)
     (.inl ⟨rfl,by decide⟩) (.inr ⟨rfl,by decide⟩) ok⟩

-- No prior work passes, even if one can choose from the entire old
-- language after seeing the two versions.
theorem gap : ¬ ∃ w, Allowed w ∧ Answers novel film w :=
  fun ⟨_,old,ok⟩ => (sacrifice ok).2 old

-- Three treatments already suffice to keep everything. There are now
-- two answers that disagree about the two outer scenes.
theorem moreLabels :
    ∃ u v : Scene → Fin 3, Answers novel film u ∧ Answers novel film v ∧
      u 0 = u 2 ∧ v 0 ≠ v 2 := by
  let u : Scene → Fin 3 := fun i => if i = 1 then 1 else 0
  refine ⟨u,id,?_,?_,rfl,by decide⟩
  · have inject : ∀ i j, u i = u j → middle i = middle j := by decide
    exact fun i j d eq => answer.1 i j d (inject i j eq)
  · intro i j d eq
    change i = j at eq
    exact answer.1 i j d (congrArg middle eq)

theorem corners : ¬ Routes.Predictable (seen novel film) := by
  have missing : ∀ i, novel i = true → film i ≠ false := by decide
  apply Routes.obstructs (a := false) (u := true) (y := false) (z := true)
  exact ⟨⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩,
    fun ⟨i,h,k⟩ => missing i h k,⟨2,rfl,rfl⟩⟩

theorem weakGap :
    Candidate novel film middle ∧
    ∀ v, Candidate novel film v → Same v middle ∧ ¬ Allowed v := by
  have eq : trace novel film = middle := funext (by decide)
  have hn := works.2.2.1
  have hf := works.2.2.2
  refine ⟨eq ▸ existsThird hn hf,?_⟩
  intro v candidate
  have same := (Third.unique hn hf).mpr corners v candidate
  have ok := enough (fun full => corners ((complete hn hf).mpr full)) candidate
  exact ⟨eq ▸ same,(sacrifice ok).2⟩

-- Treating the answer as an intrinsically better work in every
-- comparison gives a cycle, even with a failure on BOTH sides.
theorem noAbsoluteBetter (better : Work Scene → Work Scene → Prop)
    (asym : ∀ x y, better x y → ¬ better y x) :
    ¬ (∀ n f v, Miss n f → Miss f n → Candidate n f v → Answers n f v →
        better v n ∧ better v f) := by
  intro promotes
  have forward := promotes novel film middle works.2.2.1 works.2.2.2 weakGap.1 answer.1
  have reverse : Answers film middle novel := by
    have eq : trace novel film = middle := funext (by decide)
    exact eq ▸ (rotation novel film).2.1
  have pair : Miss film middle ∧ Miss middle film :=
    ⟨⟨1,2,rfl,by decide⟩,⟨0,2,rfl,by decide⟩⟩
  have eq : trace film middle = novel := funext (by decide)
  have back := promotes film middle novel pair.1 pair.2
    (eq ▸ existsThird pair.1 pair.2) reverse
  exact asym _ _ forward.1 back.2

-- Keep both released works literally fixed. Change only the proposed
-- alignment. The alternate alignment is bijective but not chronological.
def recut (i : Scene) : Scene := if i = 0 then 1 else if i = 1 then 0 else 2

theorem alternative :
    A03Pair.Bij recut ∧ Miss novel (film ∘ recut) ∧ Miss (film ∘ recut) novel ∧
    Candidate novel (film ∘ recut) film ∧ Answers novel (film ∘ recut) film := by
  have inv : ∀ i, recut (recut i) = i := by decide
  have dif : ∀ i j : Scene, (novel i = novel j ∧ film (recut i) ≠ film (recut j)) ∨
      (film (recut i) = film (recut j) ∧ novel i ≠ novel j) → film i ≠ film j := by decide
  have joint : ∀ i j, novel i = novel j → film (recut i) = film (recut j) →
      film i = film j := by decide
  exact ⟨A03Pair.inverseGivesBij recut recut inv inv,
    ⟨0,1,rfl,by decide⟩,⟨0,2,rfl,by decide⟩,⟨joint,works.2.2.1,⟨0,2,rfl,by decide⟩⟩,dif⟩

theorem alignmentMatters :
    (∃ w, Allowed w ∧ Candidate novel (film ∘ recut) w) ∧
    ¬ ∃ v, Candidate novel film v ∧ Candidate novel (film ∘ recut) v := by
  refine ⟨⟨_,works.2.1,alternative.2.2.2.1⟩,?_⟩
  rintro ⟨v,first,second⟩
  have hole : ¬ Full novel (film ∘ recut) := by
    have missing : ∀ i, novel i = true → film (recut i) ≠ false := by decide
    intro full
    obtain ⟨i,h,k⟩ := full true false
    exact missing i h k
  exact enough hole second 0 2 (.inr ⟨rfl,by decide⟩) (((weakGap.2 v first).1 0 2).mpr rfl)

-- Fill the missing corner. Now both standards exist and disagree.
theorem fullSquare :
    Candidate Prod.fst Prod.snd (trace (S := Bool × Bool) Prod.fst Prod.snd) ∧
    ∃ v, Candidate Prod.fst Prod.snd v ∧ ¬ Same v (trace Prod.fst Prod.snd) :=
  ⟨existsThird ⟨(false,false),(false,true),rfl,by decide⟩
    ⟨(false,false),(true,false),rfl,by decide⟩,
    rival (fun a b => ⟨(a,b),rfl,rfl⟩)⟩

end Adaptation

#print axioms Adaptation.works
#print axioms Adaptation.answer
#print axioms Adaptation.sacrifice
#print axioms Adaptation.gap
#print axioms Adaptation.moreLabels
#print axioms Adaptation.corners
#print axioms Adaptation.weakGap
#print axioms Adaptation.noAbsoluteBetter
#print axioms Adaptation.alternative
#print axioms Adaptation.alignmentMatters
#print axioms Adaptation.fullSquare
