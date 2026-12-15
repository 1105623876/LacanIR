import Disagreement
import Routes

/- Can we drop the rule that every disputed contrast must be kept?
   Ask only for a common standard that draws on the two descriptions
   and against which each work has at least one omission. -/
namespace Third
open Disagreement
variable {S C : Type} {n f : Work S}

def Joint (n f : Work S) (v : S → C) :=
  ∀ i j, n i = n j → f i = f j → v i = v j

def Candidate (n f v : Work S) := Joint n f v ∧ Miss n v ∧ Miss f v

def seen (n f : Work S) (a b : Bool) := ∃ i, n i = a ∧ f i = b

def Full (n f : Work S) := ∀ a b, seen n f a b

-- Enough information to distinguish the two works in both directions.
-- This ensures our existence and uniqueness statements are substantive.
theorem existsThird (hn : Miss n f) (hf : Miss f n) : Candidate n f (trace n f) := by
  obtain ⟨i,j,eq,ne⟩ := hn
  obtain ⟨x,y,s,d⟩ := hf
  refine ⟨?_,⟨i,j,eq,realizes n f i j (.inl ⟨eq,ne⟩)⟩,
    ⟨x,y,s,realizes n f x y (.inr ⟨s,d⟩)⟩⟩
  intro a b ha hb
  simp [trace,ha,hb]

theorem two : ∀ a b x : Bool, a ≠ b → x = a ∨ x = b := by decide

theorem row {i j : S} (e : n i = n j) (d : f i ≠ f j) (y : Bool) :
    seen n f (n i) y := by
  rcases two _ _ y d with h | h
  · exact ⟨i,rfl,h.symm⟩
  · exact ⟨j,e.symm,h.symm⟩

-- Two full rows would complete the whole square. With one corner
-- missing, all omissions of the first work must occur in the same row.
theorem preserve {v : S → C} (hole : ¬ Full n f) (joint : Joint n f v)
    (miss : Miss n v) {i j : S} (e : n i = n j) (d : f i ≠ f j) : v i ≠ v j := by
  obtain ⟨x,y,r,s⟩ := miss
  have t : f x ≠ f y := fun eq => s (joint x y r eq)
  have align : n x = n i := by
    apply Decidable.byContradiction
    intro ne
    apply hole
    intro a b
    rcases two _ _ a ne with h | h
    · exact h.symm ▸ row r t b
    · exact h.symm ▸ row e d b
  intro same
  have fixed (z : S) (h : n z = n i) : v z = v i := by
    rcases two _ _ (f z) d with g | g
    · exact joint z i h g
    · exact (joint z j (h.trans e) g).trans same.symm
  exact s ((fixed x align).trans (fixed y (r.symm.trans align)).symm)

theorem enough {v : Work S} (hole : ¬ Full n f) (candidate : Candidate n f v) :
    Answers n f v := by
  have flip : ¬ Full f n := by
    intro full
    apply hole
    intro a b
    obtain ⟨i,h,k⟩ := full b a
    exact ⟨i,k,h⟩
  rintro i j (⟨eq,ne⟩ | ⟨eq,ne⟩)
  · exact preserve hole candidate.1 candidate.2.1 eq ne
  · exact preserve flip (fun x y h k => candidate.1 x y k h) candidate.2.2 eq ne

-- On the full square, singling out just one corner is also a standard
-- both works fail. It keeps a contrast the first standard erases.
theorem rival (full : Full n f) :
    ∃ v, Candidate n f v ∧ ¬ Same v (trace n f) := by
  obtain ⟨a,na,fa⟩ := full false false
  obtain ⟨b,nb,fb⟩ := full false true
  obtain ⟨c,nc,fc⟩ := full true false
  obtain ⟨d,nd,fd⟩ := full true true
  let v : Work S := fun i => n i || f i
  refine ⟨v,⟨?_,⟨a,b,na.trans nb.symm,?_⟩,⟨a,c,fa.trans fc.symm,?_⟩⟩,?_⟩
  · intro i j h k
    simp [v,h,k]
  · simp [v,na,fa,nb,fb]
  · simp [v,na,fa,nc,fc]
  · intro same
    have eq := (same a d).mpr (by simp [trace,na,fa,nd,fd])
    simp [v,na,fa,nd,fd] at eq

-- Re-use the previous experiment's test on the incidence table of treatments.
-- One full row and at least one entry in each row suffice.
theorem complete (hn : Miss n f) (hf : Miss f n) :
    Routes.Predictable (seen n f) ↔ Full n f := by
  constructor
  · intro pred
    obtain ⟨i,j,e,d⟩ := hn
    obtain ⟨x,y,_,diff⟩ := hf
    have entry (a : Bool) : ∃ z, seen n f a z := by
      rcases two _ _ a diff with h | h
      · exact ⟨_,x,h.symm,rfl⟩
      · exact ⟨_,y,h.symm,rfl⟩
    intro a b
    obtain ⟨z,hz⟩ := entry a
    exact ((Routes.criterion.mp pred) (n i) a z (row e d z) hz b).mp (row e d b)
  · exact fun full => ⟨fun _ _ => True,fun _ u y _ =>
      ⟨fun _ => full u y,fun _ => trivial⟩⟩

-- Up to exchanging the two labels, exactly one third standard is
-- possible precisely when the former advance-prediction test fails.
theorem unique (hn : Miss n f) (hf : Miss f n) :
    (∀ v, Candidate n f v → Same v (trace n f)) ↔ ¬ Routes.Predictable (seen n f) := by
  rw [complete hn hf]
  constructor
  · intro only full
    obtain ⟨v,h,d⟩ := rival full
    exact d (only v h)
  · intro hole v h
    obtain ⟨i,j,m⟩ := hn
    exact forced ⟨i,j,.inl m⟩ (enough hole h)

end Third

#print axioms Third.existsThird
#print axioms Third.two
#print axioms Third.row
#print axioms Third.preserve
#print axioms Third.enough
#print axioms Third.rival
#print axioms Third.complete
#print axioms Third.unique
