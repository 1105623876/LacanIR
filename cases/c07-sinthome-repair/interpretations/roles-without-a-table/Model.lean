/-
C07, second reading. No fixed repair table. Work with arbitrary relations
on two roles and look for the missing condition behind uniqueness.
This is not a knot invariant or a test of spatial isotopy.
-/
import Init
set_option autoImplicit false

namespace C07R

inductive Role | eight | ring
  deriving DecidableEq

open Role

def flip : Role → Role
  | eight => ring
  | ring => eight

theorem undo (x : Role) : flip (flip x) = x := by cases x <;> rfl

abbrev Pattern := Role → Role → Prop

def Retains (r : Pattern) := ∃ x y, x ≠ y ∧ r x y
def Exchangeable (r : Pattern) := ∀ x y, r x y ↔ r (flip x) (flip y)
def Loop (r : Pattern) := ∃ x, r x x
def Same (r s : Pattern) :=
  (∀ x y, r x y ↔ s x y) ∨ (∀ x y, r x y ↔ s (flip x) (flip y))

variable {r s : Pattern}

theorem identity (r : Pattern) : Same r r := Or.inl (fun _ _ => Iff.rfl)

theorem reverse (e : Same r s) : Same s r := by
  cases e with
  | inl h => exact Or.inl (fun x y => (h x y).symm)
  | inr h =>
    right
    intro x y
    have back := h (flip x) (flip y)
    rw [undo, undo] at back
    exact back.symm

theorem compose {t : Pattern} (a : Same r s) (b : Same s t) : Same r t := by
  cases a with
  | inl h =>
    cases b with
    | inl k => exact Or.inl (fun x y => (h x y).trans (k x y))
    | inr k => exact Or.inr (fun x y => (h x y).trans (k x y))
  | inr h =>
    cases b with
    | inl k => exact Or.inr (fun x y => (h x y).trans (k _ _))
    | inr k =>
      left
      intro x y
      have double := (h x y).trans (k _ _)
      rw [undo, undo] at double
      exact double

theorem exchangePreserved (e : Same r s) (a : Exchangeable r) : Exchangeable s := by
  intro x y
  cases e with
  | inl h => exact (h x y).symm.trans ((a x y).trans (h _ _))
  | inr h =>
    have back := h (flip x) (flip y)
    rw [undo, undo] at back
    exact back.symm.trans ((a x y).symm.trans (h x y))

theorem loopPreserved (e : Same r s) (h : Loop r) : Loop s := by
  obtain ⟨x, xx⟩ := h
  cases e with
  | inl direct => exact ⟨x, (direct _ _).mp xx⟩
  | inr swapped => exact ⟨flip x, (swapped _ _).mp xx⟩

-- With two roles, any one retained cross-edge and exchange symmetry force
-- the other cross-edge. This says nothing about the diagonal.
theorem crossEdges (keep : Retains r) (ex : Exchangeable r) :
    r eight ring ∧ r ring eight := by
  obtain ⟨x, y, ne, xy⟩ := keep
  cases x <;> cases y
  · exact False.elim (ne rfl)
  · exact ⟨xy, (ex _ _).mp xy⟩
  · exact ⟨(ex _ _).mp xy, xy⟩
  · exact False.elim (ne rfl)

theorem diagonal (ex : Exchangeable r) (x : Role) : r x x ↔ Loop r := by
  constructor
  · exact fun edge => ⟨x, edge⟩
  · rintro ⟨y, edge⟩
    cases x <;> cases y <;> first | exact edge | exact (ex _ _).mp edge

-- Exact extra information needed: for exchangeable retaining patterns,
-- equivalence up to relabelling amounts to agreement on loop existence.
theorem equivalentIff (kr : Retains r) (ks : Retains s)
    (er : Exchangeable r) (es : Exchangeable s) :
    Same r s ↔ (Loop r ↔ Loop s) := by
  constructor
  · exact fun h => ⟨loopPreserved h, loopPreserved (reverse h)⟩
  · intro loops
    obtain ⟨r₁, r₂⟩ := crossEdges kr er
    obtain ⟨s₁, s₂⟩ := crossEdges ks es
    left
    intro x y
    cases x <;> cases y
    · exact (diagonal er _).trans (loops.trans (diagonal es _).symm)
    · exact ⟨fun _ => s₁, fun _ => r₁⟩
    · exact ⟨fun _ => s₂, fun _ => r₂⟩
    · exact (diagonal er _).trans (loops.trans (diagonal es _).symm)

structure Repairs where
  original : Pattern
  awayA : Pattern
  awayB : Pattern

structure Reading (t : Repairs) : Prop where
  keepsOriginal : Retains t.original
  keepsA : Retains t.awayA
  keepsB : Retains t.awayB
  fixed : ¬ Exchangeable t.original
  swapsA : Exchangeable t.awayA
  swapsB : Exchangeable t.awayB

def Separated (t : Repairs) :=
  ¬ Same t.original t.awayA ∧ ¬ Same t.original t.awayB

def ExactlyTwo (t : Repairs) := Separated t ∧ Same t.awayA t.awayB

theorem lowerBound {t : Repairs} (h : Reading t) : Separated t :=
  ⟨fun e => h.fixed (exchangePreserved (reverse e) h.swapsA),
   fun e => h.fixed (exchangePreserved (reverse e) h.swapsB)⟩

theorem exactCount {t : Repairs} (h : Reading t) :
    ExactlyTwo t ↔ (Loop t.awayA ↔ Loop t.awayB) := by
  have eqv := equivalentIff h.keepsA h.keepsB h.swapsA h.swapsB
  exact ⟨fun result => eqv.mp result.2,
         fun agree => ⟨lowerBound h, eqv.mpr agree⟩⟩

theorem noLoopsSuffice {t : Repairs} (h : Reading t)
    (a : ¬ Loop t.awayA) (b : ¬ Loop t.awayB) : ExactlyTwo t :=
  (exactCount h).mpr ⟨fun l => False.elim (a l), fun l => False.elim (b l)⟩

-- Add both loops to only the second off-site outcome; change nothing else.
def witness : Repairs :=
  ⟨fun x y => x = eight ∧ y = ring, fun x y => x ≠ y, fun _ _ => True⟩

theorem fitsReading : Reading witness := by
  refine ⟨⟨eight, ring, by decide, rfl, rfl⟩, ⟨eight, ring, by decide, ?_⟩,
          ⟨eight, ring, by decide, trivial⟩, ?_, ?_, fun _ _ => Iff.rfl⟩
  · exact fun h => by cases h
  · intro ex
    have bad := (ex eight ring).mp ⟨rfl, rfl⟩
    cases bad.1
  · intro x y
    change (x ≠ y) ↔ (flip x ≠ flip y)
    cases x <;> cases y <;> decide

theorem threeClasses :
    Reading witness ∧ Separated witness ∧ ¬ Same witness.awayA witness.awayB := by
  refine ⟨fitsReading, lowerBound fitsReading, ?_⟩
  intro e
  have loopB : Loop witness.awayB := ⟨ring, trivial⟩
  obtain ⟨x, hx⟩ := loopPreserved (reverse e) loopB
  exact hx rfl

end C07R

#print axioms C07R.undo
#print axioms C07R.identity
#print axioms C07R.reverse
#print axioms C07R.compose
#print axioms C07R.exchangePreserved
#print axioms C07R.loopPreserved
#print axioms C07R.crossEdges
#print axioms C07R.diagonal
#print axioms C07R.equivalentIff
#print axioms C07R.lowerBound
#print axioms C07R.exactCount
#print axioms C07R.noLoopsSuffice
#print axioms C07R.fitsReading
#print axioms C07R.threeClasses
