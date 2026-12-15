import Reciprocity

/- R a y means that earlier option a has some continuation yielding
   outcome y. It is fixed before the later choice. We vary the outcome
   actually realized, never the menu of physical histories. -/
namespace Routes
open Reciprocity
variable {A Y : Type} {R : A → Y → Prop}

-- Could u have led to the outcome of a? A prediction made before the
-- continuation may depend on a and u, but cannot consult that outcome.
def Predictable (R : A → Y → Prop) :=
  ∃ p : A → A → Prop, ∀ a u y, R a y → (p a u ↔ R u y)

def Uniform (R : A → Y → Prop) :=
  ∀ a u z, R a z → R u z → ∀ y, R a y ↔ R u y

-- The three occupied corners. We do not assume either inequality.
def Switch (R : A → Y → Prop) (a u : A) (y z : Y) :=
  R a y ∧ R a z ∧ ¬ R u y ∧ R u z

theorem genuine {a u : A} {y z : Y} (h : Switch R a u y z) : a ≠ u ∧ y ≠ z :=
  ⟨fun eq => h.2.2.1 (eq ▸ h.1),fun eq => h.2.2.1 (eq.symm ▸ h.2.2.2)⟩

theorem criterion : Predictable R ↔ Uniform R := by
  constructor
  · rintro ⟨p,ok⟩ a u z az uz y
    exact ⟨fun ay => (ok a u y ay).mp ((ok a u z az).mpr uz),
           fun uy => (ok u a y uy).mp ((ok u a z uz).mpr az)⟩
  · intro uniform
    refine ⟨fun a u => ∃ z, R a z ∧ R u z,?_⟩
    intro a u y ay
    exact ⟨fun ⟨z,az,uz⟩ => (uniform a u z az uz y).mp ay,fun uy => ⟨y,ay,uy⟩⟩

theorem obstructs {a u : A} {y z : Y} (h : Switch R a u y z) : ¬ Predictable R :=
  fun pre => h.2.2.1 ((criterion.mp pre a u z h.2.1 h.2.2.2 y).mp h.1)

theorem witness : ¬ Predictable R ↔ ∃ a u y z, Switch R a u y z := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    have fill (a u : A) (z y : Y) (az : R a z) (uz : R u z) (ay : R a y) : R u y :=
      Classical.byContradiction fun miss => absent ⟨a,u,y,z,ay,az,miss,uz⟩
    exact no (criterion.mpr fun a u z az uz y =>
      ⟨fill a u z y az uz,fill u a z y uz az⟩)
  · rintro ⟨_,_,_,_,h⟩
    exact obstructs h

-- Reuse the earlier reciprocal-determination theorem. Fix an actual
-- option and an actual outcome as the two anchors, not the entire table.
def single {T : Type} (x : T) := fun y => y = x

theorem atEdge {a : A} {z : Y} (az : R a z) :
    Determined R (single a) (single z) ↔
      ∀ u y, R u z → R a y → R u y := by
  have fit : Fits R (single a) (single z) := by
    rintro _ rfl _ rfl
    exact az
  rw [anchored (R := R) (A := single a) (B := single z) ⟨a,rfl⟩ ⟨z,rfl⟩ fit]
  constructor
  · intro full u y uz ay
    exact full u (by rintro _ rfl; exact uz) y (by rintro _ rfl; exact ay)
  · exact fun fill u hu y hy => fill u y (hu z rfl) (hy a rfl)

theorem reciprocity :
    Predictable R ↔ ∀ a z, R a z → Determined R (single a) (single z) := by
  rw [criterion]
  constructor
  · exact fun uniform a z az => (atEdge az).mpr fun u y uz => (uniform a u z az uz y).mp
  · intro unique a u z az uz y
    exact ⟨(atEdge az).mp (unique a z az) u y uz,(atEdge uz).mp (unique u z uz) a y az⟩

-- Local determinacy at every observed edge need not mean one global pair.
theorem separateBlocks :
    Predictable (fun a y : Bool => a = y) ∧ ¬ Unique (fun a y : Bool => a = y) := by
  refine ⟨⟨fun a u => u = a,?_⟩,?_⟩
  · rintro a u _ rfl
    exact Iff.rfl
  · intro one
    have impossible : false = true := (rectangle.mp one).2 false false true true rfl rfl
    contradiction

end Routes

#print axioms Routes.genuine
#print axioms Routes.criterion
#print axioms Routes.obstructs
#print axioms Routes.witness
#print axioms Routes.atEdge
#print axioms Routes.reciprocity
#print axioms Routes.separateBlocks
