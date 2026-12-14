/- A proposed reading of mutual determination, using the two derivation
   operators of formal concept analysis. Nothing here assumes Lacan's
   phallic function is a binary incidence relation. -/
namespace Reciprocity
variable {X E : Type} (R : X → E → Prop)

def bounds (D : X → Prop) (e : E) := ∀ x, D x → R x e
def common (C : E → Prop) (x : X) := ∀ e, C e → R x e

-- Exclude both vacuous sides when counting solutions.
structure Pair (D : X → Prop) (C : E → Prop) : Prop where
  member : ∃ x, D x
  candidate : ∃ e, C e
  left : ∀ x, D x ↔ common R C x
  right : ∀ e, C e ↔ bounds R D e

def Sub {T : Type} (A B : T → Prop) := ∀ x, A x → B x
def Fits (A : X → Prop) (B : E → Prop) := ∀ x, A x → ∀ e, B e → R x e

variable {R} {D A : X → Prop} {C B : E → Prop}

theorem Pair.cross (h : Pair R D C) : Fits R D C :=
  fun x dx => (h.left x).mp dx

theorem Pair.expand (h : Pair R D C) (a : Sub A D) (b : Sub B C) :
    Sub D (common R B) ∧ Sub C (bounds R A) :=
  ⟨fun x dx e be => h.cross x dx e (b e be),
   fun e ce x ax => h.cross x (a x ax) e ce⟩

-- Start with independent observations A and B, not with an equilibrium.
-- One pass in each direction gives the two extremal completions.
structure Extends (R : X → E → Prop) (A : X → Prop) (B : E → Prop)
    (D : X → Prop) (C : E → Prop) : Prop extends Pair R D C where
  keepA : Sub A D
  keepB : Sub B C

theorem extremes (a : ∃ x, A x) (b : ∃ e, B e) (ok : Fits R A B) :
    Extends R A B (common R (bounds R A)) (bounds R A) ∧
    Extends R A B (common R B) (bounds R (common R B)) := by
  obtain ⟨x,ax⟩ := a
  obtain ⟨e,be⟩ := b
  have lo : Sub A (common R (bounds R A)) := fun y ay _ c => c y ay
  have hi : Sub B (bounds R (common R B)) := fun f bf _ d => d f bf
  have cb : Sub B (bounds R A) := fun f bf y ay => ok y ay f bf
  refine ⟨⟨⟨⟨x,lo x ax⟩,⟨e,cb e be⟩,fun _ => Iff.rfl,?_⟩,lo,cb⟩,
    ⟨⟨⟨x,ok x ax⟩,⟨e,hi e be⟩,?_,fun _ => Iff.rfl⟩,ok,hi⟩⟩
  · exact fun f => ⟨fun hf y dy => dy f hf,fun hf y ay => hf y (lo y ay)⟩
  · exact fun y => ⟨fun hy f cf => cf y hy,fun hy f bf => hy f (hi f bf)⟩

-- Equality is extensional on both sides. Observing a whole does not
-- entail choosing any particular representative of its second side.
def Determined (R : X → E → Prop) (A : X → Prop) (B : E → Prop) :=
  ∀ D C D' C', Extends R A B D C → Extends R A B D' C' →
    (∀ x, D x ↔ D' x) ∧ (∀ e, C e ↔ C' e)

theorem anchored (a : ∃ x, A x) (b : ∃ e, B e) (ok : Fits R A B) :
    Determined R A B ↔ Fits R (common R B) (bounds R A) := by
  obtain ⟨lo,hi⟩ := extremes a b ok
  constructor
  · intro unique x hx e he
    exact hi.cross x hx e ((unique _ _ _ _ lo hi).2 e |>.mp he)
  · intro rect
    have forces (D C) (h : Extends R A B D C) :
        (∀ x, D x ↔ common R B x) ∧ (∀ e, C e ↔ bounds R A e) := by
      obtain ⟨l,r⟩ := h.expand h.keepA h.keepB
      exact ⟨fun x => ⟨l x,fun bx => (h.left x).mpr fun e ce => rect x bx e (r e ce)⟩,
        fun e => ⟨r e,fun ae => (h.right e).mpr fun x dx => rect x (l x dx) e ae⟩⟩
    intro D C D' C' h k
    obtain ⟨l,r⟩ := forces D C h
    obtain ⟨l',r'⟩ := forces D' C' k
    exact ⟨fun x => (l x).trans (l' x).symm,fun e => (r e).trans (r' e).symm⟩

-- Each active column generates a genuine solution.
def column (R : X → E → Prop) (e : E) := fun x => R x e

theorem byColumn {x : X} {e : E} (edge : R x e) :
    Pair R (column R e) (bounds R (column R e)) :=
  ⟨⟨x,edge⟩,⟨e,fun _ h => h⟩,
   fun y => ⟨fun h _ c => c y h,fun h => h e (fun _ d => d)⟩,fun _ => Iff.rfl⟩

def Unique (R : X → E → Prop) :=
  ∃ D C, Pair R D C ∧ ∀ D' C', Pair R D' C' →
    (∀ x, D x ↔ D' x) ∧ (∀ e, C e ↔ C' e)

-- A single nonempty solution iff the support of R is one nonempty
-- rectangle. No finiteness, excluded middle, or additional closure assumption is required.
theorem rectangle :
    Unique R ↔ (∃ x e, R x e) ∧ ∀ x e y f, R x e → R y f → R x f := by
  constructor
  · rintro ⟨D,C,h,u⟩
    obtain ⟨x,hx⟩ := h.member
    obtain ⟨e,he⟩ := h.candidate
    refine ⟨⟨x,e,h.cross x hx e he⟩,?_⟩
    intro z i y j zi yj
    exact ((u _ _ (byColumn yj)).1 z).mp (((u _ _ (byColumn zi)).1 z).mpr zi)
  · rintro ⟨⟨x,e,xe⟩,cross⟩
    refine ⟨_,_,byColumn xe,?_⟩
    intro D C h
    obtain ⟨y,dy⟩ := h.member
    obtain ⟨f,cf⟩ := h.candidate
    have l (z) : column R e z ↔ D z :=
      ⟨fun ze => (h.left z).mpr fun j cj => cross _ _ _ _ ze (h.cross y dy j cj),
       fun dz => cross _ _ _ _ (h.cross z dz f cf) xe⟩
    exact ⟨l,fun i => ⟨fun b => (h.right i).mpr fun z dz => b z ((l z).mpr dz),
      fun ci z ze => h.cross z ((l z).mp ze) i ci⟩⟩

theorem chainObstruction {R' : X → X → Prop} {x y z : X} (irr : ∀ x, ¬ R' x x) (xy : R' x y) (yz : R' y z) :
    ¬ Unique R' := fun h => irr y ((rectangle.mp h).2 y z x y yz xy)

end Reciprocity

#print axioms Reciprocity.Pair.cross
#print axioms Reciprocity.Pair.expand
#print axioms Reciprocity.extremes
#print axioms Reciprocity.anchored
#print axioms Reciprocity.byColumn
#print axioms Reciprocity.rectangle
#print axioms Reciprocity.chainObstruction
