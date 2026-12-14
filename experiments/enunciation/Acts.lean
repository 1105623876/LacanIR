import Provenance

/- A first act, or a new act drawing on actual earlier acts. One source
   may be repeated. Arbitrary countable families are a deliberate extension.
   Bool distinguishes two possible acts with the same cited material. -/
namespace Saying

inductive Act where
  | first (mode : Bool)
  | report (mode : Bool) (inputs : Nat → Act)

namespace Act

-- What the report presents and the occurrence producing it have different types.
inductive Said where
  | initial
  | record (inputs : Nat → Act)

def said : Act → Said
  | first _ => .initial
  | report _ f => .record f

def mode : Act → Bool
  | first b => b
  | report b _ => b

def reply (x : Act) := report true (fun _ => x)

def prior (x : Act) : Act → Prop
  | first _ => False
  | report _ f => ∃ i, x = f i ∨ prior x (f i)

theorem trans {x y z : Act} (a : prior x y) (b : prior y z) : prior x z := by
  induction z with
  | first => exact False.elim b
  | report _ f ih =>
    obtain ⟨i,h⟩ := b
    rcases h with rfl | h
    · exact ⟨i,.inr a⟩
    · exact ⟨i,.inr (ih i h)⟩

-- No primitive ban on self-reference. Induction on construction rules
-- out cycles of actual inputs, including through countably many inputs.
theorem strict (x : Act) : ¬ prior x x := by
  induction x with
  | first => exact fun h => h
  | report b f ih =>
    rintro ⟨i,h⟩
    have input : prior (f i) (report b f) := ⟨i,.inl rfl⟩
    apply ih i
    rcases h with eq | h
    · rw [eq] at input
      exact input
    · exact trans input h

def order : Order Act := ⟨prior,trans,strict⟩

theorem more (x : Act) : prior x (reply x) := ⟨0,.inl rfl⟩

def combine (x y : Act) := report true (fun n => if n = 0 then x else y)

theorem join : order.jointly :=
  fun x y => ⟨combine x y,⟨0,.inl rfl⟩,⟨1,.inl rfl⟩⟩

theorem pair (w : Act) :
    (Kripke.noException order.taken).holds w ∧ (Kripke.notAll order.taken).holds w :=
  ⟨order.noExOfJoint join w,order.notAll w⟩

def twin : Act → Act
  | first b => first (!b)
  | report b f => report (!b) f

theorem samePast (x y : Act) : prior x (twin y) ↔ prior x y := by
  cases y <;> rfl

theorem different (x : Act) : twin x ≠ x := by
  intro h
  have eq := congrArg mode h
  cases x <;> simp [mode, twin] at eq

-- A toy version of "the saying remains forgotten": can the inscription
-- identify the particular act? Changing what is inscribed leaves prior fixed.
def Ambiguous {C : Type} (display : Act → C) (x : Act) :=
  ∃ y, display y = display x ∧ y ≠ x

theorem omitted (x : Act) : Ambiguous said x := by
  exact ⟨twin x,by cases x <;> rfl,different x⟩

def signed (x : Act) := (said x, mode x)

theorem unique {x y : Act} (eq : signed y = signed x) : y = x := by
  cases x <;> cases y <;> simp [signed, said, mode] at eq ⊢
  · exact eq
  · exact eq.symm

-- An objectified token can uniquely denote the current occurrence while
-- the occurrence is still absent from its own causal inputs.
theorem selfDescription (x : Act) :
    (∀ y, signed y = signed x → y = x) ∧ ¬ prior x x :=
  ⟨fun _ eq => unique eq, strict x⟩

end Act
end Saying

#print axioms Saying.Act.trans
#print axioms Saying.Act.strict
#print axioms Saying.Act.more
#print axioms Saying.Act.join
#print axioms Saying.Act.pair
#print axioms Saying.Act.samePast
#print axioms Saying.Act.different
#print axioms Saying.Act.omitted
#print axioms Saying.Act.unique
#print axioms Saying.Act.selfDescription
