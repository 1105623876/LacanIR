import NotAll

/- An occurrence is an object of a later record when it belongs to its
   production history. We reuse the pilot's Kripke connectives verbatim. -/
namespace Saying

structure Order (E : Type) where
  prior : E → E → Prop
  trans : ∀ {x y z}, prior x y → prior y z → prior x z
  strict : ∀ x, ¬ prior x x

namespace Order
variable {E : Type} (P : Order E)

def frame : Kripke.Frame E where
  reaches x y := x = y ∨ P.prior x y
  refl _ := Or.inl rfl
  trans h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact .inr h
    exact .inr (P.trans h k)

def taken (x : E) : Kripke.Fact P.frame where
  holds y := P.prior x y
  persist step hx := by
    rcases step with rfl | h
    · exact hx
    exact P.trans hx h

def continues := ∀ x, ∃ y, P.prior x y
def directed := ∀ x y, ∃ z, P.frame.reaches x z ∧ P.frame.reaches y z
def jointly := ∀ x y, ∃ z, P.prior x z ∧ P.prior y z

-- Every possible candidate for a final report is itself an occurrence.
theorem notAll (w : E) : (Kripke.notAll P.taken).holds w :=
  fun v _ all => P.strict v (all v (P.frame.refl v) v)

theorem noExOfJoint (join : P.jointly) (w : E) :
    (Kripke.noException P.taken).holds w := by
  rintro v _ ⟨x, never⟩
  obtain ⟨z,hx,hv⟩ := join x v
  exact never z (Or.inr hv) hx

-- No excluded middle here. Local double negations cannot simply be
-- replaced by selected common successors in constructive metatheory.
theorem constructiveIff :
    (∀ w, (Kripke.noException P.taken).holds w) ↔
    (∀ x y, ¬ ¬ ∃ z, P.prior x z ∧ P.prior y z) := by
  constructor
  · intro h x y none
    apply h y y (P.frame.refl y)
    refine ⟨x,?_⟩
    intro z step hx
    apply h z z (P.frame.refl z)
    refine ⟨z,?_⟩
    intro t _ hz
    refine none ⟨t,P.trans hx hz,?_⟩
    rcases step with rfl | hy
    · exact hz
    · exact P.trans hy hz
  · rintro dense _ y _ ⟨x,never⟩
    exact dense x y fun ⟨z,hx,hy⟩ => never z (.inr hy) hx

-- Extracting positive witnesses is the extra classical step.
theorem jointOfNoEx (h : ∀ w, (Kripke.noException P.taken).holds w) : P.jointly :=
  fun x y => Classical.byContradiction ((P.constructiveIff.mp h) x y)

theorem joinIff : P.jointly ↔ P.continues ∧ P.directed := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨y,hx,_⟩ := h x x
      exact ⟨y,hx⟩
    · intro x y
      obtain ⟨z,hx,hy⟩ := h x y
      exact ⟨z,.inr hx,.inr hy⟩
  · rintro ⟨more,merge⟩ x y
    obtain ⟨u,hx,hy⟩ := merge x y
    obtain ⟨v,hu⟩ := more u
    have lift (a : E) (ha : P.frame.reaches a u) : P.prior a v := by
      rcases ha with rfl | h
      · exact hu
      · exact P.trans h hu
    exact ⟨v,lift x hx,lift y hy⟩

theorem pairIff :
    (∀ w, (Kripke.noException P.taken).holds w ∧ (Kripke.notAll P.taken).holds w) ↔
      P.continues ∧ P.directed :=
  ⟨fun h => P.joinIff.mp (P.jointOfNoEx fun w => (h w).1),
   fun h w => ⟨P.noExOfJoint (P.joinIff.mpr h) w,P.notAll w⟩⟩

-- A maximal occurrence is already a permanent exception at its own stage.
theorem terminal (t : E) (last : ∀ z, ¬ P.prior t z) :
    (Kripke.exception P.taken).holds t ∧ ¬ (Kripke.noException P.taken).holds t := by
  have ex : (Kripke.exception P.taken).holds t := ⟨t,fun z _ => last z⟩
  exact ⟨ex,fun no => no t (P.frame.refl t) ex⟩

end Order

-- Two mutually inaccessible chains, both without a last member.
def fork : Order (Bool × Nat) where
  prior x y := x.1 = y.1 ∧ x.2 < y.2
  trans a b := ⟨a.1.trans b.1,Nat.lt_trans a.2 b.2⟩
  strict _ h := Nat.lt_irrefl _ h.2

theorem forkControl :
    fork.continues ∧ (∀ w, (Kripke.notAll fork.taken).holds w) ∧
    (Kripke.exception fork.taken).holds (true,0) := by
  refine ⟨fun x => ⟨(x.1,x.2+1),rfl,Nat.lt_succ_self _⟩,fork.notAll,(false,0),?_⟩
  intro z step past
  have eq : true = z.1 := by
    rcases step with rfl | h
    · rfl
    · exact h.1
  exact Bool.false_ne_true (past.1.trans eq.symm)

end Saying

#print axioms Saying.Order.notAll
#print axioms Saying.Order.noExOfJoint
#print axioms Saying.Order.constructiveIff
#print axioms Saying.Order.jointOfNoEx
#print axioms Saying.Order.joinIff
#print axioms Saying.Order.pairIff
#print axioms Saying.Order.terminal
#print axioms Saying.forkControl
