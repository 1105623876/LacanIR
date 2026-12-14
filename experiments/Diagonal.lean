import Omega

/- Can every growing sequence have an upper bound in a countable repertoire?
   This question does not assume that incompatible branches can be merged. -/
namespace Saying
namespace Order
variable {E : Type} (P : Order E)

def chainBounds := ∀ f : Nat → E, (∀ n, P.prior (f n) (f (n+1))) →
  ∃ b, ∀ n, P.frame.reaches (f n) b

def cofinal (list : Nat → E) := ∀ x, ∃ n, P.frame.reaches x (list n)

theorem noBack {x y : E} (h : P.prior x y) : ¬ P.frame.reaches y x := by
  rintro (rfl | k)
  · exact P.strict _ h
  · exact P.strict _ (P.trans h k)

-- Step beyond a proposed bound if possible. Otherwise an extension of the
-- current event still cannot lie below that proposed bound.
theorem escape (more : P.continues) (current candidate : E) :
    ∃ y, P.prior current y ∧ ¬ P.frame.reaches y candidate := by
  by_cases reachable : P.frame.reaches current candidate
  · obtain ⟨y,h⟩ := more candidate
    refine ⟨y,?_,P.noBack h⟩
    rcases reachable with rfl | k
    · exact h
    · exact P.trans k h
  · obtain ⟨y,h⟩ := more current
    exact ⟨y,h,fun later => reachable (P.frame.trans (.inr h) later)⟩

-- The chosen successor avoids candidate n. Any upper bound of the whole
-- chain escapes all candidates simultaneously. We need no common future
-- for unrelated events and only ask for weak upper bounds of growing chains.
theorem diagonal (more : P.continues) (limits : P.chainBounds) (list : Nat → E) :
    ∃ b, ∀ n, ¬ P.frame.reaches b (list n) := by
  let f : Nat → E := Nat.rec (motive := fun _ => E) (list 0)
    (fun n x => Classical.choose (P.escape more x (list n)))
  have step (n : Nat) :
      P.prior (f n) (f (n+1)) ∧ ¬ P.frame.reaches (f (n+1)) (list n) :=
    Classical.choose_spec (P.escape more (f n) (list n))
  obtain ⟨b,upper⟩ := limits f (fun n => (step n).1)
  exact ⟨b,fun n h => (step n).2 (P.frame.trans (upper (n+1)) h)⟩

theorem noCofinalList (more : P.continues) (limits : P.chainBounds) (f : Nat → E) :
    ¬ P.cofinal f := by
  intro covers
  obtain ⟨b,avoids⟩ := P.diagonal more limits f
  obtain ⟨n,h⟩ := covers b
  exact avoids n h

end Order

-- Positive instance. This constructor makes the stronger assumption
-- that a single report may take *any* countable list as input.
theorem actBounds : Act.order.chainBounds :=
  fun f _ => ⟨Act.report true f, fun n => .inr ⟨n,.inl rfl⟩⟩

theorem actEscape (f : Nat → Act) : ¬ Act.order.cofinal f :=
  Act.order.noCofinalList (fun x => ⟨Act.reply x,Act.more x⟩) actBounds f

-- Controls removing one hypothesis at a time.
def line : Order Nat := ⟨Nat.lt, Nat.lt_trans, Nat.lt_irrefl⟩

theorem finiteStages : line.continues ∧ line.cofinal id ∧ ¬ line.chainBounds := by
  have more : line.continues := fun x => ⟨x+1,Nat.lt_succ_self _⟩
  have listed : line.cofinal id := fun x => ⟨x,line.frame.refl x⟩
  exact ⟨more,listed,fun h => line.noCofinalList more h id listed⟩

open HalfSaying HalfSaying.Stage

theorem singleLimit :
    stopped.chainBounds ∧ stopped.cofinal (fun _ => limit) ∧ ¬ stopped.continues := by
  have top (s : Stage) := (sameAccess s limit).mp (reachesLimit s)
  refine ⟨fun f _ => ⟨limit,fun n => top (f n)⟩,fun s => ⟨0,top s⟩,?_⟩
  intro more
  obtain ⟨z,h⟩ := more limit
  exact last z h

end Saying

#print axioms Saying.Order.noBack
#print axioms Saying.Order.escape
#print axioms Saying.Order.diagonal
#print axioms Saying.Order.noCofinalList
#print axioms Saying.actBounds
#print axioms Saying.actEscape
#print axioms Saying.finiteStages
#print axioms Saying.singleLimit
