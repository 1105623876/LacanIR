import Omega

/- Keep the same frame and predicates. At stage w range only over occurrences
   in the history of w, including w. Future stages use their own, larger range. -/
namespace Saying
namespace Order
variable {E : Type} (P : Order E)

def localException : Kripke.Fact P.frame where
  holds w := ∃ x, P.frame.reaches x w ∧ (Kripke.neg (P.taken x)).holds w
  persist step h := by
    obtain ⟨x,seen,never⟩ := h
    exact ⟨x,P.frame.trans seen step,(Kripke.neg (P.taken x)).persist step never⟩

def localAll : Kripke.Fact P.frame where
  holds w := ∀ v, P.frame.reaches w v → ∀ x, P.frame.reaches x v → P.prior x v
  persist step h := fun v r => h v (P.frame.trans step r)

theorem localNotAll (w : E) : (Kripke.neg P.localAll).holds w :=
  fun v _ all => P.strict v (all v (P.frame.refl v) v (P.frame.refl v))

theorem localExceptionIff (w : E) :
    P.localException.holds w ↔ ¬ ∃ u, P.prior w u := by
  constructor
  · rintro ⟨x,seen,never⟩ ⟨u,after⟩
    rcases seen with rfl | before
    · exact never u (.inr after) after
    · exact never w (P.frame.refl _) before
  · exact fun last => ⟨w,P.frame.refl _,fun u _ hu => last ⟨u,hu⟩⟩

theorem localNoEx (more : P.continues) (w : E) :
    (Kripke.neg P.localException).holds w :=
  fun v _ ex => (P.localExceptionIff v).mp ex (more v)

theorem localConstructiveIff :
    (∀ w, (Kripke.neg P.localException).holds w) ↔
    (∀ w, ¬ ¬ ∃ u, P.prior w u) :=
  ⟨fun h w last => h w w (P.frame.refl w) ((P.localExceptionIff w).mpr last),
   fun more _ v _ ex => more v ((P.localExceptionIff v).mp ex)⟩

theorem localPairIff :
    (∀ w, (Kripke.neg P.localException).holds w ∧ (Kripke.neg P.localAll).holds w) ↔
      P.continues := by
  constructor
  · intro h w
    exact Classical.byContradiction fun last =>
      (h w).1 w (P.frame.refl _) ((P.localExceptionIff w).mpr last)
  · exact fun more w => ⟨P.localNoEx more w,P.localNotAll w⟩

end Order

-- Both formulas in the varying-domain reading, but an actual counterexample
-- to no-exception under the fixed domain on this same disjoint union.
theorem forkSplit :
    (Kripke.exception fork.taken).holds (true,0) ∧
    (∀ w, (Kripke.neg fork.localException).holds w ∧ (Kripke.neg fork.localAll).holds w) :=
  ⟨forkControl.2.2,fun w => ⟨fork.localNoEx forkControl.1 w,fork.localNotAll w⟩⟩

open HalfSaying HalfSaying.Stage

-- Fixed quantification can name the terminal speech in advance.
-- Local quantification cannot, but already permits a future exception.
theorem premature (n : Nat) :
    (Kripke.exception stopped.taken).holds (finite n) ∧
    ¬ stopped.localException.holds (finite n) ∧
    ¬ (Kripke.neg stopped.localException).holds (finite n) := by
  refine ⟨⟨limit,fun z _ => last z⟩,?_,?_⟩
  · intro ex
    exact (stopped.localExceptionIff _).mp ex ⟨limit,(summitPast _).mpr ⟨n,rfl⟩⟩
  · intro no
    exact no limit ((sameAccess _ _).mp (reachesLimit _))
      ((stopped.localExceptionIff _).mpr (fun ⟨z,h⟩ => last z h))

end Saying

#print axioms Saying.Order.localNotAll
#print axioms Saying.Order.localExceptionIff
#print axioms Saying.Order.localNoEx
#print axioms Saying.Order.localConstructiveIff
#print axioms Saying.Order.localPairIff
#print axioms Saying.forkSplit
#print axioms Saying.premature
