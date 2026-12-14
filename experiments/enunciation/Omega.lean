import Acts
import HalfSaying

/- Compare the old limit observer, a speaking terminal limit and a limit
   which can itself be taken up. Each finite index is the same throughout. -/
namespace Saying
open Act HalfSaying HalfSaying.Stage

def pageAct : Nat → Act
  | 0 => first true
  | n+1 => reply (pageAct n)

def summit := report true pageAct

theorem ascending {i j : Nat} (lt : i < j) : prior (pageAct i) (pageAct j) := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i lt)
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | h
    · exact more _
    · exact Act.trans (ih h) (more _)

theorem pageIff (i j : Nat) : prior (pageAct i) (pageAct j) ↔ i < j := by
  refine ⟨fun h => Nat.lt_of_not_ge fun le => ?_, ascending⟩
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact strict _ h
  · exact strict _ (Act.trans h (ascending lt))

theorem finitePast (x : Act) (n : Nat) (h : prior x (pageAct n)) :
    ∃ k, x = pageAct k := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    obtain ⟨_,same | earlier⟩ := h
    · exact ⟨n,same⟩
    · exact ih earlier

theorem summitPast (x : Act) : prior x summit ↔ ∃ n, x = pageAct n := by
  constructor
  · rintro ⟨n,h | h⟩
    · exact ⟨n,h⟩
    · exact finitePast x n h
  · rintro ⟨n,h⟩
    exact ⟨n,.inl h⟩

def represented : Stage → Act
  | finite n => pageAct n
  | limit => summit

-- A restriction of the very same generation relation to ω + 1 occurrences.
def stopped : Order Stage where
  prior x y := prior (represented x) (represented y)
  trans := Act.trans
  strict x := Act.strict (represented x)

theorem last (s : Stage) : ¬ stopped.prior limit s := by
  cases s with
  | finite n => exact fun h => strict summit (Act.trans h ((summitPast _).mpr ⟨n,rfl⟩))
  | limit => exact strict summit

-- The comparison holds for EVERY finite item at EVERY old stage, including ω.
theorem sameFiniteFacts (i : Nat) (s : Stage) :
    (observed i).holds s ↔ (stopped.taken (finite i)).holds s := by
  cases s with
  | finite n => exact (exactlyWhen i n).trans (pageIff i n).symm
  | limit =>
    exact ⟨fun _ => (summitPast _).mpr ⟨i,rfl⟩,fun _ => allAtLimit _ (extended.refl _) i⟩

theorem sameAccess (s t : Stage) : extended.reaches s t ↔ stopped.frame.reaches s t := by
  cases s with
  | finite i =>
    cases t with
    | finite j =>
      rw [orderUnchanged]
      change i ≤ j ↔ finite i = finite j ∨ prior (pageAct i) (pageAct j)
      rw [pageIff, Stage.finite.injEq]
      exact ⟨Nat.eq_or_lt_of_le,fun h => h.elim Nat.le_of_eq Nat.le_of_lt⟩
    | limit => exact ⟨fun _ => .inr ((summitPast _).mpr ⟨i,rfl⟩),fun _ => reachesLimit _⟩
  | limit =>
    cases t with
    | finite j =>
      constructor
      · intro r
        exact False.elim (openNow j ((observed j).persist r (allAtLimit _ (extended.refl _) j)))
      · rintro (e | r)
        · cases e
        · exact False.elim (last _ r)
    | limit => exact ⟨fun _ => stopped.frame.refl _,fun _ => extended.refl _⟩

theorem atLimit :
    (Kripke.forallF observed).holds limit ∧
    (Kripke.exception stopped.taken).holds limit ∧
    (Kripke.notAll stopped.taken).holds limit ∧
    ¬ (Kripke.noException stopped.taken).holds limit :=
  ⟨allAtLimit,(stopped.terminal limit last).1,stopped.notAll limit,(stopped.terminal limit last).2⟩

theorem afterLimit :
    prior summit (reply summit) ∧ (Kripke.noException order.taken).holds summit ∧
    (Kripke.notAll order.taken).holds summit := ⟨more _, pair _⟩

end Saying

#print axioms Saying.ascending
#print axioms Saying.pageIff
#print axioms Saying.finitePast
#print axioms Saying.summitPast
#print axioms Saying.last
#print axioms Saying.sameFiniteFacts
#print axioms Saying.sameAccess
#print axioms Saying.atLimit
#print axioms Saying.afterLimit
