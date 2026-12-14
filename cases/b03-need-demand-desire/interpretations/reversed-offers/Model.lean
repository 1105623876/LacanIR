import Init

set_option autoImplicit false

namespace OfferB03

inductive Manner where
  | onDuty
  | volunteered
  deriving DecidableEq

/-- Fixed request to a particular person for a shared cup of water.
    A nonempty second field records that person's sitting down. -/
structure Visit where
  cups : Nat
  guest : Option Manner

def alone : Visit := ⟨1, none⟩
def duty : Visit := ⟨1, some .onDuty⟩
def free : Visit := ⟨1, some .volunteered⟩

def coarse (v : Visit) : Nat × Bool := (v.cups, v.guest.isSome)
def fine (v : Visit) : Nat × Option Manner := (v.cups, v.guest)

theorem supplyDoesNotSettle :
    alone.cups = free.cups ∧ alone.cups > 0 ∧
    alone.guest.isSome = false ∧ free.guest.isSome = true := by
  exact ⟨rfl, by decide, rfl, rfl⟩

inductive Seat where
  | left
  | right

/-- Observed choices: select x over y twice, with the presentation reversed.
    One stationary score is allowed to depend arbitrarily on display position. -/
def bothOrders {α : Type} (see : Visit → α) (x y : Visit) : Prop :=
  ∃ score : α → Seat → Nat,
    score (see x) .left > score (see y) .right ∧
    score (see x) .right > score (see y) .left

theorem oneTrialAlwaysFits {α : Type} (see : Visit → α) (x y : Visit) :
    ∃ score : α → Seat → Nat, score (see x) .left > score (see y) .right := by
  exact ⟨fun _ side => match side with | .left => 1 | .right => 0, Nat.zero_lt_succ 0⟩

theorem exactCriterion {α : Type} [DecidableEq α] (see : Visit → α) (x y : Visit) :
    bothOrders see x y ↔ see x ≠ see y := by
  constructor
  · rintro ⟨score, h₁, h₂⟩ he
    rw [he] at h₁ h₂
    exact Nat.lt_irrefl _ (Nat.lt_trans h₁ h₂)
  · intro h
    refine ⟨fun a _ => if a = see x then 1 else 0, ?_⟩
    simp only [ite_true, h.symm, ite_false]
    exact ⟨by decide, by decide⟩

theorem whatCoarseningCosts :
    coarse free = coarse duty ∧
    ¬ bothOrders coarse free duty ∧ bothOrders fine free duty := by
  refine ⟨rfl, fun h => (exactCriterion coarse free duty).mp h rfl, ?_⟩
  apply (exactCriterion fine free duty).mpr
  intro h
  have h' : Manner.volunteered = Manner.onDuty := Option.some.inj (congrArg Prod.snd h)
  cases h'

end OfferB03

#print axioms OfferB03.supplyDoesNotSettle
#print axioms OfferB03.oneTrialAlwaysFits
#print axioms OfferB03.exactCriterion
#print axioms OfferB03.whatCoarseningCosts
