/-
C01. Condition on a symbolic position already being specified. A record about
the person present is additional data, not a component of that position.
-/
import Init
set_option autoImplicit false

namespace C01

structure Position where
  s : Nat
  sq : Nat
  first : Nat
  rest : List Nat

def Position.chain (p : Position) := p.first :: p.rest

inductive Person
  | present
  | other

structure Report where
  nominee : Option Person
  offered : List Nat

def Endorsed (r : Report) : Prop := r.nominee = some .present

-- A deliberately weak proxy for knowledge: at least one item in common.
def Hit (p : Position) (r : Report) : Prop :=
  ∃ a, a ∈ r.offered ∧ a ∈ p.chain

theorem singleOffer (p : Position) (n : Option Person) (a : Nat) :
    Hit p ⟨n, [a]⟩ ↔ a ∈ p.chain := by
  constructor
  · rintro ⟨b, hb, hc⟩
    change b ∈ [a] at hb
    cases hb with
    | head => exact hc
    | tail _ h => cases h
  · intro ha
    exact ⟨a, .head _, ha⟩

-- Fix both upper signifiers, the latent chain *and* the response.
theorem noEndorsementReader (p : Position) (answer : List Nat) :
    ¬ ∃ read : Position → List Nat → Prop, ∀ n,
      read p answer ↔ Endorsed ⟨n, answer⟩ := by
  rintro ⟨read, agrees⟩
  have wrong := (agrees none).mp ((agrees (some .present)).mpr rfl)
  cases wrong

def ceiling : List Nat → Nat
  | [] => 0
  | a :: tail => max a (ceiling tail)

theorem bounded {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ ceiling xs := by
  induction h with
  | head => exact Nat.le_max_left _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

-- Even with explicit endorsement and the number of items supplied,
-- a reader still needs evidence about *which* item was supplied.
theorem noHitReader (p : Position) :
    ¬ ∃ read : Position → Option Person → Nat → Prop, ∀ items : List Nat,
      read p (some .present) items.length ↔ Hit p ⟨some .present, items⟩ := by
  rintro ⟨read, agrees⟩
  let outside := Nat.succ (ceiling p.chain)
  have miss : outside ∉ p.chain := fun h => Nat.not_succ_le_self _ (bounded h)
  have yes := (agrees [p.first]).mpr ((singleOffer _ _ _).mpr (.head _))
  have wrong := (agrees [outside]).mp yes
  exact miss ((singleOffer _ _ _).mp wrong)

def fixed : Position := ⟨5, 7, 2, [3]⟩

theorem outsideFixed : 7 ∉ fixed.chain := by
  intro h
  change 7 ∈ [2, 3] at h
  cases h with
  | tail _ t =>
    cases t with
    | tail _ e => cases e

-- A concrete three-cell control. The first two records differ only in
-- nomination; the last two only in the content of a one-item answer.
theorem threeRecords :
    (¬ Endorsed ⟨none, [7]⟩ ∧ ¬ Hit fixed ⟨none, [7]⟩) ∧
    (Endorsed ⟨some .present, [7]⟩ ∧ ¬ Hit fixed ⟨some .present, [7]⟩) ∧
    (Endorsed ⟨some .present, [2]⟩ ∧ Hit fixed ⟨some .present, [2]⟩) := by
  have miss := outsideFixed
  exact ⟨⟨(fun h => by cases h), fun h => miss ((singleOffer _ _ _).mp h)⟩,
         ⟨rfl, fun h => miss ((singleOffer _ _ _).mp h)⟩,
         ⟨rfl, (singleOffer _ _ _).mpr (.head _)⟩⟩

-- Upper Sq may coincide with a member of the lower chain, but need not.
theorem overlapVariable :
    let q : Position := { fixed with rest := [7] }
    fixed.s = q.s ∧ fixed.sq = q.sq ∧
    ¬ Hit fixed ⟨none, [fixed.sq]⟩ ∧ Hit q ⟨none, [q.sq]⟩ := by
  intro q
  refine ⟨rfl, rfl, ?_, (singleOffer _ _ _).mpr ?_⟩
  · exact fun h => outsideFixed ((singleOffer _ _ _).mp h)
  · exact .tail _ (.head _)

end C01

#print axioms C01.singleOffer
#print axioms C01.noEndorsementReader
#print axioms C01.bounded
#print axioms C01.noHitReader
#print axioms C01.outsideFixed
#print axioms C01.threeRecords
#print axioms C01.overlapVariable
