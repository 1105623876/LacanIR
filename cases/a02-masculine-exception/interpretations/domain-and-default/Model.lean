namespace A02

variable {X : Type}

-- One predicate, one domain; the conflict uses no excluded middle.
theorem sameDomain (P : X → Prop) : ¬ ((∀ x, P x) ∧ ∃ x, ¬ P x) := by
  rintro ⟨all, x, no⟩
  exact no (all x)

def Admissible (f : X → Option Bool) := { x : X // ∃ b, f x = some b }
def OnDomain (f : X → Option Bool) : Prop :=
  ∀ x : Admissible f, f x.val = some true
def Gap (f : X → Option Bool) : Prop := ∃ x, f x = none
def Negative (f : X → Option Bool) : Prop := ∃ x, f x = some false

def fill (f : X → Option Bool) (d : Bool) (x : X) : Bool := (f x).getD d

-- What is lost when a truth value d is assigned at every undefined point?
theorem fillCriterion (f : X → Option Bool) (d : Bool) :
    (∀ x, fill f d x = true) ↔ (OnDomain f ∧ (Gap f → d = true)) := by
  constructor
  · intro all
    constructor
    · rintro ⟨x, b, hx⟩
      have here := all x
      unfold fill at here
      rw [hx] at here
      change b = true at here
      exact hx.trans (congrArg some here)
    · rintro ⟨x, hx⟩
      have here := all x
      unfold fill at here
      rw [hx] at here
      exact here
  · rintro ⟨valid, atGap⟩ x
    unfold fill
    cases h : f x with
    | none => exact atGap ⟨x, h⟩
    | some b =>
      have hb := h.symm.trans (valid ⟨x, b, h⟩)
      exact Option.some.inj hb

theorem noNegative {f : X → Option Bool} (h : OnDomain f) : ¬ Negative f := by
  rintro ⟨x, hx⟩
  have impossible := hx.symm.trans (h ⟨x, false, hx⟩)
  cases impossible

theorem falseDefaultFails {f : X → Option Bool} (g : Gap f) :
    ¬ ∀ x, fill f false x = true := by
  intro all
  have impossible := ((fillCriterion f false).mp all).2 g
  cases impossible

-- A two-entry truth table for positivity of 1/x. No total division operation is used.
inductive Input where
  | zero | one

def reciprocalPositive : Input → Option Bool
  | .zero => none
  | .one => some true

def explicitlyNegative : Input → Option Bool
  | .zero => some false
  | .one => some true

theorem valid : OnDomain reciprocalPositive := by
  rintro ⟨x, b, hx⟩
  cases x with
  | zero => cases hx
  | one => rfl

theorem restrictedPair :
    (∃ x, reciprocalPositive x = some true) ∧ OnDomain reciprocalPositive ∧
    Gap reciprocalPositive ∧ ¬ Negative reciprocalPositive :=
  ⟨⟨.one, rfl⟩, valid, ⟨.zero, rfl⟩, noNegative valid⟩

theorem defaultMatters :
    (∀ x, fill reciprocalPositive true x = true) ∧
    ¬ (∀ x, fill reciprocalPositive false x = true) :=
  ⟨(fillCriterion _ _).mpr ⟨valid, fun _ => rfl⟩, falseDefaultFails ⟨.zero, rfl⟩⟩

-- A report which has already filled the gaps by false cannot recover the distinction.
theorem erasedDifference :
    (∀ x, fill reciprocalPositive false x = fill explicitlyNegative false x) ∧
    Gap reciprocalPositive ∧ ¬ Gap explicitlyNegative ∧
    OnDomain reciprocalPositive ∧ ¬ OnDomain explicitlyNegative := by
  refine ⟨?_, ⟨.zero, rfl⟩, ?_, valid, fun h => noNegative h ⟨.zero, rfl⟩⟩
  · intro x; cases x <;> rfl
  · rintro ⟨x, hx⟩; cases x <;> cases hx

end A02
