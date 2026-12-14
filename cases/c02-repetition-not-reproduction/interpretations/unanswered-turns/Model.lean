/-
C02. The displayed line is not a transcript of the whole exchange.
The log contains relational annotations, newest first. A quoted line
opens no slot. A reply closes only the slot to which it belongs.
-/
import Init
set_option autoImplicit false

namespace C02

inductive Medium | letter | phone
inductive Move | ask | answer
inductive Step | quote | atGate (gate : Nat) (kind : Move)

structure Event where
  id : Nat
  medium : Medium
  line : Nat
  log : List Step

def latest (g : Nat) : List Step → Option Move
  | [] => none
  | .quote :: xs => latest g xs
  | .atGate j m :: xs => if j = g then some m else latest g xs

def Miss (e : Event) (g : Nat) : Prop := latest g e.log = some .ask

def Reproduces (x y : Event) : Prop :=
  x.id ≠ y.id ∧ x.medium = y.medium ∧ x.line = y.line

def Repeats (x y : Event) : Prop :=
  x.id ≠ y.id ∧ ∃ g, Miss x g ∧ Miss y g

-- An answer may have occurred, yet not at this gate. Even inserting it
-- anywhere in the exchange leaves the reading at this gate invariant.
theorem unrelated (g j : Nat) (hj : j ≠ g) (before after : List Step) :
    latest g (before ++ .atGate j .answer :: after) = latest g (before ++ after) := by
  induction before with
  | nil => exact ite_eq_right hj
  | cons step _ ih =>
    cases step with
    | quote => exact ih
    | atGate k m =>
      change (if k = g then some m else _) = (if k = g then some m else _)
      by_cases h : k = g
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ih.trans (ite_eq_right h).symm)

def mail : Event := ⟨1, .letter, 4, [.atGate 0 .ask]⟩
def call : Event := ⟨2, .phone, 4, [.atGate 0 .ask]⟩
def rehearsal : Event := ⟨3, .letter, 4, [.quote]⟩
def again : Event := ⟨3, .letter, 4, [.atGate 0 .ask]⟩
def answered : Event := ⟨3, .letter, 4, [.atGate 0 .answer, .atGate 0 .ask]⟩

theorem differentSurface : Repeats mail call ∧ ¬ Reproduces mail call := by
  exact ⟨⟨by decide, 0, rfl, rfl⟩, fun h => by cases h.2.1⟩

theorem recited : Reproduces mail rehearsal ∧ ¬ Repeats mail rehearsal := by
  refine ⟨⟨by decide, rfl, rfl⟩, ?_⟩
  rintro ⟨_, g, _, h⟩
  change none = some Move.ask at h
  cases h

theorem both : Reproduces mail again ∧ Repeats mail again :=
  ⟨⟨by decide, rfl, rfl⟩, ⟨by decide, 0, rfl, rfl⟩⟩

theorem closingChangesResult : Reproduces mail answered ∧ ¬ Repeats mail answered := by
  refine ⟨⟨by decide, rfl, rfl⟩, ?_⟩
  rintro ⟨_, g, _, h⟩
  change latest g [.atGate 0 .answer, .atGate 0 .ask] = some .ask at h
  cases g <;> cases h

-- An observer with just the second line and medium cannot decide whether
-- it repeats the first event; the alternative reports even have the same id.
theorem noSurfaceReader :
    ¬ ∃ read : Nat → Medium → Nat → Prop, ∀ e,
      read e.id e.medium e.line ↔ Repeats mail e := by
  rintro ⟨read, agrees⟩
  exact recited.2 ((agrees rehearsal).mp ((agrees again).mpr both.2))

def middle : Event := ⟨2, .letter, 4, [.atGate 1 .ask, .atGate 0 .ask]⟩
def last : Event := ⟨3, .letter, 4, [.atGate 1 .ask]⟩

-- Three distinct occurrences: the common gate may change along a chain.
theorem driftingGate :
    Repeats mail middle ∧ Repeats middle last ∧ ¬ Repeats mail last := by
  refine ⟨⟨by decide, 0, rfl, rfl⟩, ⟨by decide, 1, rfl, rfl⟩, ?_⟩
  rintro ⟨_, g, h₀, h₁⟩
  cases g with
  | zero => cases h₁
  | succ _ => cases h₀

end C02

#print axioms C02.unrelated
#print axioms C02.differentSurface
#print axioms C02.recited
#print axioms C02.both
#print axioms C02.closingChangesResult
#print axioms C02.noSurfaceReader
#print axioms C02.driftingGate
