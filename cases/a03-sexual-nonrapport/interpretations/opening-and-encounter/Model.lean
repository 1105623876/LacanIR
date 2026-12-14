namespace A03

variable {W X Y : Type}

-- This asks for exact classification, not just correct guesses on one story.
def Uniform (view : W → X) (event : W → Prop) : Prop :=
  ∃ rule : X → Prop, ∀ w, rule (view w) ↔ event w

-- Necessity and sufficiency without choosing a representative for each view.
theorem uniformIff (view : W → X) (event : W → Prop) :
    Uniform view event ↔ ∀ u v, view u = view v → event u → event v := by
  constructor
  · rintro ⟨rule, correct⟩ u v same happens
    have accepted := (correct u).mpr happens
    exact (correct v).mp (same ▸ accepted : rule (view v))
  · intro stable
    refine ⟨fun x => ∃ u, view u = x ∧ event u, ?_⟩
    intro v
    exact ⟨fun ⟨u, same, happens⟩ => stable u v same happens, fun h => ⟨v, rfl, h⟩⟩

theorem collision {view : W → X} {event : W → Prop} {u v : W}
    (same : view u = view v) (yes : event u) (no : ¬ event v) :
    ¬ Uniform view event :=
  fun h => no ((uniformIff view event).mp h u v same yes)

theorem ifNever (view : W → X) (event : W → Prop) (h : ∀ w, ¬ event w) :
    Uniform view event :=
  ⟨fun _ => False, fun w => ⟨False.elim, h w⟩⟩

-- Reformatting the same information, even by an arbitrary function, cannot help.
theorem recoding {view : W → X} {event : W → Prop} (no : ¬ Uniform view event)
    (transform : X → Y) : ¬ Uniform (fun w => transform (view w)) event := by
  rintro ⟨rule, h⟩
  exact no ⟨fun x => rule (transform x), h⟩

structure Opening where
  left : Nat
  right : Nat

inductive Story where
  | met (start : Opening)
  | missed (start : Opening)

def start : Story → Opening
  | .met s | .missed s => s

def encounter : Story → Prop
  | .met _ => True
  | .missed _ => False

theorem twoContinuations (s : Opening) :
    start (.met s) = start (.missed s) ∧ encounter (.met s) ∧
    ¬ encounter (.missed s) ∧ ¬ Uniform start encounter :=
  ⟨rfl, True.intro, id, collision (u := .met s) (v := .missed s) rfl True.intro id⟩

theorem notTheSameNegation :
    ¬ Uniform start encounter ∧ ¬ (∀ w, ¬ encounter w) :=
  ⟨(twoContinuations ⟨0, 1⟩).2.2.2, fun never => never (.met ⟨0, 1⟩) True.intro⟩

def ending : Story → Bool
  | .met _ => true
  | .missed _ => false

theorem retrospective : Uniform (fun w => (start w, ending w)) encounter := by
  refine ⟨fun pair => pair.2 = true, ?_⟩
  intro w
  cases w with
  | met _ => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | missed _ => exact ⟨fun h => Bool.noConfusion h, False.elim⟩

end A03
