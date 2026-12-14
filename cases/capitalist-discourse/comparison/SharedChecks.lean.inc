theorem freeDiagram : exactDiagram free :=
  fun _ _ => ⟨fun h => ⟨0, 0, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩

theorem spendDiagram : exactDiagram spend :=
  fun _ _ => ⟨fun h => ⟨1, 0, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩

theorem sameVisibleSteps (x y : Node) (b : Nat) :
    (∃ c, free (x, b+1) (y, c)) ↔ (∃ c, spend (x, b+1) (y, c)) :=
  ⟨fun ⟨_, h, _⟩ => ⟨b, h, rfl⟩, fun ⟨_, h, _⟩ => ⟨b+1, h, rfl⟩⟩

def infiniteRun (R : Rule) (s : State) : Prop :=
  ∃ path : Nat → State, path 0 = s ∧ ∀ i, R (path i) (path (i+1))

def stuck (R : Rule) (s : State) : Prop := ∀ t, ¬ R s t

inductive Walk (R : Rule) (s : State) : Nat → State → Prop where
  | start : Walk R s 0 s
  | extend {n : Nat} {u v : State} : Walk R s n u → R u v → Walk R s (n+1) v

