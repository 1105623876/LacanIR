theorem freeInfinite (x : Node) (b : Nat) : infiniteRun free (x, b) :=
  ⟨fun i => (visit x i, b), rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem freeNeverStuck (s : State) : ¬ stuck free s :=
  fun h => h (nextNode s.1, s.2) ⟨rfl, rfl⟩

