theorem spendStuckIff (s : State) : stuck spend s ↔ s.2 = 0 := by
  constructor
  · intro h
    cases e : s.2 with
    | zero => rfl
    | succ b => exact False.elim (h (nextNode s.1, b) ⟨rfl, e⟩)
  · intro e t h
    exact Nat.noConfusion (h.2.symm.trans e)

-- Any finite length is possible with sufficient initial stock.
theorem spendWalk (x : Node) (n b : Nat) :
    Walk spend (x, b+n) n (visit x n, b) := by
  induction n generalizing b with
  | zero => exact .start
  | succ n ih =>
    have prev := ih (b+1)
    rw [Nat.succ_add] at prev
    exact .extend prev ⟨rfl, rfl⟩

theorem spendStops (x : Node) (b : Nat) :
    Walk spend (x, b) b (visit x b, 0) ∧ stuck spend (visit x b, 0) := by
  have run := spendWalk x b 0
  rw [Nat.zero_add] at run
  exact ⟨run, (spendStuckIff _).mpr rfl⟩

theorem oneLap (x : Node) :
    Walk spend (x, 4) 4 (x, 0) ∧ stuck spend (x, 0) := by
  have run := spendStops x 4
  rw [(fourCycle x).1] at run
  exact run

theorem balance {s t : State} {n : Nat} (run : Walk spend s n t) :
    s.2 = t.2 + n := by
  induction run with
  | start => rfl
  | @extend n u v _ edge ih =>
    exact ih.trans ((congrArg (fun k => k + n) edge.2).trans (Nat.succ_add v.2 n))

theorem maximalLength {s t : State} {n : Nat} (run : Walk spend s n t)
    (stop : stuck spend t) : s.2 = n := by
  rw [balance run, (spendStuckIff t).mp stop, Nat.zero_add]

theorem spendNoInfinite (s : State) : ¬ infiniteRun spend s := by
  intro h
  obtain ⟨path, first, steps⟩ := h
  have prefixes : ∀ n, Walk spend s n (path n) := by
    intro n
    induction n with
    | zero => rw [first]; exact .start
    | succ n ih => exact .extend ih (steps n)
  have bound (n : Nat) : n ≤ s.2 :=
    (balance (prefixes n)).symm ▸ Nat.le_add_left n (path n).2
  exact Nat.not_succ_le_self s.2 (bound (s.2+1))

