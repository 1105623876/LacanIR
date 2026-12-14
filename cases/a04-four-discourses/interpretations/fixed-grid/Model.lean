namespace A04

inductive Letter where
  | s1 | s2 | a | subject
  deriving DecidableEq

-- Read clockwise: upper left, upper right, lower right, lower left.
structure Grid where
  ul : Letter
  ur : Letter
  lr : Letter
  ll : Letter
  deriving DecidableEq

def master : Grid := ⟨.s1, .s2, .a, .subject⟩
def turn (d : Grid) : Grid := ⟨d.ll, d.ul, d.ur, d.lr⟩
def back (d : Grid) : Grid := ⟨d.ur, d.lr, d.ll, d.ul⟩
def half (d : Grid) := turn (turn d)
def inventory (d : Grid) := [d.ul, d.ur, d.lr, d.ll]

def after : Letter → Letter
  | .s1 => .s2
  | .s2 => .a
  | .a => .subject
  | .subject => .s1

-- Four local adjacency constraints, without naming any discourse.
def Ordered (d : Grid) : Prop :=
  d.ur = after d.ul ∧ d.lr = after d.ur ∧ d.ll = after d.lr ∧ d.ul = after d.ll

def Orbit (d : Grid) : Prop :=
  d = master ∨ d = turn master ∨ d = half master ∨ d = turn (half master)

theorem classify (d : Grid) : Ordered d ↔ Orbit d := by
  constructor
  · cases d with
    | mk w x y z =>
      intro h
      change x = after w ∧ y = after x ∧ z = after y ∧ w = after z at h
      obtain ⟨rfl, rfl, rfl, _⟩ := h
      cases w with
      | s1 => exact .inl rfl
      | s2 => exact .inr (.inr (.inr rfl))
      | a => exact .inr (.inr (.inl rfl))
      | subject => exact .inr (.inl rfl)
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- A permutation preserves multiplicities, not merely membership.
theorem sameInventory (d : Grid) : (inventory d).Perm (inventory (turn d)) :=
  .trans (.cons d.ul (.cons d.ur (.swap d.ll d.lr [])))
    (.trans (.cons d.ul (.swap d.ll d.ur [d.lr])) (.swap d.ll d.ul [d.ur, d.lr]))

theorem movingFrame (d : Grid) : back (turn d) = d ∧ turn (back d) = d := ⟨rfl, rfl⟩

def corners (step : Grid → Grid) (d : Grid) :=
  [d.ul, (step d).ul, (step (step d)).ul, (step (step (step d))).ul]

def Returns (step : Grid → Grid) (d : Grid) : Prop := step (step (step (step d))) = d

theorem returnsBothWays (d : Grid) : Returns turn d ∧ Returns back d := ⟨rfl, rfl⟩

theorem recordedSequence :
    corners turn master = [.s1, .subject, .a, .s2] ∧
    corners back master = [.s1, .s2, .a, .subject] := ⟨rfl, rfl⟩

-- Four different readings at a single fixed corner certify four different diagrams.
theorem fourDifferent (d : Grid) (h : Ordered d) :
    (corners turn d).Nodup ∧ (corners back d).Nodup := by
  rcases (classify d).mp h with rfl | rfl | rfl | rfl <;> decide

theorem fourDifferentGrids (d : Grid) (h : Ordered d) :
    [d, turn d, half d, turn (half d)].Nodup := by
  rcases (classify d).mp h with rfl | rfl | rfl | rfl <;> decide

-- Both bad implementations pass a fourth-step-only test.
theorem falsePositives :
    Returns id master ∧ Returns half master ∧ half master ≠ master ∧
    half (half master) = master ∧ ¬ (corners id master).Nodup ∧
    ¬ (corners half master).Nodup := by
  unfold Returns
  decide

def exchanged : Grid := ⟨.s2, .s1, .a, .subject⟩

theorem unorderedSwap :
    (inventory master).Perm (inventory exchanged) ∧ ¬ Orbit exchanged := by
  refine ⟨.swap Letter.s2 .s1 [.a, .subject], ?_⟩
  intro h
  have bad := ((classify exchanged).mpr h).1
  cases bad

end A04
