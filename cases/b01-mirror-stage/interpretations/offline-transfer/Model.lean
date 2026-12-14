import Init

set_option autoImplicit false

namespace TransferB01

inductive Side where
  | left
  | right
  deriving DecidableEq

def flip : Side → Side
  | .left => .right
  | .right => .left

inductive Site where
  | hand
  | knee
  deriving DecidableEq

structure Point where
  site : Site
  side : Side
  deriving DecidableEq

/-- The generative frame is never passed to the learner. -/
inductive Frame where
  | direct
  | reversed
  deriving DecidableEq

def cue (f : Frame) (p : Point) : Point :=
  match f with
  | .direct => p
  | .reversed => { p with side := flip p.side }

structure Pairing where
  seen : Point
  felt : Point

def handPair (f : Frame) (side : Side) : Pairing :=
  ⟨cue f ⟨.hand, side⟩, ⟨.hand, side⟩⟩

/-- Map by same/opposite relative to a single tactile and visual pairing.
    No knee observation occurs in the calibration data. -/
def project (pair : Pairing) (q : Point) : Point :=
  ⟨q.site, if q.side = pair.seen.side then pair.felt.side else flip pair.felt.side⟩

inductive Policy where
  | online
  | lookup
  | across
  deriving DecidableEq

/-- Online feedback is used by all. Without feedback the three policies
    respectively use raw coordinates, exact lookup, or relative projection.
    The default without any pairing is always the raw coordinate. -/
def localize (r : Policy) (prior live : Option Pairing) (q : Point) : Point :=
  match live with
  | some p => project p q
  | none =>
    match prior with
    | none => q
    | some p =>
      match r with
      | .online => q
      | .lookup => if q = p.seen then p.felt else q
      | .across => project p q

structure Motor where
  capacity : Nat
  support : Nat
  load : Nat

def act (m : Motor) (target : Point) : Option Point :=
  if m.load ≤ m.capacity + m.support then some target else none

/-- A report of self-recognition is held fixed at true. A full series of
    motor capacities and supports can vary in any way, equally for all rules. -/
def inMirror (r : Policy) (schedule : Nat → Motor) (frames : Nat → Frame)
    (sides : Nat → Side) (n : Nat) : Motor × Bool × Pairing × Option Point :=
  let p := handPair (frames n) (sides n)
  (schedule n, true, p, act (schedule n) (localize r none (some p) p.seen))

theorem matchedHistory (r t : Policy) (schedule : Nat → Motor)
    (frames : Nat → Frame) (sides : Nat → Side) (n : Nat) :
    inMirror r schedule frames sides n = inMirror t schedule frames sides n := rfl

theorem onlineCorrect (r : Policy) (f : Frame) (s : Side) :
    let p := handPair f s
    localize r none (some p) p.seen = p.felt := by
  cases f <;> cases s <;> rfl

/-- No mirror or tactile feedback on test. A symbolic cue is still phrased
    in display coordinates. The two frame parameters may differ. -/
def knee (r : Policy) (m : Motor) (learn test : Frame) (handSide legSide : Side) :=
  let q := cue test ⟨.knee, legSide⟩
  act m (localize r (some (handPair learn handSide)) none q)

theorem exactSeparation (m : Motor) (f : Frame) (h k : Side) :
    knee .across m f f h k ≠ knee .online m f f h k ↔
      f = .reversed ∧ m.load ≤ m.capacity + m.support := by
  by_cases motor : m.load ≤ m.capacity + m.support <;>
    cases f <;> cases h <;> cases k <;>
    simp [knee, act, motor, localize, handPair, cue, project, flip]

/-- A mismatch between sites defeats transfer despite retention. -/
theorem transferCorrectIff (m : Motor) (ready : m.load ≤ m.capacity + m.support)
    (learn test : Frame) (h k : Side) :
    knee .across m learn test h k = some ⟨.knee, k⟩ ↔ learn = test := by
  cases learn <;> cases test <;> cases h <;> cases k <;>
    simp [knee, act, ready, localize, handPair, cue, project, flip]

/-- An exact lookup can reproduce the learned hand but cannot, by itself,
    produce the across-site effect on an unpractised knee. -/
theorem roteControl (m : Motor) (f : Frame) (h k : Side) :
    let p := handPair f h
    localize .lookup (some p) none p.seen = localize .across (some p) none p.seen ∧
    knee .lookup m f f h k = knee .online m f f h k := by
  cases f <;> cases h <;> cases k <;> exact ⟨rfl, rfl⟩

theorem removePairing (r t : Policy) (q : Point) :
    localize r none none q = localize t none none q := rfl

/-- Feed the pairing actually observed on the last hand trial into the
    next trial. The body/support schedule is shared, including its test step. -/
def nextTrial (r : Policy) (schedule : Nat → Motor) (frames : Nat → Frame)
    (sides : Nat → Side) (n : Nat) (k : Side) : Option Point :=
  let observed := (inMirror r schedule frames sides n).2.2.1
  let saved := if r = .online then none else some observed
  let q := cue (frames n) ⟨.knee, k⟩
  act (schedule (n + 1)) (localize r saved none q)

theorem pairedComparison (schedule : Nat → Motor) (frames : Nat → Frame)
    (sides : Nat → Side) (n : Nat) (k : Side) :
    (∀ i, i ≤ n → inMirror .across schedule frames sides i =
      inMirror .online schedule frames sides i) ∧
    (nextTrial .across schedule frames sides n k ≠
      nextTrial .online schedule frames sides n k ↔
      frames n = .reversed ∧ (schedule (n + 1)).load ≤
        (schedule (n + 1)).capacity + (schedule (n + 1)).support) := by
  exact ⟨fun i _ => matchedHistory _ _ _ _ _ i,
         exactSeparation (schedule (n + 1)) (frames n) (sides n) k⟩

end TransferB01

#print axioms TransferB01.matchedHistory
#print axioms TransferB01.onlineCorrect
#print axioms TransferB01.exactSeparation
#print axioms TransferB01.transferCorrectIff
#print axioms TransferB01.roteControl
#print axioms TransferB01.removePairing
#print axioms TransferB01.pairedComparison
