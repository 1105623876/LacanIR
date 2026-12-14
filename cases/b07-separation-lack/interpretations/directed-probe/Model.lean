import Init

set_option autoImplicit false

namespace SeparationB07

inductive Axis where
  | absent
  | otherCares
  | shortStaffed
  deriving DecidableEq

abbrev Situation := Axis → Bool

/-- A probe records two *proposed settings*, not two observed replies.
    A separate question specifies what one asks to learn. -/
structure Probe where
  baseline : Situation
  alternative : Situation
  ask : Situation → Bool

def variesOnly (x : Axis) (a b : Situation) : Prop :=
  a x ≠ b x ∧ ∀ z, z ≠ x → a z = b z

/-- A question concerns a coordinate if changing just that coordinate
    can change its answer. This is not a stored label on the question. -/
def concerns (p : Probe) (y : Axis) : Prop :=
  ∃ a b, variesOnly y a b ∧ p.ask a ≠ p.ask b

def probes (p : Probe) (x y : Axis) : Prop :=
  variesOnly x p.baseline p.alternative ∧ concerns p y

def footprint (p : Probe) (z : Axis) : Prop :=
  p.baseline z ≠ p.alternative z ∨ concerns p z

def zero : Situation := fun _ => false
def single (x : Axis) : Situation := fun z => decide (z = x)

theorem toggle (x : Axis) : variesOnly x zero (single x) := by
  exact ⟨by simp [zero, single], fun z h => by simp [zero, single, h]⟩

def askByChanging (x y : Axis) : Probe := ⟨zero, single x, fun a => a y⟩

theorem readout (x y z : Axis) : concerns (askByChanging x y) z ↔ z = y := by
  constructor
  · rintro ⟨a, b, h, hn⟩
    by_cases e : z = y
    · exact e
    · exact False.elim (hn (h.2 y (Ne.symm e)))
  · rintro rfl
    exact ⟨zero, single z, toggle z, (toggle z).1⟩

theorem eraseDirection (x y z : Axis) :
    footprint (askByChanging x y) z ↔ footprint (askByChanging y x) z := by
  unfold footprint
  rw [readout, readout]
  simp [askByChanging, zero, single, or_comm]

structure Episode where
  earlier : Axis
  later : Axis
  probe : Probe

def orderOf (e : Episode) := (e.earlier, e.later)
def returnsToEarlier (e : Episode) : Prop := probes e.probe e.earlier e.later

def forward : Episode := ⟨.absent, .otherCares, askByChanging .absent .otherCares⟩
def reverse : Episode := ⟨.absent, .otherCares, askByChanging .otherCares .absent⟩
def headcount : Episode := ⟨.absent, .otherCares, ⟨zero, zero, fun a => a .shortStaffed⟩⟩

theorem controlledContrast :
    orderOf forward = orderOf headcount ∧
    orderOf forward = orderOf reverse ∧
    (∀ z, footprint forward.probe z ↔ footprint reverse.probe z) ∧
    returnsToEarlier forward ∧
    ¬ returnsToEarlier headcount ∧ ¬ returnsToEarlier reverse ∧
    probes reverse.probe reverse.later reverse.earlier := by
  refine ⟨rfl, rfl, eraseDirection _ _, ?_, ?_, ?_, ?_⟩
  · exact ⟨toggle _, (readout _ _ _).mpr rfl⟩
  · exact fun h => h.1.1 rfl
  · exact fun h => h.1.1 rfl
  · exact ⟨toggle _, (readout _ _ _).mpr rfl⟩

/-- Even the ordered pair of prior questions plus the set of coordinates
    involved in the probe cannot recover which coordinate tests which. -/
theorem noUnlabelledRule :
    ¬ ∃ f : (Axis × Axis) → (Axis → Prop) → Prop,
      ∀ e, f (orderOf e) (footprint e.probe) ↔ returnsToEarlier e := by
  rintro ⟨f, correct⟩
  obtain ⟨_, ho, hs, hf, _, hn, _⟩ := controlledContrast
  have hp : footprint forward.probe = footprint reverse.probe :=
    funext fun z => propext (hs z)
  have h := (correct forward).mpr hf
  rw [ho, hp] at h
  exact hn ((correct reverse).mp h)

end SeparationB07

#print axioms SeparationB07.toggle
#print axioms SeparationB07.readout
#print axioms SeparationB07.eraseDirection
#print axioms SeparationB07.controlledContrast
#print axioms SeparationB07.noUnlabelledRule
