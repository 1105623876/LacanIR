/- A costly warning. "Live" measures what the editor would do in the
   absence of a warning, not sincerity. The reviewer knows the state.
   Compare total costs before dividing by the common positive mass.
   A tie favours silence. -/
namespace Silence

structure Group where
  live : Nat -- forwards to the printer iff no warning
  probe : Nat -- would never print

-- The editor's two contingent plans, including a real ability to back out.
def printNow (live warning : Bool) : Bool := live && !warning

-- Weighted costs for a reviewer who sees the truth but not the plan.
def cost (c d : Nat) (clear live warning : Bool) : Nat :=
  if warning then c else if !clear && printNow live warning then d else 0

def total (g : Group) (c d : Nat) (ok warn : Bool) : Nat :=
  g.live * cost c d ok true warn + g.probe * cost c d ok false warn

def alert (g : Group) (c d : Nat) (ok : Bool) : Bool :=
  decide (total g c d ok true < total g c d ok false)

def Knows {E : Type} (see : Bool → E) (actual : Bool) :=
  ∀ w, see w = see actual → w = actual

def learns (g : Group) (c d : Nat) (actual : Bool) := Knows (alert g c d) actual

theorem clearQuiet (g : Group) (c d : Nat) : alert g c d true = false := by
  simp [alert, total, cost]

theorem ifError (g : Group) (c d : Nat) :
    alert g c d false = true ↔ (g.live + g.probe) * c < g.live * d := by
  simp [alert,total,cost,printNow,Nat.add_mul]

theorem knowledge (g : Group) (c d : Nat) (actual : Bool) :
    learns g c d actual ↔ (g.live + g.probe) * c < g.live * d := by
  rw [← ifError]
  unfold learns Knows
  cases actual <;> cases e : alert g c d false <;>
    simp [Bool.forall_bool, e, clearQuiet]

theorem majority (g : Group) (actual : Bool) :
    learns g 1 2 actual ↔ g.probe < g.live := by
  rw [knowledge]
  omega

theorem pureProbe (n c d : Nat) (actual : Bool) : ¬ learns ⟨0,n⟩ c d actual := by
  simp [knowledge]

theorem noProbeActs (g : Group) (c d : Nat) (actual : Bool) :
    printNow false (alert g c d actual) = false := by rfl

theorem protects (g : Group) (c d : Nat) (learnsNow : learns g c d true) (live : Bool) :
    printNow live (alert g c d false) = false := by
  rw [(ifError g c d).mpr ((knowledge _ _ _ _).mp learnsNow)]
  simp [printNow]

-- A knows the possible beliefs of B, not necessarily which he has.
-- Each such belief may accompany either state of the manuscript.
def Cert (possible : Group → Prop) (c d : Nat) (heard verdict : Bool) :=
  ∀ g, possible g → ∀ w, alert g c d w = heard → w = verdict

theorem robust (possible : Group → Prop) (c d : Nat) :
    Cert possible c d false true ↔
    ∀ g, possible g → (g.live + g.probe) * c < g.live * d := by
  constructor
  · intro h g hg
    rw [← ifError]
    cases e : alert g c d false with
    | true => rfl
    | false => exact (Bool.false_ne_true (h g hg false e)).elim
  · intro h g hg w heard
    cases w with
    | true => rfl
    | false => rw [(ifError _ _ _).mpr (h g hg)] at heard; contradiction

theorem mustKnowIgnorance (possible : Group → Prop) (c d : Nat)
    (probePossible : ∀ g, possible g → 0 < g.probe)
    (k : Cert possible c d false true) :
    ∀ g, possible g → 0 < g.live ∧ 0 < g.probe := by
  intro g hg
  refine ⟨?_,probePossible g hg⟩
  have enough := (robust _ _ _).mp k g hg
  cases h : g.live with
  | zero => simp [h] at enough
  | succ x => exact Nat.zero_lt_succ _

theorem actualWarning (possible : Group → Prop) (c d : Nat) :
    Cert possible c d true false := by
  intro g _ w heard
  cases w with
  | false => rfl
  | true => rw [clearQuiet] at heard; contradiction

-- The actual reviewer would warn, but the editor cannot rule out
-- a reviewer who has already seen through the probe.
def unsure (g : Group) := g = ⟨2,1⟩ ∨ g = ⟨0,1⟩
theorem hidden : alert ⟨2,1⟩ 1 2 true = false ∧
    Cert (fun g => g = ⟨2,1⟩) 1 2 false true ∧
    ¬ Cert unsure 1 2 false true ∧ Cert unsure 1 2 true false := by
  refine ⟨clearQuiet _ _ _, ?_, ?_, actualWarning _ _ _⟩
  · rw [robust]; simp
  · intro h
    have contra := (robust _ _ _).mp h ⟨0,1⟩ (.inr rfl)
    contradiction

-- Uncertainty about the plan alone need not motivate a warning.
theorem notEnough :
    (∀ g : Group, g = ⟨1,2⟩ → 0 < g.live ∧ 0 < g.probe) ∧
    ¬ Cert (fun g => g = ⟨1,2⟩) 1 2 false true := by
  simp [robust]

-- Even the possibility of a fully informed reviewer blocks certainty.
theorem early (possible : Group → Prop) (c d : Nat)
    (seen : ∃ g, possible g ∧ g.live = 0) : ¬ Cert possible c d false true := by
  rintro h
  obtain ⟨g,hg,z⟩ := seen
  have bad := (robust _ _ _).mp h g hg
  simp [z] at bad

end Silence

#print axioms Silence.clearQuiet
#print axioms Silence.ifError
#print axioms Silence.knowledge
#print axioms Silence.majority
#print axioms Silence.pureProbe
#print axioms Silence.noProbeActs
#print axioms Silence.protects
#print axioms Silence.robust
#print axioms Silence.mustKnowIgnorance
#print axioms Silence.actualWarning
#print axioms Silence.hidden
#print axioms Silence.notEnough
#print axioms Silence.early
