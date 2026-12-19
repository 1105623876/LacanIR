import Warnings

/- The same decision rule with two orders of truthful disclosure.
   The editor knows the protocol and their own plan. Nobody forgets. -/
namespace Silence

-- Merely appending a known fact cannot change the editor's information.
def disclosedAfter (g : Group) (c d : Nat) (live : Bool) (ok : Bool) :=
  (alert g c d ok, live)

theorem discloseAfter (g : Group) (c d : Nat) (live ok : Bool) :
    Knows (disclosedAfter g c d live) ok ↔ learns g c d ok := by
  simp [Knows,disclosedAfter,learns]

theorem timing (w : Bool) :
    Knows (disclosedAfter ⟨2,1⟩ 1 2 false) w ∧
    ¬Knows (disclosedAfter ⟨0,1⟩ 1 2 false) w ∧
    (alert ⟨2,1⟩ 1 2 true, false) = (alert ⟨0,1⟩ 1 2 true, false) := by
  simp [discloseAfter, majority, clearQuiet]

-- Either tell the truth about the plan before the reviewer decides, or after.
structure World where
  ok : Bool
  live : Bool

-- Condition the weights (2,1) on the signal available at decision time.
def priorSignal (earlyTell : Bool) (w : World) := if earlyTell then some w.live else none

def stats : Option Bool → Group
  | none => ⟨2,1⟩
  | some true => ⟨2,0⟩
  | some false => ⟨0,1⟩

def warning (e : Bool) (w : World) := alert (stats (priorSignal e w)) 1 2 w.ok

def informed {V : Type} (view : World → V) (fact : World → Bool) (w : World) :=
  ∀ v, view v = view w → fact v = fact w

def editor (e : Bool) (w : World) := (w.live,warning e w,printNow w.live (warning e w))

def checkerAtDecision (e : Bool) (w : World) := (w.ok,priorSignal e w)

def checkerAfter (e : Bool) (w : World) := (checkerAtDecision e w, w.live)

theorem lateDecodes (w : World) : warning false w = !w.ok := by
  rcases w with ⟨_ | _, b⟩ <;> rfl

theorem bothLater (w : World) :
    informed (editor false) World.ok w ∧
    ¬ informed (checkerAtDecision false) World.live w ∧
    informed (checkerAfter false) World.live w := by
  constructor
  · intro v hv
    have h := (Prod.mk.inj (Prod.mk.inj hv).2).1
    rw [lateDecodes,lateDecodes] at h
    simpa using h
  constructor
  · intro h
    have z : (!w.live) = w.live := h ⟨w.ok,!w.live⟩ rfl
    cases hh : w.live <;> simp [hh] at z
  · intro v hv
    exact (Prod.mk.inj hv).2

theorem earlyOnlyOne (ok : Bool) :
    ¬ informed (editor true) World.ok ⟨ok,false⟩ ∧
    informed (checkerAtDecision true) World.live ⟨ok,false⟩ ∧
    informed (checkerAfter true) World.live ⟨ok,false⟩ := by
  refine ⟨?_,?_,fun _ hv => (Prod.mk.inj hv).2⟩
  · intro h
    have bad := h ⟨!ok,false⟩ (by cases ok <;> rfl)
    cases ok <;> contradiction
  · intro v hv
    exact Option.some.inj (Prod.mk.inj hv).2

-- Compare the editor's observations across protocols, without the
-- order label. The true cases match, the error cases do not.
theorem sameVisible :
    editor false ⟨true,false⟩ = editor true ⟨true,false⟩ ∧
    editor false ⟨false,false⟩ ≠ editor true ⟨false,false⟩ := by decide

theorem costlyToOther : warning false ⟨false,false⟩ = true ∧
    printNow false true = false ∧ cost 1 2 false false true = 1 ∧ cost 1 2 false false false = 0 := by decide

end Silence

#print axioms Silence.discloseAfter
#print axioms Silence.timing
#print axioms Silence.lateDecodes
#print axioms Silence.bothLater
#print axioms Silence.earlyOnlyOne
#print axioms Silence.sameVisible
#print axioms Silence.costlyToOther
