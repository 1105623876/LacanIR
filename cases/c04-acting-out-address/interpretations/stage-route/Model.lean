/-
C04. A theatrical analogy only. The visible act throughout is putting one
blank page on a desk. An offstage allocation gives the desk its function.
Neither the allocation nor any audience response classifies an acting-out.
-/
import Init
set_option autoImplicit false

namespace C04

structure Script where
  deskToTray : Nat → Option Nat
  trayToJudge : Nat → Option Nat

def destination (s : Script) (desk : Nat) : Option Nat :=
  (s.deskToTray desk).bind s.trayToJudge

def Directed (s : Script) (desk : Nat) : Prop :=
  ∃ judge, destination s desk = some judge

-- Each entry is a witness to seeing the page, not necessarily its judge.
structure Viewer where
  person : Nat
  claps : Bool
  guessedJudge : Option Nat

abbrev House := List Viewer

def feedback (h : House) := h.map (fun v => (v.person, v.claps))

def Applause (h : House) : Prop := ∃ v, v ∈ h ∧ v.claps = true

-- A proxy for uptake, limited to getting the addressee right.
def Recognised (s : Script) (desk : Nat) (h : House) : Prop :=
  ∃ v, v ∈ h ∧ ∃ j, v.guessedJudge = some j ∧ destination s desk = some j

theorem uptakeNeedsRoute {s : Script} {desk : Nat} {h : House}
    (ok : Recognised s desk h) : Directed s desk ∧ h ≠ [] := by
  obtain ⟨v, mem, j, _, route⟩ := ok
  refine ⟨⟨j, route⟩, ?_⟩
  intro e
  subst h
  cases mem

-- Desk 0 is routed to a tray. Tray 4 goes to the absent judge 7;
-- tray 5, also a possible prop location, is not assigned to any judge.
def plan (tray : Nat) : Script :=
  ⟨fun d => if d = 0 then some tray else none,
   fun t => if t = 4 then some 7 else none⟩

def audience (claps : Bool) (guess : Option Nat) : House := [⟨1, claps, guess⟩]

theorem routeSwitch :
    ¬ Directed (plan 5) 0 ∧ Directed (plan 4) 0 ∧
    (∀ v ∈ audience false none, destination (plan 4) 0 ≠ some v.person) := by
  refine ⟨?_, ⟨7, rfl⟩, ?_⟩
  · rintro ⟨j, hj⟩
    cases hj
  · intro v hv
    change v ∈ [⟨1, false, none⟩] at hv
    cases hv with
    | head => intro h; cases h
    | tail _ h => cases h

theorem applauseControl :
    ¬ Applause (audience false none) ∧ Applause (audience true none) := by
  refine ⟨?_, ⟨⟨1, true, none⟩, .head _, rfl⟩⟩
  rintro ⟨v, hv, yes⟩
  change v ∈ [⟨1, false, none⟩] at hv
  cases hv with
  | head => cases yes
  | tail _ h => cases h

-- The desk and entire audience record, including anyone's guess,
-- do not determine which route the unseen allocation supplies.
theorem noRouteReader (h : House) :
    ¬ ∃ read : Nat → House → Prop, ∀ s, read 0 h ↔ Directed s 0 := by
  rintro ⟨read, ok⟩
  exact routeSwitch.1 ((ok (plan 5)).mp ((ok (plan 4)).mpr routeSwitch.2.1))

-- Even an observer who knows the route and sees who claps cannot recover
-- who interpreted the page correctly. This works with either response.
theorem uptakeSwitch (claps : Bool) :
    feedback (audience claps none) = feedback (audience claps (some 7)) ∧
    ¬ Recognised (plan 4) 0 (audience claps none) ∧
    Recognised (plan 4) 0 (audience claps (some 7)) := by
  refine ⟨rfl, ?_, ⟨⟨1, claps, some 7⟩, .head _, 7, rfl, rfl⟩⟩
  rintro ⟨v, hv, j, guessed, _⟩
  change v ∈ [⟨1, claps, none⟩] at hv
  cases hv with
  | head => cases guessed
  | tail _ h => cases h

theorem noUptakeReader :
    ¬ ∃ read : Script → Nat → List (Nat × Bool) → Prop, ∀ h,
      read (plan 4) 0 (feedback h) ↔ Recognised (plan 4) 0 h := by
  rintro ⟨read, ok⟩
  obtain ⟨same, no, yes⟩ := uptakeSwitch true
  apply no
  apply (ok _).mp
  rw [same]
  exact (ok _).mpr yes

end C04

#print axioms C04.uptakeNeedsRoute
#print axioms C04.routeSwitch
#print axioms C04.applauseControl
#print axioms C04.noRouteReader
#print axioms C04.uptakeSwitch
#print axioms C04.noUptakeReader
