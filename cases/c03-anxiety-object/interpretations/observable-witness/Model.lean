/-
C03. We grant the stronger premise of a unique related item per world.
The speaker must answer from the observation, not by reading the world.
-/
import Init
set_option autoImplicit false

namespace C03

variable {W X O P : Type}

def OneEach (r : W → X → Prop) : Prop :=
  ∀ w, ∃ x, r w x ∧ ∀ y, r w y → y = x

def Identifies (r : W → X → Prop) (observe : W → O) : Prop :=
  ∃ answer : O → X, ∀ w, r w (answer (observe w))

-- Any successful answer survives an enrichment from which the old clue
-- can be recovered. Nothing here says every enrichment suffices.
theorem finer {r : W → X → Prop} {old : W → O} {new : W → P}
    (forget : P → O) (projects : ∀ w, forget (new w) = old w)
    (h : Identifies r old) : Identifies r new := by
  obtain ⟨answer, ok⟩ := h
  refine ⟨fun p => answer (forget p), ?_⟩
  intro w
  change r w (answer (forget (new w)))
  rw [projects]
  exact ok w

-- A conflict inside one observational class refutes any answer function.
theorem collision {r : W → X → Prop} {observe : W → O} {u v : W}
    (same : observe u = observe v) (apart : ∀ x, r u x → r v x → False) :
    ¬ Identifies r observe := by
  rintro ⟨answer, ok⟩
  have h := ok u
  rw [same] at h
  exact apart _ h (ok v)

-- Two situations, each related to just one item. Boolean labels name
-- alternatives, not truth values of a diagnosis.
def related (world item : Bool) : Prop := item = world

theorem oneInEveryWorld : OneEach related :=
  fun w => ⟨w, rfl, fun _ h => h⟩

theorem exactClue [DecidableEq O] (clue : Bool → O) :
    Identifies related clue ↔ clue false ≠ clue true := by
  constructor
  · intro h same
    apply collision same _ h
    intro x hf ht
    have wrong : false = true := Eq.trans (Eq.symm hf) ht
    cases wrong
  · intro sep
    refine ⟨fun c => if c = clue true then true else false, ?_⟩
    intro w
    cases w with
    | false => exact ite_eq_right sep
    | true => exact ite_eq_left rfl

theorem beforeAndAfter :
    OneEach related ∧ ¬ Identifies related (fun _ => ()) ∧
    Identifies related (fun w => !w) := by
  refine ⟨oneInEveryWorld, ?_, ?_⟩
  · exact fun h => ((exactClue _).mp h) rfl
  · exact (exactClue _).mpr (by decide)

-- Even a strictly more informative clue may be about the wrong thing.
-- First coordinate: related item. Second coordinate: extraneous detail.
theorem irrelevantDetail :
    (∃ u v : Bool × Bool, u.2 ≠ v.2) ∧
    ¬ Identifies (fun w : Bool × Bool => related w.1) Prod.snd ∧
    Identifies (fun w : Bool × Bool => related w.1) Prod.fst := by
  refine ⟨⟨(false, false), (false, true), by decide⟩, ?_, ⟨id, fun _ => rfl⟩⟩
  apply collision (u := (false, false)) (v := (true, false)) rfl
  intro x hf ht
  have wrong : false = true := Eq.trans (Eq.symm hf) ht
  cases wrong

-- A second relation may have a unique target of its own. No principle
-- equating the two was used in the foregoing proofs.
def target (world item : Bool) : Prop := item = !world

theorem distinctRelations :
    OneEach target ∧ ∀ w x, related w x → ¬ target w x := by
  refine ⟨fun w => ⟨!w, rfl, fun _ h => h⟩, ?_⟩
  intro w x hx
  change x = w at hx
  subst x
  cases w <;> intro h <;> cases h

end C03

#print axioms C03.finer
#print axioms C03.collision
#print axioms C03.oneInEveryWorld
#print axioms C03.exactClue
#print axioms C03.beforeAndAfter
#print axioms C03.irrelevantDetail
#print axioms C03.distinctRelations
