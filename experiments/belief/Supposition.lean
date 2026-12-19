/- Does the result depend on calling probability above one half belief?
   Two agents, each with one private bit. Whoever reasons retains their
   own bit and assumes the other's is positive. One selected alternative
   makes for a very strong (possibly mistaken) belief. -/
namespace Supposition

abbrev World := Bool → Bool
abbrev Claim := World → Prop

def view (i : Bool) (w : World) : World :=
  fun j => if j = i then w i else true

def believes (i : Bool) (q : Claim) : Claim := fun w => q (view i w)
def someone (q : Claim) : Claim := fun w => ∃ i, believes i q w
def nobody (q : Claim) : Claim := fun w => ∀ i, ¬ believes i q w

-- A concrete proposition about the signals, with no belief operator.
def both : Claim := fun w => ∀ i, w i = true
def actual : World := fun _ => false

-- Reconsidering any judgment in one's own selected world preserves it.
theorem introspection (i : Bool) (w : World) (q : Claim) :
    believes i (believes i q) w ↔ believes i q w := by
  have fixed : view i (view i w) = view i w := by
    funext j
    simp [view]
  simp [believes, fixed]

theorem direct (i : Bool) (w : World) :
    believes i both w ↔ w i = true := by
  constructor
  · intro h
    simpa [view] using h i
  · intro h j
    simp [view, h]

theorem eachDefers :
    nobody both actual ∧ ∀ i, believes i (fun w => ¬ both w) actual ∧
                            believes i (believes (!i) both) actual := by
  constructor
  · intro i
    simp [direct,actual]
  · intro i
    refine ⟨fun h => ?_, (direct _ _).mpr ?_⟩
    · simpa [view,actual] using h i
    · cases i <;> rfl

-- Common belief means every nonempty finite sequence of belief operators.
-- No empty sequence: common belief need not be true.
def along : List Bool → Claim → Claim
  | [], q => q
  | i :: is, q => believes i (along is q)

def common (q : Claim) (w : World) := ∀ i rest, along (i :: rest) q w

theorem unnamedCommon : common (someone both) actual ∧
    ¬ ∃ j, common (believes j both) actual := by
  constructor
  · intro i rest
    suffices h : ∀ xs j w, along (j :: xs) (someone both) w from h rest i actual
    intro xs
    induction xs with
    | nil =>
      intro j w
      exact ⟨!j, (direct _ _).mpr (by cases j <;> rfl)⟩
    | cons k _ ih => exact fun j w => ih k (view j w)
  · rintro ⟨j, h⟩
    exact eachDefers.1 j ((introspection j actual both).mp (h j []))

-- The obstruction if every attribution of belief must be correct.
theorem factiveBoundary {Agent State : Type}
    (B : Agent → (State → Prop) → State → Prop) (w : State) (p : State → Prop)
    (accurate : ∀ i q, B i q w → q w) (none : ∀ i, ¬ B i p w) (i : Agent) :
    ¬ B i (fun v => ∃ j, B j p v) w := by
  intro h
  obtain ⟨j, hj⟩ := accurate i _ h
  exact none j hj

end Supposition

#print axioms Supposition.introspection
#print axioms Supposition.direct
#print axioms Supposition.eachDefers
#print axioms Supposition.unnamedCommon
#print axioms Supposition.factiveBoundary
