import Routes

/- An opening and an ending use the same set of motifs. A plan is
   a response to either possible opening. No epistemic uncertainty is
   needed to compare two plans chosen after exactly the same opening. -/
namespace Refrain
open Routes

variable {A : Type}
abbrev Plan (A : Type) := A → A

-- Unrestricted comparison: the counterfactual may choose another plan.
def reach (allowed : Plan A → Prop) (a y : A) :=
  ∃ p, allowed p ∧ p a = y

-- Controlled comparison: hold the actual plan fixed on the other input.
def sameEnd (p : Plan A) (a u : A) := p u = p a

theorem controlled {allowed : Plan A → Prop} {p : Plan A} {a u : A}
    (legal : allowed p) (h : sameEnd p a u) : reach allowed u (p a) :=
  ⟨p,legal,h⟩

-- A specific lost opportunity: the actual ending differs from the opening.
-- Could a different opening have both kept this ending and matched it?
def candidate (p : Plan A) (a u : A) := u ≠ a ∧ sameEnd p a u ∧ p u = u

def missed (p : Plan A) (a : A) := ∃ u, candidate p a u

theorem fixedPoint (p : Plan A) (a : A) :
    missed p a ↔ p a ≠ a ∧ p (p a) = p a := by
  constructor
  · rintro ⟨u,ne,same,fixed⟩
    have eq : p a = u := same.symm.trans fixed
    exact ⟨fun e => ne (eq.symm.trans e),by rw [eq]; exact fixed⟩
  · exact fun ⟨ne,h⟩ => ⟨p a,ne,h,h⟩

-- Some opening misses its own ending exactly when a fixed point
-- has a distinct predecessor. Non-injectivity alone would be weaker.
theorem existsMiss (p : Plan A) :
    (∃ a, missed p a) ↔ ∃ u, p u = u ∧ ∃ a, a ≠ u ∧ p a = u := by
  constructor
  · rintro ⟨a,u,ne,same,fixed⟩
    exact ⟨u,fixed,a,Ne.symm ne,same.symm.trans fixed⟩
  · rintro ⟨u,fixed,a,ne,eq⟩
    exact ⟨a,u,Ne.symm ne,fixed.trans eq.symm,fixed⟩

-- If all openings are interchangeable under transformations commuting
-- with the plan, a fixed point can be carried back to the actual opening.
theorem symmetry (p : Plan A) (a : A)
    (moves : ∀ u, ∃ f : A → A, f u = a ∧ ∀ x, p (f x) = f (p x)) :
    ¬ missed p a := by
  intro h
  have changed := ((fixedPoint p a).mp h).1
  obtain ⟨u,_,_,fixed⟩ := h
  obtain ⟨f,m,commute⟩ := moves u
  exact changed (by rw [← m,commute,fixed])

-- Two notes, α = true and β = false. Repeat the opening or use the
-- festival's fixed closing motif β. The missing corner is β → α.
def theme : Plan Bool := fun _ => false
def contrast : Plan Bool := fun x => !x
def concert (p : Plan Bool) := p = id ∨ p = theme
def extended (p : Plan Bool) := concert p ∨ p = contrast

theorem concertIff (a y : Bool) : reach concert a y ↔ y = a ∨ y = false := by
  constructor
  · rintro ⟨_,rfl | rfl,eq⟩
    · exact .inl eq.symm
    · exact .inr eq.symm
  · rintro (rfl | rfl)
    · exact ⟨id,.inl rfl,rfl⟩
    · exact ⟨theme,.inr rfl,rfl⟩

theorem switch : Switch (reach concert) true false true false :=
  ⟨⟨id,.inl rfl,rfl⟩,⟨theme,.inr rfl,rfl⟩,
   fun h => (concertIff _ _ |>.mp h).elim Bool.noConfusion Bool.noConfusion,
   ⟨id,.inl rfl,rfl⟩⟩

theorem allEnds (a y : Bool) : reach extended a y := by
  by_cases h : a = y
  · exact ⟨id,.inl (.inl rfl),h⟩
  · exact ⟨contrast,.inr rfl,by cases a <;> cases y <;> first | rfl | contradiction⟩

-- Adding a plan on the rival branch erases outcome-dependence, even
-- though the chosen branch gets no further possible ending.
theorem moreFreedom :
    (∀ y, reach concert true y ↔ reach extended true y) ∧
    ¬ Predictable (reach concert) ∧ Predictable (reach extended) := by
  refine ⟨?_,obstructs switch,⟨fun _ _ => True,fun _ u y _ => ⟨fun _ => allEnds u y,fun _ => trivial⟩⟩⟩
  intro y
  rw [concertIff]
  exact ⟨fun _ => allEnds _ _,by intro _; cases y <;> simp⟩

-- Full classification of all four Bool plans. The independence conclusion
-- is specific to two motifs and does not follow from fixedPoint in general.
theorem twoMotifs (p : Plan Bool) (a : Bool) :
    missed p a ↔ ∀ x, p x = !a := by
  rw [fixedPoint]
  constructor
  · rintro ⟨ne,h⟩
    have value : p a = !a := by cases a <;> cases h' : p _ <;> first | rfl | exact (ne h').elim
    rw [value] at h
    intro x
    have either : x = a ∨ x = !a := by cases x <;> cases a <;> simp
    exact either.elim (fun eq => eq.symm ▸ value) (fun eq => eq.symm ▸ h)
  · intro all
    exact ⟨by rw [all]; cases a <;> decide,by rw [all,all a]⟩

-- Even knowing the menu and both observed notes cannot decide the
-- controlled counterfactual. Actual output is the same for both plans.
theorem indistinguishable :
    theme true = contrast true ∧ missed theme true ∧ ¬ missed contrast true ∧
    ¬ ∃ infer : Bool → Bool → Prop,
      ∀ p, extended p → ∀ a, infer a (p a) ↔ missed p a := by
  have yes : missed theme true := (fixedPoint _ _).mpr ⟨by decide,rfl⟩
  have no : ¬ missed contrast true := fun h => Bool.noConfusion ((fixedPoint _ _).mp h).2
  refine ⟨rfl,yes,no,?_⟩
  rintro ⟨infer,works⟩
  exact no ((works contrast (.inr rfl) true).mp ((works theme (.inl (.inr rfl)) true).mpr yes))

end Refrain

#print axioms Refrain.controlled
#print axioms Refrain.fixedPoint
#print axioms Refrain.existsMiss
#print axioms Refrain.symmetry
#print axioms Refrain.concertIff
#print axioms Refrain.switch
#print axioms Refrain.allEnds
#print axioms Refrain.moreFreedom
#print axioms Refrain.twoMotifs
#print axioms Refrain.indistinguishable
