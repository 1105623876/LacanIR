/- A comparison protocol. A public deadline passes only if nobody
   knows their own colour. True means white. -/
namespace Deadlines
abbrev Person := Fin 3
abbrev World := Person → Bool
abbrev Pool := World → Prop

def count (w : World) := (w 0).toNat + (w 1).toNat + (w 2).toNat
def legal (w : World) := 1 ≤ count w
def actual : World := fun _ => true

def view (i : Person) (w u : World) := ∀ j, j ≠ i → w j = u j
def knows (p : Pool) (i : Person) (w : World) :=
  ∀ u, p u → view i w u → w i = u i

def flip (i : Person) (w : World) : World := fun j => if j = i then !(w j) else w j

theorem alternative (p : Pool) (i : Person) (w : World) :
    knows p i w ↔ ¬ p (flip i w) := by
  constructor
  · intro sure alt
    have eq := sure _ alt (fun j ne => by simp [flip,ne])
    cases h : w i <;> simp [flip,h] at eq
  · intro no u hu same
    apply Decidable.byContradiction
    intro diff
    have eq : flip i w = u := by
      funext j
      by_cases h : j = i
      · subst j
        have law : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
        simpa [flip] using law _ _ diff
      · simpa [flip,h] using same j h
    exact no (eq.symm ▸ hu)

theorem shift (i : Person) (w : World) :
    count (flip i w) + (w i).toNat = count w + (!w i).toNat := by
  have all : ∀ j : Person, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases all i with rfl | rfl | rfl <;> simp [count,flip] <;> omega

theorem threshold (k : Nat) (i : Person) (w : World) (hw : k ≤ count w) :
    knows (fun u => k ≤ count u) i w ↔ w i = true ∧ count w = k := by
  rw [alternative]
  have eq := shift i w
  cases h : w i <;> simp [h] at eq ⊢ <;> omega

-- Silence means that anyone with a proof would already have left.
def quiet (p : Pool) : Pool := fun w => p w ∧ ∀ i, ¬ knows p i w

def after : Nat → Pool
  | 0 => legal
  | k+1 => quiet (after k)

theorem bounds (w : World) :
    count w ≤ 3 ∧ (1 ≤ count w → ∃ i, w i = true) := by
  unfold count
  constructor
  · cases w 0 <;> cases w 1 <;> cases w 2 <;> decide
  · intro h
    cases h₀ : w 0
    · cases h₁ : w 1
      · cases h₂ : w 2
        · simp [h₀,h₁,h₂] at h
        · exact ⟨2,h₂⟩
      · exact ⟨1,h₁⟩
    · exact ⟨0,h₀⟩

theorem survivors (k : Nat) (w : World) : after k w ↔ k + 1 ≤ count w := by
  induction k generalizing w with
  | zero => exact Iff.rfl
  | succ k ih =>
    have eq : after k = fun u => k+1 ≤ count u := by
      funext u
      exact propext (ih u)
    rw [after,eq]
    constructor
    · rintro ⟨old,none⟩
      obtain ⟨i,hi⟩ := (bounds w).2 (by omega)
      have ne : count w ≠ k+1 := fun h => none i ((threshold _ i w old).mpr ⟨hi,h⟩)
      omega
    · intro h
      refine ⟨by omega,?_⟩
      intro i yes
      have eq' := ((threshold (k+1) i w (by omega)).mp yes).2
      omega

theorem exit (k : Nat) (w : World) (hw : after k w) (i : Person) :
    knows (after k) i w ↔ w i = true ∧ count w = k+1 := by
  have eq : after k = fun u => k+1 ≤ count u := funext fun u => propext (survivors k u)
  rw [eq]
  exact threshold _ _ _ ((survivors k w).mp hw)

theorem perfect (i : Person) :
    ¬ knows (after 0) i actual ∧ ¬ knows (after 1) i actual ∧
    knows (after 2) i actual ∧ ¬ after 3 actual := by
  have stay (k : Nat) (h : k ≤ 2) : after k actual :=
    (survivors _ _).mpr (by change k+1 ≤ 3; omega)
  rw [exit _ _ (stay 0 (by decide)),exit _ _ (stay 1 (by decide)),
      exit _ _ (stay 2 (by decide)),survivors]
  simp [actual,count]

-- Drop promptness. A person needs a proof to exit but may delay.
-- The all-stay profile is then compatible with every current world.
def optional (p : Pool) (w : World) :=
  p w ∧ ∃ leaves : Person → Bool, (∀ i, leaves i = true → knows p i w) ∧
    ∀ i, leaves i = false

theorem noDeadline (p : Pool) : optional p = p := by
  funext w
  exact propext ⟨fun h => h.1,fun hw =>
    ⟨hw,fun _ => false,fun _ bad => Bool.false_ne_true bad |>.elim,fun _ => rfl⟩⟩

end Deadlines

#print axioms Deadlines.alternative
#print axioms Deadlines.shift
#print axioms Deadlines.threshold
#print axioms Deadlines.bounds
#print axioms Deadlines.survivors
#print axioms Deadlines.exit
#print axioms Deadlines.perfect
#print axioms Deadlines.noDeadline
