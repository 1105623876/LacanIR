/-
C07. Two-role relation as a combinatorial reading, NOT a knot invariant.
The three sites are possible repairs of one fault, not three components.
-/
import Init
set_option autoImplicit false

namespace C07

inductive Role | eight | ring

def flip : Role → Role
  | .eight => .ring
  | .ring => .eight

theorem twice (x : Role) : flip (flip x) = x := by cases x <;> rfl

abbrev Pattern := Role → Role → Prop

def Retains (r : Pattern) : Prop := ∃ x y, x ≠ y ∧ r x y

def Exchangeable (r : Pattern) : Prop := ∀ x y, r x y ↔ r (flip x) (flip y)

-- With two roles there are only the identity and simultaneous exchange.
def EquivRoles (r s : Pattern) : Prop :=
  (∀ x y, r x y ↔ s x y) ∨ (∀ x y, r x y ↔ s (flip x) (flip y))

theorem reflRoles (r : Pattern) : EquivRoles r r :=
  Or.inl (fun _ _ => Iff.rfl)

-- No assumption on the repair sites or examples is needed for this test.
theorem preservesExchange {r s : Pattern} (h : EquivRoles r s)
    (e : Exchangeable r) : Exchangeable s := by
  intro x y
  cases h with
  | inl direct =>
    exact (direct x y).symm.trans ((e x y).trans (direct _ _))
  | inr swapped =>
    have back := swapped (flip x) (flip y)
    rw [twice, twice] at back
    exact back.symm.trans ((e x y).symm.trans (swapped x y))

def oneWay (x y : Role) : Prop := x = .eight ∧ y = .ring
def bothWays (x y : Role) : Prop := oneWay x y ∨ oneWay y x

theorem differentSymmetries : Exchangeable bothWays ∧ ¬ Exchangeable oneWay := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [bothWays, oneWay, flip]
  · intro e
    have wrong := (e .eight .ring).mp ⟨rfl, rfl⟩
    cases wrong.1

theorem incompatible : ¬ EquivRoles bothWays oneWay :=
  fun h => differentSymmetries.2 (preservesExchange h differentSymmetries.1)

theorem incompatibleRev : ¬ EquivRoles oneWay bothWays := by
  intro h
  apply incompatible
  cases h with
  | inl direct => exact Or.inl (fun x y => (direct x y).symm)
  | inr swapped =>
    right
    intro x y
    have back := swapped (flip x) (flip y)
    rw [twice, twice] at back
    exact back.symm

inductive Site | original | otherA | otherB
  deriving DecidableEq

-- Interpretation input, NOT extracted from a drawing by Lean.
def report : Site → Pattern
  | .original => oneWay
  | .otherA | .otherB => bothWays

theorem everyRepairRetains (p : Site) : Retains (report p) := by
  refine ⟨.eight, .ring, (fun e => by cases e), ?_⟩
  cases p with
  | original => exact ⟨rfl, rfl⟩
  | otherA | otherB => exact Or.inl ⟨rfl, rfl⟩

theorem twoClasses (p q : Site) :
    EquivRoles (report p) (report q) ↔ (p = .original ↔ q = .original) := by
  cases p <;> cases q <;>
    simp [report, incompatible, incompatibleRev, reflRoles]

-- Uniqueness here includes existence. Empty candidate sets do not count.
def UniqueResult (allowed : Site → Prop) : Prop :=
  (∃ p, allowed p ∧ Retains (report p)) ∧
  ∀ p q, allowed p → allowed q → EquivRoles (report p) (report q)

theorem scopeCriterion (allowed : Site → Prop) :
    UniqueResult allowed ↔
      (∃ p, allowed p) ∧ ¬ (allowed .original ∧ ∃ q, allowed q ∧ q ≠ .original) := by
  constructor
  · rintro ⟨⟨p, hp, _⟩, same⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    rintro ⟨orig, q, hq, different⟩
    exact different (((twoClasses _ _).mp (same _ _ orig hq)).mp rfl)
  · rintro ⟨⟨p, hp⟩, noMix⟩
    refine ⟨⟨p, hp, everyRepairRetains p⟩, ?_⟩
    intro u v hu hv
    apply (twoClasses _ _).mpr
    have collapse (w : Site) (ho : allowed .original) (hw : allowed w) :
        w = .original := by
      by_cases eq : w = .original
      · exact eq
      · exact False.elim (noMix ⟨ho, w, hw, eq⟩)
    exact ⟨fun eq => collapse v (eq ▸ hu) hv, fun eq => collapse u (eq ▸ hv) hu⟩

theorem alternatives :
    ¬ UniqueResult (fun _ => True) ∧
    UniqueResult (fun p => p = .original) ∧
    UniqueResult (fun p => p ≠ .original) := by
  refine ⟨?_, (scopeCriterion _).mpr ⟨⟨.original, rfl⟩, ?_⟩,
          (scopeCriterion _).mpr ⟨⟨.otherA, (fun h => by cases h)⟩, ?_⟩⟩
  · intro h
    exact ((scopeCriterion _).mp h).2 ⟨trivial, .otherA, trivial, fun e => by cases e⟩
  · rintro ⟨_, q, same, diff⟩
    exact diff same
  · exact fun h => h.1 rfl

-- If one forgets the direction of every relation, the distinction vanishes.
def forget (r : Pattern) (x y : Role) : Prop := r x y ∨ r y x

theorem erasingDirection (p : Site) (x y : Role) :
    forget (report p) x y ↔ bothWays x y := by
  cases p with
  | original => exact Iff.rfl
  | otherA | otherB =>
    exact ⟨fun h => h.elim id (fun h' => Or.symm h'), Or.inl⟩

end C07

#print axioms C07.twice
#print axioms C07.reflRoles
#print axioms C07.preservesExchange
#print axioms C07.differentSymmetries
#print axioms C07.incompatible
#print axioms C07.incompatibleRev
#print axioms C07.everyRepairRetains
#print axioms C07.twoClasses
#print axioms C07.scopeCriterion
#print axioms C07.alternatives
#print axioms C07.erasingDirection
