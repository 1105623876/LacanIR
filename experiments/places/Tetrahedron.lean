import Places

/- Check the claim in the 3 February 1972 lecture *before* breaking an
   edge. Here the four names enumerate vertices. No vertex is marked. -/
namespace Places
open Pole A04

-- One independent choice for each of the six unordered pairs.
def orient (a b c d e f : Bool) : Graph Pole
  | semblant, jouissance => a | jouissance, semblant => !a
  | jouissance, surplus => b  | surplus, jouissance => !b
  | surplus, truth => c       | truth, surplus => !c
  | truth, semblant => d      | semblant, truth => !d
  | truth, jouissance => e    | jouissance, truth => !e
  | surplus, semblant => f    | semblant, surplus => !f
  | _, _ => false

def six := orient true true true true true true

def nodes := [semblant, jouissance, surplus, truth]

-- On a full tetrahedron this excludes both triple convergence and
-- triple divergence. It is *not* imposed on the diagram with a break.
def balanced (r : Graph Pole) :=
  nodes.all fun x => nodes.any (r x) && nodes.any (fun y => r y x)

instance somePole (q : Pole → Prop) [DecidablePred q] : Decidable (∃ x, q x) :=
  decidable_of_iff (q semblant ∨ q jouissance ∨ q surplus ∨ q truth) (by
    constructor
    · rintro (h|h|h|h) <;> exact ⟨_,h⟩
    · rintro ⟨x,h⟩
      cases x <;> simp [h])

def covers (f : Pole → Pole) := ∀ i, ∃ x, f x = i

-- Each balanced orientation is a renamed copy of the same six arrows.
-- In particular the assertion is about isomorphism, not just degree counts.
set_option maxHeartbeats 4000000 in
theorem classification : ∀ a b c d e f,
    let r := orient a b c d e f
    balanced r = true ↔ ∃ s j p t,
      Matches six r (tabulate s j p t) ∧ covers (tabulate s j p t) := by
  unfold Matches covers
  decide +kernel

theorem sixRigid : ∀ f : Pole → Pole, Matches six six f → ∀ x, f x = x := by
  unfold Matches
  decide +kernel

def cut (r : Graph Pole) (x y : Pole) : Graph Pole :=
  fun i j => r i j && !(i == x && j == y)

def source (r : Graph Pole) (x : Pole) := nodes.all fun y => !(r y x)
def emits (r : Graph Pole) := nodes.all fun x => nodes.any (r x)

-- Read the text's distinguishing feature independently of the drawing.
-- A source alone leaves two choices. Excluding sinks forces the right one.
theorem whichBreak :
    (∀ x y, (nodes.any (source (cut six x y)) = true ↔
      (x = surplus ∧ y = truth) ∨ (x = jouissance ∧ y = surplus))) ∧
    (∀ x y, (nodes.any (source (cut six x y)) && emits (cut six x y)) = true ↔
      x = surplus ∧ y = truth) ∧
    (∀ i j, cut six surplus truth i j = five i j) := by decide

-- The correct cut exists for any balanced orientation, without starting
-- from named positions. Other cuts need not preserve identifiability.
theorem realizable (a b c d e f : Bool) (h : balanced (orient a b c d e f) = true) :
    ∃ x y k, orient a b c d e f x y = true ∧ covers k ∧
      Matches five (cut (orient a b c d e f) x y) k := by
  obtain ⟨s,j,p,t,matchSix,surj⟩ := (classification a b c d e f).mp h
  let k := tabulate s j p t
  have injective : ∀ x y, k x = k y → x = y := by
    intro x y eq
    have same : six x y = six y x := by
      rw [← matchSix, ← matchSix]
      change orient a b c d e f (k x) (k y) = orient a b c d e f (k y) (k x)
      rw [eq]
    cases x <;> cases y <;> first | rfl | cases same
  refine ⟨k surplus,k truth,k,matchSix surplus truth,surj,?_⟩
  intro x y
  have test (v w) : (k v == k w) = (v == w) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨injective _ _,congrArg k⟩
  unfold cut
  rw [test, test, show orient a b c d e f (k x) (k y) = six x y from matchSix x y]
  exact whichBreak.2.2 x y

theorem badBreak :
    let g := cut six truth semblant
    let exchange := tabulate truth jouissance surplus semblant
    Matches g g exchange ∧ exchange truth ≠ truth ∧ ∀ x, exchange (exchange x) = x := by
  unfold Matches
  decide

-- The complete orientation has only one directed Hamiltonian cycle
-- up to choice of start. The four positions are obtained before putting
-- the four letters on them.
def step := tabulate jouissance surplus truth semblant

theorem onlyCycle : ∀ u v w z : Pole, [u,v,w,z].Nodup →
    ((six u v && six v w && six w z && six z u) = true ↔
    v = step u ∧ w = step v ∧ z = step w ∧ u = step z) := by
  decide +kernel

-- Agreement of the *letter* successor with the unique *place* cycle
-- is a separate requirement. This is exactly A04's restriction.
theorem coupling (d : Grid) :
    (∀ x, fill d (step x) = after (fill d x)) ↔ d ∈ Discourse.standard := by
  rw [Discourse.standardIff]
  constructor
  · exact fun h => ⟨h semblant,h jouissance,h surplus,h truth⟩
  · intro h x
    cases x; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2

end Places

#print axioms Places.classification
#print axioms Places.sixRigid
#print axioms Places.whichBreak
#print axioms Places.realizable
#print axioms Places.badBreak
#print axioms Places.onlyCycle
#print axioms Places.coupling
