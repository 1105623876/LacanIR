import Discourse

/- The labelled lower diagram of 3 February 1972. An arrow is an incidence
   in this diagram, not necessarily an available action or a causal link. -/
namespace Places
open A04

inductive Pole where
  | semblant | jouissance | surplus | truth
  deriving DecidableEq
open Pole

abbrev Graph (X : Type) := X → X → Bool

def five : Graph Pole
  | truth, semblant | truth, jouissance | semblant, jouissance
  | jouissance, surplus | surplus, semblant => true
  | _, _ => false

-- Uses all arrows and all absences. No name, colour or coordinate test.
def Matches {X Y : Type} (r : Graph X) (s : Graph Y) (f : X → Y) :=
  ∀ x y, s (f x) (f y) = r x y

def tabulate {X : Type} (s j p t : X) : Pole → X
  | semblant => s
  | jouissance => j
  | surplus => p
  | truth => t

-- Finite universal quantifiers, including maps without a bijectivity assumption.
instance allPoles (p : Pole → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p semblant ∧ p jouissance ∧ p surplus ∧ p truth)
    ⟨fun h x => by cases x; exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2,
     fun h => ⟨h _,h _,h _,h _⟩⟩

instance allMaps (p : (Pole → Pole) → Prop) [DecidablePred p] : Decidable (∀ f, p f) :=
  decidable_of_iff (∀ s j p₁ t : Pole, p (tabulate s j p₁ t)) (by
    constructor
    · intro h f
      have e : tabulate (f semblant) (f jouissance) (f surplus) (f truth) = f :=
        funext fun x => by cases x <;> rfl
      exact e ▸ h (f semblant) (f jouissance) (f surplus) (f truth)
    · exact fun h _ _ _ _ => h _)

-- Every way of matching the unlabeled diagram to itself fixes all four nodes.
theorem rigid : ∀ f : Pole → Pole, Matches five five f → ∀ x, f x = x := by
  unfold Matches
  decide +kernel

-- Consequently any graph, on any set of names, has at most one such chart
-- if the first chart accounts for all nodes.
theorem unique {X : Type} {r : Graph X} {f g : Pole → X}
    (hf : Matches five r f) (onto : ∀ x, ∃ i, f i = x) (hg : Matches five r g) : g = f := by
  obtain ⟨s,hs⟩ := onto (g semblant)
  obtain ⟨j,hj⟩ := onto (g jouissance)
  obtain ⟨p,hp⟩ := onto (g surplus)
  obtain ⟨t,ht⟩ := onto (g truth)
  let k := tabulate s j p t
  have e (x) : f (k x) = g x := by cases x; exact hs; exact hj; exact hp; exact ht
  have h : Matches five five k := by
    intro x y
    rw [← hf, e, e, hg]
  exact funext fun x => (e x).symm.trans (congrArg f (rigid k h x))

-- Many tokens per place. Ask whether any assignment gives exactly the
-- observed arrows, with at least one representative for each pole.
section
variable {X : Type} {r : Graph X} {role : X → Pole}

def Realizes (g : Graph X) (π : X → Pole) :=
  (∀ i, ∃ x, π x = i) ∧ Matches g five π

theorem distinctRows : ∀ i j, (∀ k, five i k = five j k) → i = j := by decide

-- This test can be performed without knowing the names of the places.
theorem samePlace (h : Realizes r role) (x y : X) :
    role x = role y ↔ ∀ z, r x z = r y z := by
  constructor
  · intro e z
    rw [← h.2,← h.2 y,e]
  · intro rows
    apply distinctRows
    intro k
    obtain ⟨z,rfl⟩ := h.1 k
    rw [h.2,h.2,rows]

-- Even the naming of the classes is forced by the directed template.
-- The rival assignment need not be assumed onto.
theorem forced (h : Realizes r role) {other : X → Pole} (h' : Matches r five other) :
    other = role := by
  obtain ⟨s,hs⟩ := h.1 semblant
  obtain ⟨j,hj⟩ := h.1 jouissance
  obtain ⟨p,hp⟩ := h.1 surplus
  obtain ⟨t,ht⟩ := h.1 truth
  let rep := tabulate s j p t
  have sec (i) : role (rep i) = i := by cases i; exact hs; exact hj; exact hp; exact ht
  have m : Matches five five (other ∘ rep) := by
    intro x y
    rw [Function.comp_apply, Function.comp_apply, h', ← h.2, sec, sec]
  have e (i) : other (rep i) = i := rigid _ m i
  funext x
  apply distinctRows
  intro i
  calc
    five (other x) i = five (other x) (other (rep i)) := by rw [e]
    _ = r x (rep i) := h' _ _
    _ = five (role x) (role (rep i)) := (h.2 _ _).symm
    _ = five (role x) i := by rw [sec]

-- Every change within a place preserves the relation and conversely.
theorem substitutions (h : Realizes r role) (f : X → X) :
    Matches r r f ↔ ∀ x, role (f x) = role x := by
  constructor
  · intro hf
    have e : role ∘ f = role := forced h (fun x y => (h.2 _ _).trans (hf x y))
    exact congrFun e
  · intro e x y
    rw [← h.2, e, e, h.2]

-- Here no place has an indispensable occupant.
theorem doubled :
    let g : Graph (Pole × Bool) := fun x y => five x.1 y.1
    let swap : Pole × Bool → Pole × Bool := fun x => (x.1,!x.2)
    Realizes g Prod.fst ∧ Matches g g swap ∧ ∀ x, swap x ≠ x ∧ swap (swap x) = x := by
  refine ⟨⟨fun i => ⟨(i,true),rfl⟩,fun _ _ => rfl⟩,fun _ _ => rfl,?_⟩
  rintro ⟨i,b⟩
  cases b <;> simp

end

-- Observe changes of occupant, using the original A04 layouts.
def fill (d : Grid) := tabulate d.ul d.ur d.lr d.ll

def arrows (d : Grid) : Graph Letter := fun x y =>
  [(d.ll,d.ul), (d.ll,d.ur), (d.ul,d.ur), (d.ur,d.lr), (d.lr,d.ul)].contains (x,y)

theorem chart (d : Grid) (h : Ordered d) :
    Matches five (arrows d) (fill d) ∧ ∀ x, ∃ i, fill d i = x := by
  rcases (classify d).mp h with rfl | rfl | rfl | rfl <;> constructor
  all_goals first
    | unfold Matches; decide
    | intro x; cases x <;> first
       | exact ⟨semblant,rfl⟩
       | exact ⟨jouissance,rfl⟩
       | exact ⟨surplus,rfl⟩
       | exact ⟨truth,rfl⟩

-- The correspondence itself is inferred. It need not preserve a single letter.
theorem alignment {d e : Grid} (hd : Ordered d) (he : Ordered e) (f : Letter → Letter) :
    Matches (arrows d) (arrows e) f ↔ ∀ x, f (fill d x) = fill e x := by
  obtain ⟨rd,sd⟩ := chart d hd
  obtain ⟨re,se⟩ := chart e he
  constructor
  · intro h
    have eq : f ∘ fill d = fill e :=
      unique re se (fun x y => (h _ _).trans (rd x y))
    exact congrFun eq
  · intro eq x y
    obtain ⟨i,rfl⟩ := sd x
    obtain ⟨j,rfl⟩ := sd y
    rw [eq,eq,rd,re]

def university := back master

theorem masterUniversity :
    Discourse.card university = A05.university ∧
    ∀ f, Matches (arrows master) (arrows university) f ↔ f = after := by
  refine ⟨rfl, fun f => ?_⟩
  rw [alignment (classify master |>.mpr (.inl rfl))
    (classify university |>.mpr (.inr (.inr (.inr rfl))))]
  constructor
  · intro h
    exact funext fun x => by
      cases x; exact h semblant; exact h jouissance; exact h surplus; exact h truth
  · rintro rfl x
    cases x <;> rfl

-- Hold the triangle fixed. An outside node points to a subset of the three
-- vertices, with nothing pointing back. Which subsets distinguish all roles?
def attach (s j p : Bool) : Graph Pole
  | truth, x => tabulate s j p false x
  | x, y => five x y

def spin := tabulate jouissance surplus semblant truth

theorem uniform :
    ∀ b : Bool, Matches (attach b b b) (attach b b b) spin ∧
      (∀ x, spin (spin (spin x)) = x) ∧ (∀ x, spin x = x ↔ x = truth) := by
  unfold Matches
  decide

def Rigid (r : Graph Pole) :=
  ∀ f, (∀ x, ∀ y, f x = f y → x = y) → Matches r r f → ∀ x, f x = x

set_option maxHeartbeats 2000000 in
theorem attachment : ∀ s j p, Rigid (attach s j p) ↔ ¬ (s = j ∧ j = p) := by
  unfold Rigid Matches
  decide +kernel

-- A directionless reading and one that retains only reachability both
-- forget the distinction between semblant and jouissance.
def reverseTop := tabulate jouissance semblant surplus truth

def undirected (x y : Pole) := five x y || five y x
def twoSteps (x y : Pole) := x == y || five x y ||
  [semblant,jouissance,surplus,truth].any (fun z => five x z && five z y)

theorem erasures :
    Matches undirected undirected reverseTop ∧ ¬ Matches five five reverseTop ∧
    (∀ x y, twoSteps x y = decide (x = truth ∨ y ≠ truth)) ∧ Matches twoSteps twoSteps spin := by
  unfold Matches
  decide

-- The Milan capitalist route in the original study is a bare directed cycle.
def milan : Graph Letter := fun x y => y == after x

theorem milanRoute (x y : Letter) : milan x y = true ↔ Discourse.edge x y := by
  simp [milan, Discourse.edge, ← Discourse.successor, Discourse.faithful]

theorem milanSymmetry : Matches milan milan after ∧ ∀ x, after x ≠ x := by
  constructor
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x
    cases x <;> decide

-- Even a property invariant merely under the rotation cannot pick a single node.
theorem milanFlat (q : Letter → Prop) (h : ∀ x, q (after x) ↔ q x) (x y) : q x ↔ q y := by
  have all (z) : q z ↔ q .s1 := by
    cases z with
    | s1 => exact Iff.rfl
    | s2 => exact h .s1
    | a => exact (h .s2).trans (h .s1)
    | subject => exact (h .subject).symm
  exact (all x).trans (all y).symm

end Places

#print axioms Places.rigid
#print axioms Places.unique
#print axioms Places.distinctRows
#print axioms Places.samePlace
#print axioms Places.forced
#print axioms Places.substitutions
#print axioms Places.doubled
#print axioms Places.chart
#print axioms Places.alignment
#print axioms Places.masterUniversity
#print axioms Places.uniform
#print axioms Places.attachment
#print axioms Places.erasures
#print axioms Places.milanRoute
#print axioms Places.milanSymmetry
#print axioms Places.milanFlat
