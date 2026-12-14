import Omega

/- Distinguish a pointwise universal, a record covering its domain, and
   a record presenting exactly that domain. Being outside is not falsity. -/
namespace Saying
namespace Boundary
variable {E : Type} (P : Order E)

def covers (D : E → Prop) (a : E) := ∀ x, D x → P.prior x a

def presents (D : E → Prop) (a : E) := ∀ x, D x ↔ P.prior x a

def available (D allowed : E → Prop) := ∃ a, allowed a ∧ presents P D a

theorem outside {D : E → Prop} {a : E} (h : covers P D a) : ¬ D a :=
  fun inside => P.strict a (h a inside)

theorem lostInside (D : E → Prop) : ¬ available P D D := by
  rintro ⟨a,ha,exactAt⟩
  exact P.strict a ((exactAt a).mp ha)

-- Removing all exterior speakers never changes a pointwise verdict on D.
theorem pointwise (D predicate : E → Prop) :
    (∀ x, D x → predicate x) ↔ (∀ x : {t // D t}, predicate x.val) :=
  ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x,hx⟩⟩

-- For a *particular* occurrence to be indispensable, there must be no
-- distinct presenter of the same domain. Necessity need not be unique.
theorem indispensable (D : E → Prop) (a : E) :
    (available P D (fun _ => True) ∧ ¬ available P D (fun b => b ≠ a)) ↔
    (presents P D a ∧ ∀ b, presents P D b → b = a) := by
  constructor
  · rintro ⟨⟨b,_,hb⟩,after⟩
    have only (c : E) (hc : presents P D c) : c = a :=
      Classical.byContradiction fun ne => after ⟨c,ne,hc⟩
    exact ⟨(only b hb) ▸ hb,only⟩
  · rintro ⟨ha,only⟩
    exact ⟨⟨a,True.intro,ha⟩,fun ⟨b,ne,hb⟩ => ne (only b hb)⟩

open Act

def pages (x : Act) := ∃ n, x = pageAct n

theorem archive : presents order pages summit := fun x => (summitPast x).symm

-- The same finite pages, the same order. Only the admissible speakers vary.
theorem deletionTest :
    available order pages (fun _ => True) ∧
    available order pages (fun x => x ≠ summit) ∧
    ¬ available order pages pages :=
  ⟨⟨summit,True.intro,archive⟩,
   ⟨twin summit,different _,fun x => (archive x).trans (samePast x summit).symm⟩,
   lostInside order pages⟩

-- Stronger control: no individual presenter is indispensable anywhere in
-- this free construction. An alternative reading of its inputs always exists.
theorem replaceable (D : Act → Prop) (a : Act) (h : presents order D a) :
    available order D (fun b => b ≠ a) :=
  ⟨twin a,different a,fun x => (h x).trans (samePast x a).symm⟩

-- In the restricted world ω + 1, the very same finite series instead
-- has a unique possible presenter. Remove it and the presentation vanishes.
open HalfSaying HalfSaying.Stage

def early : Stage → Prop
  | finite _ => True
  | limit => False

theorem uniqueInRestriction :
    available stopped early (fun _ => True) ∧ ¬ available stopped early (fun s => s ≠ limit) := by
  apply (indispensable stopped early limit).mpr
  constructor
  · intro s
    cases s with
    | finite n => exact ⟨fun _ => (summitPast _).mpr ⟨n,rfl⟩,fun _ => True.intro⟩
    | limit => exact ⟨False.elim, last limit⟩
  · intro b hb
    cases b with
    | finite n => exact False.elim (stopped.strict _ ((hb (finite n)).mp True.intro))
    | limit => rfl

-- Both speakers present the very same whole. The example predicate holds
-- everywhere inside and can be either true or false at the speaking site.
theorem exclusionIsNotNegation :
    (∀ x, pages x → mode x = true) ∧
    (∀ b : Bool, ∃ a, presents order pages a ∧ ¬ pages a ∧ mode a = b) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    cases n <;> rfl
  · intro b
    have exactAt : presents order pages (report b pageAct) :=
      fun x => (summitPast x).symm
    exact ⟨_,exactAt,outside order (fun x => (exactAt x).mp),rfl⟩

-- Reading the very same domain by a finite rule. A statement about
-- all stages can be proved without ingesting each stage as a prior input.
inductive Generated : Act → Prop where
  | beginSeries : Generated (first true)
  | next {x} : Generated x → Generated (reply x)

theorem byRule (x : Act) : Generated x ↔ pages x := by
  constructor
  · intro h
    induction h with
    | beginSeries => exact ⟨0,rfl⟩
    | next _ ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,rfl⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .beginSeries
    | succ _ ih => exact .next ih

theorem inductionTest (predicate : Act → Prop) :
    (∀ x, pages x → predicate x) ↔
      predicate (first true) ∧ (∀ x, Generated x → predicate x → predicate (reply x)) := by
  constructor
  · intro all
    exact ⟨all _ ⟨0,rfl⟩,fun _ h _ => all _ ((byRule _).mp (.next h))⟩
  · rintro ⟨start,step⟩ x hx
    have gen := (byRule x).mpr hx
    clear hx
    induction gen with
    | beginSeries => exact start
    | next h ih => exact step _ h ih

theorem truthWithoutPresentation :
    (∀ x, pages x → mode x = true) ∧ ¬ available order pages pages :=
  ⟨(inductionTest _).mpr ⟨rfl,fun _ _ _ => rfl⟩,lostInside _ _⟩

end Boundary
end Saying

#print axioms Saying.Boundary.outside
#print axioms Saying.Boundary.lostInside
#print axioms Saying.Boundary.pointwise
#print axioms Saying.Boundary.indispensable
#print axioms Saying.Boundary.archive
#print axioms Saying.Boundary.deletionTest
#print axioms Saying.Boundary.replaceable
#print axioms Saying.Boundary.uniqueInRestriction
#print axioms Saying.Boundary.exclusionIsNotNegation
#print axioms Saying.Boundary.byRule
#print axioms Saying.Boundary.inductionTest
#print axioms Saying.Boundary.truthWithoutPresentation
