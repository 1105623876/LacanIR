import Reciprocity
import Replacement

/- Both arrows are tested on the same free model as the earlier archive.
   "Covers at least" and "presents exactly" keep different distinctions. -/
namespace ArchiveCuts
open Saying Saying.Act Saying.Boundary Reciprocity

abbrev Region := Act → Prop
def past (a : Act) : Region := fun x => prior x a
def exactAt (D : Region) : Region := presents order D
def allBounds (D : Region) : Region := bounds prior D

-- Candidates in a single orbit with D held pointwise fixed.
def OnePlace (D C : Region) :=
  ∀ a, C a → ∀ b, C b → ∃ f, Symmetry D f ∧ f a = b

variable {D C : Region} {a : Act}

-- Every exactly realizable nonempty archive solves both equations
-- with the inclusive candidate rule.
theorem fromExact (m : ∃ x, D x) (h : exactAt D a) :
    Pair prior D (allBounds D) :=
  ⟨m,⟨a,fun x dx => (h x).mp dx⟩,
   fun x => ⟨fun dx _ b => b x dx,fun seen => (h x).mpr (seen a (fun y dy => (h y).mp dy))⟩,
   fun _ => Iff.rfl⟩

theorem outside (h : Pair prior D C) (x : Act) (cx : C x) : ¬ D x :=
  fun dx => strict x (h.cross x dx x cx)

-- Every solution admits a strictly larger whole. Take a boundary candidate
-- and use a reply to it. The candidate moves from outside to inside.
theorem larger (h : Pair prior D C) :
    ∃ D' C', Pair prior D' C' ∧ Sub D D' ∧ ∃ x, C x ∧ ¬ D x ∧ D' x := by
  obtain ⟨x,cx⟩ := h.candidate
  refine ⟨past (reply x),_,byColumn (more x),?_,x,cx,outside h x cx,more x⟩
  exact fun z dz => Act.trans (h.cross z dz x cx) (more x)

-- Fix all finite pages as members, and one particular later response as
-- a candidate bound. The two solutions below satisfy BOTH observations.
def later : Region := fun x => x = reply summit
def HasLast (D : Region) := ∃ t, D t ∧ ∀ x, D x → x = t ∨ prior x t

theorem old : Extends prior pages later pages (allBounds pages) := by
  refine ⟨fromExact ⟨_,0,rfl⟩ archive,fun _ => id,?_⟩
  rintro _ rfl x dx
  exact Act.trans ((archive x).mp dx) (more summit)

theorem extended : Extends prior pages later (past (reply summit)) (allBounds (past (reply summit))) := by
  refine ⟨byColumn (more summit),fun x hx => old.keepB _ rfl x hx,?_⟩
  rintro _ rfl _ hx
  exact hx

theorem distinct :
    ¬ HasLast pages ∧ HasLast (past (reply summit)) ∧ ¬ Determined prior pages later := by
  constructor
  · rintro ⟨_,⟨n,rfl⟩,last⟩
    have next := ascending (Nat.lt_succ_self n)
    rcases last _ ⟨n+1,rfl⟩ with eq | lt
    · exact strict (pageAct n) (eq ▸ next)
    · exact strict _ (Act.trans next lt)
  · refine ⟨⟨summit,more _,?_⟩,?_⟩
    · rintro x ⟨_,hx⟩
      exact hx
    · intro u
      have h := (u _ _ _ _ old extended).1 summit
      exact strict summit ((archive _).mp (h.mpr (more summit)))

-- Any order isomorphism between the two wholes would preserve a last
-- member. Only the forward order implications and surjectivity are needed.
theorem notRenaming :
    ¬ ∃ f : Act → Act, (∀ x, past (reply summit) x → pages (f x)) ∧
      (∀ y, pages y → ∃ x, past (reply summit) x ∧ f x = y) ∧
      (∀ x y, past (reply summit) x → past (reply summit) y → prior x y → prior (f x) (f y)) := by
  rintro ⟨f,into,onto,keep⟩
  obtain ⟨t,ht,last⟩ := distinct.2.1
  apply distinct.1
  refine ⟨f t,into t ht,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := onto y hy
  exact (last x hx).imp (congrArg f) (keep x t hx ht)

-- A contrasting observation: commit to the eligibility of all exact
-- presenters of the pages without distinguishing a particular speaker.
theorem pinned : Determined prior pages (exactAt pages) := by
  apply (anchored ⟨_,0,rfl⟩ ⟨_,archive⟩ (fun x dx _ h => (h x).mp dx)).mpr
  exact fun x hx e he => he x ((archive x).mpr (hx summit archive))

-- Requiring ALL covers to be interchangeable is impossible in this model.
-- First prove well-foundedness in just the form needed for the argument.
theorem descent (step : ∀ x, C x → ∃ y, C y ∧ prior y x) (x : Act) :
    ¬ C x ∧ ∀ y, prior y x → ¬ C y := by
  induction x with
  | first m =>
    refine ⟨?_,fun _ h => False.elim h⟩
    intro hx
    obtain ⟨_,_,h⟩ := step _ hx
    exact h
  | report m xs ih =>
    have before : ∀ y, prior y (report m xs) → ¬ C y := by
      rintro y ⟨i,eq | h⟩
      · rw [eq]
        exact (ih i).1
      · exact (ih i).2 y h
    refine ⟨?_,before⟩
    intro hx
    obtain ⟨y,hy,lt⟩ := step _ hx
    exact before y lt hy

theorem notOnePlace (h : Pair prior D C) : ¬ OnePlace D C := by
  intro same
  obtain ⟨u,cu⟩ := h.candidate
  have next : C (reply u) :=
    (h.right _).mpr fun x dx => Act.trans (h.cross x dx u cu) (more u)
  have step (z) (cz : C z) : ∃ y, C y ∧ prior y z := by
    obtain ⟨f,hf,eq⟩ := same _ next z cz
    refine ⟨f u,(h.right _).mpr ?_,eq ▸ (hf.2.2 _ _).mpr (more u)⟩
    intro x dx
    have lt := (hf.2.2 x u).mpr (h.cross x dx u cu)
    rwa [hf.2.1 x dx] at lt
  exact (descent step u).1 cu

-- Keep the first equation. Tighten just the return arrow to "exactly".
structure Exact (D C : Region) : Prop where
  member : ∃ x, D x
  candidate : ∃ e, C e
  left : ∀ x, D x ↔ common prior C x
  right : ∀ e, C e ↔ exactAt D e

theorem exactIff :
    Exact D C ↔ (∃ x, D x) ∧ (∃ e, C e) ∧ (∀ e, C e ↔ exactAt D e) := by
  constructor
  · exact fun h => ⟨h.member,h.candidate,h.right⟩
  · rintro ⟨member,candidate,right⟩
    obtain ⟨a,ca⟩ := candidate
    refine ⟨member,⟨a,ca⟩,fun x => ⟨?_,?_⟩,right⟩
    · exact fun dx e ce => ((right e).mp ce x).mp dx
    · exact fun hx => ((right a).mp ca x).mpr (hx a ca)

theorem oneButNoBearer (h : Exact D C) :
    OnePlace D C ∧ ¬ ∃ a, C a ∧ ∀ f, Symmetry D f → f a = a := by
  refine ⟨fun x cx y cy => (orbit ((h.right x).mp cx) y).mp ((h.right y).mp cy),?_⟩
  rintro ⟨x,cx,fixed⟩
  exact noFixedPresenter D ⟨x,(h.right x).mp cx,fixed⟩

theorem stillTwo :
    Exact pages (exactAt pages) ∧
    Exact (past (reply summit)) (exactAt (past (reply summit))) := by
  exact ⟨exactIff.mpr ⟨⟨_,0,rfl⟩,⟨_,archive⟩,fun _ => Iff.rfl⟩,
    exactIff.mpr ⟨⟨summit,more _⟩,⟨reply summit,fun _ => Iff.rfl⟩,fun _ => Iff.rfl⟩⟩

end ArchiveCuts

#print axioms ArchiveCuts.fromExact
#print axioms ArchiveCuts.outside
#print axioms ArchiveCuts.larger
#print axioms ArchiveCuts.old
#print axioms ArchiveCuts.extended
#print axioms ArchiveCuts.distinct
#print axioms ArchiveCuts.notRenaming
#print axioms ArchiveCuts.pinned
#print axioms ArchiveCuts.descent
#print axioms ArchiveCuts.notOnePlace
#print axioms ArchiveCuts.exactIff
#print axioms ArchiveCuts.oneButNoBearer
#print axioms ArchiveCuts.stillTwo
