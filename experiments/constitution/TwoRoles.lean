import ArchiveCuts

/- Can a given whole and a demand for ONE interchangeable position
   determine the return arrow? Two invariant answers on the very same D. -/
namespace ArchiveCuts
open Saying Saying.Act Saying.Boundary Reciprocity

-- A second rule. The candidate has exactly one additional predecessor,
-- itself an exact presenter of D. No particular intermediate is named.
def insert (D : Region) (a : Act) : Region := fun x => x = a ∨ D x
def nextAt (D : Region) : Region :=
  fun e => ∃ a, exactAt D a ∧ exactAt (insert D a) e

variable {D : Region} {a e : Act}

theorem byReply (h : exactAt D a) : exactAt (insert D a) (reply a) := by
  intro x
  constructor
  · rintro (eq|dx)
    · exact ⟨0,.inl eq⟩
    · exact ⟨0,.inr ((h x).mp dx)⟩
  · rintro ⟨_,hx⟩
    exact hx.imp_right (h x).mpr

theorem excludes (h : exactAt D a) : ¬ D a :=
  fun da => strict _ ((h a).mp da)

theorem separated (h : nextAt D e) : ¬ exactAt D e := by
  obtain ⟨x,hx,above⟩ := h
  intro original
  exact excludes hx ((original x).mpr ((above x).mp (.inl rfl)))

-- Even preserving D merely as a set (allowing its members to move)
-- cannot carry an occupant of the first role into the second.
theorem noConjugacy (h : exactAt D a) (n : nextAt D e) :
    ¬ ∃ f : Act → Act, A03Pair.Bij f ∧ (∀ x, D (f x) ↔ D x) ∧
      (∀ x y, prior (f x) (f y) ↔ prior x y) ∧ f a = e := by
  rintro ⟨f,bij,keep,iso,rfl⟩
  apply separated n
  intro z
  obtain ⟨x,rfl⟩ := bij.2 z
  exact (keep x).trans ((h x).trans (iso x a).symm)

-- Intersecting the pasts of the candidates recovers D even though
-- no individual candidate on the second rule has D as its full past.
theorem recover (h : exactAt D a) (z : Act) :
    D z ↔ common prior (nextAt D) z := by
  constructor
  · rintro dz e ⟨x,_,above⟩
    exact (above z).mp (.inr dz)
  · intro all
    obtain ⟨b,ne,hb⟩ := replaceable D a h
    have atEach (x) (hx : exactAt D x) : z = x ∨ D z :=
      (byReply hx z).mpr (all _ ⟨x,hx,byReply hx⟩)
    rcases atEach a h with eq|dz
    · exact (atEach b hb).elim (fun eb => False.elim (ne (eb.symm.trans eq))) id
    · exact dz

-- Transport an intermediate and its successor together.
theorem transport {f : Act → Act} (hf : Symmetry D f)
    (h : exactAt (insert D a) e) : exactAt (insert D (f a)) (f e) := by
  intro x
  obtain ⟨y,rfl⟩ := hf.1.2 x
  have onD : D (f y) ↔ D y := by
    constructor
    · intro hy
      have eq := hf.1.1 _ _ (hf.2.1 _ hy)
      rwa [eq] at hy
    · intro hy
      rwa [hf.2.1 y hy]
  have eq : f y = f a ↔ y = a := ⟨hf.1.1 _ _,congrArg f⟩
  exact (or_congr eq onD).trans ((h y).trans (hf.2.2 y e).symm)

theorem respects {f : Act → Act} (hf : Symmetry D f) (x : Act) (hx : nextAt D x) :
    nextAt D (f x) := by
  obtain ⟨u,hu,above⟩ := hx
  exact ⟨f u,(invariant hf u).mpr hu,transport hf above⟩

theorem oneNext : OnePlace D (nextAt D) := by
  rintro x ⟨u,hu,up⟩ y ⟨v,hv,vp⟩
  obtain ⟨f,hf,eq⟩ := (orbit hu v).mp hv
  have moved := transport hf up
  rw [eq] at moved
  obtain ⟨g,hg,target⟩ := (orbit moved y).mp vp
  refine ⟨g ∘ f,⟨⟨?_,?_⟩,?_,?_⟩,target⟩
  · exact fun i j h => hf.1.1 i j (hg.1.1 _ _ h)
  · intro z
    obtain ⟨j,rfl⟩ := hg.1.2 z
    obtain ⟨i,rfl⟩ := hf.1.2 j
    exact ⟨i,rfl⟩
  · intro z dz
    exact (congrArg g (hf.2.1 z dz)).trans (hg.2.1 z (.inr dz))
  · exact fun i j => (hg.2.2 _ _).trans (hf.2.2 i j)

-- For the very same archive, two disjoint invariant classes, each a
-- single orbit, recover precisely the same whole. No empty candidates.
def Role (D C : Region) :=
  (∃ x, C x) ∧ (∀ z, D z ↔ common prior C z) ∧ OnePlace D C ∧
  ∀ f, Symmetry D f → ∀ x, C x → C (f x)

theorem twoRoles (h : exactAt D a) :
    Role D (exactAt D) ∧ Role D (nextAt D) ∧ ∀ x, nextAt D x → ¬ exactAt D x := by
  refine ⟨⟨⟨a,h⟩,?_,?_,fun _ hf x => (invariant hf x).mpr⟩,
    ⟨⟨_,a,h,byReply h⟩,recover h,oneNext,fun _ hf => respects hf⟩,fun _ => separated⟩
  · exact fun z => ⟨fun dz _ hx => (hx z).mp dz,fun all => (h z).mpr (all a h)⟩
  · exact fun x hx y hy => (orbit hx y).mp hy

-- An extra substantive choice: prefer the LEAST past by inclusion among
-- all covers. This works whenever there is an exact presenter.
def leastPast (D : Region) (x : Act) :=
  allBounds D x ∧ ∀ y, allBounds D y → Sub (past x) (past y)

theorem selection (h : exactAt D a) (x : Act) : leastPast D x ↔ exactAt D x := by
  constructor
  · rintro ⟨cover,least⟩ z
    exact ⟨cover z,fun hx => (h z).mpr (least a (fun w dw => (h w).mp dw) z hx)⟩
  · intro exactX
    exact ⟨fun z dz => (exactX z).mp dz,fun y bound z hx => bound z ((exactX z).mpr hx)⟩

theorem atOmega : Role pages (exactAt pages) ∧ Role pages (nextAt pages) ∧
    exactAt pages summit ∧ nextAt pages (reply summit) ∧
    ¬ leastPast pages (reply summit) := by
  obtain ⟨one,two,disjoint⟩ := twoRoles archive
  have next : nextAt pages (reply summit) := ⟨_,archive,byReply archive⟩
  exact ⟨one,two,archive,next,fun h => disjoint _ next ((selection archive _).mp h)⟩

end ArchiveCuts

#print axioms ArchiveCuts.byReply
#print axioms ArchiveCuts.excludes
#print axioms ArchiveCuts.separated
#print axioms ArchiveCuts.noConjugacy
#print axioms ArchiveCuts.recover
#print axioms ArchiveCuts.transport
#print axioms ArchiveCuts.respects
#print axioms ArchiveCuts.oneNext
#print axioms ArchiveCuts.twoRoles
#print axioms ArchiveCuts.selection
#print axioms ArchiveCuts.atOmega
