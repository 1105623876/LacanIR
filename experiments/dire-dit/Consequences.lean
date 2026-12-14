import Reference

/- A controlled change of interpretation. Observe which responses become
   possible, without promoting a semantic relation to an edge of the tree. -/
namespace Consequences
open Saying Saying.Act Saying.Boundary ArchiveCuts Reference
variable {D : Region} {a b : Act}

-- A record is closed under material already used. Ready permits inspection
-- of the same potential response before and after recording a.
def Closed (D : Region) := ∀ y, D y → ∀ x, prior x y → D x
def Ready (D : Region) (y : Act) := ∀ x, prior x y → D x
def Opens (D : Region) (x y : Act) := ¬ Ready D y ∧ Ready (insert D x) y

theorem archiveClosed (h : exactAt D a) : Closed D :=
  fun y dy x xy => (h x).mpr (Act.trans xy ((h y).mp dy))

theorem response (h : Closed D) (x : Act) : Ready D (reply x) ↔ D x := by
  refine ⟨fun ok => ok x (more x),?_⟩
  rintro dx y ⟨_,eq | earlier⟩
  · exact eq ▸ dx
  · exact h x dx y earlier

-- This is an indexed family of probes. A probe naming x presupposes
-- the ability to identify x. It is not an anonymous inference test.
theorem distinguish {E : Region} (d : Closed D) (e : Closed E)
    (agree : ∀ x, Ready D (reply x) ↔ Ready E (reply x)) (x : Act) : D x ↔ E x :=
  (response d x).symm.trans ((agree x).trans (response e x))

-- The observers' two time slices are the very same events. No premise
-- says that a newly enabled response has to be actually made.
theorem opensOfExact (ha : exactAt D a) (h : exactAt (insert D a) b) : Opens D a b :=
  ⟨fun ok => excludes ha (ok a ((h a).mp (.inl rfl))),fun z hz => (h z).mpr hz⟩

theorem opensIff (ha : exactAt D a) (y : Act) :
    Opens D a y ↔ exactAt (insert D a) y := by
  constructor
  · rintro ⟨old,new⟩
    have used : prior a y := by
      apply Classical.byContradiction
      intro missing
      exact old fun z h => (new z h).elim (fun eq => False.elim (missing (eq ▸ h))) id
    intro z
    refine ⟨?_,new z⟩
    rintro (eq|dz)
    · exact eq ▸ used
    · exact Act.trans ((ha z).mp dz) used
  · exact opensOfExact ha

theorem profiles (ha : exactAt D a) (y : Act) :
    Opens D a y ↔ about D id a y := by
  rw [opensIff ha, rebase ha (key := id) (fun _ _ eq => eq)]

theorem pool (D : Region) (y : Act) :
    nextAt D y ↔ ∃ x, exactAt D x ∧ Opens D x y := by
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hx,(opensIff hx _).mpr hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hx,(opensIff hx _).mp hy⟩

-- The rival first reports open disjoint nonempty families of responses.
theorem uniqueOrigin {y : Act} (pa : Opens D a y) (pb : Opens D b y) : a = b := by
  exact Classical.byContradiction fun ne => pa.1 fun z used =>
    (pa.2 z used).elim (fun za => (pb.2 z used).elim
      (fun zb => False.elim (ne (za.symm.trans zb))) id) id

theorem openReply (ha : exactAt D a) : Opens D a (reply a) :=
  opensOfExact ha (byReply ha)

theorem namedReply (ha : exactAt D a) (h : Opens D b (reply a)) : b = a :=
  (h.2 a (more a)).elim Eq.symm (fun da => False.elim (excludes ha da))

-- "Not a reduction to the content" has a precise cost: if the predicted
-- responses are logical consequences solely of a repeatable record,
-- equally recorded acts cannot have different consequences.
theorem predictIff (ha : exactAt D a) {K : Type} (key : Act → K) :
    (∃ prediction : Region, ∀ x, exactAt D x → key x = key a →
       ∀ y, prediction y ↔ Opens D x y) ↔ identifies D key a := by
  constructor
  · rintro ⟨rule,works⟩ x hx eq
    have p := (works a ha rfl _).mpr (openReply ha)
    exact namedReply ha ((works x hx eq _).mp p)
  · intro singles
    refine ⟨Opens D a,?_⟩
    intro x hx eq y
    rw [singles x hx eq]

theorem sameWords (ha : exactAt D a) :
    said a = said (twin a) ∧ Opens D a (reply a) ∧
    ¬ Opens D (twin a) (reply a) :=
  ⟨(sameRecord a).symm,openReply ha,
    fun h => different a (namedReply ha h)⟩

-- A complement to the preceding impossibility. The same criterion
-- decides prediction of the next moves and loss of the extra item.
theorem tradeoff (ha : exactAt D a) {K : Type} (key : Act → K) :
    (∀ x, D x ↔ Reciprocity.common prior (about D key a) x) ↔
    ¬ ∃ prediction : Region, ∀ u, exactAt D u → key u = key a →
       ∀ y, prediction y ↔ Opens D u y := by
  rw [originalIff ha, predictIff ha]

-- Compare only observations that survive a simultaneous relabelling
-- of the reports AND their replies. These cannot distinguish the rivals.
theorem anonymous (ha : exactAt D a) (hb : exactAt D b) (test : Region)
    (stable : ∀ f, Symmetry D f → ∀ y, test y → test (f y)) :
    (∃ y, Opens D a y ∧ test y) ↔ (∃ y, Opens D b y ∧ test y) := by
  have move {u v : Act} (hu : exactAt D u) (hv : exactAt D v)
      (found : ∃ y, Opens D u y ∧ test y) : ∃ y, Opens D v y ∧ test y := by
    obtain ⟨f,hf,rfl⟩ := (orbit hu v).mp hv
    obtain ⟨y,hy,ty⟩ := found
    exact ⟨f y,(opensIff hv _).mpr (transport hf ((opensIff hu y).mp hy)),stable f hf y ty⟩
  exact ⟨move ha hb,move hb ha⟩

-- No hierarchy of strict levels can also orient the opposite semantic
-- dependence in the direction of material use.
theorem crossing {X : Type} (P : Order X) (a b : X) (used : P.prior a b)
    (applies : X → X → Prop) (back : applies a b) :
    ¬ ∀ x y, applies x y → P.prior y x :=
  fun collapse => P.strict a (P.trans used (collapse a b back))

end Consequences

#print axioms Consequences.archiveClosed
#print axioms Consequences.response
#print axioms Consequences.distinguish
#print axioms Consequences.opensOfExact
#print axioms Consequences.opensIff
#print axioms Consequences.profiles
#print axioms Consequences.pool
#print axioms Consequences.uniqueOrigin
#print axioms Consequences.openReply
#print axioms Consequences.namedReply
#print axioms Consequences.predictIff
#print axioms Consequences.sameWords
#print axioms Consequences.tradeoff
#print axioms Consequences.anonymous
#print axioms Consequences.crossing
