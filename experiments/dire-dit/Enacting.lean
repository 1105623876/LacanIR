import Consequences

/- Distinguish selecting already possible inputs by a proposition from
   producing a new output. The comparison is relative to an observation. -/
namespace Enacting
open Saying Saying.Act ArchiveCuts Consequences
variable {S V : Type}

def observe (view : S → V) (K : S → Prop) (v : V) :=
  ∃ s, K s ∧ view s = v

def test (p K : S → Prop) (s : S) := K s ∧ p s
def post (ok : S → Prop) (run : S → S) (K : S → Prop) (t : S) :=
  ∃ s, K s ∧ ok s ∧ run s = t

-- One input proposition must work across all sets K of possibilities.
def Filterable (ok : S → Prop) (run : S → S) (view : S → V) :=
  ∃ p, ∀ K v, observe view (post ok run K) v ↔ observe view (test p K) v

theorem criterion (ok : S → Prop) (run : S → S) (view : S → V) :
    Filterable ok run view ↔ ∀ s, ok s → view (run s) = view s := by
  constructor
  · rintro ⟨p,h⟩ s hs
    obtain ⟨u,⟨rfl,_⟩,eq⟩ :=
      (h (fun t => t = s) (view (run s))).mp ⟨run s,⟨s,rfl,hs,rfl⟩,rfl⟩
    exact eq.symm
  · intro same
    refine ⟨ok,fun K v => ⟨?_,?_⟩⟩
    · rintro ⟨_,⟨s,k,h,rfl⟩,eq⟩
      exact ⟨s,⟨k,h⟩,(same s h).symm.trans eq⟩
    · rintro ⟨s,⟨k,h⟩,eq⟩
      exact ⟨run s,⟨s,k,h,rfl⟩,(same s h).trans eq⟩

-- Positive control. A truth condition on PAIRS of states can represent
-- the graph of every such operation, with no restriction on the view.
theorem onPairs (ok : S → Prop) (run : S → S) (view : S → V) (K : S → Prop) (v : V) :
    observe view (post ok run K) v ↔
    observe (fun st : S × S => view st.2)
      (test (fun st => ok st.1 ∧ run st.1 = st.2) (fun st => K st.1)) v := by
  constructor
  · rintro ⟨t,⟨s,k,h,eq⟩,e⟩
    exact ⟨(s,t),⟨k,h,eq⟩,e⟩
  · rintro ⟨⟨s,t⟩,⟨k,h,eq⟩,e⟩
    exact ⟨t,⟨s,k,h,eq⟩,e⟩

def record (a : Act) (D : Region) := insert D a
def permitted (a : Act) (D : Region) := Closed D ∧ Ready D a
def probe (y : Act) (D : Region) := Ready D y
def Immediate (a y : Act) := prior a y ∧ ¬ ∃ z, prior a z ∧ prior z y

-- A single recording can complete the prerequisites of y precisely for
-- a cover of the material order. Other independent prerequisites may exist.
theorem visible (a y : Act) :
    (∃ D, permitted a D ∧ Opens D a y) ↔ Immediate a y := by
  constructor
  · rintro ⟨D,⟨closed,_⟩,old,new⟩
    constructor
    · exact Classical.byContradiction fun missing => old fun z h =>
        (new z h).elim (fun eq => False.elim (missing (eq ▸ h))) id
    · rintro ⟨z,az,zy⟩
      have dz : D z := (new z zy).elim (fun e => False.elim (strict a (e ▸ az))) id
      exact old fun x xy => (new x xy).elim (fun e => e.symm ▸ closed z dz a az) id
  · rintro ⟨ay,gap⟩
    let E : Region := fun z => prior z y ∧ z ≠ a
    refine ⟨E,⟨?_,?_⟩,?_,?_⟩
    · exact fun z dz x xz => ⟨Act.trans xz dz.1,fun eq => gap ⟨z,eq ▸ xz,dz.1⟩⟩
    · exact fun z za => ⟨Act.trans za ay,fun eq => strict a (eq ▸ za)⟩
    · exact fun ready => (ready a ay).2 rfl
    · intro z zy
      by_cases eq : z = a
      · exact .inl eq
      · exact .inr ⟨zy,eq⟩

theorem boundary (a y : Act) :
    Filterable (permitted a) (record a) (probe y) ↔ ¬ Immediate a y := by
  rw [criterion,← visible]
  constructor
  · rintro same ⟨D,ok,old,new⟩
    exact old (Eq.mp (same D ok) new)
  · intro none D ok
    apply propext
    exact ⟨fun new => Classical.byContradiction fun old => none ⟨D,ok,old,new⟩,
      fun old z h => .inr (old z h)⟩

-- The reply detects the change. Neither a itself nor a reply one
-- step further on can detect it with this single readiness probe.
theorem threeViews (a : Act) :
    Filterable (permitted a) (record a) (probe a) ∧
    ¬ Filterable (permitted a) (record a) (probe (reply a)) ∧
    Filterable (permitted a) (record a) (probe (reply (reply a))) := by
  refine ⟨(boundary _ _).mpr (fun h => strict _ h.1),?_,
    (boundary _ _).mpr (fun h => h.2 ⟨reply a,more a,more _⟩)⟩
  intro h
  have ha : exactAt (past a) a := fun _ => Iff.rfl
  exact (boundary _ _).mp h ((visible _ _).mp
    ⟨past a,⟨archiveClosed ha,fun _ p => p⟩,openReply ha⟩)

end Enacting

#print axioms Enacting.criterion
#print axioms Enacting.onPairs
#print axioms Enacting.visible
#print axioms Enacting.boundary
#print axioms Enacting.threeViews
