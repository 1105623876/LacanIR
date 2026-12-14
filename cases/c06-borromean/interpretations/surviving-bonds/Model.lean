/-
C06. A finite hypergraph of supports, NOT a knot or link invariant.
A pair is indexed by the one colour it omits. "Locked" means at least
one bond survives, not that all surviving parts form one component.
-/
import Init
set_option autoImplicit false

namespace C06

inductive Colour | red | yellow | blue
inductive Bond | pair (omits : Colour) | triple

abbrev Kit := List Bond

-- none: keep all three. some c: remove c.
def survives : Bond → Option Colour → Prop
  | _, none => True
  | .triple, some _ => False
  | .pair missing, some removed => missing = removed

def Locked (k : Kit) (cut : Option Colour) : Prop :=
  ∃ b ∈ k, survives b cut

def SamePairs (x y : Kit) : Prop :=
  ∀ c, Locked x (some c) ↔ Locked y (some c)

def BorromeanTable (k : Kit) : Prop :=
  Locked k none ∧ ∀ c, ¬ Locked k (some c)

theorem afterCut (k : Kit) (c : Colour) :
    Locked k (some c) ↔ Bond.pair c ∈ k := by
  constructor
  · rintro ⟨b, mem, remains⟩
    cases b with
    | triple => exact False.elim remains
    | pair j =>
      change j = c at remains
      exact remains ▸ mem
  · intro mem
    exact ⟨.pair c, mem, rfl⟩

theorem persists {k : Kit} {c : Colour} (h : Locked k (some c)) : Locked k none :=
  ⟨.pair c, (afterCut _ _).mp h, trivial⟩

theorem cannotSeeTriple (k : Kit) : SamePairs k (.triple :: k) := by
  intro c
  rw [afterCut, afterCut, List.mem_cons]
  exact ⟨Or.inr, fun h => h.elim (fun e => by cases e) id⟩

def isPair : Bond → Bool
  | .pair _ => true
  | .triple => false

theorem discardTriples (k : Kit) : SamePairs k (k.filter isPair) := by
  intro c
  rw [afterCut, afterCut, List.mem_filter]
  exact ⟨fun h => ⟨h, rfl⟩, And.left⟩

-- Are all completions of these three observations forced to agree?
def DeterminesWhole (k : Kit) : Prop :=
  ∀ other, SamePairs k other → (Locked k none ↔ Locked other none)

theorem exactCriterion (k : Kit) :
    DeterminesWhole k ↔ ∃ c, Locked k (some c) := by
  constructor
  · intro agreed
    have forced := (agreed _ (cannotSeeTriple k)).mpr ⟨.triple, .head _, trivial⟩
    obtain ⟨b, mem, _⟩ := (agreed _ (discardTriples k)).mp forced
    obtain ⟨original, keep⟩ := List.mem_filter.mp mem
    cases b with
    | triple => cases keep
    | pair c => exact ⟨c, (afterCut _ _).mpr original⟩
  · rintro ⟨c, h⟩ other same
    exact ⟨fun _ => persists ((same c).mp h), fun _ => persists h⟩

theorem allFreeCounterexample :
    SamePairs [] [.triple] ∧ ¬ Locked [] none ∧ BorromeanTable [.triple] := by
  refine ⟨cannotSeeTriple [], ?_, ⟨⟨.triple, .head _, trivial⟩, ?_⟩⟩
  · rintro ⟨_, mem, _⟩
    cases mem
  · intro c h
    have impossible := (afterCut [] c).mp ((cannotSeeTriple [] c).mpr h)
    cases impossible

-- Removing blue happens to free the pair. Removing red does not.
theorem oneCutInsufficient :
    let k := [Bond.pair .red]
    Locked k none ∧ ¬ Locked k (some .blue) ∧ Locked k (some .red) := by
  intro k
  refine ⟨⟨_, .head _, trivial⟩, ?_, (afterCut _ _).mpr (.head _)⟩
  intro h
  have mem := (afterCut _ _).mp h
  change Bond.pair .blue ∈ [Bond.pair .red] at mem
  cases mem with
  | tail _ t => cases t

end C06

#print axioms C06.afterCut
#print axioms C06.persists
#print axioms C06.cannotSeeTriple
#print axioms C06.discardTriples
#print axioms C06.exactCriterion
#print axioms C06.allFreeCounterexample
#print axioms C06.oneCutInsufficient
