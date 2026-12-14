import TwoRoles

/- What is being held fixed by "this statement"? Keep the original
   archive and generation rules. Vary only the criterion for picking
   the first item referred to by a second report. -/
namespace Reference
open Saying Saying.Act Saying.Boundary ArchiveCuts Reciprocity
variable {K : Type} {D : Region} {a b : Act}

def about (D : Region) (key : Act → K) (a : Act) : Region :=
  fun y => ∃ u, exactAt D u ∧ key u = key a ∧ exactAt (insert D u) y

def identifies (D : Region) (key : Act → K) (a : Act) :=
  ∀ u, exactAt D u → key u = key a → u = a

-- An exact second-level report must cite its particular intermediate
-- directly. Merely appearing somewhere in the tree would be weaker.
theorem direct (ha : exactAt D a) (hb : exactAt (insert D a) b) : quotes a b := by
  have before : prior a b := (hb a).mp (.inl rfl)
  cases b with
  | first => exact False.elim before
  | report m xs =>
    obtain ⟨i,eq | lt⟩ := before
    · exact ⟨i,eq.symm⟩
    · have hx : prior (xs i) (report m xs) := ⟨i,.inl rfl⟩
      rcases (hb _).mpr hx with e | dx
      · rw [e] at lt
        exact (strict _ lt).elim
      · exact (strict _ (Act.trans lt ((ha _).mp dx))).elim

-- The common material ALWAYS includes D. There is exactly one possible
-- extra item, present iff the key identifies the first occurrence.
theorem shared (ha : exactAt D a) (key : Act → K) (x : Act) :
    common prior (about D key a) x ↔ D x ∨ (x = a ∧ identifies D key a) := by
  constructor
  · intro all
    have each (u) (hu : exactAt D u) (same : key u = key a) : x = u ∨ D x :=
      (byReply hu x).mpr (all _ ⟨u,hu,same,byReply hu⟩)
    rcases each a ha rfl with eq | dx
    · subst x
      refine .inr ⟨rfl,fun u hu same => ?_⟩
      exact (each u hu same).elim Eq.symm (fun da => False.elim (excludes ha da))
    · exact .inl dx
  · rintro h y ⟨u,hu,same,hy⟩
    apply (hy x).mp
    exact h.elim Or.inr (fun ⟨e,i⟩ => .inl (e.trans (i _ hu same).symm))

theorem originalIff (ha : exactAt D a) (key : Act → K) :
    (∀ x, D x ↔ common prior (about D key a) x) ↔ ¬ identifies D key a := by
  constructor
  · intro recovers unique
    exact excludes ha ((recovers a).mpr ((shared ha key a).mpr (.inr ⟨rfl,unique⟩)))
  · intro ambiguous x
    rw [shared ha key x]
    exact ⟨Or.inl,fun h => h.elim id fun extra => False.elim (ambiguous extra.2)⟩

-- With the referent fixed, the second role is an exact first role on
-- a changed archive, down to equality of the sets of candidates.
theorem rebase (ha : exactAt D a) {key : Act → K} (one : identifies D key a) (y : Act) :
    about D key a y ↔ exactAt (insert D a) y := by
  refine ⟨?_,fun h => ⟨a,ha,rfl,h⟩⟩
  rintro ⟨u,hu,same,h⟩
  rwa [one u hu same] at h

theorem twinExact (ha : exactAt D a) : exactAt D (twin a) :=
  fun x => (ha x).trans (samePast x a).symm

theorem sameRecord (a : Act) : said (twin a) = said a := by cases a <;> rfl

-- 'said' retains the entire ordered input sequence; 'signed' adds mode.
-- Neither is assumed to be a full semantics of the French term dit.
theorem twoReadings (ha : exactAt D a) :
    (∀ x, D x ↔ common prior (about D said a) x) ∧
    (∀ x, insert D a x ↔ common prior (about D signed a) x) ∧
    ¬ (∀ x, D x ↔ common prior (about D signed a) x) := by
  have one : identifies D signed a := fun _ _ e => Act.unique e
  refine ⟨(originalIff ha said).mpr (fun i => different a (i _ (twinExact ha) (sameRecord a))),
    ?_,fun h => (originalIff ha signed).mp h one⟩
  intro x
  rw [shared ha signed x]
  exact ⟨fun h => h.elim (fun e => .inr ⟨e,one⟩) Or.inl,
    fun h => h.elim Or.inr (fun u => .inl u.1)⟩

-- Every invariant under all relabellings fixing D is constant on the
-- first orbit. Such a key cannot implement a pointer to one occurrence.
theorem invariantKey (ha : exactAt D a) (key : Act → K)
    (stable : ∀ f, Symmetry D f → ∀ x, key (f x) = key x) (y : Act) :
    about D key a y ↔ nextAt D y := by
  refine ⟨fun ⟨u,hu,_,h⟩ => ⟨u,hu,h⟩,?_⟩
  rintro ⟨u,hu,h⟩
  obtain ⟨f,hf,rfl⟩ := (orbit ha u).mp hu
  exact ⟨_,hu,stable f hf a,h⟩

end Reference

#print axioms Reference.direct
#print axioms Reference.shared
#print axioms Reference.originalIff
#print axioms Reference.rebase
#print axioms Reference.twinExact
#print axioms Reference.sameRecord
#print axioms Reference.twoReadings
#print axioms Reference.invariantKey
