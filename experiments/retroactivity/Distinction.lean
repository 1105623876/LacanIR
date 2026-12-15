import Pairing
import Refrain

/- Old evidence: the realized opening a, otherwise anonymous motifs,
   and all possible later constant themes, none yet privileged.
   Renamings therefore fix a, and may permute unused motifs freely.
   The new evidence singles out an actual plan. -/
namespace Distinction
open Refrain A03Pair
variable {A : Type} {a u v : A} {p : Plan A}

-- A witness defeats every old test invariant under these renamings.
def Separates (p : Plan A) (a : A) :=
  ∃ (f : A → A) (u : A), Bij f ∧ f a = a ∧ candidate p a u ∧ ¬ candidate p a (f u)

theorem noOldTest (new : Separates p a)
    (test : A → Prop) (old : ∀ f, Bij f → f a = a → ∀ u, test u → test (f u)) :
    ¬ ∀ u, test u ↔ candidate p a u := by
  obtain ⟨f,u,bij,fix,h,no⟩ := new
  exact fun read => no ((read _).mp (old f bij fix u ((read u).mpr h)))

theorem onlyOne (h : candidate p a u) : p a = u :=
  h.2.1.symm.trans h.2.2

-- If the role changes under an old renaming, that renaming necessarily
-- fails to preserve the new plan, already at the actual opening.
theorem broken {f : A → A} (fix : f a = a) (h : candidate p a u)
    (changed : ¬ candidate p a (f u)) : f (p a) ≠ p (f a) := by
  rw [fix,onlyOne h]
  exact fun eq => changed (eq.symm ▸ h)

-- Sharp lower bound: the actual opening, the ending and a third
-- distinct motif. No finite-domain restriction.
theorem third [DecidableEq A] :
    Separates p a ↔ missed p a ∧ ∃ v, v ≠ a ∧ v ≠ p a := by
  constructor
  · rintro ⟨f,u,bij,fix,h,no⟩
    refine ⟨⟨u,h⟩,f u,fun eq => h.1 (bij.1 _ _ (eq.trans fix.symm)),?_⟩
    rw [onlyOne h]
    exact fun eq => no (eq.symm ▸ h)
  · rintro ⟨⟨u,h⟩,v,va,vu⟩
    rw [onlyOne h] at vu
    let f := fun x => if x = u then v else if x = v then u else x
    have flip : f u = v := by simp [f]
    have back : f v = u := by simp [f,vu]
    have twice : ∀ x, f (f x) = x := by
      intro x
      by_cases xu : x = u
      · rw [xu,flip,back]
      by_cases xv : x = v
      · rw [xv,back,flip]
      simp [f,xu,xv]
    refine ⟨f,u,inverseGivesBij f f twice twice,?_,h,?_⟩
    · simp [f,Ne.symm h.1,Ne.symm va]
    · rw [flip]
      exact fun hv => vu ((onlyOne hv).symm.trans (onlyOne h))

theorem twoInsufficient (p : Plan Bool) (a : Bool) : ¬ Separates p a := by
  intro new
  obtain ⟨yes,v,va,ve⟩ := third.mp new
  rw [(twoMotifs p a).mp yes a] at ve
  cases a <;> cases v <;> contradiction

-- All constant themes were available in advance. The old *conditional*
-- survives simultaneous renaming, even when its instantiated answer
-- cannot be read from any invariant unary property of the old options.
def choose (b : A) : Plan A := fun _ => b

theorem chosen (b : A) : candidate (choose b) a u ↔ u ≠ a ∧ b = u :=
  ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,rfl,h.2⟩⟩

theorem inAdvance (f : A → A) (hf : Bij f) (b : A) :
    candidate (choose (f b)) (f a) (f u) ↔ candidate (choose b) a u := by
  rw [chosen,chosen]
  exact ⟨fun h => ⟨fun eq => h.1 (congrArg f eq),hf.1 _ _ h.2⟩,
         fun h => ⟨fun eq => h.1 (hf.1 _ _ eq),congrArg f h.2⟩⟩

theorem potential : (∃ b, candidate (choose b) a u) ↔ u ≠ a :=
  ⟨fun ⟨_,h⟩ => h.1,fun ne => ⟨u,(chosen u).mpr ⟨ne,rfl⟩⟩⟩

theorem threeSuffice :
    Separates (choose (1 : Fin 3)) 0 ∧
    candidate (choose (1 : Fin 3)) 0 1 ∧ ¬ candidate (choose (1 : Fin 3)) 0 2 ∧
    candidate (choose (2 : Fin 3)) 0 2 ∧ ¬ candidate (choose (2 : Fin 3)) 0 1 := by
  refine ⟨third.mpr ⟨(fixedPoint _ _).mpr ⟨by decide,rfl⟩,2,by decide,by decide⟩,?_⟩
  simp only [chosen]
  decide

end Distinction

#print axioms Distinction.noOldTest
#print axioms Distinction.onlyOne
#print axioms Distinction.broken
#print axioms Distinction.third
#print axioms Distinction.twoInsufficient
#print axioms Distinction.chosen
#print axioms Distinction.inAdvance
#print axioms Distinction.potential
#print axioms Distinction.threeSuffice
