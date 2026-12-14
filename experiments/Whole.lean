import Actual

/- Distinguish inclusive presence from being available as prior material.
   The interesting comparison is across these two predicates, not a pair
   of contradictory statements about the same total predicate. -/
namespace Saying
namespace Order
variable {E : Type} (P : Order E)

def here (x : E) : Kripke.Fact P.frame where
  holds w := P.frame.reaches x w
  persist step seen := P.frame.trans seen step

def top (t : E) := ∀ x, P.frame.reaches x t

theorem allHereIff (t : E) : (Kripke.forallF P.here).holds t ↔ P.top t :=
  ⟨fun h x => h t (P.frame.refl t) x,
   fun h _ step x => P.frame.trans (h x) step⟩

theorem finalOfTop {t : E} (all : P.top t) : ∀ z, ¬ P.prior t z := by
  intro z step
  rcases all z with eq | back
  · rw [eq] at step
    exact P.strict _ step
  · exact P.strict _ (P.trans step back)

-- Only t fails the STRICT predicate permanently here. All events,
-- including t, satisfy the inclusive one.
theorem uniqueException {t : E} (all : (Kripke.forallF P.here).holds t) (x : E) :
    (Kripke.neg (P.taken x)).holds t ↔ x = t := by
  have topAt := (P.allHereIff t).mp all
  constructor
  · intro never
    exact (topAt x).elim id (fun before => False.elim (never t (P.frame.refl t) before))
  · rintro rfl z _ hz
    exact P.finalOfTop topAt z hz

-- Non-vacuous implication. Inclusive universality is attainable (see
-- stoppedWhole), while strict universality was already impossible.
theorem noExceptionForbidsWhole (w : E) (h : (Kripke.noException P.taken).holds w) :
    (Kripke.notAll P.here).holds w :=
  fun v step all => h v step ⟨v,(P.uniqueException all v).mpr rfl⟩

-- Directedness rules out an exception caused merely by incompatible futures.
-- It turns a negative witness at any world into a greatest occurrence.
theorem exceptionIsTop (joint : P.directed) {w x : E}
    (never : (Kripke.neg (P.taken x)).holds w) : P.top x := by
  intro y
  obtain ⟨z,rwz,ryz⟩ := joint w y
  obtain ⟨t,rzt,rxt⟩ := joint z x
  have eq : x = t := rxt.elim id
    (fun h => False.elim (never t (P.frame.trans rwz rzt) h))
  rw [eq]
  exact P.frame.trans ryz rzt

theorem link (joint : P.directed) (w : E) :
    (Kripke.noException P.taken).holds w ↔ (Kripke.notAll P.here).holds w := by
  refine ⟨P.noExceptionForbidsWhole w,?_⟩
  rintro never v _ ⟨x,h⟩
  have greatest := P.exceptionIsTop joint h
  exact never x (greatest w) ((P.allHereIff x).mpr greatest)

-- Global rather than local. At all worlds, having no fixed-domain
-- exceptions requires BOTH no whole and directedness.
theorem globalLink :
    (∀ w, (Kripke.noException P.taken).holds w) ↔
      P.directed ∧ (∀ w, (Kripke.notAll P.here).holds w) :=
  ⟨fun h => ⟨(P.joinIff.mp (P.jointOfNoEx h)).2,
    fun w => P.noExceptionForbidsWhole w (h w)⟩,
   fun h w => (P.link h.1 w).mpr (h.2 w)⟩

-- Negative control. With a growing domain, inclusive presence of all
-- current members is automatic, even at stages which keep extending.
def localHereAll : Kripke.Fact P.frame where
  holds w := ∀ v, P.frame.reaches w v → ∀ x, P.frame.reaches x v → (P.here x).holds v
  persist step h := fun v r => h v (P.frame.trans step r)

theorem localTrivial (w : E) : P.localHereAll.holds w := fun _ _ _ seen => seen

end Order

open HalfSaying HalfSaying.Stage
theorem stoppedWhole :
    (Kripke.forallF stopped.here).holds limit ∧
    (∀ x, (Kripke.neg (stopped.taken x)).holds limit ↔ x = limit) := by
  have all := (stopped.allHereIff limit).mpr (fun x => (sameAccess x limit).mp (reachesLimit x))
  exact ⟨all,stopped.uniqueException all⟩

theorem forkRefutesConverse :
    (∀ w, (Kripke.notAll fork.here).holds w) ∧
    ¬ (Kripke.noException fork.taken).holds (true,0) := by
  refine ⟨?_,fun h => h _ (fork.frame.refl _) forkControl.2.2⟩
  intro _ v _ all
  obtain ⟨z,more⟩ := forkControl.1 v
  exact fork.finalOfTop ((fork.allHereIff v).mp all) z more

end Saying

#print axioms Saying.Order.allHereIff
#print axioms Saying.Order.finalOfTop
#print axioms Saying.Order.uniqueException
#print axioms Saying.Order.noExceptionForbidsWhole
#print axioms Saying.Order.exceptionIsTop
#print axioms Saying.Order.link
#print axioms Saying.Order.globalLink
#print axioms Saying.Order.localTrivial
#print axioms Saying.stoppedWhole
#print axioms Saying.forkRefutesConverse
