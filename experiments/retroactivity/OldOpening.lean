import Reentry
import Refrain

/- Realize both early options and the two later plans inside the previous
   non-merging frame. No changes to its material order or accessibility.
   The extra reading: mode is a motif. Each new version uses the original
   opening to compute its ending, retaining the prior version as input. -/
namespace OldOpening
open Saying Saying.Act ArchiveCuts Refrain
open Reentry (branch taken)

def play (w : Act) (i : Bool) := report i (fun _ => w)
def version (w : Act) (a : Bool) (p : Plan Bool) := play w (p a)

theorem precise (w : Act) (i : Bool) :
    exactAt (insert (past w) w) (play w i) := by
  have hw : exactAt (past w) w := fun _ => Iff.rfl
  cases i
  · exact Reference.twinExact (byReply hw)
  · exact byReply hw

theorem available (w : Act) (i : Bool) : branch.reaches w (play w i) :=
  Reentry.allResponses (D := past w) (fun _ => Iff.rfl) (precise w i)

-- Both opening events are accessible from the common past.
-- As soon as α is played, the *event* β at that fork is lost, even
-- if the same note β is played again at a different position.
theorem lost (w : Act) :
    branch.reaches w (play w false) ∧ branch.reaches w (play w true) ∧
    (Kripke.neg (taken (play w false))).holds (play w true) := by
  refine ⟨available w _,available w _,?_⟩
  intro v step used
  have ne : play w false ≠ play w true := fun eq => Bool.noConfusion (congrArg mode eq)
  rcases step.2 _ used with (eq | before) | after
  · exact ne eq
  · exact apart (precise w true) (precise w false) before
  · exact apart (precise w false) (precise w true) after

-- The actual held-fixed plan is not itself part of the Act recording.
-- Even access to this whole input tree cannot recover it.
theorem sameRecording (w : Act) :
    let a := play w true
    version a true theme = version a true contrast ∧
    ¬ ∃ read : Act → Prop, ∀ p, extended p →
      (read (version a true p) ↔ missed p true) := by
  refine ⟨rfl,?_⟩
  rintro ⟨read,h⟩
  exact indistinguishable.2.2.1 ((h contrast (.inr rfl)).mp
    ((h theme (.inl (.inr rfl))).mpr indistinguishable.2.1))

-- Same opening α in every revision. Only the target note is read
-- from the current version. β is an alternative route to that result
-- if *some* concert plan could produce it from β.
def otherRoute (v : Act) := reach concert false (mode v)

theorem target (v : Act) : otherRoute v ↔ mode v = false := by
  rw [otherRoute,concertIff]
  exact ⟨fun h => h.elim id id,Or.inl⟩

-- A change within a single growing history, not just two scenarios
-- sharing a prefix. Version one repeats α. Version two adopts β.
theorem reversal (w : Act) :
    let a := play w true
    let v := version a true id
    let z := version v true theme
    branch.reaches a v ∧ branch.reaches v z ∧
    (taken v).holds z ∧ ¬ otherRoute v ∧ otherRoute z ∧
    (Kripke.neg (taken (play w false))).holds z ∧
    ¬ sameEnd id true false ∧ sameEnd theme true false := by
  have h := branch.trans (available (play w true) true) (available (play (play w true) true) false)
  exact ⟨available _ _,available _ _,⟨0,.inl rfl⟩,
    fun old => switch.2.2.1 old,switch.2.2.2,
    (Kripke.neg (taken (play w false))).persist h (lost w).2.2,
    fun bad => Bool.noConfusion bad,rfl⟩

-- Any finite pattern of retrospective verdicts can be obtained by
-- continuing with the two original plans. The loss persists to the end.
inductive Revisions : Act → List Bool → Act → Prop where
  | stop (v) : Revisions v [] v
  | next {v z p verdict rest} :
      concert p →
      (otherRoute (version v true p) ↔ verdict = true) →
      Revisions (version v true p) rest z → Revisions v (verdict :: rest) z

theorem forward {v z : Act} {answers : List Bool} (h : Revisions v answers z) :
    branch.reaches v z := by
  induction h with
  | stop => exact branch.refl _
  | next _ _ _ ih => exact branch.trans (available _ _) ih

theorem anyList (v : Act) (answers : List Bool) : ∃ z, Revisions v answers z := by
  induction answers generalizing v with
  | nil => exact ⟨v,.stop v⟩
  | cons b bs ih =>
    let p : Plan Bool := if b then theme else id
    obtain ⟨z,hz⟩ := ih (version v true p)
    refine ⟨z,.next (p := p) ?_ ?_ hz⟩
    · cases b
      · exact .inl rfl
      · exact .inr rfl
    · rw [target]
      cases b <;> simp [p,version,play,mode,theme]

theorem arbitraryAfterLoss (w : Act) (answers : List Bool) :
    ∃ z, Revisions (play w true) answers z ∧
      (Kripke.neg (taken (play w false))).holds z := by
  obtain ⟨z,h⟩ := anyList (play w true) answers
  exact ⟨z,h,(Kripke.neg (taken (play w false))).persist (forward h) (lost w).2.2⟩

-- Unlike the record of a past performance, the current verdict cannot
-- be represented as a persistent fact, even just above this fork.
theorem notPersistent (w : Act) :
    ¬ ∃ fact : Kripke.Fact branch,
      ∀ v, branch.reaches (play w true) v → (fact.holds v ↔ otherRoute v) := by
  rintro ⟨fact,read⟩
  have h := available (play w true) false
  have k := available (play (play w true) false) true
  have yes := (read _ h).mpr switch.2.2.2
  exact switch.2.2.1 ((read _ (branch.trans h k)).mp (fact.persist k yes))

end OldOpening

#print axioms OldOpening.precise
#print axioms OldOpening.available
#print axioms OldOpening.lost
#print axioms OldOpening.sameRecording
#print axioms OldOpening.target
#print axioms OldOpening.reversal
#print axioms OldOpening.forward
#print axioms OldOpening.anyList
#print axioms OldOpening.arbitraryAfterLoss
#print axioms OldOpening.notPersistent
