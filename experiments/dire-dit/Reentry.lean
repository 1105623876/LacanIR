import Consequences

/- Keep all acts, all materials and every single reply. Vary only which
   later states can be reached from a given one. -/
namespace Reentry
open Saying Saying.Act Saying.Boundary ArchiveCuts Consequences
variable {D : Region} {a b : Act}

-- The sole extra restriction. Each item used at the new stage must
-- already have been present, or arise downstream of the current stage.
def branch : Kripke.Frame Act where
  reaches x y := order.frame.reaches x y ∧
    ∀ z, prior z y → order.frame.reaches z x ∨ prior x z
  refl x := ⟨order.frame.refl x,fun _ p => .inl (.inr p)⟩
  trans := by
    rintro x y w ⟨xy,h⟩ ⟨yw,k⟩
    refine ⟨order.frame.trans xy yw,?_⟩
    intro z p
    rcases k z p with (rfl | zy) | yz
    · exact xy.elim (fun eq => .inl (.inl eq.symm)) Or.inr
    · exact h z zy
    · exact .inr (xy.elim (fun eq => eq.symm ▸ yz) (fun lt => Act.trans lt yz))

def taken (x : Act) : Kripke.Fact branch where
  holds := (order.taken x).holds
  persist h := (order.taken x).persist h.1

theorem identical (w x : Act) :
    (taken x).holds w ↔ (order.taken x).holds w := Iff.rfl

-- Every newly enabled response in the previous test remains possible.
theorem allResponses (ha : exactAt D a) (hb : exactAt (insert D a) b) :
    branch.reaches a b := by
  refine ⟨.inr ((hb a).mp (.inl rfl)),?_⟩
  intro z p
  exact .inl (((hb z).mpr p).imp_right (ha z).mp)

theorem enabled (ha : exactAt D a) (h : Opens D a b) : branch.reaches a b :=
  allResponses ha ((opensIff ha _).mp h)

theorem alwaysReply (w : Act) : branch.reaches w (reply w) ∧ (taken w).holds (reply w) :=
  ⟨allResponses (D := past w) (fun _ => Iff.rfl) (byReply (fun _ => Iff.rfl)),more w⟩

-- Every item already here, including the current act, can be used.
theorem alreadyHere (w x : Act) (seen : order.frame.reaches x w) :
    ¬ (Kripke.neg (taken x)).holds w := by
  intro never
  apply never (reply w) (alwaysReply w).1
  rcases seen with rfl | p
  · exact more _
  · exact Act.trans p (more _)

-- Exact classification among rival presenters. No name or mode occurs
-- in the rule for branch. Selection occurs in the history itself.
theorem excludedIff (ha : exactAt D a) (hb : exactAt (insert D a) b)
    {u : Act} (hu : exactAt D u) :
    (Kripke.neg (taken u)).holds b ↔ u ≠ a := by
  constructor
  · rintro never rfl
    exact never b (branch.refl b) ((hb _).mp (.inl rfl))
  intro ne w step used
  rcases (branch.trans (allResponses ha hb) step).2 u used with (eq | ua) | au
  · exact ne eq
  · exact excludes hu ((ha u).mpr ua)
  · exact excludes ha ((hu a).mpr au)

-- In the old frame the very same alternative actually can be taken up.
theorem contrast (ha : exactAt D a) (hb : exactAt (insert D a) b) :
    (∃ w, order.frame.reaches b w ∧ (order.taken (twin a)).holds w) ∧
    (Kripke.neg (taken (twin a))).holds b := by
  obtain ⟨w,h,k⟩ := Act.join b (twin a)
  exact ⟨⟨w,.inr h,k⟩,(excludedIff ha hb (Reference.twinExact ha)).mpr (different a)⟩

-- No terminal stage anywhere. The strict not-all survives, the other
-- half of the pair fails even at the next reply to any act.
theorem split (ha : exactAt D a) (hb : exactAt (insert D a) b) :
    ((Kripke.noException order.taken).holds b ∧ (Kripke.notAll order.taken).holds b) ∧
    (¬ (Kripke.noException taken).holds b ∧ (Kripke.notAll taken).holds b) :=
  ⟨Act.pair b,fun no => no b (branch.refl b) ⟨_,(contrast ha hb).2⟩,
   fun v _ all => strict v (all v (branch.refl v) v)⟩

-- The whole previous omega example, including its finite stages.
theorem finiteToOmega (i : Nat) : branch.reaches (pageAct i) summit := by
  refine ⟨.inr ((summitPast _).mpr ⟨i,rfl⟩),?_⟩
  intro z hz
  obtain ⟨j,rfl⟩ := (summitPast _).mp hz
  rcases Nat.lt_trichotomy j i with lt | rfl | gt
  · exact .inl (.inr (ascending lt))
  · exact .inl (.inl rfl)
  · exact .inr (ascending gt)

theorem atOmega :
    exactAt pages summit ∧ nextAt pages (reply summit) ∧
    branch.reaches summit (reply summit) ∧
    (Kripke.neg (taken (twin summit))).holds (reply summit) :=
  ⟨archive,⟨summit,archive,byReply archive⟩,(alwaysReply _).1,(contrast archive (byReply archive)).2⟩

end Reentry

#print axioms Reentry.identical
#print axioms Reentry.allResponses
#print axioms Reentry.enabled
#print axioms Reentry.alwaysReply
#print axioms Reentry.alreadyHere
#print axioms Reentry.excludedIff
#print axioms Reentry.contrast
#print axioms Reentry.split
#print axioms Reentry.finiteToOmega
#print axioms Reentry.atOmega
