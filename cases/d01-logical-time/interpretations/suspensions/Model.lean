/- Two episodes of movement, suspension, and renewed movement.
   No public deadline. A start can be tentative. A hesitation requires
   live doubt. Failing to observe one supplies no negative evidence. -/
namespace Suspensions
abbrev Person := Fin 3
abbrev World := Person → Bool
abbrev Pool := World → Prop
abbrev Stops := Person → Bool
abbrev Network := Person → Person → Bool

def legal (w : World) := w 0 = true ∨ w 1 = true ∨ w 2 = true
def white : World := fun _ => true
def blackA : World := fun i => decide (i ≠ 0)
def all : Stops := fun _ => true
def none : Stops := fun _ => false
def publicView : Network := fun _ => all

-- The other possible assignment with the same two visible disks.
def flip (i : Person) (w : World) : World := fun j => if j = i then !(w j) else w j
def doubt (p : Pool) (i : Person) (w : World) := p (flip i w)

theorem each (p : Person → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
  rintro ⟨a,b,c⟩ i
  have three : ∀ j : Person, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases three i with rfl | rfl | rfl <;> assumption

theorem alternative (p : Pool) (i : Person) (w : World) :
    doubt p i w ↔ ∃ u, p u ∧ (∀ j, j ≠ i → w j = u j) ∧ w i ≠ u i := by
  constructor
  · intro h
    refine ⟨_,h,fun j ne => by simp [flip,ne],?_⟩
    cases e : w i <;> simp [flip,e]
  · rintro ⟨u,hu,view,ne⟩
    have eq : flip i w = u := by
      funext j
      by_cases h : j = i
      · subst j
        have t : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
        simpa [flip] using t _ _ ne
      · simpa [flip,h] using view j h
    exact show p (flip i w) from eq.symm ▸ hu

-- A tentative move does not disclose the colour one intends to name.
-- Any colour still compatible with the mover's view can be proposed.
def canSay (p : Pool) (i : Person) (w : World) (guess : Bool) :=
  ∃ u, p u ∧ (∀ j, j ≠ i → w j = u j) ∧ u i = guess

def start (p : Pool) : Pool := fun w => p w ∧ ∀ i, ∃ c, canSay p i w c

theorem movement (p : Pool) : start p = p := by
  funext w
  exact propext ⟨fun h => h.1,fun h => ⟨h,fun i => ⟨w i,w,h,fun _ _ => rfl,rfl⟩⟩⟩

-- The observer knows both lists of actual stops and who witnessed
-- which first stops. Participants reason only from what they witnessed.
def first (p visible : Stops) : Pool := fun w =>
  legal w ∧ ∀ i, p i = true → visible i = true → doubt legal i w

def record (net : Network) (p q : Stops) : Pool := fun w =>
  first p all w ∧ ∀ i, q i = true → doubt (first p (net i)) i w

-- The observer occupies A's position, seeing two white disks.
def certain (p : Pool) := ∀ w, p w → w 1 = true → w 2 = true → w 0 = true

theorem test (p : Pool) : certain p ↔ ¬ p blackA := by
  constructor
  · exact fun yes h => Bool.false_ne_true (yes blackA h rfl rfl)
  · intro no w hw b c
    cases h : w 0
    · have eq : w = blackA := by
        funext i
        exact (each (fun j => w j = blackA j)).mpr ⟨h,b,c⟩ i
      exact (no (eq ▸ hw)).elim
    · rfl

theorem firstOpen (p visible : Stops) : first p visible blackA := by
  simp [first,each,doubt,legal,flip,blackA]

-- No criterion of knowledge below is obtained by an impossible record.
theorem possible (net : Network) (p q : Stops) : record net p q white := by
  simp [record,first,each,doubt,legal,flip,white]

-- The first suspension has to reach a different person before the
-- second one. Neither synchrony nor a count of gestures occurs here.
def cross (net : Network) (p q : Stops) :=
  (p 1 = true ∧ net 2 1 = true ∧ q 2 = true) ∨
  (p 2 = true ∧ net 1 2 = true ∧ q 1 = true)

theorem criterion (net : Network) (p q : Stops) :
    certain (record net p q) ↔ cross net p q := by
  rw [test]
  simp only [record,firstOpen,true_and,each]
  simp [first,each,doubt,legal,flip,blackA,cross] <;> grind

-- Public special case. The physical order is a start, a suspension,
-- a restart, another suspension. Merely restarting adds no evidence.
def pause (p : Pool) (stops : Stops) : Pool := fun w =>
  p w ∧ ∀ i, stops i = true → doubt p i w

def episode (p : Pool) (stops : Stops) := pause (start p) stops

theorem publicRecord (p q : Stops) :
    episode (episode legal p) q = record publicView p q := by
  have eq : episode legal p = first p all := by
    funext w
    simp [episode,movement,pause,first,all]
  rw [eq,episode,movement]
  rfl

theorem oneLeft (w : World) : record publicView all all w ↔ w = white := by
  constructor
  · intro h
    have facts : w 0 = true ∧ w 1 = true ∧ w 2 = true := by
      simp [record,first,each,doubt,legal,flip,all,publicView] at h
      grind
    funext i
    exact (each (fun j => w j = true)).mpr facts i
  · rintro rfl
    exact possible _ _ _

theorem finished (i : Person) :
    canSay (episode legal all) i white false ∧
    canSay (episode legal all) i white true ∧
    ∀ guess, canSay (episode (episode legal all) all) i white guess ↔ guess = true := by
  have before : episode legal all white ∧ ∀ j, doubt (episode legal all) j white := by
    have h := (publicRecord all all).symm ▸ possible publicView all all
    rw [episode,movement] at h
    exact ⟨h.1,fun j => h.2 j rfl⟩
  refine ⟨⟨flip i white,before.2 i,fun j ne => by simp [flip,ne],by simp [flip,white]⟩,
    ⟨white,before.1,fun _ _ => rfl,rfl⟩,?_⟩
  rw [publicRecord]
  intro guess
  constructor
  · rintro ⟨u,hu,_,e⟩
    rw [(oneLeft u).mp hu] at e
    exact e.symm
  · rintro rfl
    exact ⟨white,possible _ _ _,fun _ _ => rfl,rfl⟩

def certainStart (p : Pool) (w : World) := p w ∧ ∀ i, ¬ doubt p i w

theorem anticipation :
    ¬ certainStart legal white ∧
    ¬ certainStart (episode legal all) white ∧
    certainStart (episode (episode legal all) all) white ∧
    ¬ episode (episode (episode legal all) all) all white := by
  have h : episode (episode legal all) all white := by
    rw [publicRecord]
    exact possible _ _ _
  have stopped : pause (episode legal all) all white := by
    rw [episode,movement] at h
    exact h
  have endDoubt (i : Person) : ¬ doubt (episode (episode legal all) all) i white := by
    rw [publicRecord,doubt,oneLeft]
    intro e
    have bad := congrFun e i
    simp [flip,white] at bad
  refine ⟨fun ready => ready.2 0 (.inr (.inl rfl)),fun ready => ready.2 0 (stopped.2 0 rfl),
    ⟨h,endDoubt⟩,?_⟩
  rw [episode,movement]
  exact fun more => endDoubt 0 (more.2 0 rfl)

-- A sees exactly the same two waves. Only B and C lose mutual
-- access to each other's pauses. Disk visibility never changes.
def isolated : Network := fun i j => decide (i = 0 ∨ j = 0 ∨ i = j)

theorem sameDisplay :
    (∀ j, isolated 0 j = publicView 0 j) ∧
    certain (record publicView all all) ∧
    record isolated all all white ∧ record isolated all all blackA := by
  refine ⟨by decide,(criterion _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩),possible _ _ _,?_⟩
  simp [record,first,each,doubt,legal,flip,blackA,isolated,all]

def only (i : Person) : Stops := fun j => decide (j = i)

theorem sparse :
    certain (record publicView (only 1) (only 2)) ∧
    ¬ certain (record publicView (only 1) (only 1)) ∧
    ¬ certain (record publicView all none) := by
  rw [criterion,criterion,criterion]
  unfold cross
  decide

-- Repeating just one person's hesitation is idempotent, even when
-- observed publicly. This holds for an arbitrary initial pool.
theorem repeatOne (p : Pool) (i : Person) :
    episode (episode p (only i)) (only i) = episode p (only i) := by
  simp only [episode,movement]
  funext w
  apply propext
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro j hj
  have eq : j = i := of_decide_eq_true hj
  subst j
  refine ⟨h.2 i (by simp [only]),?_⟩
  intro k hk
  have eq : k = i := of_decide_eq_true hk
  subst k
  have inv : flip i (flip i w) = w := by
    funext a
    by_cases e : a = i <;> simp [flip,e]
  rw [doubt,inv]
  exact h.1

-- In the public, unanimous special case the colour filter coincides
-- with the deadline protocol. This limits the interpretation of the result.
theorem publicCollapse (p : Pool) :
    episode p all = fun w => p w ∧ ∀ i,
      ¬ (∀ u, p u → (∀ j, j ≠ i → w j = u j) → w i = u i) := by
  rw [episode,movement]
  funext w
  apply propext
  constructor
  · rintro ⟨hw,stops⟩
    refine ⟨hw,?_⟩
    intro i knows
    obtain ⟨u,hu,view,diff⟩ := (alternative p i w).mp (stops i rfl)
    exact diff (knows u hu view)
  · rintro ⟨hw,unknown⟩
    refine ⟨hw,?_⟩
    intro i _
    apply Classical.byContradiction
    intro sure
    apply unknown i
    intro u hu view
    exact Decidable.byContradiction fun ne => sure ((alternative p i w).mpr ⟨u,hu,view,ne⟩)

-- Positive reports may omit observed movements. Strengthening a record
-- can remove possible worlds, never bring one back.
theorem stronger (net : Network) {p q p' q' : Stops}
    (moreP : ∀ i, p i = true → p' i = true) (moreQ : ∀ i, q i = true → q' i = true)
    (w : World) (h : record net p' q' w) : record net p q w := by
  have forget (v : Stops) (u : World) (old : first p' v u) : first p v u :=
    ⟨old.1,fun i hi => old.2 i (moreP i hi)⟩
  exact ⟨forget all w h.1,fun i hi => forget _ _ (h.2 i (moreQ i hi))⟩

end Suspensions

#print axioms Suspensions.each
#print axioms Suspensions.alternative
#print axioms Suspensions.movement
#print axioms Suspensions.test
#print axioms Suspensions.firstOpen
#print axioms Suspensions.possible
#print axioms Suspensions.criterion
#print axioms Suspensions.publicRecord
#print axioms Suspensions.oneLeft
#print axioms Suspensions.finished
#print axioms Suspensions.anticipation
#print axioms Suspensions.sameDisplay
#print axioms Suspensions.sparse
#print axioms Suspensions.repeatOne
#print axioms Suspensions.publicCollapse
#print axioms Suspensions.stronger
