import Uses
import NotAll

/- An infinite history chooses the use of each successive utterance.
   The only observations available at a finite stage are A06's actual surfaces. -/
namespace HalfSaying
open A06Supplement Kripke

abbrev History := (i : Nat) → UseAt i

def act (h : History) : (i : Nat) → Act i
  | 0 => .quote (h 0)
  | i+1 => .gloss (act h i) (h (i+1))

def page (h : History) (n : Nat) := printed (act h n)

theorem readUse (h : History) (n : Nat) : current (act h n) = h n := by
  cases n <;> rfl

theorem prior {h k : History} {n : Nat} (eq : page h (n+1) = page k (n+1)) :
    act h n = act k n :=
  (reportExact (act h n) (h (n+1))).symm.trans
    ((congrArg readPrevious eq).trans (reportExact (act k n) (k (n+1))))

theorem earlier {h k : History} {i j : Nat} (le : i ≤ j) (eq : page h j = page k j) :
    page h i = page k i := by
  induction le with
  | refl => exact eq
  | step _ ih => exact ih (congrArg printed (prior eq))

-- The target is a particular use, not an index test or a free hidden field.
def known (i : Nat) : Fact Chain.frame where
  holds n := ∀ h k : History, page h n = page k n → h i = k i
  persist le knows h k eq := knows h k (earlier le eq)

theorem nextPage (i : Nat) : (known i).holds (i+1) := by
  intro h k eq
  exact (readUse h i).symm.trans ((congrArg current (prior eq)).trans (readUse k i))

-- Every finite ambiguity is realized by two continuing histories.
def normal : History
  | 0 => .assent
  | _+1 => .earnest

def other : History
  | 0 => .irony
  | _+1 => .example

def alter (i : Nat) : History := fun j => if j = i then other j else normal j

theorem agreeBefore (i j : Nat) (lt : j < i) : act (alter i) j = act normal j := by
  induction j with
  | zero => simp [act, alter, Nat.ne_of_lt lt]
  | succ j ih =>
    rw [act, act, ih (Nat.lt_of_succ_lt lt)]
    simp [alter, Nat.ne_of_lt lt]

theorem openNow (i : Nat) : ¬ (known i).holds i := by
  intro knows
  have eq : page (alter i) i = page normal i := by
    cases i with
    | zero => rfl
    | succ j =>
      exact congrArg (fun a : Act j => Surface.report (printed a) (current a))
        (agreeBefore (j+1) j (Nat.lt_succ_self j))
  have conflict := knows (alter i) normal eq
  cases i <;> simp [alter, normal, other] at conflict

theorem exactlyWhen (i n : Nat) : (known i).holds n ↔ i < n := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun le => openNow i ((known i).persist le h)
  · intro lt
    exact (known i).persist lt (nextPage i)

theorem shift (i n : Nat) : (known i).holds n ↔ (Chain.atom (i+1)).holds n :=
  exactlyWhen i n

theorem pair (n : Nat) : (noException known).holds n ∧ (notAll known).holds n := by
  constructor
  · rintro m _ ⟨i, never⟩
    exact never (m+i+1) (by change m ≤ m+i+1; omega) ((exactlyWhen i _).mpr (by omega))
  · intro m _ all
    exact openNow m (all m (Nat.le_refl m) m)

theorem wholeTranscript {h k : History} (eq : ∀ n, page h n = page k n) : h = k :=
  funext fun i => nextPage i h k (eq (i+1))

-- A change in admissible stages only. No new reports or labels are supplied.
inductive Stage where
  | finite (n : Nat)
  | limit

open Stage

def same : Stage → History → History → Prop
  | finite n, h, k => page h n = page k n
  | limit, h, k => ∀ n, page h n = page k n

def extended : Frame Stage where
  reaches u v := ∀ h k, same v h k → same u h k
  refl _ _ _ s := s
  trans a b h k s := a h k (b h k s)

def observed (i : Nat) : Fact extended where
  holds t := ∀ h k, same t h k → h i = k i
  persist step knows h k s := knows h k (step h k s)

theorem unchanged (i n : Nat) : (observed i).holds (finite n) ↔ (known i).holds n :=
  Iff.rfl

theorem orderUnchanged (n m : Nat) :
    extended.reaches (finite n) (finite m) ↔ n ≤ m := by
  constructor
  · intro step
    exact Nat.le_of_not_gt fun lt => openNow m
      ((observed m).persist step ((exactlyWhen m n).mpr lt))
  · exact fun le _ _ eq => earlier le eq

theorem reachesLimit (t : Stage) : extended.reaches t limit := by
  cases t with
  | finite n => exact fun _ _ sameAll => sameAll n
  | limit => exact extended.refl _

theorem allAtLimit : (forallF observed).holds limit := by
  intro t later i h k eq
  exact congrFun (wholeTranscript (later h k eq)) i

-- At every finite stage of the enlarged frame, the universal itself is
-- still unassertible, even though its double negation is now forced.
theorem finiteAfterLimit (n : Nat) :
    (¬ (forallF observed).holds (finite n)) ∧
    (neg (neg (forallF observed))).holds (finite n) :=
  ⟨fun all => openNow n (all (finite n) (extended.refl _) n),
   fun t _ never => never limit (reachesLimit t) allAtLimit⟩

theorem limitChangesPair (t : Stage) :
    (noException observed).holds t ∧ ¬ (notAll observed).holds t := by
  refine ⟨?_, fun h => h limit (reachesLimit t) allAtLimit⟩
  rintro u _ ⟨i, never⟩
  exact never limit (reachesLimit u) (allAtLimit limit (extended.refl _) i)

end HalfSaying

#print axioms HalfSaying.readUse
#print axioms HalfSaying.prior
#print axioms HalfSaying.earlier
#print axioms HalfSaying.nextPage
#print axioms HalfSaying.agreeBefore
#print axioms HalfSaying.openNow
#print axioms HalfSaying.exactlyWhen
#print axioms HalfSaying.shift
#print axioms HalfSaying.pair
#print axioms HalfSaying.wholeTranscript
#print axioms HalfSaying.unchanged
#print axioms HalfSaying.orderUnchanged
#print axioms HalfSaying.reachesLimit
#print axioms HalfSaying.allAtLimit
#print axioms HalfSaying.finiteAfterLimit
#print axioms HalfSaying.limitChangesPair
