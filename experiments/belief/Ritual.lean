import Warnings

/- A public ritual. With n participants the worlds are none (no direct
   believer) and some j (only j believes). Initially each has weight one.
   We follow the actual world none. A list of distinct names records
   surviving alternatives some j. Each person knows their own attitude.

   A believer participates. A skeptic weighs the cost c of participating
   against the loss d of disappointing a believer by staying out. Reuse
   the reviewer's decision with live = someone to disappoint, probe = none,
   and the potential harm active. Rounds are simultaneous. -/
namespace Ritual

variable {n : Nat}

def joins (c d others : Nat) := Silence.alert ⟨others, 1⟩ c d false

theorem threshold (c d m : Nat) :
    joins c d m = true ↔ (m + 1) * c < m * d := Silence.ifError _ _ _

def play (c d : Nat) (s : List (Fin n)) (w : Option (Fin n)) (i : Fin n) : Bool :=
  if w = some i then true else joins c d (s.erase i).length

-- Keep each world whose ENTIRE public roll call agrees with the actual one.
def update (c d : Nat) (s : List (Fin n)) :=
  s.filter fun j => decide (∀ i, play c d s (some j) i = play c d s none i)

-- Only j's own action can distinguish world j from none.
theorem sameRoll (c d : Nat) (s : List (Fin n)) (j : Fin n) :
    (∀ i, play c d s (some j) i = play c d s none i) ↔ play c d s none j = true := by
  constructor
  · intro h
    rw [← h j]
    simp [play]
  · intro h i
    by_cases e : j = i
    · subst i
      rw [h]
      simp [play]
    · simp [play, e]

-- Either all candidates survive the round, or all are eliminated at once.
theorem oneRound (c d : Nat) (s : List (Fin n)) :
    update c d s = if joins c d (s.length - 1) then s else [] := by
  unfold update
  split <;> rename_i h
  · apply List.filter_eq_self.mpr
    intro j hj
    rw [decide_eq_true_eq, sameRoll]
    simpa [play, List.length_erase_of_mem hj] using h
  · apply List.filter_eq_nil_iff.mpr
    intro j hj
    rw [decide_eq_true_eq, sameRoll]
    simpa [play, List.length_erase_of_mem hj] using h

def afterRounds (c d : Nat) (s : List (Fin n)) : Nat → List (Fin n)
  | 0 => s
  | r+1 => update c d (afterRounds c d s r)

theorem noLearning (c d : Nat) (s : List (Fin n))
    (h : joins c d (s.length - 1) = true) (r : Nat) :
    afterRounds c d s r = s := by
  induction r with
  | zero => rfl
  | succ _ ih => simp [afterRounds, ih, oneRound, h]

-- No tie is needed. With costs 3 and 5, one possible believer is too few.
theorem cutoff (m : Nat) : joins 3 5 m = true ↔ 2 ≤ m := by
  rw [threshold]
  omega

-- Each skeptic conditions the same public pool on "not me". The extra
-- unit in the denominator is the world none, which is never eliminated.
def privatePool (s : List (Fin n)) (i : Fin n) :=
  none :: (s.erase i).map some

def thinks (s : List (Fin n)) (i : Fin n) (event : Option (Fin n) → Bool) : Prop :=
  let pool := privatePool s i
  pool.length < 2 * (pool.filter event).length

-- Strictly below half excludes indifference as well.
def unlikely (s : List (Fin n)) (i : Fin n) (event : Option (Fin n) → Bool) : Prop :=
  let pool := privatePool s i
  2 * (pool.filter event).length < pool.length

theorem unnamed (s : List (Fin n)) (h : s.Nodup) (many : 3 ≤ s.length) (i : Fin n) :
    thinks s i Option.isSome ∧
    (∀ j, unlikely s i (fun w => w == some j)) ∧ play 3 5 s none i = true := by
  have size : 2 ≤ (s.erase i).length := by
    rw [List.length_erase]; split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · have all : (s.erase i).filter (Option.isSome ∘ some) = s.erase i :=
      List.filter_eq_self.mpr (by intros; rfl)
    simp [thinks, privatePool, List.filter_map, all]; omega
  · intro j
    have small : (s.erase i).count j ≤ 1 := by
      rw [(h.erase i).count]; split <;> decide
    rw [List.count_eq_length_filter] at small
    simp [unlikely, privatePool, List.filter_map, Function.comp_def]
    omega
  · simpa [play,cutoff] using size

-- Any number of repetitions from the uniform prior. The truth in the
-- actual world remains "none", while the public record never narrows.
theorem persistence (many : 3 ≤ n) (r : Nat) (i : Fin n) :
    let s := afterRounds 3 5 (List.finRange n) r
    thinks s i Option.isSome ∧
    (∀ j, unlikely s i (fun w => w == some j)) ∧ play 3 5 s none i = true := by
  have h : joins 3 5 ((List.finRange n).length - 1) = true := by
    rw [cutoff, List.length_finRange]; omega
  rw [noLearning _ _ _ h]
  exact unnamed _ (List.nodup_finRange n) (by simpa using many) i

theorem emptyPool (c d : Nat) (i : Fin n) : play c d [] none i = false := by
  simp [play, joins, Silence.alert, Silence.total, Silence.cost, Silence.printNow]

-- Suppose exactly two candidates remain. Their private polls exclude
-- themselves. Publicly cleared skeptics have no further name to remove.
theorem twoLeft (c d : Nat) (one : joins c d 1 = false) (two : joins c d 2 = true)
    (s : List (Fin n)) (len : s.length = 2) :
    (∀ i, play c d s none i = true ↔ i ∉ s) ∧
    update c d s = [] ∧ (∀ i, play c d (update c d s) none i = false) := by
  have gone : update c d s = [] := by simp [oneRound, len, one]
  refine ⟨?_, gone, fun i => gone ▸ emptyPool c d i⟩
  intro i
  by_cases h : i ∈ s <;> simp [play, List.length_erase, h, len, one, two]

-- A truthful public denial by one person rules out just that name.
-- Any strict cost ratio between 1/2 and 2/3 works (e.g. 3/5).
theorem lastToStop (c d : Nat) (lo : d < 2 * c) (hi : 3 * c < 2 * d) (a : Fin 3) :
    let initial := List.finRange 3
    let remaining := initial.erase a
    (∀ i, play c d initial none i = true) ∧
    (∀ i, play c d remaining none i = true ↔ i = a) ∧
    update c d remaining = [] ∧
    (∀ i, play c d (update c d remaining) none i = false) := by
  have one : joins c d 1 = false := by
    simp only [Bool.eq_false_iff, Ne, threshold]; omega
  have two : joins c d 2 = true := (threshold _ _ _).mpr hi
  have len : ((List.finRange 3).erase a).length = 2 := by
    simp [List.length_erase_of_mem (List.mem_finRange a)]
  obtain ⟨first, rest⟩ := twoLeft c d one two _ len
  refine ⟨fun i => ?_, fun i => ?_, rest⟩
  · simp [play, List.length_erase_of_mem (List.mem_finRange i), two]
  · rw [first]
    by_cases e : i = a
    · subst i
      exact iff_of_true (List.nodup_finRange 3 |>.not_mem_erase) rfl
    · simp [List.mem_erase_of_ne e, e]

end Ritual

#print axioms Ritual.threshold
#print axioms Ritual.sameRoll
#print axioms Ritual.oneRound
#print axioms Ritual.noLearning
#print axioms Ritual.cutoff
#print axioms Ritual.unnamed
#print axioms Ritual.persistence
#print axioms Ritual.emptyPool
#print axioms Ritual.twoLeft
#print axioms Ritual.lastToStop
