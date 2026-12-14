namespace A01Tree

-- An exact classifier for proposed endpoints. It need not be computable.
def Decodes {W X Y : Type} (legal : W → Prop) (see : W → X) (target : W → Y) : Prop :=
  ∃ test : X → Y → Prop, ∀ w, legal w → ∀ y, test (see w) y ↔ target w = y

theorem classifierIff {W X Y : Type} (legal : W → Prop) (see : W → X) (target : W → Y) :
    Decodes legal see target ↔
    ∀ u v, legal u → legal v → see u = see v → target u = target v := by
  constructor
  · rintro ⟨test, correct⟩ u v hu hv same
    have hvv := (correct v hv (target v)).mpr rfl
    rw [← same] at hvv
    exact (correct u hu (target v)).mp hvv
  · intro agree
    refine ⟨fun x y => ∃ v, legal v ∧ see v = x ∧ target v = y, ?_⟩
    intro u hu y
    exact ⟨fun ⟨v, hv, same, right⟩ => (agree u v hu hv same.symm).trans right,
      fun h => ⟨u, hu, rfl, h⟩⟩

inductive Kind where
  | tip | fork

structure Card where
  kind : Kind
  stamped : Bool

def leaf : Card := ⟨.tip, true⟩
def branch : Card := ⟨.fork, true⟩

-- The grammar does not read stamps. Each item uses one pending place.
def remaining (k : Nat) : Kind → Nat
  | .tip => k
  | .fork => k + 2

def scan : Nat → List Card → Option Nat
  | n, [] => some n
  | 0, _ :: _ => none
  | n + 1, c :: cs => scan (remaining n c.kind) cs

def Marked (xs : List Card) : Prop := ∀ x ∈ xs, x.stamped = true
def Tips (xs : List Card) : Prop := ∀ x ∈ xs, x.kind = .tip

-- A completion is checked against the entire grammar, not by comparing lengths.
def Complete (roots : Nat) (p t : List Card) : Prop :=
  Marked (p ++ t) ∧ scan roots (p ++ t) = some 0

def endpoint (p t : List Card) := p.length + t.length

-- Require a completion (possibly the empty suffix), ruling out vacuous agreement.
def FixedEnd (p : List Card) (admissible : List Card → Prop) : Prop :=
  ∃ u, admissible u ∧ ∀ v, admissible v → endpoint p v = endpoint p u

theorem appendScan (n : Nat) (p t : List Card) :
    scan n (p ++ t) = (scan n p).bind (fun k => scan k t) := by
  induction p generalizing n with
  | nil => rfl
  | cons c ps ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (remaining n c.kind)

theorem afterScan {n k : Nat} {p : List Card} (hp : scan n p = some k) (t : List Card) :
    scan n (p ++ t) = scan k t := by
  rw [appendScan, hp]
  rfl

theorem appendMarked {p t : List Card} (left : Marked p) (right : Marked t) :
    Marked (p ++ t) := by
  induction p with
  | nil => exact right
  | cons x xs ih =>
    intro y hy
    cases hy with
    | head => exact left x (.head _)
    | tail _ rest => exact ih (fun z hz => left z (.tail _ hz)) y rest

def leaves : Nat → List Card
  | 0 => []
  | k + 1 => leaf :: leaves k

theorem fillPlaces (k : Nat) :
    Marked (leaves k) ∧ Tips (leaves k) ∧ scan k (leaves k) = some 0 ∧ (leaves k).length = k := by
  induction k with
  | zero => exact ⟨(by intro x h; cases h), (by intro x h; cases h), rfl, rfl⟩
  | succ k ih =>
    refine ⟨?_, ?_, ih.2.2.1, congrArg Nat.succ ih.2.2.2⟩
    · intro x h
      cases h with
      | head => rfl
      | tail _ h => exact ih.1 x h
    · intro x h
      cases h with
      | head => rfl
      | tail _ h => exact ih.2.1 x h

theorem finish {n k : Nat} {p t : List Card} (hp : scan n p = some k)
    (mp : Marked p) (mt : Marked t) (done : scan k t = some 0) : Complete n p t :=
  ⟨appendMarked mp mt, (afterScan hp t).trans done⟩

-- A legal open prefix can be completed at two different endpoints.
-- Both witnesses are wholly stamped; only the longer one introduces another fork.
theorem twoCompletions {n k : Nat} {p : List Card} (hp : scan n p = some (k + 1))
    (mp : Marked p) :
    ∃ u v, Complete n p u ∧ Complete n p v ∧ Tips u ∧ ¬ Tips v ∧
      endpoint p u ≠ endpoint p v := by
  have a := fillPlaces (k + 1)
  have b := fillPlaces (k + 2)
  refine ⟨leaves (k + 1), branch :: leaves (k + 2), finish hp mp a.1 a.2.2.1,
    finish hp mp ?_ b.2.2.1, a.2.1, ?_, ?_⟩
  · intro x h
    cases h with
    | head => rfl
    | tail _ h => exact b.1 x h
  · intro all
    have bad := all branch (.head _)
    cases bad
  · intro eq
    change p.length + (leaves (k + 1)).length = p.length + ((leaves (k + 2)).length + 1) at eq
    rw [a.2.2.2, b.2.2.2] at eq
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (p.length + (k + 1)))) eq

theorem disagreement {p u v : List Card} {ok : List Card → Prop}
    (hu : ok u) (hv : ok v) (ne : endpoint p u ≠ endpoint p v) : ¬ FixedEnd p ok := by
  rintro ⟨w, _, agree⟩
  exact ne ((agree u hu).trans (agree v hv).symm)

theorem nothingAfterZero {n : Nat} {p t : List Card}
    (hp : scan n p = some 0) (ok : Complete n p t) : t = [] := by
  have done : scan 0 t = some 0 := (afterScan hp t).symm.trans ok.2
  cases t with
  | nil => rfl
  | cons _ _ => cases done

theorem fixedIffNoPlace {n k : Nat} {p : List Card} (hp : scan n p = some k)
    (mp : Marked p) : FixedEnd p (Complete n p) ↔ k = 0 := by
  cases k with
  | zero =>
    refine ⟨fun _ => rfl, fun _ => ⟨[], finish hp mp (fillPlaces 0).1 rfl, ?_⟩⟩
    intro t ht
    exact congrArg (endpoint p) (nothingAfterZero hp ht)
  | succ k =>
    obtain ⟨u, v, hu, hv, _, _, diff⟩ := twoCompletions hp mp
    exact ⟨fun h => False.elim (disagreement hu hv diff h), fun h => by cases h⟩

-- A restrictive witness: only leaves will follow. It contains no numeral for the end.
theorem tipsLength {t : List Card} {k : Nat} (tips : Tips t) (done : scan k t = some 0) :
    t.length = k := by
  induction t generalizing k with
  | nil => exact (Option.some.inj done).symm
  | cons x xs ih =>
    cases k with
    | zero => cases done
    | succ k =>
      have hx := tips x (.head _)
      change scan (remaining k x.kind) xs = some 0 at done
      rw [hx] at done
      exact congrArg Nat.succ (ih (fun y hy => tips y (.tail _ hy)) done)

theorem tipsFixEnd {n k : Nat} {p : List Card} (hp : scan n p = some k) (mp : Marked p) :
    FixedEnd p (fun t => Complete n p t ∧ Tips t) := by
  have w := fillPlaces k
  refine ⟨leaves k, ⟨finish hp mp w.1 w.2.2.1, w.2.1⟩, ?_⟩
  rintro t ⟨ok, tips⟩
  have len := tipsLength tips ((afterScan hp t).symm.trans ok.2)
  exact congrArg (Nat.add p.length) (len.trans w.2.2.2.symm)

structure Record where
  seen : List Card
  rest : List Card

def Legal (r : Record) := Complete 1 r.seen r.rest
def stop (r : Record) := endpoint r.seen r.rest

theorem noPrefixClassifier : ¬ Decodes Legal Record.seen stop := by
  intro read
  have marked : Marked [branch] := by
    intro x hx
    cases hx with
    | head => rfl
    | tail _ h => cases h
  obtain ⟨u, v, hu, hv, _, _, ne⟩ :=
    twoCompletions (n := 1) (k := 1) (p := [branch]) rfl marked
  exact ne ((classifierIff Legal Record.seen stop).mp read
    ⟨[branch], u⟩ ⟨[branch], v⟩ hu hv rfl)

theorem classifierWithTips :
    Decodes (fun r => Legal r ∧ Tips r.rest) Record.seen stop := by
  apply (classifierIff _ _ _).mpr
  rintro ⟨p, u⟩ ⟨q, v⟩ ⟨hu, tu⟩ ⟨hv, tv⟩ eq
  change p = q at eq
  cases eq
  have endU : scan 1 (p ++ u) = some 0 := hu.2
  have endV : scan 1 (p ++ v) = some 0 := hv.2
  cases h : scan 1 p with
  | none =>
    rw [appendScan, h] at endU
    cases endU
  | some k =>
    have lu := tipsLength tu ((afterScan h u).symm.trans endU)
    have lv := tipsLength tv ((afterScan h v).symm.trans endV)
    exact congrArg (Nat.add p.length) (lu.trans lv.symm)

def Forest (p t : List Card) := ∃ m, Complete (m + 1) p t
def specimen := [branch, leaf, leaf]

-- Exactly this same prefix has a fixed endpoint for one tree, but not for a forest.
theorem oneTreeVsForest :
    FixedEnd specimen (Complete 1 specimen) ∧ ¬ FixedEnd specimen (Forest specimen) := by
  have mp : Marked specimen := by
    intro x hx
    cases hx with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ h =>
        cases h with
        | head => rfl
        | tail _ h => cases h
  have short : Forest specimen [] := ⟨0, mp, rfl⟩
  have long : Forest specimen [leaf] :=
    ⟨1, appendMarked mp (fillPlaces 1).1, rfl⟩
  exact ⟨(fixedIffNoPlace (n := 1) (k := 0) rfl mp).mpr rfl,
    disagreement short long (by decide : endpoint specimen [] ≠ endpoint specimen [leaf])⟩

end A01Tree
