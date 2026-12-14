namespace A01

inductive Name where
  | jia | yi

structure Card where
  name : Name
  stamped : Bool

structure Book where
  cards : List Card
  marker : Option Name

-- The enumerative reading quantifies only over the cards on the table.
def AllStamped (xs : List Card) : Prop := ∀ x ∈ xs, x.stamped = true

-- A second reading, given by two local operations. The seal is not a card.
inductive Assemble : List Card → Option Name → Prop where
  | finish (x : Card) (h : x.stamped = true) : Assemble [x] (some x.name)
  | prepend (x y : Card) {ys : List Card} {s : Option Name}
      (h : x.stamped = true) (tail : Assemble (y :: ys) s) : Assemble (x :: y :: ys) s

def lastName : List Card → Option Name
  | [] => none
  | [x] => some x.name
  | _ :: y :: ys => lastName (y :: ys)

theorem addCard {x : Card} {xs : List Card} (hx : x.stamped = true)
    (rest : AllStamped xs) : AllStamped (x :: xs) := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ h => exact rest y h

theorem readBack {xs : List Card} {s : Option Name} (a : Assemble xs s) :
    AllStamped xs ∧ ∃ n, lastName xs = some n ∧ s = some n := by
  induction a with
  | finish x h =>
    exact ⟨addCard h (by intro y hy; cases hy), x.name, rfl, rfl⟩
  | prepend x y h _ ih => exact ⟨addCard h ih.1, ih.2⟩

-- The reverse implication is a property of our particular operations, not a textual claim.
theorem reconstruct {xs : List Card} {s : Option Name} (stamps : AllStamped xs)
    (check : ∃ n, lastName xs = some n ∧ s = some n) : Assemble xs s := by
  induction xs with
  | nil =>
    obtain ⟨_, impossible, _⟩ := check
    cases impossible
  | cons x xs ih =>
    have hx := stamps x (.head xs)
    cases xs with
    | nil =>
      obtain ⟨n, named, sealed⟩ := check
      change some x.name = some n at named
      cases named
      cases sealed
      exact .finish x hx
    | cons y ys =>
      exact .prepend x y hx (ih (fun z hz => stamps z (.tail x hz)) check)

theorem noSeal {xs : List Card} : ¬ Assemble xs none := by
  intro a
  obtain ⟨_, _, h⟩ := (readBack a).2
  cases h

def j : Card := ⟨.jia, true⟩
def y : Card := ⟨.yi, true⟩
def closedBook : Book := ⟨[j, y], some .yi⟩
def openBook : Book := ⟨[j, y], none⟩
def earlySeal : Book := ⟨[j, y], some .jia⟩

theorem closedOK : Assemble closedBook.cards closedBook.marker :=
  .prepend j y rfl (.finish y rfl)

theorem twoBooks :
    closedBook.cards = openBook.cards ∧ AllStamped closedBook.cards ∧
    AllStamped openBook.cards ∧ Assemble closedBook.cards closedBook.marker ∧
    ¬ Assemble openBook.cards openBook.marker :=
  ⟨rfl, (readBack closedOK).1, (readBack closedOK).1, closedOK, noSeal⟩

theorem wrongEnd : ¬ Assemble earlySeal.cards earlySeal.marker := by
  intro a
  obtain ⟨n, named, sealed⟩ := (readBack a).2
  have bad : some Name.yi = some Name.jia := named.trans sealed.symm
  cases bad

-- Even the entire ordered list, not just the count of stamps, is insufficient.
theorem noCardOnlyCriterion :
    ¬ ∃ test : List Card → Prop, ∀ b : Book, test b.cards ↔ Assemble b.cards b.marker := by
  rintro ⟨test, exactOn⟩
  have accepted := (exactOn closedBook).mpr closedOK
  exact noSeal ((exactOn openBook).mp accepted)

end A01
