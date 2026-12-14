import Init

set_option autoImplicit false

namespace EditingB04

structure Page (W : Type) where
  subject : W
  predicate : W
  focus : W

variable {W : Type}

/-- Legality depends on the chain of contacts, not on whether a slot is edited. -/
def allowed (link : W → W → Prop) (fromWord : W) : List W → Prop
  | [] => True
  | w :: rest => link fromWord w ∧ allowed link w rest

/-- In either mode follow the same cursor. Only one mode writes into the draft. -/
def visit (write : Bool) (s : Page W) (w : W) : Page W :=
  { s with subject := if write then w else s.subject, focus := w }

def trace (write : Bool) (s : Page W) : List W → List (Page W)
  | [] => []
  | w :: rest =>
    let s' := visit write s w
    s' :: trace write s' rest

theorem sameFocus (write : Bool) (s : Page W) (path : List W) :
    (trace write s path).map Page.focus = path := by
  induction path generalizing s with
  | nil => rfl
  | cons w rest ih =>
    simp only [trace, List.map_cons, ih]
    rfl

theorem readingLeavesText (s : Page W) (path : List W) :
    ∀ p ∈ trace false s path, p.subject = s.subject ∧ p.predicate = s.predicate := by
  induction path generalizing s with
  | nil => exact fun _ h => nomatch h
  | cons w rest ih =>
    intro p h
    rw [trace, List.mem_cons] at h
    rcases h with rfl | hm
    · exact ⟨rfl, rfl⟩
    · exact ih (visit false s w) p hm

theorem writtenSubjects (s : Page W) (path : List W) :
    (trace true s path).map Page.subject = path := by
  induction path generalizing s with
  | nil => rfl
  | cons w rest ih =>
    simp only [trace, List.map_cons, ih]
    rfl

def changed (s : Page W) (history : List (Page W)) : Prop :=
  ∃ p ∈ history, p.subject ≠ s.subject

theorem exactChange (s : Page W) (path : List W) :
    changed s (trace true s path) ↔ ∃ w ∈ path, w ≠ s.subject := by
  constructor
  · rintro ⟨p, hm, hn⟩
    have hx : p.subject ∈ (trace true s path).map Page.subject := List.mem_map.mpr ⟨p, hm, rfl⟩
    rw [writtenSubjects] at hx
    exact ⟨_, hx, hn⟩
  · rintro ⟨w, hw, hn⟩
    rw [← writtenSubjects s path] at hw
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hw
    exact ⟨p, hm, hn⟩

inductive Word where
  | writer
  | pen
  | poet
  | critic
  | refuses
  deriving DecidableEq

def link : Word → Word → Prop
  | .writer, .pen | .pen, .writer | .writer, .refuses => True
  | .poet, .pen | .critic, .refuses => True
  | _, _ => False

def original : Page Word := ⟨.writer, .refuses, .writer⟩
def route : List Word := [.pen, .writer]

/-- Each contact alone admits a rival. One possible retrieval rule uses
    contacts to both the replacement and the predicate that remained. -/
theorem recoverInThisGraph :
    let edited := visit true original .pen
    link .poet edited.subject ∧ link .critic edited.predicate ∧
    ∀ w, (link w edited.subject ∧ link w edited.predicate) ↔ w = original.subject := by
  refine ⟨trivial, trivial, ?_⟩
  intro w
  cases w <;> simp [original, visit, link]

/-- A contact to the old subject survives. Even the final full page and the
    complete focus sequence together cannot recover the intervening edit. -/
theorem roundTrip :
    allowed link original.focus route ∧
    link original.subject (visit true original .pen).predicate ∧
    (trace true original route).map Page.focus =
      (trace false original route).map Page.focus ∧
    (trace true original route).getLast? = some original ∧
    (trace false original route).getLast? = some original ∧
    changed original (trace true original route) ∧
    ¬ changed original (trace false original route) := by
  refine ⟨⟨trivial, trivial, trivial⟩, trivial, rfl, rfl, rfl, ?_, ?_⟩
  · exact (exactChange original route).mpr ⟨.pen, .head _, by decide⟩
  · rintro ⟨p, hm, hn⟩
    exact hn (readingLeavesText original route p hm).1

end EditingB04

#print axioms EditingB04.sameFocus
#print axioms EditingB04.readingLeavesText
#print axioms EditingB04.writtenSubjects
#print axioms EditingB04.exactChange
#print axioms EditingB04.recoverInThisGraph
#print axioms EditingB04.roundTrip
