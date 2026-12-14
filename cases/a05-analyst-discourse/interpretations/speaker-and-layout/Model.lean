namespace A05

inductive Term where
  | s1 | s2 | a | subject

-- Row order on the card: top left, top right; bottom left, bottom right.
structure Layout where
  lead : Term
  addressed : Term
  lowerLeft : Term
  lowerRight : Term

def analyst : Layout := ⟨.a, .subject, .s2, .s1⟩
def university : Layout := ⟨.s2, .a, .s1, .subject⟩

def nextTerm : Term → Term
  | .s1 => .s2
  | .s2 => .a
  | .a => .subject
  | .subject => .s1

-- Read around the perimeter, not across the lower row from left to right.
def Standard (d : Layout) : Prop :=
  d.addressed = nextTerm d.lead ∧ d.lowerRight = nextTerm d.addressed ∧
  d.lowerLeft = nextTerm d.lowerRight ∧ d.lead = nextTerm d.lowerLeft

def completeFrom (x : Term) : Layout :=
  ⟨x, nextTerm x, nextTerm (nextTerm (nextTerm x)), nextTerm (nextTerm x)⟩

theorem reconstruction (d : Layout) (h : Standard d) : d = completeFrom d.lead := by
  cases d with
  | mk u b c e =>
    change b = nextTerm u ∧ e = nextTerm b ∧ c = nextTerm e ∧ u = nextTerm c at h
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl

theorem everyLead (x : Term) : Standard (completeFrom x) := by
  cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem cornerSuffices (d : Layout) (h : Standard d) : d.lead = .a ↔ d = analyst := by
  constructor
  · intro ha
    exact (reconstruction d h).trans (congrArg completeFrom ha)
  · intro ha
    cases ha
    rfl

structure Profile where
  name : Nat
  practitioner : Bool
  style : Nat

structure Card where
  speaker : Profile
  layout : Layout

def Analytic (c : Card) : Prop := c.layout = analyst

theorem sameSpeaker (p : Profile) :
    (Card.mk p analyst).speaker = (Card.mk p university).speaker ∧
    Standard analyst ∧ Standard university ∧
    Analytic ⟨p, analyst⟩ ∧ ¬ Analytic ⟨p, university⟩ := by
  exact ⟨rfl, everyLead .a, everyLead .s2, rfl, fun h => by cases h⟩

theorem changeProfile (p q : Profile) (d : Layout) :
    Analytic ⟨p, d⟩ ↔ Analytic ⟨q, d⟩ := Iff.rfl

theorem noProfileRule :
    ¬ ∃ test : Profile → Prop, ∀ c : Card, Standard c.layout →
      (test c.speaker ↔ Analytic c) := by
  rintro ⟨test, works⟩
  let p : Profile := ⟨7, true, 1⟩
  obtain ⟨_, ha, hu, yes, no⟩ := sameSpeaker p
  have accepted := (works ⟨p, analyst⟩ ha).mpr yes
  exact no ((works ⟨p, university⟩ hu).mp accepted)

-- Swap the lower entries. The whole upper row and the four materials are unchanged.
def swapped : Layout := ⟨.a, .subject, .s1, .s2⟩

def materials (d : Layout) := [d.lead, d.addressed, d.lowerLeft, d.lowerRight]

theorem topRowInsufficient :
    swapped.lead = analyst.lead ∧ swapped.addressed = analyst.addressed ∧
    (materials analyst).Perm (materials swapped) ∧ swapped ≠ analyst ∧ ¬ Standard swapped := by
  refine ⟨rfl, rfl, .cons Term.a (.cons Term.subject (.swap Term.s1 Term.s2 [])), ?_, ?_⟩
  · intro h; cases h
  · intro h; have bad := h.2.1; cases bad

end A05
