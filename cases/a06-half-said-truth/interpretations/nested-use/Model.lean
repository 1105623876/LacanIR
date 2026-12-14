namespace A06Supplement

-- Exact declarations from the first model, ending before Settled.
-- These are possible attempts by a listener, not two certified solutions.
inductive Attempt where
  | hole | well

inductive Use where
  | assent | irony | illustration

inductive Episode where
  | riddle (attempt : Attempt)
  | citation (use : Use)

structure Paper where
  inscription : List Char
  signature : Nat

def displayed : Episode → Paper
  | .riddle _ => ⟨['越', '挖', '越', '大', '，', '是', '什', '么', '？'], 7⟩
  | .citation _ => ⟨['我', '同', '意'], 7⟩

inductive Voice where
  | asks
  | cites (use : Use)

def voice : Episode → Voice
  | .riddle _ => .asks
  | .citation u => .cites u

def supplied : Episode → List Char
  | .riddle .hole => ['洞']
  | .riddle .well => ['井']
  | .citation _ => ['我', '同', '意']

-- A three-valued index, used together with the original sheet.
inductive Digit where
  | zero | one | two

def number : Episode → Digit
  | .riddle .hole | .citation .assent => .zero
  | .riddle .well | .citation .irony => .one
  | .citation .illustration => .two

def readNumber (p : Paper) (d : Digit) : Option Episode :=
  if p.signature = 7 then
    if p.inscription = ['我', '同', '意'] then
      match d with
      | .zero => some (.citation .assent)
      | .one => some (.citation .irony)
      | .two => some (.citation .illustration)
    else if p.inscription = ['越', '挖', '越', '大', '，', '是', '什', '么', '？'] then
      match d with
      | .zero => some (.riddle .hole)
      | .one => some (.riddle .well)
      | .two => none
    else none
  else none

theorem recoverEpisode (e : Episode) : readNumber (displayed e) (number e) = some e := by
  cases e with
  | riddle a => cases a <;> rfl
  | citation u => cases u <;> rfl

theorem recoverBothFields (e : Episode) :
    (readNumber (displayed e) (number e)).map (fun x => (voice x, supplied x)) =
    some (voice e, supplied e) := by
  rw [recoverEpisode]
  rfl

theorem booleanCollision (x y z : Bool) : x = y ∨ x = z ∨ y = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem oneBitNotEnough :
    ¬ ∃ (tag : Episode → Bool) (read : Paper → Bool → Option Episode),
      ∀ e, read (displayed e) (tag e) = some e := by
  rintro ⟨tag, read, correct⟩
  have unique : ∀ u v, tag (.citation u) = tag (.citation v) → u = v := by
    intro u v same
    have hu := correct (.citation u)
    rw [same] at hu
    have eq := hu.symm.trans (correct (.citation v))
    cases eq
    rfl
  rcases booleanCollision (tag (.citation .assent)) (tag (.citation .irony))
      (tag (.citation .illustration)) with h | h | h
  · have bad := unique .assent .irony h; cases bad
  · have bad := unique .assent .illustration h; cases bad
  · have bad := unique .irony .illustration h; cases bad

-- The initial quotation has three uses; a new gloss has two modes of utterance.
inductive Mode where
  | earnest | example

def UseAt : Nat → Type
  | 0 => Use
  | _ + 1 => Mode

inductive Act : Nat → Type where
  | quote (u : Use) : Act 0
  | gloss {n : Nat} (previous : Act n) (mode : Mode) : Act (n + 1)

-- At level zero, the same signed "我同意" in every case.
-- Each gloss prints the previous display and an accurate account of its last use.
inductive Surface : Nat → Type where
  | signedQuote : Surface 0
  | report {n : Nat} (previous : Surface n) (label : UseAt n) : Surface (n + 1)

def current : {n : Nat} → Act n → UseAt n
  | _, .quote u => u
  | _, .gloss _ m => m

def printed : {n : Nat} → Act n → Surface n
  | _, .quote _ => .signedQuote
  | _, .gloss a _ => .report (printed a) (current a)

def original : {n : Nat} → Act n → Use
  | _, .quote u => u
  | _, .gloss a _ => original a

def restore : {n : Nat} → Surface n → UseAt n → Act n
  | _, .signedQuote, u => .quote u
  | _, .report p label, m => .gloss (restore p label) m

theorem restoreExact {n : Nat} (a : Act n) : restore (printed a) (current a) = a := by
  induction a with
  | quote _ => rfl
  | gloss _ m ih => exact congrArg (fun old => Act.gloss old m) ih

def Prior : Nat → Type
  | 0 => Unit
  | n + 1 => Act n

def previous : {n : Nat} → Surface n → Prior n
  | _, .signedQuote => ()
  | _, .report p label => restore p label

def readPrevious {n : Nat} (s : Surface (n + 1)) : Act n := previous s

theorem reportExact {n : Nat} (a : Act n) (m : Mode) :
    readPrevious (printed (.gloss a m)) = a := restoreExact a

def CanTell {n : Nat} {X : Type} (allowed : Act n → Prop) (field : Act n → X) : Prop :=
  ∃ rule : Surface n → X, ∀ a, allowed a → rule (printed a) = field a

def TracksOriginal : (n : Nat) → Act n → Prop
  | 0, _ => True
  | _ + 1, a => original (readPrevious (printed a)) = original a

theorem tracks {n : Nat} (a : Act n) : TracksOriginal n a := by
  cases a with
  | quote _ => exact True.intro
  | gloss a m => exact congrArg original (reportExact a m)

theorem firstUseAfterOne (n : Nat) :
    CanTell (n := n + 1) (fun _ => True) original :=
  ⟨fun s => original (readPrevious s), fun a _ => tracks a⟩

theorem allIffCurrent {n : Nat} (allowed : Act n → Prop) :
    CanTell allowed id ↔ CanTell allowed current := by
  constructor
  · rintro ⟨rule, h⟩
    exact ⟨fun s => current (rule s), fun a ha => congrArg current (h a ha)⟩
  · rintro ⟨rule, h⟩
    refine ⟨fun s => restore s (rule s), ?_⟩
    intro a ha
    exact (congrArg (restore (printed a)) (h a ha)).trans (restoreExact a)

def exampleAt : (n : Nat) → Act n
  | 0 => .quote .irony
  | n + 1 => .gloss (exampleAt n) .earnest

theorem twoUsesOfReport {n : Nat} (a : Act n) :
    printed (.gloss a .earnest) = printed (.gloss a .example) ∧
    current (.gloss a .earnest) ≠ current (.gloss a .example) :=
  ⟨rfl, fun e => by cases e⟩

theorem ambiguity (n : Nat) :
    ∃ a b : Act n, printed a = printed b ∧ current a ≠ current b := by
  cases n with
  | zero => exact ⟨.quote .assent, .quote .irony, rfl, fun h => by cases h⟩
  | succ n =>
    exact ⟨.gloss (exampleAt n) .earnest, .gloss (exampleAt n) .example,
      twoUsesOfReport (exampleAt n)⟩

theorem noFiniteClosure (n : Nat) : ¬ CanTell (n := n) (fun _ => True) id := by
  intro total
  obtain ⟨rule, h⟩ := (allIffCurrent _).mp total
  obtain ⟨a, b, same, different⟩ := ambiguity n
  exact different ((h a True.intro).symm.trans ((congrArg rule same).trans (h b True.intro)))

-- Control: restrict only the outermost gloss. Earlier uses remain unrestricted.
def FinalEarnest {n : Nat} (a : Act (n + 1)) : Prop := current a = Mode.earnest

theorem oneModeCloses (n : Nat) :
    (∀ old : Act n, FinalEarnest (.gloss old .earnest)) ∧
    CanTell (n := n + 1) FinalEarnest id := by
  refine ⟨fun _ => rfl, (allIffCurrent _).mpr ?_⟩
  exact ⟨fun _ => Mode.earnest, fun _ allowed => Eq.symm allowed⟩

end A06Supplement
