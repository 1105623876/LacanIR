import Acts
import OtherSite

/- The same quantifier pattern on two different relations does not make
   production history into a warrant. "OtherSite" is the full pilot 003. -/
namespace Saying
namespace Authority
open NoMeta

-- Distinct sorts alone do not require every proposed comment to be uttered.
def enacted {E C : Type} (say comment : E → C) :=
  ∀ x, ∃ y, say y = comment x

def comment (x : Act) := Act.Said.record (fun _ => x)

theorem enactedHere : enacted Act.said comment :=
  fun x => ⟨Act.reply x,rfl⟩

theorem typingAlone :
    ¬ enacted (fun _ : Bool => Act.Said.initial) (fun b => comment (Act.first b)) := by
  intro h
  obtain ⟨_,eq⟩ := h true
  cases eq

-- If quotation is only naming, the speaker can name itself.
-- The caption denotes its own publicly assigned label. No causal loop is needed.
inductive Caption where
  | named (x : Bool)

def label (b : Bool) := Caption.named b
def mentions : Caption → Bool → Prop
  | .named x, y => x = y

theorem namesSelf :
    enacted label Caption.named ∧ ∀ x, mentions (label x) x :=
  ⟨fun x => ⟨x,rfl⟩,fun _ => rfl⟩

-- Both labels can additionally be mentioned by the same line. Every
-- line can be commented on by a DISTINCT act. There is still a final
-- summary if reference, rather than prior material, is what counts.
inductive Note where
  | overview
  | onOverview

def note (b : Bool) : Note := if b then .overview else .onOverview

def discusses : Note → Bool → Prop
  | .overview, _ => True
  | .onOverview, x => x = true

theorem internalSummary :
    (∀ x, ∃ y, y ≠ x ∧ discusses (note y) x) ∧
    Uniform (fun y x => discusses (note y) x) := by
  constructor
  · intro x
    cases x with
    | false => exact ⟨true,by decide,True.intro⟩
    | true => exact ⟨false,by decide,rfl⟩
  · exact ⟨true,fun _ => True.intro⟩

-- Apply the pilot's quantifier patterns to *representation* only.
def represents (speaker object : Act) := Act.prior object speaker

theorem localButNotFinal : Covered represents ∧ ¬ Uniform represents := by
  refine ⟨fun x => ⟨Act.reply x,Act.more x⟩,?_⟩
  rintro ⟨x,h⟩
  exact Act.strict x (h x)

-- Irreflexivity without causal generation does not imply an endless regress.
abbrev mutualReading (speaker object : Bool) := speaker ≠ object

theorem twoCycle :
    Covered mutualReading ∧ (∀ x, ¬ mutualReading x x) ∧ ¬ Uniform mutualReading ∧
      mutualReading true false ∧ mutualReading false true := by
  refine ⟨?_,fun _ h => h rfl,?_,by decide,by decide⟩
  · intro x
    exact ⟨!x,by cases x <;> decide⟩
  · rintro ⟨x,h⟩
    exact h x rfl

-- A general bridge for the *speakable* metalanguage reading. The antecedents
-- concern every speakable token, not just the particular comments in 'enacted'.
theorem noOutside {E S : Type} {site : Site S} (say : E → S)
    (realize : ∀ s, site.speakable s → ∃ e, say e = s)
    (located : ∀ e, site.inside (say e)) :
    Closed site ∧ ¬ External site := by
  have closed : Closed site := by
    intro s hs
    obtain ⟨e,rfl⟩ := realize s hs
    exact located e
  exact ⟨closed,noExternal closed⟩

-- The earlier countermodels already separate external and uniform warrant.
theorem independence :
    (Closed Example.here ∧ Uniform Example.one) ∧
    (External Example.elsewhere ∧ ¬ Uniform Example.both) :=
  ⟨⟨Example.split.1,Example.insideOnly.2.2⟩,Example.outsideOnly⟩

-- If an authority statement can only be warranted by its own enunciation,
-- AND a warrant must take that event as a prior input, it has no warrant at all.
theorem conflation {E C : Type} (P : Order E) (origin : C → E) (r : E → C → Prop)
    (only : OnlyOwn origin r)
    (retrospective : ∀ e c, r e c → P.prior (origin c) e) :
    ∀ e c, ¬ r e c := by
  intro e c warrant
  have dep := retrospective e c warrant
  rw [only e c warrant] at dep
  exact P.strict _ dep

-- Use the same single token both as a signifier and as a terminal stage.
-- Closedness alone imposes no condition on the choice of predicate.
def single : Order Unit where
  prior _ _ := False
  trans h _ := h
  strict _ := id

theorem closedWithException :
    ¬ External Example.here ∧ (Kripke.exception single.taken).holds () ∧
    ¬ (Kripke.noException single.taken).holds () :=
  ⟨Example.insideOnly.1,single.terminal () (fun _ => id)⟩

def everywhere (_ : Unit) : Kripke.Fact single.frame where
  holds _ := True
  persist _ _ := True.intro

theorem closedWithAll :
    ¬ External Example.here ∧
    (Kripke.noException everywhere).holds () ∧ ¬ (Kripke.notAll everywhere).holds () := by
  refine ⟨Example.insideOnly.1,?_,fun h => h () (single.frame.refl _) (fun _ _ _ => True.intro)⟩
  rintro u _ ⟨x,never⟩
  exact never u (single.frame.refl _) True.intro

-- Hold the production of all comments fixed. Vary only what is taken to
-- be "inside". Here backsOrder is merely a test of structural coverage.
def scopeSite (inside : Act → Prop) : Site Act where
  speakable _ := True
  inside := inside
  backsOrder a := ∀ x, inside x → represents a x

theorem relativeOutside (w : Act) :
    (¬ Uniform represents) ∧
    External (scopeSite (fun x => Act.prior x w)) ∧
    ¬ External (scopeSite (fun _ => True)) :=
  ⟨localButNotFinal.2,⟨w,True.intro,Act.strict w,fun _ h => h⟩,
    noExternal (fun _ _ => True.intro)⟩

-- A rival reading of "truth about truth". Interpret first tokens as signed
-- verdicts and a report as conjunction of the embedded verdicts. This adds a
-- semantics, not a thesis that all speech or all truth has this form.
def valid : Act → Prop
  | .first b => b = true
  | .report _ f => ∀ i, valid (f i)

theorem reflection :
    (¬ Uniform represents) ∧ valid (.first true) ∧ ¬ valid (.first false) ∧
    ∀ x, (valid (Act.reply x) ↔ valid x) :=
  ⟨localButNotFinal.2,rfl,fun h => Bool.false_ne_true h,
    fun _ => ⟨fun h => h 0,fun h _ => h⟩⟩

end Authority
end Saying

#print axioms Saying.Authority.enactedHere
#print axioms Saying.Authority.typingAlone
#print axioms Saying.Authority.namesSelf
#print axioms Saying.Authority.internalSummary
#print axioms Saying.Authority.localButNotFinal
#print axioms Saying.Authority.twoCycle
#print axioms Saying.Authority.noOutside
#print axioms Saying.Authority.independence
#print axioms Saying.Authority.conflation
#print axioms Saying.Authority.closedWithException
#print axioms Saying.Authority.closedWithAll
#print axioms Saying.Authority.relativeOutside
#print axioms Saying.Authority.reflection
