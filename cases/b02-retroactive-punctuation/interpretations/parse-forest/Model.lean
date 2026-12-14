import Init

set_option autoImplicit false

namespace PunctuationB02

inductive Use where
  | progressive
  | locative
  deriving DecidableEq

/-- A tiny fragment, not an exhaustive grammar of Chinese.
    The final field can contain any further elaboration. -/
inductive Parse where
  | studying (object : List Char)
  | working (action : List Char)

def surface : Parse → List Char
  | .studying obj => "他在研究".toList ++ obj
  | .working act => "他在研究所".toList ++ act

def zai : Parse → Use
  | .studying _ => .progressive
  | .working _ => .locative

/-- The only lexical restriction on objects here: if supplied,
    the first character is not 所. This assumption will be removed below. -/
def licensed : Parse → Prop
  | .studying obj => obj.head? ≠ some '所'
  | .working _ => True

def possible (xs : List Char) (r : Use) : Prop :=
  ∃ p, licensed p ∧ List.IsPrefix xs (surface p) ∧ zai p = r

theorem filterOnly {xs ys : List Char} (h : List.IsPrefix xs ys) {r : Use} :
    possible ys r → possible xs r := by
  rintro ⟨p, hp, hy, hr⟩
  exact ⟨p, hp, h.trans hy, hr⟩

def science := Parse.studying "量子力学".toList
def lab := Parse.working "工作".toList
def stem := "他在研究".toList

theorem bothOpen : possible stem .progressive ∧ possible stem .locative := by
  exact ⟨⟨science, by unfold science licensed; decide, ⟨"量子力学".toList, rfl⟩, rfl⟩,
         ⟨lab, trivial, ⟨"所工作".toList, rfl⟩, rfl⟩⟩

theorem noEarlyCommitment :
    ¬ ∃ f : List Char → Use, ∀ p, licensed p → f ((surface p).take 4) = zai p := by
  rintro ⟨f, hf⟩
  have h1 : f stem = .progressive := hf science (by unfold science licensed; decide)
  have h2 : f stem = .locative := hf lab trivial
  exact Use.noConfusion (h1.symm.trans h2)

def afterBoundary (s : List Char) : Use :=
  if s[4]? = some '所' then .locative else .progressive

theorem lateRule (p : Parse) (hp : licensed p) :
    afterBoundary (surface p) = zai p := by
  cases p with
  | studying obj =>
    change obj.head? ≠ some '所' at hp
    unfold afterBoundary
    apply ite_eq_right
    change (obj[0]?) ≠ some '所'
    cases obj <;> exact hp
  | working _ => rfl

/-- After the fifth character the set of parses licenses exactly one role.
    Choosing a role earlier is not required. -/
theorem lateUnique (p : Parse) (hp : licensed p) (long : 5 ≤ (surface p).length)
    (r : Use) : possible (surface p) r ↔ zai p = r := by
  constructor
  · rintro ⟨q, hq, ⟨tail, ht⟩, rfl⟩
    rw [← lateRule p hp, ← lateRule q hq, ← ht]
    unfold afterBoundary
    rw [List.getElem?_append_left (show 4 < (surface p).length from long)]
  · exact fun e => ⟨p, hp, List.prefix_refl _, e⟩

/-- Remove the lexical boundary and even a completed string can be ambiguous. -/
theorem dropLexicon :
    ∃ p q, surface p = surface q ∧ zai p ≠ zai q ∧ licensed p ∧ ¬ licensed q := by
  exact ⟨lab, .studying "所工作".toList, rfl, by decide, trivial, fun h => h rfl⟩

end PunctuationB02

#print axioms PunctuationB02.filterOnly
#print axioms PunctuationB02.bothOpen
#print axioms PunctuationB02.noEarlyCommitment
#print axioms PunctuationB02.lateRule
#print axioms PunctuationB02.lateUnique
#print axioms PunctuationB02.dropLexicon
