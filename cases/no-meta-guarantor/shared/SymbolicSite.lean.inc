/-
  Trial reading of Écrits, p. 813. A warrant concerns the authority of a
  statement, not the truth of its content. No relation is intrinsically reflexive.
-/
set_option autoImplicit false

namespace NoMeta

-- One fixed symbolic site. An external guarantee is a stronger role than
-- being a warrant for any number of individual statements within that site.
structure Site (S : Type) where
  speakable : S → Prop
  inside : S → Prop
  backsOrder : S → Prop

variable {S C W : Type}

def Closed (a : Site S) := ∀ s, a.speakable s → a.inside s
def External (a : Site S) :=
  ∃ s, a.speakable s ∧ ¬ a.inside s ∧ a.backsOrder s

theorem noExternal {a : Site S} (h : Closed a) : ¬ External a :=
  fun ⟨s, hs, hn, _⟩ => hn (h s hs)

-- C: authority statements; W: possible acts of enunciation.
-- own records which act produced the statement, independently of warrant.
def Covered (r : W → C → Prop) := ∀ c, ∃ w, r w c
def Uniform (r : W → C → Prop) := ∃ w, ∀ c, r w c
def Gap (r : W → C → Prop) := ∃ c, ∀ w, ¬ r w c
