variable {own : C → W} {r : W → C → Prop}

theorem coverageIff (h : OnlyOwn own r) : Covered r ↔ OwnSuffices own r := by
  constructor
  · intro all c
    obtain ⟨w, hw⟩ := all c
    exact (h w c hw) ▸ hw
  · exact fun ok c => ⟨own c, ok c⟩

theorem uniformIff (h : OnlyOwn own r) :
    Uniform r ↔ Covered r ∧ ∃ w, ∀ c, w = own c := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨fun c => ⟨w, hw c⟩, w, fun c => h w c (hw c)⟩
  · rintro ⟨all, w, eq⟩
    exact ⟨w, fun c => (eq c).symm ▸ (coverageIff h).mp all c⟩

-- This extra bridge is NOT part of Closed. It is tested below.
theorem viaBridge {a : Site S} (h : Closed a) (bridge : Uniform r → External a) :
    ¬ Uniform r := fun u => noExternal h (bridge u)

namespace Example

inductive Claim where | first | second
inductive Act where | alpha | beta

def origin : Claim → Act
  | .first => .alpha
  | .second => .beta

def here : Site Unit := ⟨fun _ => True, fun _ => True, fun _ => True⟩
def elsewhere : Site Unit := { here with inside := fun _ => False }

-- Same origins, same site; the only change is whether beta warrants second.
def both (w : Act) (c : Claim) := w = origin c
def partialR (w : Act) (c : Claim) := w = origin c ∧ c = .first

