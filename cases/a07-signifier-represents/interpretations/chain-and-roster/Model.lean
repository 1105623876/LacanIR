namespace A07

variable {S P : Type}

-- Preserve two marginal tables: the observed pairs of signs and the positions
-- ever seen with each first sign. The link between second sign and position is lost.
def Rejoined (R : S → S → P → Prop) (s t : S) (p : P) : Prop :=
  (∃ q, R s t q) ∧ (∃ u, R s u p)

theorem noOriginalLost (R : S → S → P → Prop) {s t : S} {p : P}
    (h : R s t p) : Rejoined R s t p := ⟨⟨p, h⟩, ⟨t, h⟩⟩

-- Rejoining is lossless precisely when positions can be exchanged across
-- observed second signs while holding the first sign fixed.
theorem losslessIff (R : S → S → P → Prop) :
    (∀ s t p, Rejoined R s t p ↔ R s t p) ↔
    (∀ s t u p q, R s t p → R s u q → R s t q) := by
  constructor
  · intro exactAt s t u p q left right
    exact (exactAt s t q).mp ⟨⟨p, left⟩, ⟨u, right⟩⟩
  · intro swap s t p
    refine ⟨?_, noOriginalLost R⟩
    rintro ⟨⟨q, hq⟩, ⟨u, hp⟩⟩
    exact swap s t u q p hq hp

-- Control: a genuinely unused second parameter incurs no such loss.
theorem decorative (label : S → P → Prop) (s t : S) (p : P) :
    Rejoined (fun x _ y => label x y) s t p ↔ label s p := by
  exact (losslessIff (fun x _ y => label x y)).mpr
    (fun _ _ _ _ _ _ h => h) s t p

inductive Sign where
  | seven | report | absent

inductive Person where
  | registered

def roster : Sign → Option Person
  | .seven => some .registered
  | .report => none
  | .absent => none

inductive Position where
  | summoned | recordedMissing

-- These are annotations, not inferences from the spelling of the signs.
inductive Represents : Sign → Sign → Position → Prop where
  | summons : Represents .seven .report .summoned
  | note : Represents .seven .absent .recordedMissing

theorem extraRow :
    Rejoined Represents .seven .report .recordedMissing ∧
    ¬ Represents .seven .report .recordedMissing :=
  ⟨⟨⟨.summoned, .summons⟩, ⟨.absent, .note⟩⟩, fun h => by cases h⟩

theorem observedPairResolves (s t : Sign) (p q : Position)
    (hp : Represents s t p) (hq : Represents s t q) : p = q := by
  cases hp <;> cases hq <;> rfl

theorem noFirstAndPersonRule :
    ¬ ∃ rule : Sign → Option Person → Position,
      ∀ s t p, Represents s t p → rule s (roster s) = p := by
  rintro ⟨rule, correct⟩
  have first := correct .seven .report .summoned .summons
  have second := correct .seven .absent .recordedMissing .note
  have impossible := first.symm.trans second
  cases impossible

theorem actualLookup :
    roster .seven = some .registered ∧ Represents .seven .report .summoned ∧
    Represents .seven .absent .recordedMissing :=
  ⟨rfl, .summons, .note⟩

end A07
