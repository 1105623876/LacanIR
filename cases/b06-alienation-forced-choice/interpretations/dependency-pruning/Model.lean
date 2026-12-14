import Init

set_option autoImplicit false

namespace ChoiceB06

/-- Two optional arrows: A requires the core of B, and B's extra requires A. -/
structure Rules where
  aNeedsCore : Bool
  extraNeedsA : Bool

structure Parts where
  a : Prop
  core : Prop
  extra : Prop

def within (x y : Parts) : Prop :=
  (x.a → y.a) ∧ (x.core → y.core) ∧ (x.extra → y.extra)

def supported (r : Rules) (x : Parts) : Prop :=
  (x.a → r.aNeedsCore = true → x.core) ∧
  (x.extra → r.extraNeedsA = true → x.a)

def prune (r : Rules) (x : Parts) : Parts :=
  ⟨x.a ∧ (r.aNeedsCore = true → x.core),
   x.core,
   x.extra ∧ (r.extraNeedsA = true → x.a)⟩

def outcome (r : Rules) (x : Parts) := prune r (prune r x)

theorem keepSupported (r : Rules) {x y : Parts} (hy : supported r y)
    (h : within y x) : within y (prune r x) := by
  exact ⟨fun a => ⟨h.1 a, fun c => h.2.1 (hy.1 a c)⟩, h.2.1,
         fun e => ⟨h.2.2 e, fun b => h.1 (hy.2 e b)⟩⟩

/-- The pruning algorithm retains exactly the largest internally supported
    selection. No restriction to the two menu choices is needed here. -/
theorem greatest (r : Rules) (x : Parts) :
    within (outcome r x) x ∧ supported r (outcome r x) ∧
    ∀ y, within y x → supported r y → within y (outcome r x) := by
  refine ⟨⟨fun a => a.1.1, id, fun e => e.1.1⟩, ?_, ?_⟩
  · exact ⟨fun a => a.2, fun e b => ⟨e.2 b, (e.2 b).2⟩⟩
  · exact fun _ h s => keepSupported r s (keepSupported r s h)

def chooseA : Parts := ⟨True, False, False⟩
def chooseB : Parts := ⟨False, True, True⟩
def linked : Rules := ⟨true, true⟩
def detached : Rules := ⟨false, false⟩

/-- Without the core, losing A can remove B's extra one round later.
    This stress test lies outside the two ordinary menu choices. -/
theorem onePassCanFail :
    let x : Parts := ⟨True, False, True⟩
    (prune linked x).extra ∧ ¬ (outcome linked x).extra := by
  exact ⟨⟨trivial, fun _ => trivial⟩, fun e => (e.2 rfl).2 rfl⟩

theorem lossesByEdge (r : Rules) :
    (¬ (outcome r chooseA).a ↔ r.aNeedsCore = true) ∧
    (outcome r chooseB).core ∧
    (¬ (outcome r chooseB).extra ↔ r.extraNeedsA = true) := by
  rcases r with ⟨u, v⟩
  cases u <;> cases v <;> simp [outcome, prune, chooseA, chooseB]

theorem detachedKeepsBothOptionsIntact :
    within chooseA (outcome detached chooseA) ∧
    within chooseB (outcome detached chooseB) := by
  constructor <;> apply (greatest detached _).2.2 _ ⟨id, id, id⟩ <;>
    simp [supported, detached]

end ChoiceB06

#print axioms ChoiceB06.keepSupported
#print axioms ChoiceB06.greatest
#print axioms ChoiceB06.onePassCanFail
#print axioms ChoiceB06.lossesByEdge
#print axioms ChoiceB06.detachedKeepsBothOptionsIntact
