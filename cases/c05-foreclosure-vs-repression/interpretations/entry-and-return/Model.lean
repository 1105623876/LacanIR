/-
C05. One item at one level. The edit log is a formal dependency order,
not a timeline of a person's life. Marks of return are a separate record.
-/
import Init
set_option autoImplicit false

namespace C05

inductive Edit | enter | withhold | sayNo | refuse
inductive State | blank | refused | spoken | hidden | negated

-- A later annotation can cover an admitted item but cannot erase its
-- admission. A refusal is effective only for a still unlisted item.
def update : Edit → State → State
  | .enter, _ => .spoken
  | .refuse, .blank => .refused
  | .refuse, s => s
  | _, .blank => .blank
  | _, .refused => .refused
  | .withhold, _ => .hidden
  | .sayNo, _ => .negated

def run : List Edit → State
  | [] => .blank
  | e :: es => update e (run es)

def Registered : State → Prop
  | .blank | .refused => False
  | _ => True

def voiced : State → Bool
  | .spoken | .negated => true
  | _ => false

theorem stepPreserves (e : Edit) (s : State) :
    Registered (update e s) ↔ .enter = e ∨ Registered s := by
  cases e <;> cases s <;> simp [Registered, update]

theorem archive (log : List Edit) :
    Registered (run log) ↔ .enter ∈ log := by
  induction log with
  | nil => simp [Registered, run]
  | cons e es ih => rw [run, stepPreserves, ih, List.mem_cons]

theorem denialNeedsEntry {log : List Edit} (h : run log = .negated) :
    Edit.enter ∈ log := (archive log).mp (by rw [h]; trivial)

inductive Mark | substitute (slot : Nat) | outside (slot : Nat)

structure Record where
  log : List Edit
  marks : List Mark

-- These are signatures in our archive, not classifications of people.
def MaskTrace (r : Record) : Prop :=
  run r.log = .hidden ∧ ∃ n, Mark.substitute n ∈ r.marks

def RefusalTrace (r : Record) : Prop :=
  run r.log = .refused ∧ ∃ n, Mark.outside n ∈ r.marks

theorem entrySplit (r : Record) :
    (MaskTrace r → Edit.enter ∈ r.log) ∧
    (RefusalTrace r → Edit.enter ∉ r.log) := by
  constructor
  · intro h
    apply (archive _).mp
    rw [h.1]
    trivial
  · intro h he
    have hr := (archive _).mpr he
    rw [h.1] at hr
    exact hr

-- The extra bit suffices *on the promised pair of signatures* only.
theorem recovery {r : Record} (either : MaskTrace r ∨ RefusalTrace r) :
    (Edit.enter ∈ r.log ↔ MaskTrace r) ∧ (Edit.enter ∉ r.log ↔ RefusalTrace r) := by
  obtain ⟨yes, no⟩ := entrySplit r
  exact ⟨⟨fun he => either.resolve_right (fun h => no h he), yes⟩,
         ⟨fun hn => either.resolve_left (fun h => hn (yes h)), no⟩⟩

def masked : Record := ⟨[.withhold, .enter], [.substitute 2]⟩
def refused : Record := ⟨[.refuse], [.outside 2]⟩

theorem sameAbsence :
    voiced (run masked.log) = false ∧ voiced (run refused.log) = false ∧
    MaskTrace masked ∧ RefusalTrace refused :=
  ⟨rfl, rfl, ⟨rfl, 2, .head _⟩, ⟨rfl, 2, .head _⟩⟩

theorem absenceFails :
    ¬ ∃ decideFrom : Bool → Prop, ∀ r, MaskTrace r ∨ RefusalTrace r →
        (decideFrom (voiced (run r.log)) ↔ MaskTrace r) := by
  rintro ⟨read, ok⟩
  obtain ⟨_, _, m, f⟩ := sameAbsence
  have yes := (ok masked (.inl m)).mpr m
  have wrong := (ok refused (.inr f)).mp yes
  exact (entrySplit refused).2 f ((entrySplit refused).1 wrong)

-- Retaining even the entire log cannot manufacture the missing return mark.
theorem noReturnFromLog :
    ¬ ∃ read : List Edit → Prop, ∀ r, read r.log ↔ RefusalTrace r := by
  rintro ⟨read, ok⟩
  have yes := (ok refused).mpr sameAbsence.2.2.2
  obtain ⟨_, n, h⟩ := (ok ⟨refused.log, []⟩).mp yes
  cases h

end C05

#print axioms C05.stepPreserves
#print axioms C05.archive
#print axioms C05.denialNeedsEntry
#print axioms C05.entrySplit
#print axioms C05.recovery
#print axioms C05.sameAbsence
#print axioms C05.absenceFails
#print axioms C05.noReturnFromLog
