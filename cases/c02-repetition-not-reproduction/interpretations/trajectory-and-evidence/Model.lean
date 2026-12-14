/-
C02, second reading. Each row keeps the event's time, a code for the
surface (medium and line), and its unresolved gates. Gate assignments are
inputs. Occurrence order and the order of opening evidence are different.
-/
import Init
set_option autoImplicit false

namespace C02R

structure Row where
  time : Nat
  surface : Nat
  gates : List Nat

def Shared (x y : Row) : Prop := ∃ g, g ∈ x.gates ∧ g ∈ y.gates

def Adjacent (x : Row) : List Row → Prop
  | [] => True
  | y :: ys => x.time < y.time ∧ Shared x y ∧ Adjacent y ys

def Covers (g : Nat) : List Row → Prop
  | [] => True
  | x :: xs => g ∈ x.gates ∧ Covers g xs

-- Recurrence will be asked only on ordered histories of at least two rows.
def Common (history : List Row) : Prop := ∃ g, Covers g history

def Narrow (r : Row) : Prop :=
  ∀ a b, a ∈ r.gates → b ∈ r.gates → a = b

-- The endpoints are unrestricted. Only an internal row carries a witness
-- from an incoming pair to an outgoing pair.
def NarrowInside : List Row → Prop
  | [] => True
  | [_] => True
  | y :: z :: tail => Narrow y ∧ NarrowInside (z :: tail)

theorem propagate {x y : Row} {rest : List Row}
    (pairs : Adjacent x (y :: rest)) (bridge : NarrowInside (y :: rest)) :
    Common (x :: y :: rest) := by
  induction rest generalizing x y with
  | nil =>
    obtain ⟨g, hx, hy⟩ := pairs.2.1
    exact ⟨g, hx, hy, trivial⟩
  | cons z zs ih =>
    obtain ⟨a, hx, hy⟩ := pairs.2.1
    obtain ⟨b, hb⟩ := ih pairs.2.2 bridge.2
    have ab := bridge.1 a b hy hb.1
    exact ⟨b, ab ▸ hx, hb⟩

def first : Row := ⟨1, 4, [0,1]⟩
def middle : Row := ⟨2, 4, [1,2]⟩
def drift : Row := ⟨3, 4, [0,2]⟩
def stays : Row := ⟨3, 4, [1,3]⟩

def surfaceLog (rows : List Row) := rows.map (fun r => (r.time, r.surface))

-- Stronger counterexample: even checking the non-adjacent pair, the order,
-- the surfaces, and the size of the last row does not remove the ambiguity.
theorem allPairsStillFail :
    Adjacent first [middle, drift] ∧ Shared first drift ∧
    Adjacent first [middle, stays] ∧ Shared first stays ∧
    surfaceLog [first, middle, drift] = surfaceLog [first, middle, stays] ∧
    drift.gates.length = stays.gates.length ∧
    ¬ Common [first, middle, drift] ∧ Common [first, middle, stays] := by
  have fm : Shared first middle := ⟨1, .tail _ (.head _), .head _⟩
  refine ⟨⟨by decide, fm, by decide, ⟨2, .tail _ (.head _), .tail _ (.head _)⟩, trivial⟩,
          ⟨0, .head _, .head _⟩,
          ⟨by decide, fm, by decide, ⟨1, .head _, .head _⟩, trivial⟩,
          ⟨1, .tail _ (.head _), .head _⟩, rfl, rfl, ?_,
          ⟨1, .tail _ (.head _), .head _, .head _, trivial⟩⟩
  rintro ⟨g, gf, gm, gd, _⟩
  simp [first, middle, drift] at gf gm gd
  rcases gf with (rfl | rfl)
  · simp at gm
  · simp at gd

-- An audit opens columns (gates) in a chosen order. It never rewrites a
-- row's time or its surface, and it cannot add a missed gate.
def reveal (audit : List Nat) (r : Row) : Row :=
  { r with gates := r.gates.filter (fun g => audit.contains g) }

def view (audit : List Nat) (h : List Row) := h.map (reveal audit)

def Certified (h : List Row) (audit : List Nat) : Prop :=
  ∀ k, view audit k = view audit h → Common k

theorem sameChronology (audit : List Nat) (h : List Row) :
    surfaceLog (view audit h) = surfaceLog h := by
  induction h with
  | nil => rfl
  | cons r rs ih =>
    exact congrArg (List.cons (r.time, r.surface)) ih

theorem idempotent (audit : List Nat) (h : List Row) :
    view audit (view audit h) = view audit h := by
  let keep := fun g => audit.contains g
  have fixed (xs : List Nat) : (xs.filter keep).filter keep = xs.filter keep := by
    induction xs with
    | nil => rfl
    | cons g gs ih =>
      by_cases hit : keep g = true
      · rw [List.filter_cons_of_pos hit, List.filter_cons_of_pos hit, ih]
      · rw [List.filter_cons_of_neg hit]
        exact ih
  have twice (r : Row) : reveal audit (reveal audit r) = reveal audit r :=
    congrArg (Row.mk r.time r.surface) (fixed r.gates)
  induction h with
  | nil => rfl
  | cons r rs ih =>
    change reveal audit (reveal audit r) :: view audit (view audit rs) =
      reveal audit r :: view audit rs
    rw [twice, ih]

theorem visibleGate (audit : List Nat) (r : Row) (g : Nat) :
    g ∈ (reveal audit r).gates ↔ g ∈ r.gates ∧ g ∈ audit := by
  change g ∈ (r.gates.filter (fun n => audit.contains n)) ↔ _
  letI : LawfulBEq Nat := {
    rfl := fun {n} => decide_eq_true (show n = n from rfl)
    eq_of_beq := fun {_ _} h => of_decide_eq_true h
  }
  exact List.mem_filter.trans (and_congr_right (fun _ => List.contains_iff_mem))

theorem visibleCover (audit : List Nat) (r : Row) (rs : List Row) (g : Nat) :
    Covers g (view audit (r :: rs)) ↔ g ∈ audit ∧ Covers g (r :: rs) := by
  induction rs generalizing r with
  | nil =>
    change (_ ∧ True) ↔ _ ∧ _ ∧ True
    rw [visibleGate]
    exact ⟨fun h => ⟨h.1.2, h.1.1, trivial⟩, fun h => ⟨⟨h.2.1, h.1⟩, trivial⟩⟩
  | cons s ss ih =>
    change (g ∈ (reveal audit r).gates ∧ Covers g (view audit (s :: ss))) ↔
        g ∈ audit ∧ g ∈ r.gates ∧ Covers g (s :: ss)
    rw [visibleGate, ih]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2.2⟩,
           fun h => ⟨⟨h.2.1, h.1⟩, h.1, h.2.2⟩⟩

theorem unmask (audit : List Nat) (h : List Row) :
    Common (view audit h) → Common h := by
  rintro ⟨g, cover⟩
  cases h with
  | nil => exact ⟨g, trivial⟩
  | cons r rs => exact ⟨g, ((visibleCover audit r rs g).mp cover).2⟩

-- Certainty is quantified over all compatible histories, not a stored label.
-- The masked history itself is a compatible counterexample if no opened
-- column covers every row.
theorem exactEvidence (r : Row) (rs : List Row) (audit : List Nat) :
    Certified (r :: rs) audit ↔ ∃ g, g ∈ audit ∧ Covers g (r :: rs) := by
  constructor
  · intro cert
    obtain ⟨g, cover⟩ := cert _ (idempotent audit (r :: rs))
    exact ⟨g, (visibleCover _ _ _ _).mp cover⟩
  · rintro ⟨g, seen, cover⟩ k same
    apply unmask audit
    rw [same]
    exact ⟨g, (visibleCover _ _ _ _).mpr ⟨seen, cover⟩⟩

def actual := [first, middle, stays]

-- Same three past events. A 0-first inspection has to wait; a 1-first
-- inspection can certify immediately. Their final evidence coincides.
theorem recognitionOrder :
    surfaceLog actual = [(1,4), (2,4), (3,4)] ∧ Common actual ∧
    ¬ Certified actual [] ∧ ¬ Certified actual [0] ∧ Certified actual [0,1] ∧
    Certified actual [1] ∧ Certified actual [1,0] ∧
    view [0,1] actual = view [1,0] actual := by
  have one : Covers 1 actual := ⟨.tail _ (.head _), .head _, .head _, trivial⟩
  have cert (audit : List Nat) (h : 1 ∈ audit) : Certified actual audit :=
    (exactEvidence _ _ _).mpr ⟨1, h, one⟩
  refine ⟨rfl, ⟨1, one⟩, ?_, ?_, cert _ (.tail _ (.head _)), cert _ (.head _),
          cert _ (.head _), rfl⟩
  · intro early
    obtain ⟨g, seen, _⟩ := (exactEvidence _ _ _).mp early
    cases seen
  · intro early
    obtain ⟨g, seen, cover⟩ := (exactEvidence _ _ _).mp early
    have zero : g = 0 := List.mem_singleton.mp seen
    subst g
    exact (show 0 ∉ middle.gates by simp [middle]) cover.2.1

end C02R

#print axioms C02R.propagate
#print axioms C02R.allPairsStillFail
#print axioms C02R.sameChronology
#print axioms C02R.idempotent
#print axioms C02R.visibleGate
#print axioms C02R.visibleCover
#print axioms C02R.unmask
#print axioms C02R.exactEvidence
#print axioms C02R.recognitionOrder
