import Grid
import Analyst
import Milan

/- Only placements of the four letters are counted. The route through the
   places in the Milan figure stays fixed when labels are moved. -/
namespace Discourse
open A04

def node : Letter → Circulation.Node
  | .subject => .subject
  | .s1 => .s1
  | .s2 => .s2
  | .a => .a

theorem successor (x : Letter) : node (after x) = Circulation.nextNode (node x) := by
  cases x <;> rfl

theorem faithful (x y : Letter) : node x = node y ↔ x = y := by
  cases x <;> cases y <;> simp [node]

def swap (d : Grid) : Grid := ⟨d.ll,d.ur,d.lr,d.ul⟩
def capital := swap master
def hysteric := turn master

-- In Milan the route is UL → LL → UR → LR → UL, not clockwise.
def edge (x y : Letter) := node y = Circulation.nextNode (node x)
def route (d : Grid) :=
  edge d.ul d.ll ∧ edge d.ll d.ur ∧ edge d.ur d.lr ∧ edge d.lr d.ul

theorem routeIff (d : Grid) : route d ↔ Ordered (swap d) := by
  simp only [route, edge, ← successor, faithful, Ordered, swap]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨b,c,e,a⟩, fun ⟨b,c,e,a⟩ => ⟨a,b,c,e⟩⟩

def rotations (d : Grid) : List Grid := [d, turn d, half d, turn (half d)]
def standard := rotations master
def rotating := standard ++ rotations capital
def routed := standard ++ standard.map swap

theorem standardIff (d : Grid) : d ∈ standard ↔ Ordered d := by
  simp [standard, rotations, classify, Orbit]

theorem routedIff (d : Grid) : d ∈ routed ↔ Ordered d ∨ route d := by
  rw [routed, List.mem_append, routeIff, ← standardIff d, ← standardIff (swap d), List.mem_map]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨swap d,h,rfl⟩⟩
  rintro ⟨x,h,rfl⟩
  exact h

theorem twoEights :
    rotating.Nodup ∧ rotating.length = 8 ∧ routed.Nodup ∧ routed.length = 8 ∧
    rotating.filter (fun d => routed.contains d) = standard ++ [capital] := by decide

-- Negative control: starting at another ordinary layout changes which fifth
-- survives. The intersection by itself cannot single out the master's mutation.
theorem seedMatters (base : Grid) (h : Ordered base) :
    (standard ++ rotations (swap base)).filter (fun d => routed.contains d) =
      standard ++ [swap base] ∧ swap base ∉ standard ∧
    (swap base = capital ↔ base = master) := by
  rcases (classify base).mp h with rfl | rfl | rfl | rfl <;> decide

-- An independent anchor on the routed reading does fix the layout.
theorem subjectAnchor (d : Grid) : route d ∧ d.ul = .subject ↔ d = capital := by
  constructor
  · rintro ⟨hr, top⟩
    have h := (classify (swap d)).mp ((routeIff d).mp hr)
    have move : ∀ x, swap d = x → d = swap x := fun _ eq => congrArg swap eq
    rcases h with h | h | h | h <;> rw [move _ h] at top ⊢ <;> first | rfl | cases top
  · rintro rfl
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem five (d : Grid) :
    d ∈ rotating ∧ (Ordered d ∨ route d) ↔ Ordered d ∨ d = capital := by
  rw [← routedIff, ← standardIff]
  have h := congrArg (fun xs : List Grid => d ∈ xs) twoEights.2.2.2.2
  simpa using Iff.of_eq h

def term : Letter → A05.Term
  | .s1 => .s1
  | .s2 => .s2
  | .a => .a
  | .subject => .subject

-- A05 lists the lower row left to right, unlike A04's clockwise order.
def card (d : Grid) : A05.Layout := ⟨term d.ul,term d.ur,term d.ll,term d.lr⟩

theorem cornerBreaks :
    hysteric ≠ capital ∧ hysteric.ul = capital.ul ∧
    hysteric.ur ≠ capital.ur ∧ ¬ Ordered capital ∧ route capital := by
  refine ⟨by decide,rfl,by decide,fun h => ?_,rfl,rfl,rfl,rfl⟩
  cases h.1

theorem analystSurvives (d : Grid) (h : Ordered d ∨ d = capital) :
    (card d).lead = .a ↔ card d = A05.analyst := by
  rcases h with h | rfl
  · apply A05.cornerSuffices
    rcases (classify d).mp h with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · constructor <;> intro eq <;> cases eq

-- Arbitrary quarter turns before, between and after at most n left swaps.
def grow (xs : List Grid) :=
  (xs ++ xs.flatMap (fun d => rotations (swap d))).eraseDups

def once := grow standard
def twice := grow once

inductive Reach : Grid → Prop where
  | start : Reach master
  | spin {d} : Reach d → Reach (turn d)
  | flip {d} : Reach d → Reach (swap d)

theorem reachRotations {d x : Grid} (h : Reach d) (mem : x ∈ rotations d) : Reach x := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact h
  · exact h.spin
  · exact h.spin.spin
  · exact h.spin.spin.spin

theorem growSound {xs : List Grid} (ok : ∀ x ∈ xs, Reach x) :
    ∀ y ∈ grow xs, Reach y := by
  intro y hy
  rw [grow, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hy
  rcases hy with h | ⟨x,hx,rot⟩
  · exact ok y h
  · exact reachRotations (ok x hx).flip rot

set_option maxHeartbeats 4000000 in
theorem counts :
    standard.length = 4 ∧ once.length = 20 ∧ twice.length = 24 ∧
    standard.Nodup ∧ once.Nodup ∧ twice.Nodup := by decide +kernel

-- A finite closure certificate, not just a count after a chosen search depth.
def closed (xs : List Grid) : Bool :=
  xs.contains master && xs.all fun x => xs.contains (turn x) && xs.contains (swap x)

set_option maxHeartbeats 4000000 in
theorem complete : closed twice = true := by decide +kernel

theorem reachIff (d : Grid) : Reach d ↔ d ∈ twice := by
  have cert := complete
  simp only [closed, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at cert
  constructor
  · intro h
    induction h with
    | start => exact cert.1
    | spin _ ih => exact (cert.2 _ ih).1
    | flip _ ih => exact (cert.2 _ ih).2
  · exact growSound (growSound (fun _ h => reachRotations Reach.start h)) d

end Discourse

#print axioms Discourse.successor
#print axioms Discourse.faithful
#print axioms Discourse.routeIff
#print axioms Discourse.standardIff
#print axioms Discourse.routedIff
#print axioms Discourse.twoEights
#print axioms Discourse.seedMatters
#print axioms Discourse.subjectAnchor
#print axioms Discourse.five
#print axioms Discourse.cornerBreaks
#print axioms Discourse.analystSurvives
#print axioms Discourse.reachRotations
#print axioms Discourse.growSound
#print axioms Discourse.counts
#print axioms Discourse.complete
#print axioms Discourse.reachIff
