/-
C06, second reading. Directed, local waiting rules only. A forced removal
is external; a legal first move is tested against all pieces still there.
This is a finite scheduling model, NOT a knot or link invariant.
-/
import Init
set_option autoImplicit false

namespace C06R

inductive Piece | red | yellow | blue
  deriving DecidableEq

open Piece

-- ry means "red must wait until yellow has gone". No self-loops.
structure Links where
  ry : Bool
  yb : Bool
  br : Bool
  yr : Bool
  byellow : Bool
  rb : Bool
  deriving DecidableEq

def waits (g : Links) : Piece → Piece → Bool
  | red, yellow => g.ry
  | yellow, blue => g.yb
  | blue, red => g.br
  | yellow, red => g.yr
  | blue, yellow => g.byellow
  | red, blue => g.rb
  | _, _ => false

def legal (g : Links) : List Piece → Bool
  | [] => true
  | p :: remaining => !(remaining.any (waits g p)) && legal g remaining

-- none: no external intervention; some p: p has already been taken away,
-- regardless of whether p was legally removable.
def orders : Option Piece → List (List Piece)
  | none => [[red,yellow,blue], [red,blue,yellow],
             [yellow,red,blue], [yellow,blue,red],
             [blue,red,yellow], [blue,yellow,red]]
  | some red => [[yellow,blue], [blue,yellow]]
  | some yellow => [[red,blue], [blue,red]]
  | some blue => [[red,yellow], [yellow,red]]

theorem fullOrders (xs : List Piece) :
    xs ∈ orders none ↔
    ∃ x y z, xs = [x,y,z] ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · intro h
    simp [orders] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨_, _, _, rfl, by decide, by decide, by decide⟩
  · rintro ⟨x, y, z, rfl, hxy, hxz, hyz⟩
    cases x <;> cases y <;> cases z <;> simp_all [orders]

theorem forcedOrders (p : Piece) (xs : List Piece) :
    xs ∈ orders (some p) ↔
    ∃ x y, xs = [x,y] ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y := by
  constructor
  · intro h
    cases p <;> simp [orders] at h <;> rcases h with (rfl | rfl) <;>
      exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  · rintro ⟨x, y, rfl, hxp, hyp, hxy⟩
    cases p <;> cases x <;> cases y <;> simp_all [orders]

def free (g : Links) (cut : Option Piece) : Bool := (orders cut).any (legal g)

theorem freeIff (g : Links) (cut : Option Piece) :
    free g cut = true ↔ ∃ order ∈ orders cut, legal g order = true :=
  List.any_eq_true

def projection (g : Links) :=
  (free g (some red), free g (some yellow), free g (some blue))

-- The observations see precisely the mutual waits, not one-way waits.
theorem whatPairsSee (g : Links) :
    projection g = (!(g.yb && g.byellow), !(g.br && g.rb), !(g.ry && g.yr)) := by
  obtain ⟨a,b,c,d,e,f⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def forward : Links := ⟨true,true,true,false,false,false⟩
def backward : Links := ⟨false,false,false,true,true,true⟩
def empty : Links := ⟨false,false,false,false,false,false⟩
def mutualRY : Links := ⟨true,false,false,true,false,false⟩

theorem blockedButReleasable (p : Piece) :
    (∃ q, q ≠ p ∧ waits forward p q = true) ∧ free forward (some p) = true := by
  cases p with
  | red => exact ⟨⟨yellow, by decide, rfl⟩, rfl⟩
  | yellow => exact ⟨⟨blue, by decide, rfl⟩, rfl⟩
  | blue => exact ⟨⟨red, by decide, rfl⟩, rfl⟩

theorem afterBlue :
    legal forward [yellow, red] = true ∧ legal forward [red, yellow] = false ∧
    legal forward [blue, yellow, red] = false := ⟨rfl, rfl, rfl⟩

theorem sameProjection :
    projection forward = projection empty ∧ projection empty = (true,true,true) ∧
    free forward none = false ∧ free empty none = true := ⟨rfl, rfl, rfl, rfl⟩

theorem noReader :
    ¬ ∃ read : Bool × Bool × Bool → Bool, ∀ g, read (projection g) = free g none := by
  rintro ⟨read, ok⟩
  have wrong := (ok forward).symm.trans ((congrArg read sameProjection.1).trans (ok empty))
  cases wrong

theorem mutualFailure :
    free mutualRY none = false ∧ projection mutualRY = (true,true,false) :=
  ⟨rfl, rfl⟩

-- Kernel checks all six independent choices of directed edges. The test
-- has no primitive three-place bond and never consults the cycle labels.
def signature (g : Links) : Bool :=
  !free g none && free g (some red) && free g (some yellow) && free g (some blue)

set_option maxHeartbeats 1000000 in
theorem all64 (g : Links) :
    signature g = true ↔ g = forward ∨ g = backward := by
  obtain ⟨a,b,c,d,e,f⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

end C06R

#print axioms C06R.fullOrders
#print axioms C06R.forcedOrders
#print axioms C06R.freeIff
#print axioms C06R.whatPairsSee
#print axioms C06R.blockedButReleasable
#print axioms C06R.afterBlue
#print axioms C06R.sameProjection
#print axioms C06R.noReader
#print axioms C06R.mutualFailure
#print axioms C06R.all64
