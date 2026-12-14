/-
  Milan, 12 May 1972, diagram on PDF p. 5, lower panel.
  Interpret the four arrows as visible adjacency. Two *added* rules
  for executing those arrows are compared, not attributed to the text.
-/
set_option autoImplicit false
namespace Circulation

inductive Node where
  | subject | s1 | s2 | a

def nextNode : Node → Node
  | .subject => .s1
  | .s1 => .s2
  | .s2 => .a
  | .a => .subject

def visit (x : Node) : Nat → Node
  | 0 => x
  | n + 1 => nextNode (visit x n)

theorem fourCycle (x : Node) :
    visit x 4 = x ∧ visit x 1 ≠ x ∧ visit x 2 ≠ x ∧ visit x 3 ≠ x := by
  cases x <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h

abbrev State := Node × Nat
abbrev Rule := State → State → Prop

-- An edge is visible if some full states realize it. No claim about every budget.
def exactDiagram (R : Rule) : Prop :=
  ∀ x y, y = nextNode x ↔ ∃ b c, R (x, b) (y, c)

