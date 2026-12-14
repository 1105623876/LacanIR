import Release

namespace Freedom
open C06R C06R.Piece

-- With two survivors, either one can go first iff both orders work.
-- We keep the original waits, forced removal, and test for a legal order.
def independent (g : Links) (cut : Piece) : Bool :=
  (orders (some cut)).all (legal g)

theorem eitherFirst (g : Links) (cut : Piece) :
    independent g cut = true ↔ ∀ xs ∈ orders (some cut), legal g xs = true :=
  List.all_eq_true

def allCuts (g : Links) := independent g red && independent g yellow && independent g blue

theorem onlyEmpty (g : Links) : allCuts g = true ↔ g = empty := by
  obtain ⟨a,b,c,d,e,f⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem noStrongLock (g : Links) :
    ¬ (free g none = false ∧ allCuts g = true) := by
  rintro ⟨locked, cuts⟩
  rw [(onlyEmpty g).mp cuts] at locked
  cases locked

-- Even ONE cut with both orders admissible rules out the old two solutions.
theorem everyCutLeavesAnOrder (g : Links) (weak : signature g = true) (p : Piece) :
    free g (some p) = true ∧ independent g p = false := by
  rcases (all64 g).mp weak with rfl | rfl <;> cases p <;> decide

-- Observing only the blue demonstration, without the other two cuts, is weaker.
def redBlue : Links := ⟨false,false,true,false,false,true⟩

theorem singleDemonstration :
    free redBlue none = false ∧ independent redBlue blue = true ∧
    free redBlue (some yellow) = false := by decide

end Freedom

#print axioms Freedom.eitherFirst
#print axioms Freedom.onlyEmpty
#print axioms Freedom.noStrongLock
#print axioms Freedom.everyCutLeavesAnOrder
#print axioms Freedom.singleDemonstration
