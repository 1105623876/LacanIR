namespace A03Pair

variable {X Y C : Type}

def Bij (f : X → Y) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

theorem inverseGivesBij (f : X → Y) (g : Y → X)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) : Bij f :=
  ⟨fun x y eq => (left x).symm.trans ((congrArg g eq).trans (left y)),
   fun y => ⟨g y, right y⟩⟩

theorem bijId (T : Type) : Bij (id : T → T) :=
  inverseGivesBij id id (fun _ => rfl) (fun _ => rfl)

-- Each side may be renamed. Color names may also be renamed, but only by
-- the same permutation on the two sides. Taking k = id preserves literal labels.
def Admissible (l : X → C) (r : Y → C) (s : X → X) (t : Y → Y) : Prop :=
  Bij s ∧ Bij t ∧ ∃ k : C → C, Bij k ∧
    (∀ x, l (s x) = k (l x)) ∧ (∀ y, r (t y) = k (r y))

def Invariant (l : X → C) (r : Y → C) (f : X → Y) : Prop :=
  ∀ s t, Admissible l r s t → ∀ x, f (s x) = t (f x)

theorem fixedPointObstruction {l : X → C} {r : Y → C} {s : X → X} {t : Y → Y}
    (allowed : Admissible l r s t) (x : X) (fixed : s x = x)
    (movesEvery : ∀ y, y ≠ t y) (f : X → Y) : ¬ Invariant l r f := by
  intro h
  exact movesEvery (f x) ((congrArg f fixed).symm.trans (h s t allowed x))

theorem markRule {l : X → C} {r : Y → C} {f : X → Y}
    (distinct : ∀ y z, r y = r z → y = z) (pairedByColor : ∀ x, r (f x) = l x) :
    Invariant l r f := by
  rintro s t ⟨_, _, k, _, hl, hr⟩ x
  apply distinct
  exact (pairedByColor (s x)).trans ((hl x).trans
    ((congrArg k (pairedByColor x)).symm.trans (hr (f x)).symm))

inductive Left where
  | x0 | x1

inductive Right where
  | y0 | y1

inductive Color where
  | amber | blue

def swapL : Left → Left
  | .x0 => .x1
  | .x1 => .x0

def swapR : Right → Right
  | .y0 => .y1
  | .y1 => .y0

def swapC : Color → Color
  | .amber => .blue
  | .blue => .amber

def cross : Left → Right
  | .x0 => .y1
  | .x1 => .y0

def straight : Left → Right
  | .x0 => .y0
  | .x1 => .y1

def undoCross : Right → Left
  | .y1 => .x0
  | .y0 => .x1

def undoStraight : Right → Left
  | .y0 => .x0
  | .y1 => .x1

theorem bothBijections : Bij cross ∧ Bij straight ∧ ∀ x, straight x ≠ cross x := by
  refine ⟨inverseGivesBij cross undoCross ?_ ?_, inverseGivesBij straight undoStraight ?_ ?_, ?_⟩
  · intro x; cases x <;> rfl
  · intro y; cases y <;> rfl
  · intro x; cases x <;> rfl
  · intro y; cases y <;> rfl
  · intro x; cases x <;> intro h <;> cases h

def plainL (_ : Left) : Color := .amber
def plainR (_ : Right) : Color := .amber

theorem swapRBijection : Bij swapR :=
  inverseGivesBij swapR swapR (by intro y; cases y <;> rfl) (by intro y; cases y <;> rfl)

theorem rightAlone : Admissible plainL plainR id swapR :=
  ⟨bijId _, swapRBijection, id, bijId _, fun _ => rfl, fun _ => rfl⟩

theorem noInvariantBlank (f : Left → Right) : ¬ Invariant plainL plainR f := by
  apply fixedPointObstruction rightAlone .x0 rfl _ f
  intro y
  cases y <;> intro h <;> cases h

theorem existsButNotInvariant :
    (∃ f : Left → Right, Bij f) ∧ ¬ ∃ f, Bij f ∧ Invariant plainL plainR f :=
  ⟨⟨cross, bothBijections.1⟩, fun ⟨f, _, h⟩ => noInvariantBlank f h⟩

def inkL : Left → Color
  | .x0 => .amber
  | .x1 => .blue

def inkR : Right → Color
  | .y0 => .blue
  | .y1 => .amber

theorem rightInkDistinct (y z : Right) (same : inkR y = inkR z) : y = z := by
  cases y <;> cases z <;> first | rfl | cases same

theorem crossMatches (x : Left) : inkR (cross x) = inkL x := by cases x <;> rfl

theorem coloredSolution : Bij cross ∧ Invariant inkL inkR cross :=
  ⟨bothBijections.1, markRule rightInkDistinct crossMatches⟩

theorem symmetryChanged :
    ¬ Admissible inkL inkR id swapR ∧ Admissible inkL inkR swapL swapR := by
  constructor
  · intro h
    have impossible := coloredSolution.2 id swapR h .x0
    cases impossible
  · refine ⟨inverseGivesBij swapL swapL ?_ ?_, swapRBijection, swapC,
      inverseGivesBij swapC swapC ?_ ?_, ?_, ?_⟩
    all_goals intro x; cases x <;> rfl

theorem otherUnique {u v w : Right} (hu : u ≠ w) (hv : v ≠ w) : u = v := by
  cases u <;> cases v <;> cases w <;>
    first | rfl | exact False.elim (hu rfl) | exact False.elim (hv rfl)

-- The other bijection is also invariant: symmetry alone has not made a unique choice.
theorem straightAlsoInvariant : Invariant inkL inkR straight := by
  intro s t allowed x
  apply otherUnique (w := cross (s x)) (bothBijections.2.2 (s x))
  intro collision
  have eq := collision.trans (coloredSolution.2 s t allowed x)
  exact bothBijections.2.2 x (allowed.2.1.1 _ _ eq)

theorem onlyMatchingRule (f : Left → Right) (h : ∀ x, inkR (f x) = inkL x) :
    ∀ x, f x = cross x :=
  fun x => rightInkDistinct _ _ ((h x).trans (crossMatches x).symm)

end A03Pair
