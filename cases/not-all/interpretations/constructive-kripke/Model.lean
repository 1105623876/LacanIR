namespace Kripke

structure Frame (W : Type) where
  reaches : W → W → Prop
  refl : ∀ w, reaches w w
  trans : ∀ {w v u}, reaches w v → reaches v u → reaches w u

variable {W D : Type} {F : Frame W}

structure Fact (F : Frame W) where
  holds : W → Prop
  persist : ∀ {w v}, F.reaches w v → holds w → holds v

def neg (A : Fact F) : Fact F where
  holds w := ∀ v, F.reaches w v → A.holds v → False
  persist r h u s := h u (F.trans r s)

def existsF (P : D → Fact F) : Fact F where
  holds w := ∃ x, (P x).holds w
  persist r := fun ⟨x, h⟩ => ⟨x, (P x).persist r h⟩

def forallF (P : D → Fact F) : Fact F where
  holds w := ∀ v, F.reaches w v → ∀ x, (P x).holds v
  persist r h u s := h u (F.trans r s)

variable (Φ : D → Fact F)

def exception : Fact F := existsF (fun x => neg (Φ x))
def noException : Fact F := neg (exception Φ)
def notAll : Fact F := neg (forallF Φ)

theorem pointwise (w : W) :
    (noException Φ).holds w ↔ (forallF (fun x => neg (neg (Φ x)))).holds w := by
  constructor
  · intro h v r x u s hn
    exact h u (F.trans r s) ⟨x, hn⟩
  · intro h v r he
    obtain ⟨x, hn⟩ := he
    exact h v r x v (F.refl v) hn

-- A finite list of individuals cannot be permanently barred from joint verification.
theorem finiteList (xs : List D) (w : W) (h : (noException Φ).holds w) :
    ¬ (∀ v, F.reaches w v → (∀ x ∈ xs, (Φ x).holds v) → False) := by
  induction xs generalizing w with
  | nil =>
    intro ban
    exact ban w (F.refl w) (by intro x hx; cases hx)
  | cons x xs ih =>
    intro ban
    apply h w (F.refl w)
    refine ⟨x, ?_⟩
    intro v r hx
    apply ih v ((noException Φ).persist r h)
    intro u s tail
    apply ban u (F.trans r s)
    intro y hy
    cases hy with
    | head => exact (Φ x).persist s hx
    | tail _ t => exact tail y t

theorem finiteDomain (xs : List D) (covers : ∀ x, x ∈ xs) (w : W) :
    ¬ ((noException Φ).holds w ∧ (notAll Φ).holds w) := by
  intro h
  apply finiteList Φ xs w h.1
  intro v r verified
  exact h.2 v r fun _ s x => (Φ x).persist s (verified x (covers x))

theorem terminalFuture (w t : W) (r : F.reaches w t)
    (terminal : ∀ u, F.reaches t u → u = t) :
    ¬ ((noException Φ).holds w ∧ (notAll Φ).holds w) := by
  intro h
  apply h.2 t r
  intro v s x
  apply (Φ x).persist s
  apply Classical.byContradiction
  intro hn
  apply h.1 t r
  refine ⟨x, ?_⟩
  intro u p hu
  exact hn (terminal u p ▸ hu)

namespace Chain

def frame : Frame Nat where
  reaches := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans

def atom (x : Nat) : Fact frame where
  holds w := x ≤ w
  persist r h := Nat.le_trans h r

theorem eventually (w x : Nat) :
    ∃ v, frame.reaches w v ∧ (atom x).holds v :=
  ⟨w + x, Nat.le_add_right w x, Nat.le_add_left x w⟩

theorem noEx (w : Nat) : (noException atom).holds w := by
  intro v _ he
  obtain ⟨x, hn⟩ := he
  obtain ⟨u, s, hx⟩ := eventually v x
  exact hn u s hx

theorem pending (w : Nat) :
    ¬ (atom w.succ).holds w ∧ ¬ (neg (atom w.succ)).holds w :=
  ⟨Nat.not_succ_le_self w, fun hn => noEx w w (frame.refl w) ⟨w.succ, hn⟩⟩

theorem neverAll (w : Nat) : ¬ (forallF atom).holds w :=
  fun hall => Nat.not_succ_le_self w (hall w (frame.refl w) w.succ)

theorem notAllForced (w : Nat) : (notAll atom).holds w :=
  fun v _ => neverAll v

theorem pair (w : Nat) : (noException atom).holds w ∧ (notAll atom).holds w :=
  ⟨noEx w, notAllForced w⟩

theorem shiftFails (w : Nat) :
    (forallF (fun x => neg (neg (atom x)))).holds w ∧
    ¬ (neg (neg (forallF atom))).holds w :=
  ⟨(pointwise atom w).mp (noEx w), fun h => h w (frame.refl w) (notAllForced w)⟩

end Chain
end Kripke
