namespace Literal

variable {D : Type} (Φ : D → Prop)

def noException : Prop := ¬ (∃ x, ¬ Φ x)
def notAll : Prop := ¬ (∀ x, Φ x)

theorem pointwise : noException Φ ↔ ∀ x, ¬ ¬ Φ x :=
  ⟨fun h x hn => h ⟨x, hn⟩, fun h ⟨x, hn⟩ => h x hn⟩

theorem incompatible : ¬ (noException Φ ∧ notAll Φ) := by
  intro h
  exact h.2 fun x => Classical.byContradiction ((pointwise Φ).mp h.1 x)

end Literal

