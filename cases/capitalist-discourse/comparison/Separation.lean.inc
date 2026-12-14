theorem diagramInsufficient :
    ¬ (∀ R : Rule, exactDiagram R → ∃ s, infiniteRun R s) := by
  intro h
  obtain ⟨s, run⟩ := h spend spendDiagram
  exact spendNoInfinite s run

end Circulation
