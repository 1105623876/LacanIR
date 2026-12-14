theorem split : Closed here ∧ OnlyOwn origin both ∧ Covered both ∧ ¬ Uniform both := by
  refine ⟨fun _ h => h, fun _ _ h => h, fun c => ⟨origin c, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩
  have bad : Act.alpha = Act.beta := (hw .first).symm.trans (hw .second)
  cases bad

theorem missing : Closed here ∧ OnlyOwn origin partialR ∧
    partialR .alpha .first ∧ Gap partialR ∧ ¬ Uniform partialR := by
  have no : ∀ w, ¬ partialR w .second := fun _ h => by cases h.2
  exact ⟨fun _ h => h, fun _ _ h => h.1, ⟨rfl, rfl⟩, ⟨.second, no⟩,
    fun ⟨w, hw⟩ => no w (hw .second)⟩

