-- One act can carry two statements if their origins are allowed to coincide.
def shared (_ : Claim) : Act := .alpha
def one (w : Act) (c : Claim) := w = shared c

theorem insideOnly : ¬ External here ∧ OnlyOwn shared one ∧ Uniform one :=
  ⟨noExternal split.1, fun _ _ h => h, .alpha, fun _ => rfl⟩

-- Counterfactual control: this site deliberately fails Closed.
theorem outsideOnly : External elsewhere ∧ ¬ Uniform both :=
  ⟨⟨(), True.intro, fun h => h, True.intro⟩, split.2.2.2⟩

end Example
end NoMeta
