def OwnSuffices (own : C → W) (r : W → C → Prop) :=
  ∀ c, r (own c) c

