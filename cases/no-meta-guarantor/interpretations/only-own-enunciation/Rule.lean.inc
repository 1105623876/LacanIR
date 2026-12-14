def OnlyOwn (own : C → W) (r : W → C → Prop) :=
  ∀ w c, r w c → w = own c
