def spend (s t : State) : Prop := t.1 = nextNode s.1 ∧ s.2 = t.2 + 1

