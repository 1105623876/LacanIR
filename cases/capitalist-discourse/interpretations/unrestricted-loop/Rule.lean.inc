def free (s t : State) : Prop := t.1 = nextNode s.1 ∧ t.2 = s.2
