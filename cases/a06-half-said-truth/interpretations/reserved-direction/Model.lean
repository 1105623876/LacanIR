namespace A06

-- These are possible attempts by a listener, not two certified solutions.
inductive Attempt where
  | hole | well

inductive Use where
  | assent | irony | illustration

inductive Episode where
  | riddle (attempt : Attempt)
  | citation (use : Use)

structure Paper where
  inscription : List Char
  signature : Nat

def displayed : Episode → Paper
  | .riddle _ => ⟨['越', '挖', '越', '大', '，', '是', '什', '么', '？'], 7⟩
  | .citation _ => ⟨['我', '同', '意'], 7⟩

inductive Voice where
  | asks
  | cites (use : Use)

def voice : Episode → Voice
  | .riddle _ => .asks
  | .citation u => .cites u

def supplied : Episode → List Char
  | .riddle .hole => ['洞']
  | .riddle .well => ['井']
  | .citation _ => ['我', '同', '意']

-- A question is settled by this paper iff all compatible readings agree on it.
def Settled {X : Type} (field : Episode → X) (e : Episode) : Prop :=
  ∀ u v, displayed u = displayed e → displayed v = displayed e → field u = field v

theorem differentPapers (a : Attempt) (u : Use) :
    displayed (.riddle a) ≠ displayed (.citation u) := by
  intro h
  exact (by decide : ['越', '挖', '越', '大', '，', '是', '什', '么', '？'] ≠ ['我', '同', '意']) (congrArg Paper.inscription h)

theorem riddle (a : Attempt) :
    Settled voice (.riddle a) ∧ ¬ Settled supplied (.riddle a) := by
  constructor
  · intro p q hp hq
    cases p with
    | citation u => exact False.elim (differentPapers a u hp.symm)
    | riddle _ =>
      cases q with
      | citation v => exact False.elim (differentPapers a v hq.symm)
      | riddle _ => rfl
  · intro h
    exact (by decide : ['洞'] ≠ ['井']) (h (.riddle .hole) (.riddle .well) rfl rfl)

theorem citation (u : Use) :
    Settled supplied (.citation u) ∧ ¬ Settled voice (.citation u) := by
  constructor
  · intro p q hp hq
    cases p with
    | riddle a => exact False.elim (differentPapers a u hp)
    | citation _ =>
      cases q with
      | riddle b => exact False.elim (differentPapers b u hq)
      | citation _ => rfl
  · intro h
    have impossible := h (.citation .assent) (.citation .irony) rfl rfl
    cases impossible

theorem fullCopy (u : Use) :
    (displayed (.citation u)).inscription = supplied (.citation u) ∧
    (displayed (.citation u)).inscription.length = 3 ∧
    (displayed (.citation u)).signature = 7 ∧ ¬ Settled voice (.citation u) :=
  ⟨rfl, rfl, rfl, (citation u).2⟩

def OneOpen (e : Episode) : Prop :=
  (Settled voice e ∧ ¬ Settled supplied e) ∨ (Settled supplied e ∧ ¬ Settled voice e)

theorem sameCountOppositeTask (a : Attempt) (u : Use) :
    OneOpen (.riddle a) ∧ OneOpen (.citation u) ∧
    ¬ (Settled voice (.riddle a) ↔ Settled voice (.citation u)) :=
  ⟨.inl (riddle a), .inr (citation u), fun eq => (citation u).2 (eq.mp (riddle a).1)⟩

-- Crucially, splicing the two settled fields produces no member of this corpus.
theorem noSplice (a : Attempt) (u : Use) :
    ¬ ∃ e, voice e = voice (.riddle a) ∧ supplied e = supplied (.citation u) := by
  rintro ⟨e, hv, hs⟩
  cases e with
  | citation _ => cases hv
  | riddle b =>
    cases b with
    | hole => exact (by decide : ['洞'] ≠ ['我', '同', '意']) hs
    | well => exact (by decide : ['井'] ≠ ['我', '同', '意']) hs

end A06
