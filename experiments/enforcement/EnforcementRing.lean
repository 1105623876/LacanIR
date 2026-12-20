import Sanctions

/- Three agents, one separate case per person. Plans may differ between
   cases, but a case never observes another case. Losses add. -/
namespace Circle
open Enforcement
abbrev Person := Fin 3
abbrev Profile := Person → Plan

def next (a : Person) (t : Nat) : Person := ⟨(a.val + t) % 3,by omega⟩

def game (a : Person) : Game Person where
  turn := next a
  distinct := by
    intro t eq
    have h := congrArg Fin.val eq
    simp [next] at h
    omega
  fee := fun t => if t = 0 then 1 else 2
  positive := by intro t; split <;> decide
  harm := 3

theorem turns (a b : Person) : ∃ t, (game a).turn t = b := by
  refine ⟨b.val + 3 - a.val, ?_⟩
  apply Fin.ext
  simp [game, next]
  omega

theorem strict (a : Person) : ∀ t, (game a).fee t < (game a).harm := by
  intro t
  change (if t = 0 then 1 else 2) < 3
  split <;> decide

def onDuty : Profile := fun _ => comply
def offDuty : Profile := fun _ => refuse
def Stable (p : Profile) := ∀ a, SPE (game a) openEnded (p a)

theorem stableIff (p : Profile) :
    Stable p ↔ ∀ a, p a = refuse ∨ p a = comply :=
  forall_congr' fun a => twoPlans (game a) (strict a) (p a)

noncomputable def total (p : Profile) (i : Person) : Nat :=
  loss (game 0) (p 0) 0 i + loss (game 1) (p 1) 0 i + loss (game 2) (p 2) 0 i

theorem complianceCost (i : Person) : total onDuty i = 1 := by
  have one (a : Person) :
      loss (game a) (onDuty a) 0 i = if i = a then 1 else 0 := by
    rw [now (game a) (p := onDuty a) (t := 0) rfl]
    have start : (game a).turn 0 = a := by
      apply Fin.ext
      simp [game,next, Nat.mod_eq_of_lt a.isLt]
    simp [bill,start]
    rfl
  unfold total
  rw [one, one, one]
  clear one
  revert i
  decide

theorem abolitionCost (i : Person) : total offDuty i = 0 := by
  have none (a : Person) : loss (game a) (offDuty a) 0 i = 0 :=
    noAction _ _ _ (fun _ _ => rfl) _
  simp [total,none]

theorem unanimous :
    Stable onDuty ∧ Stable offDuty ∧ ∀ i, total offDuty i < total onDuty i :=
  ⟨(stableIff _).mpr fun _ => .inr rfl, (stableIff _).mpr fun _ => .inl rfl,
    fun i => by rw [abolitionCost,complianceCost]; decide⟩

-- Whoever pays a penalty at the first intervention has previously passed.
theorem victim (p : Profile) (a : Person) (t : Nat) (first : First (p a) 0 (t+1)) :
    let i := (game a).turn t
    p a t = false ∧ 3 ≤ total p i := by
  refine ⟨first.2.2 t (Nat.zero_le _) (Nat.lt_succ_self _),?_⟩
  have hit : 3 ≤ loss (game a) (p a) 0 ((game a).turn t) := by
    rw [atFirst _ first]
    simp [bill,game]
  unfold total
  have cases3 : a = 0 ∨ a = 1 ∨ a = 2 := by
    exact (by decide : ∀ x : Person, x = 0 ∨ x = 1 ∨ x = 2) a
  rcases cases3 with rfl | rfl | rfl <;> omega

-- A coalition can jointly rewrite all of its members' moves, including
-- all later punishments in all three cases. Outsiders retain their plans.
def CanChange (members : Person → Prop) (p : Profile) :=
  ∀ a t, p a t = false → members ((game a).turn t)

theorem blockade (members : Person → Prop) (p : Profile)
    (proper : ∃ i, ¬members i) (allowed : CanChange members p)
    (exit : ∃ a, p a 0 = false) :
    ∃ i, members i ∧ total onDuty i < total p i := by
  obtain ⟨b,out⟩ := proper
  obtain ⟨a,pass⟩ := exit
  obtain ⟨t,turn⟩ := turns a b
  have acts : p a t = true := by
    cases e : p a t with
    | true => rfl
    | false => exact (out (turn ▸ allowed a t e)).elim
  obtain ⟨k,first⟩ := hasFirst (Nat.zero_le t) acts
  cases k with
  | zero => exact (Bool.false_ne_true (pass.symm.trans first.2.1)).elim
  | succ j =>
    obtain ⟨skipped,cost⟩ := victim p a j first
    exact ⟨_, allowed a j skipped, by rw [complianceCost]; omega⟩

-- Remove one person's power to punish but keep their own ritual and
-- their exposure to sanctions. Even a forced pass can be punished.
def barred (a b : Person) : Permission :=
  fun t => t = 0 ∨ (game a).turn t ≠ b

-- If someone acts immediately before the blocked turn, they could
-- instead pass. The first subsequent punishment, if any, has to fall
-- on the blocked person, and must be carried out by the third person.
theorem beforeBlock {a b : Person} {p : Plan}
    (eq : SPE (game a) (barred a b) p) (t : Nat) (link : next a (t+1) = b) :
    p t = false := by
  cases e : p t with
  | false => rfl
  | true =>
    have free : loss (game a) (changeAt p t false) t ((game a).turn t) = 0 := by
      by_cases ex : ∃ k, First (changeAt p t false) t k
      · obtain ⟨k,h⟩ := ex
        have lt : t < k := by
          have neq : k ≠ t := by
            intro ke
            have bad := h.2.1
            simp [changeAt,ke] at bad
          exact Nat.lt_of_le_of_ne h.1 (Ne.symm neq)
        have act : p k = true := by
          simpa [changeAt, Nat.ne_of_gt lt] using h.2.1
        have later : t+1 < k := by
          have ok := eq.1 k act
          by_cases ke : k = t+1
          · subst k
            simp [barred,game,link] at ok
          · omega
        have pass : p (k-1) = false := by
          have prev := h.2.2 (k-1) (by omega) (by omega)
          simpa [changeAt, show k-1 ≠ t by omega] using prev
        have victimIsB : next a (k-1) = b := by
          apply Classical.byContradiction
          intro ne
          have bad := noSwitch eq (k-1) (.inr ne) (strict a _) pass
          rw [Nat.sub_add_cancel (by omega), act] at bad
          contradiction
        have diff : next a t ≠ b := by
          rw [← link]
          exact (game a).distinct t
        have other : next a t ≠ next a k := by
          have hit := congrArg Fin.val (victimIsB.trans link.symm)
          intro same
          have sameVal := congrArg Fin.val same
          simp [next] at hit sameVal
          omega
        rw [atFirst _ h]
        simp [bill,game,other,victimIsB,diff]
      · unfold loss
        rw [dite_eq_right ex]
    have bad := single eq t false (by simp)
    rw [ownFee _ e, free] at bad
    exact absurd ((game a).positive t) (Nat.not_lt.mpr bad)

-- Only the third person could still act at a positive depth. They can
-- drop every one of their own future sanctions without facing another.
theorem brokenCircle (a b : Person) (p : Plan) :
    SPE (game a) (barred a b) p ↔ p = refuse := by
  refine ⟨fun eq => ?_, fun h => h ▸ refusalStable _ _⟩
  have only : ∀ k, 0 < k → p k = true → (game a).turn k = next b 1 := by
    intro k pos act
    have hb : next a k ≠ b :=
      (eq.1 k act).resolve_left (Nat.ne_of_gt pos)
    have hp : next a (k+1) ≠ b := by
      intro e
      exact Bool.false_ne_true ((beforeBlock eq k e).symm.trans act)
    change next a k = next b 1
    apply Fin.ext
    have ne1 := mt (@Fin.ext 3 (next a k) b) hb
    have ne2 := mt (@Fin.ext 3 (next a (k+1)) b) hp
    simp [next] at ne1 ne2 ⊢
    omega
  have clear : ∀ t, 0 < t → p t = false := by
    intro t pos
    cases e : p t with
    | false => rfl
    | true =>
      let q : Plan := fun k => if k = 0 then p k else false
      have solo : Alone (game a) p q ((game a).turn t) := by
        intro k ne
        by_cases z : k = 0
        · simp [q,z]
        cases ek : p k with
        | false => simp [q,z]
        | true => exact (ne ((only k (by omega) ek).trans (only t pos e).symm)).elim
      have ok : Legal (barred a b) q := by
        intro k act
        by_cases z : k = 0
        · exact .inl z
        · simp [q,z] at act
      have bad := eq.2 t _ q ok solo
      rw [ownFee _ e, noAction _ q t (fun k le => by simp [q, show k ≠ 0 by omega])] at bad
      exact absurd ((game a).positive t) (Nat.not_lt.mpr bad)
  funext t
  exact noLast eq t (fun k lt => clear k (by omega))

-- The public sees the three initial choices. Assume the rules and pure
-- subgame perfection are common knowledge, not the players' plans.
theorem identify (p : Profile) (s : Stable p) (obs : ∀ a, p a 0 = true) :
    p = onDuty := by
  funext a
  rcases (stableIff p).mp s a with h|h
  · have impossible := obs a
    rw [h] at impossible
    contradiction
  · exact h

-- An endorsement is a separate bit. It confers neither reward nor power.
-- Disclosure is truthful and public. Without disclosure each player
-- knows only their own endorsement and the visible choices.
structure World where
  endorses : Person → Bool
  plan : Profile
  stable : Stable plan

def actual : World := ⟨fun _ => false,onDuty,unanimous.1⟩
def nobody (w : World) := ∀ i, w.endorses i = false

def same (publicly : Bool) (i : Person) (w v : World) :=
  (∀ a, w.plan a 0 = v.plan a 0) ∧ w.endorses i = v.endorses i ∧
  (publicly = true → w.endorses = v.endorses)

def knows (publicly : Bool) : List Person → (World → Prop) → World → Prop
  | [], q, w => q w
  | i :: rest, q, w => ∀ v, same publicly i w v → knows publicly rest q v

theorem beforeDisclosure (i : Person) :
    ¬ knows false [i] nobody actual := by
  let v : World := ⟨fun j => decide (j ≠ i),onDuty,unanimous.1⟩
  have h : same false i actual v :=
    ⟨fun _ => rfl,by simp [v,actual], fun bad => by contradiction⟩
  intro k
  have no := k v h (next i 1)
  have diff : next i 1 ≠ i := by
    intro e
    have eq := congrArg Fin.val e
    simp [next] at eq
    omega
  simp [v,diff] at no

-- Even the empty list must satisfy the claim in the actual world.
theorem publicDissent (chain : List Person) :
    knows true chain (fun w => nobody w ∧ w.plan = onDuty ∧
      ∀ i, total offDuty i < total w.plan i) actual := by
  suffices h : ∀ w, nobody w → w.plan = onDuty →
      knows true chain (fun v => nobody v ∧ v.plan = onDuty ∧
        ∀ i, total offDuty i < total v.plan i) w from h actual (fun _ => rfl) rfl
  induction chain with
  | nil =>
    intro w no acts
    exact ⟨no,acts,by rw [acts]; exact unanimous.2.2⟩
  | cons i rest ih =>
    intro w no acts v see
    apply ih
    · unfold nobody
      rw [← see.2.2 rfl]
      exact no
    · apply identify v.plan v.stable
      intro a
      rw [← see.1 a, acts]
      rfl

end Circle

#print axioms Circle.turns
#print axioms Circle.strict
#print axioms Circle.stableIff
#print axioms Circle.complianceCost
#print axioms Circle.abolitionCost
#print axioms Circle.unanimous
#print axioms Circle.victim
#print axioms Circle.blockade
#print axioms Circle.beforeBlock
#print axioms Circle.brokenCircle
#print axioms Circle.identify
#print axioms Circle.beforeDisclosure
#print axioms Circle.publicDissent
