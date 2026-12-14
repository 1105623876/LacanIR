import Boundary
import Places
import Pairing

/- Same archive, fixed future references, and consistently relabelled
   futures are three different tests. -/
namespace Saying
open Boundary Act

-- A symmetry of the prior relation which fixes the archive pointwise.
-- Reuse the bijection test of the independent relabelling case A03.
def Symmetry (D : Act → Prop) (f : Act → Act) :=
  A03Pair.Bij f ∧ (∀ x, D x → f x = x) ∧
    ∀ x y, prior (f x) (f y) ↔ prior x y

variable {D : Act → Prop} {a b : Act}

theorem apart (ha : presents order D a) (hb : presents order D b) : ¬ prior b a :=
  fun earlier => strict b ((hb b).mp ((ha b).mpr earlier))

-- The response naming a is a concrete later context. No other presenter
-- of D occurs in that response, even indirectly.
theorem testReply (ha : presents order D a) (hb : presents order D b) :
    prior b (reply a) ↔ b = a := by
  constructor
  · rintro ⟨_,eq | h⟩
    · exact eq
    · exact (apart ha hb h).elim
  · rintro rfl
    exact more _

theorem frozen (ha : presents order D a) (hb : presents order D b) {f : Act → Act}
    (hf : Symmetry D f) (ab : f a = b) (fixReply : f (reply a) = reply a) : a = b := by
  have h := (hf.2.2 a (reply a)).mpr (more a)
  rw [ab,fixReply] at h
  exact ((testReply ha hb).mp h).symm

-- Exchange a and b wherever either occurs. Otherwise keep the mode and
-- recursively transport each input. Comparing infinite trees is classical.
def lift (f : Act → Act) : Act → Act
  | first m => first m
  | report m xs => report m (fun i => f (xs i))

open Classical in
noncomputable def exchange (a b : Act) : Act → Act
  | first m =>
    if first m = a then b else if first m = b then a else first m
  | report m xs =>
    if report m xs = a then b else if report m xs = b then a
    else report m (fun i => exchange a b (xs i))

theorem swaps (a b : Act) : exchange a b a = b ∧ exchange a b b = a := by
  constructor
  · cases a <;> simp [exchange]
  · by_cases h : b = a
    · subst b
      cases a <;> simp [exchange]
    · cases b <;> simp [exchange,h]

theorem elsewhere {x : Act} (u : x ≠ a) (v : x ≠ b) :
    exchange a b x = lift (exchange a b) x := by
  cases x <;> simp [exchange,u,v,lift]

section
variable (ha : presents order D a) (hb : presents order D b)
include ha hb

theorem fixesArchive {x : Act} (hx : D x) : exchange a b x = x := by
  have off (z : Act) (hz : D z) : exchange a b z = lift (exchange a b) z :=
    elsewhere (fun e => strict a ((ha a).mp (e ▸ hz))) (fun e => strict b ((hb b).mp (e ▸ hz)))
  induction x with
  | first => rw [off _ hx]; rfl
  | report m xs ih =>
    rw [off _ hx]
    apply congrArg (report m)
    apply funext
    intro i
    exact ih i ((ha _).mpr (Act.trans (y := report m xs) ⟨i,.inl rfl⟩ ((ha _).mp hx)))

-- Crucial for invertibility: neither of the two target trees can be
-- created by merely renaming its inputs. Their inputs are all fixed.
theorem inputsFixed {x : Act} (hx : presents order D x) : lift (exchange a b) x = x := by
  cases x with
  | first => rfl
  | report m xs =>
    exact congrArg (report m) (funext fun i => fixesArchive ha hb ((hx _).mpr ⟨i,.inl rfl⟩))

theorem twice (x : Act) : exchange a b (exchange a b x) = x := by
  let f := exchange a b
  suffices step : ∀ y, lift f (lift f y) = y → f (f y) = y by
    induction x with
    | first => exact step _ rfl
    | report m xs ih => exact step _ (congrArg (report m) (funext ih))
  intro y ih
  obtain ⟨ab,ba⟩ := swaps a b
  by_cases u : y = a
  · subst y
    exact (congrArg f ab).trans ba
  by_cases v : y = b
  · subst y
    exact (congrArg f ba).trans ab
  have avoid (z : Act) (hz : presents order D z) (ne : y ≠ z) : lift f y ≠ z :=
    fun e => ne (ih.symm.trans ((congrArg (lift f) e).trans (inputsFixed ha hb hz)))
  exact (congrArg f (elsewhere u v)).trans
    ((elsewhere (avoid a ha u) (avoid b hb v)).trans ih)

theorem carries {x y : Act} (h : prior x y) : prior (exchange a b x) (exchange a b y) := by
  induction y with
  | first => exact False.elim h
  | report m xs ih =>
    by_cases u : report m xs = a
    · rw [u] at h ⊢
      have hx := (ha x).mpr h
      rw [(swaps a b).1,fixesArchive ha hb hx]
      exact (hb x).mp hx
    by_cases v : report m xs = b
    · rw [v] at h ⊢
      have hx := (hb x).mpr h
      rw [(swaps a b).2,fixesArchive ha hb hx]
      exact (ha x).mp hx
    rw [elsewhere u v]
    obtain ⟨i,eq | h⟩ := h
    · exact ⟨i,.inl (congrArg (exchange a b) eq)⟩
    · exact ⟨i,.inr (ih i h)⟩

theorem symmetry : Symmetry D (exchange a b) := by
  refine ⟨A03Pair.inverseGivesBij _ _ (twice ha hb) (twice ha hb),
    fun _ => fixesArchive ha hb,fun x y => ⟨?_,carries ha hb⟩⟩
  intro h
  simpa only [twice ha hb] using carries ha hb h

end

-- The role of presenting D survives. No individual realizing it is
-- fixed by every symmetry that fixes every member of D.
theorem invariant {f : Act → Act} (hf : Symmetry D f) (x : Act) :
    presents order D (f x) ↔ presents order D x := by
  have fixed (z : Act) : D (f z) ↔ D z := by
    constructor
    · intro h
      have e := hf.1.1 _ _ (hf.2.1 _ h)
      rwa [e] at h
    · intro h
      rwa [hf.2.1 _ h]
  constructor
  · intro h z
    exact (fixed z).symm.trans ((h _).trans (hf.2.2 z x))
  · intro h z
    obtain ⟨y,rfl⟩ := hf.1.2 z
    exact (fixed y).trans ((h y).trans (hf.2.2 y x).symm)

-- In this free model the exact presenters form a single orbit, even
-- under the stronger requirement that the relabelling undo itself.
theorem orbit (ha : presents order D a) (y : Act) :
    presents order D y ↔ ∃ f, Symmetry D f ∧ f a = y := by
  constructor
  · intro hy
    exact ⟨_,symmetry ha hy,(swaps a y).1⟩
  · rintro ⟨f,hf,rfl⟩
    exact (invariant hf a).mpr ha

theorem noFixedPresenter (D : Act → Prop) :
    ¬ ∃ x, presents order D x ∧ ∀ f, Symmetry D f → f x = x := by
  rintro ⟨x,hx,fixed⟩
  obtain ⟨y,ne,hy⟩ := replaceable D x hx
  obtain ⟨f,hf,eq⟩ := (orbit hx y).mp hy
  exact ne (eq.symm.trans (fixed f hf))

-- A stricter language distinguishes some reports of the very same D.
-- One quotes page zero directly. The other starts with page one.
def quotes (x : Act) : Act → Prop
  | first _ => False
  | report _ xs => ∃ i, xs i = x

theorem quotedEarlier {x y : Act} (h : quotes x y) : prior x y := by
  cases y with
  | first => exact False.elim h
  | report _ xs =>
    obtain ⟨i,eq⟩ := h
    exact ⟨i,.inl eq.symm⟩

-- Refining the language refines the equivalence exactly. Citation order
-- and multiplicity are still unobserved.
theorem directOrbit (ha : presents order D a) (hb : presents order D b) :
    (∀ z, quotes z a ↔ quotes z b) ↔
    ∃ f, Symmetry D f ∧ f a = b ∧ ∀ x y, quotes (f x) (f y) ↔ quotes x y := by
  constructor
  · intro same
    let f := exchange a b
    have move {x y : Act} (h : quotes x y) : quotes (f x) (f y) := by
      change quotes (exchange a b x) (exchange a b y)
      by_cases u : y = a
      · subst y
        rw [(swaps a b).1,fixesArchive ha hb ((ha x).mpr (quotedEarlier h))]
        exact (same x).mp h
      by_cases v : y = b
      · subst y
        rw [(swaps a b).2,fixesArchive ha hb ((hb x).mpr (quotedEarlier h))]
        exact (same x).mpr h
      rw [elsewhere u v]
      cases y with
      | first => exact False.elim h
      | report _ xs =>
        obtain ⟨i,e⟩ := h
        exact ⟨i,congrArg f e⟩
    refine ⟨f,symmetry ha hb,(swaps a b).1,fun x y => ⟨?_,move⟩⟩
    intro h
    simpa only [f,twice ha hb] using move h
  · rintro ⟨f,hf,ab,keep⟩ z
    have test := keep z a
    rw [ab] at test
    constructor
    · intro hz
      rw [hf.2.1 z ((ha z).mpr (quotedEarlier hz))] at test
      exact test.mpr hz
    · intro hz
      rw [hf.2.1 z ((hb z).mpr (quotedEarlier hz))] at test
      exact test.mp hz

def late := report true (fun i => pageAct (i+1))

theorem skipped : presents order pages late := by
  intro x
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,.inr (ascending (Nat.lt_succ_self n))⟩
  · rintro ⟨n,eq | h⟩
    · exact ⟨n+1,eq⟩
    · exact finitePast _ _ h

theorem citationMatters :
    presents order pages summit ∧ presents order pages late ∧
    ¬ ∃ f, Symmetry pages f ∧ f summit = late ∧
      ∀ x y, quotes (f x) (f y) ↔ quotes x y := by
  refine ⟨archive,skipped,?_⟩
  rintro ⟨f,hf,e,quotesKept⟩
  have h := (quotesKept (pageAct 0) summit).mpr ⟨0,rfl⟩
  rw [e,hf.2.1 _ ⟨0,rfl⟩] at h
  obtain ⟨i,bad⟩ := h
  cases bad

-- A role diagram cannot itself be the strict generation order on acts.
-- Even preserving just the three positive edges of its cycle is impossible.
theorem noStrictReading {E : Type} (P : Order E) :
    ¬ ∃ f : Places.Pole → E, ∀ x y, Places.five x y = true → P.prior (f x) (f y) := by
  rintro ⟨f,h⟩
  exact P.strict _ (P.trans (h .semblant .jouissance rfl)
    (P.trans (h .jouissance .surplus rfl) (h .surplus .semblant rfl)))

end Saying

#print axioms Saying.apart
#print axioms Saying.testReply
#print axioms Saying.frozen
#print axioms Saying.swaps
#print axioms Saying.elsewhere
#print axioms Saying.fixesArchive
#print axioms Saying.inputsFixed
#print axioms Saying.twice
#print axioms Saying.carries
#print axioms Saying.symmetry
#print axioms Saying.invariant
#print axioms Saying.orbit
#print axioms Saying.noFixedPresenter
#print axioms Saying.quotedEarlier
#print axioms Saying.directOrbit
#print axioms Saying.skipped
#print axioms Saying.citationMatters
#print axioms Saying.noStrictReading
