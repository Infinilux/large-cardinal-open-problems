import Mitchell.Complete

/-! # Approximation by cofinal elementary maps and inverse products -/

namespace Mitchell
universe u
variable {X : Type u} [Rank X] {f g : X → X}

def Fixed (f : X → X) (n : Nat) : Prop := ∀ x, x ∈ᵣ L[n] → f x = x

def Expands (f : X → X) : Prop := ∀ n x, x ∈ᵣ L[n] → x ∈ᵣ f L[n]

/-- The prefix p agrees locally with f and its range covers the whole
range of f. This last clause is essential for reflecting paths. -/
def Approx (f : X → X) : Prop :=
  ∀ n, ∃ p : X → X, Good p ∧ Expands p ∧
    (∀ x, x ∈ᵣ L[n] → f x = p x) ∧ ∀ x, ∃ y, f x = p y

theorem Approx.map (h : Approx f) : Map f where
  pair x y := by
    obtain ⟨n, hx, hy⟩ := bound2 x y
    obtain ⟨p, hp, _, he, _⟩ := h n
    rw [he _ (Rank.closed hx hy), he _ hx, he _ hy, hp.pair]
  transfer hp x := by
    obtain ⟨n, hn⟩ := Rank.covers x
    obtain ⟨p, hg, _, he, _⟩ := h n
    rw [he _ hn]
    exact hg.transfer hp x
  cover x := by
    obtain ⟨n, hn⟩ := Rank.covers x
    obtain ⟨p, _, ha, he, _⟩ := h (n+1)
    exact ⟨n, by rw [he _ (step n)]; exact ha _ x hn⟩

theorem Approx.expands (h : Approx f) : Expands f := by
  intro n x hx
  obtain ⟨p, _, ha, he, _⟩ := h (n+1)
  rw [he _ (step n)]
  exact ha _ x hx

theorem Good.pull_two (hp : Good g) {R v : Nat → X} (hv : Thread (g ∘ R) v)
    {a b : X} (ha : v 0 ∈ᵣ g a) (hb : v 1 ∈ᵣ g b) :
    ∃ u, Thread R u ∧ u 0 ∈ᵣ a ∧ u 1 ∈ᵣ b := by
  let D : Nat → X
    | 0 => a
    | 1 => b
    | n+2 => L[(hp.cover (v (n+2))).choose]
  have hd (n : Nat) : v n ∈ᵣ g (D n) := by
    match n with
    | 0 => exact ha
    | 1 => exact hb
    | n+2 => exact (hp.cover (v (n+2))).choose_spec
  let P := fun z x y : X => x ∈ᵣ π₁ z ∧ ⟪x, y⟫ ∈ᵣ π₂ z
  have hq : EdgeFormula P := by unfold EdgeFormula P; first_order
  obtain ⟨u, hu⟩ := hp.pull hq (fun n => ⟪D n, R n⟫) (v := v) (fun n => by
    simp only [P, hp.pair, Rank.left_pair, Rank.right_pair]
    exact ⟨hd n, hv n⟩)
  simp only [P, Rank.left_pair, Rank.right_pair] at hu
  exact ⟨u, fun n => (hu n).2, (hu 0).1, (hu 1).1⟩

/-- Lift a path back into the original image system with a small preimage
at its second vertex and a prescribed restriction on its first vertex. -/
theorem Approx.improve (h : Approx f) {R v : Nat → X} (hv : Thread (f ∘ R) v)
    {n : Nat} (hb : v 1 ∈ᵣ L[n]) {a : X} (ha : v 0 ∈ᵣ f a) (hs : a ∈ᵣ L[n]) :
    ∃ u x y, Thread (f ∘ R) u ∧ x ∈ᵣ a ∧ u 0 = f x ∧ u 1 = f y := by
  obtain ⟨p, hp, ha', he, hr⟩ := h n
  let S := fun i => (hr (R i)).choose
  have eq : f ∘ R = p ∘ S := funext fun i => (hr (R i)).choose_spec
  rw [eq] at hv
  rw [he a hs] at ha
  obtain ⟨w, hw, hw0, hw1⟩ := hp.pull_two hv ha (ha' n _ hb)
  rw [eq]
  exact ⟨p ∘ w, w 0, w 1, hw.map hp.toElementary, hw0,
    (he _ (Rank.trans hs hw0)).symm, (he _ hw1).symm⟩

def Live (f : X → X) (R : Nat → X) (n : Nat) (x : X) : Prop :=
  ∃ v, Thread (fun i => f (R (n+i))) v ∧ v 0 = f x

theorem Approx.start (h : Approx f) {R v : Nat → X} (hv : Thread (f ∘ R) v) :
    ∃ x, Live f R 0 x := by
  obtain ⟨i, hi⟩ := h.map.cover (v 0)
  obtain ⟨n, hn, hn'⟩ := bound2 (v 1) (L[i] : X)
  obtain ⟨u, x, _, hu, _, hx, _⟩ := h.improve hv hn hi hn'
  exact ⟨x, u, by simp only [Nat.zero_add]; exact hu, hx⟩

theorem Approx.next (h : Approx f) {R : Nat → X} {n : Nat} {x : X} (hx : Live f R n x) :
    ∃ y, Live f R (n+1) y ∧ ⟪x, y⟫ ∈ᵣ R n := by
  obtain ⟨v, hv, hv0⟩ := hx
  obtain ⟨i, hi⟩ := Rank.covers x
  obtain ⟨a, _, ha⟩ := Rank.subsets i (fun z => z = x) (by rintro _ rfl; exact hi)
  obtain ⟨k, hk, hk'⟩ := bound2 (v 1) a
  have h0 : v 0 ∈ᵣ f a := by rw [hv0]; exact h.map.mem.mpr ((ha x).mpr rfl)
  obtain ⟨u, z, y, hu, hz, hu0, hu1⟩ :=
    h.improve (R := fun i => R (n+i)) hv hk h0 hk'
  have ez := (ha z).mp hz
  refine ⟨y, ⟨fun i => u (i+1), ?_, hu1⟩, ?_⟩
  · intro i
    have e := hu (i+1)
    simp only [Function.comp_apply] at e
    dsimp only
    rw [show n+1+i = n+(i+1) by omega]
    exact e
  · have e := hu 0
    rw [hu0, hu1, ez, ← h.map.pair] at e
    exact h.map.mem.mp e

theorem Approx.good (h : Approx f) : Good f := by
  refine ⟨h.map, ?_⟩
  rintro R ⟨v, hv⟩
  let V := fun n => { x // Live f R n x }
  let path : (n : Nat) → V n := Nat.rec (motive := V)
    ⟨(h.start hv).choose, (h.start hv).choose_spec⟩
    (fun _ x => ⟨(h.next x.property).choose, (h.next x.property).choose_spec.1⟩)
  exact ⟨fun n => (path n).val, fun n => (h.next (path n).property).choose_spec.2⟩

/-- At time i the new right factor fixes all of L[i]. -/
structure Schedule (J : Nat → X → X) : Prop where
  good (i) : Good (J i)
  expands (i) : Expands (J i)
  fixed (i) : Fixed (J i) i

def run (J : Nat → X → X) : Nat → X → X
  | 0 => id
  | n+1 => run J n ∘ J n

namespace Schedule
variable {J : Nat → X → X} (h : Schedule J)
include h

theorem prefixGood (n) : Good (run J n) := by
  induction n with
  | zero => exact Good.identity
  | succ n ih => exact ih.comp (h.good n)

theorem prefixExp (n) : Expands (run J n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih =>
    intro i x hx
    exact (h.prefixGood n).incl (h.expands n i) x (ih i x hx)

theorem stable {x : X} {n m : Nat} (hx : x ∈ᵣ L[n]) (h₁ : n ≤ m) :
    run J m x = run J n x := by
  induction h₁ with
  | refl => rfl
  | @step k hnk ih => rw [run, Function.comp_apply, h.fixed k x (grow hnk hx), ih]

omit h [Rank X] in
theorem range {n m : Nat} (hm : n ≤ m) (x : X) : ∃ y, run J m x = run J n y := by
  induction hm generalizing x with
  | refl => exact ⟨x, rfl⟩
  | @step k _ ih => exact ih (J k x)

end Schedule

noncomputable def lim (J : Nat → X → X) (x : X) : X := run J (Rank.covers x).choose x

theorem Schedule.value {J : Nat → X → X} (h : Schedule J) {x : X} {n : Nat}
    (hx : x ∈ᵣ L[n]) : lim J x = run J n x := by
  let m := (Rank.covers x).choose
  exact (h.stable (Rank.covers x).choose_spec (Nat.le_max_left m n)).symm.trans
    (h.stable hx (Nat.le_max_right m n))

theorem Schedule.approx {J : Nat → X → X} (h : Schedule J) : Approx (lim J) := by
  intro n
  refine ⟨run J n, h.prefixGood n, h.prefixExp n, fun _ hx => h.value hx, fun x => ?_⟩
  obtain ⟨m, hm⟩ := Rank.covers x
  rw [h.value (grow (Nat.le_max_left m n) hm)]
  exact Schedule.range (Nat.le_max_right m n) x

end Mitchell
