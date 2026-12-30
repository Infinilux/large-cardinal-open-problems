import Mitchell.Answer

/-!
# A Cantor family in every bounded neighbourhood

The bits are repeated in disjoint cofinal sets of slots. An entire
initial rank of a prescribed rank-to-rank map can be kept unchanged.
-/
namespace Mitchell
open Slots
universe u

abbrev Branch := Nat → Bool

namespace Branch

def bit (b : Bool) : Nat := if b then 1 else 0

def spot (N k t : Nat) (b : Bool) : Nat := N + 1 + 2 * cell k t + bit b

theorem spot_inj {N k t a v : Nat} {b c : Bool}
    (h : spot N k t b = spot N a v c) : k = a ∧ t = v ∧ b = c := by
  cases b <;> cases c <;> simp only [spot, bit, Bool.false_eq_true, ↓reduceIte] at h
  all_goals first | omega | exact ⟨(cell_inj (by omega : cell k t = cell a v)).1,
    (cell_inj (by omega : cell k t = cell a v)).2, rfl⟩

theorem large (N k t : Nat) (b : Bool) :
    N < spot N k t b ∧ k < spot N k t b ∧ t < spot N k t b := by
  have := cell_high k t
  have hk : k ≤ cell k t := Nat.le_add_left _ _
  unfold spot
  omega

def mask (N : Nat) (x : Branch) : Mask := fun i => ∃ k t, i = spot N k t (x k)

theorem far {N i : Nat} {x : Branch} (h : mask N x i) : N < i := by
  obtain ⟨k,t,rfl⟩ := h
  exact (large ..).1

theorem zero_out (N : Nat) (x : Branch) : ¬ mask N x 0 :=
  fun h => Nat.not_lt_zero _ (far h)

theorem hits (N k t : Nat) (x y : Branch) :
    mask N x (spot N k t (y k)) ↔ x k = y k := by
  constructor
  · rintro ⟨a,v,h⟩
    obtain ⟨rfl,_,e⟩ := spot_inj h
    exact e.symm
  · intro h
    exact ⟨k,t,by rw [h]⟩

theorem many (N : Nat) (x : Branch) (n : Nat) : ∃ i, n < i ∧ mask N x i :=
  ⟨spot N 0 n (x 0), (large ..).2.2, 0,n,rfl⟩

theorem separate (N : Nat) {x y : Branch} (hne : x ≠ y) (n : Nat) :
    ∃ i, n < i ∧ mask N y i ∧ ¬ mask N x i := by
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := Classical.byContradiction fun e =>
    hne (funext fun k => Classical.byContradiction fun h => e ⟨k,h⟩)
  exact ⟨spot N k n (y k), (large ..).2.2, ⟨k,n,rfl⟩, fun h => hk ((hits N k n x y).mp h)⟩

theorem finite_bits {m : Nat} {x y : Branch} (N : Nat)
    (h : ∀ k, k < m → x k = y k) {i} (hi : i < m) :
    mask N x i ↔ mask N y i := by
  constructor
  · rintro ⟨k,t,rfl⟩
    exact (hits N k t y x).mpr (h k (Nat.lt_trans (large ..).2.1 hi)).symm
  · rintro ⟨k,t,rfl⟩
    exact (hits N k t x y).mpr (h k (Nat.lt_trans (large ..).2.1 hi))

end Branch

namespace Start
variable {X : Type u} [Rank X] {j : X → X} (hj : Start j)
include hj

theorem part_eq {S T : Mask} (n : Nat) (h : ∀ i, i < n → (S i ↔ T i)) :
    part j S n = part j T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have he := h n (Nat.lt_succ_self _)
    by_cases hs : S n
    · rw [hj.insert S n hs, hj.insert T n (he.mp hs), prev]
    · have ht := mt he.mpr hs
      change part j S n ∘ factors j S S n = part j T n ∘ factors j T T n
      rw [factors, factors, ite_eq_right hs, ite_eq_right ht, prev]

theorem prod_eq {S T : Mask} (n : Nat) (h : ∀ i, i < n → (S i ↔ T i)) {z : X}
    (hz : z ∈ᵣ L[n]) : prod j S z = prod j T z := by
  have step (A : Mask) : prod j A z = part j A n z :=
    hj.stop A A n z (by
      intro i hi _
      exact grow (by have := index_low A i; omega) hz)
  rw [step S,step T,hj.part_eq n h]

theorem delay (N : Nat) (x : Branch) :
    Fixed (prod j (Branch.mask N x)) (N+1) := by
  intro z hz
  exact hj.stop _ _ 0 z (by
    intro i _ h
    have := Branch.far h
    have := index_low (Branch.mask N x) i
    exact grow (by omega) hz)

theorem agrees (N : Nat) (x : Branch) {z : X} (hz : z ∈ᵣ L[N]) :
    anchor j (Branch.mask N x) 0 z = j z := by
  let S := Branch.mask N x
  have h := hj.delay N x
  have h₁ : prod j S z = z := h z (grow (Nat.le_succ _) hz)
  have h₂ : prod j S (j z) = j z := h (j z) (by rw [← hj.shift N]; exact hj.mem.mpr hz)
  change (prod j S ⋆ j) z = j z
  exact (congrArg (prod j S ⋆ j) h₁.symm).trans
    ((braid (hj.prodGood S).toMap hj.toElementary z).trans h₂)

theorem local_bits (N n : Nat) :
    ∃ m : Nat, ∀ x y : Branch, (∀ k, k < m → x k = y k) →
      ∀ z, z ∈ᵣ L[n] → anchor j (Branch.mask N x) 0 z = anchor j (Branch.mask N y) 0 z := by
  obtain ⟨F, hF⟩ := graph_on hj.toElementary L[n]
  obtain ⟨m,hm⟩ := Rank.covers F
  refine ⟨m,fun x y h z hz => ?_⟩
  have eval (A : Mask) : anchor j A 0 z = prod j A F •ᵣ z :=
    applies (hj.prodGood A).toMap hj.toElementary hF z ((hj.schedule A A).approx.expands n z hz)
  rw [eval, eval, hj.prod_eq m (fun _ hi => Branch.finite_bits N h hi) hm]

end Start
end Mitchell

namespace Mitchell
open V
universe u

/-- The usual bounded-rank topology on restrictions to V_λ.
The first implication gives continuity. The second reads a bit by
evaluating at a single input, independently of the branch. -/
structure CantorFamily {lam : V.{u}} (E : Branch → RankExtender lam) : Prop where
  distinct : Function.Injective (fun x => (E x).code)
  antichain (x y) : ¬ (E x).Mitchell (E y)
  continuous (α) : α ∈ᵥ lam → ∃ m : Nat, ∀ x y : Branch, (∀ k, k < m → x k = y k) →
    ∀ z, z ∈ᵥ stage α → J (E x).good z = J (E y).good z
  decode (k : Nat) : ∃ z, z ∈ᵥ stage lam ∧ ∀ x y, J (E x).good z = J (E y).good z → x k = y k

namespace I2
variable {j : V.{u} → V.{u}} {M} {κ lam : V.{u}} (H : I2 j M κ lam)

noncomputable def branch (N : Nat) (x : Branch) : RankExtender lam where
  A := H.ladder
  height := rfl
  f := anchor H.embedding.restrict (Branch.mask N x) 0
  good := H.start.anchorGood _ _
  crit := κ
  rankToRank := H.ladder.J_i2 (H.start.anchorGood _ _) H.ordinal
    (H.start.critical (Branch.zero_out N x)) (H.start.anchorOrbit (Branch.zero_out N x))

theorem branch_eval (N : Nat) (x : Branch) (z : H.ladder.Carrier) :
    J (H.branch N x).good (H.ladder.inc z) =
      H.ladder.inc (anchor H.embedding.restrict (Branch.mask N x) 0 z) :=
  H.ladder.J_inc (H.start.anchorGood _ _) z

theorem branch_agrees (N : Nat) (x : Branch) (z : V) (hz : z ∈ᵥ H.ladder.level N) :
    J (H.branch N x).good z = j z := by
  obtain ⟨v,rfl⟩ := H.ladder.exists_inc (H.ladder.level_sub _ _ hz)
  have hv : v ∈ᵣ L[N] := by
    change H.ladder.inc v ∈ᵥ H.ladder.inc L[N]
    rwa [H.ladder.inc_level]
  rw [H.branch_eval, H.start.agrees N x hv, H.embedding.action]
  rfl

theorem branch_continuous (N : Nat) (α) (hα : α ∈ᵥ lam) :
    ∃ m : Nat, ∀ x y : Branch, (∀ k, k < m → x k = y k) →
      ∀ z, z ∈ᵥ stage α → J (H.branch N x).good z = J (H.branch N y).good z := by
  obtain ⟨n,hn⟩ := (H.ladder.union α).mp hα
  obtain ⟨m,hm⟩ := H.start.local_bits N n
  refine ⟨m, fun x y h z hz => ?_⟩
  have hz' := stage_mono ((H.ladder.limit n).trans _ hn) z hz
  obtain ⟨v,rfl⟩ := H.ladder.exists_inc (H.ladder.level_sub n _ hz')
  have hv : v ∈ᵣ L[n] := by
    change H.ladder.inc v ∈ᵥ H.ladder.inc L[n]
    rwa [H.ladder.inc_level]
  rw [H.branch_eval,H.branch_eval,hm x y h v hv]

theorem branch_decode (N k : Nat) :
    ∃ z, z ∈ᵥ stage lam ∧ ∀ x y, J (H.branch N x).good z = J (H.branch N y).good z → x k = y k := by
  let i := Branch.spot N k 0 true
  have hp : 0 < i := (Branch.large ..).2.2
  refine ⟨H.ladder.inc L[mark i - 1], H.ladder.inside _, fun x y e => ?_⟩
  rw [H.branch_eval,H.branch_eval,H.start.jump _ hp, H.start.jump _ hp] at e
  have he := level_eq.mp (H.ladder.inc_inj e)
  have test (w : Branch) : Branch.mask N w i ↔ w k = true :=
    Branch.hits N k 0 w (fun _ => true)
  simp only [test] at he
  cases hx : x k <;> cases hy : y k <;> first | rfl | simp [hx,hy] at he

theorem branch_injective (N : Nat) :
    Function.Injective (fun x => (H.branch N x).code) := by
  intro x y eq
  change (H.branch N x).code = (H.branch N y).code at eq
  rw [RankExtender.code_eq,RankExtender.code_eq] at eq
  have e : anchor H.embedding.restrict (Branch.mask N x) 0 =
      anchor H.embedding.restrict (Branch.mask N y) 0 :=
    ext_injective (pack_inj H.ladder.founded eq)
  funext k
  obtain ⟨z,hz,dec⟩ := H.branch_decode N k
  obtain ⟨v,rfl⟩ := H.ladder.exists_inc hz
  apply dec x y
  rw [H.branch_eval,H.branch_eval,e]

theorem branch_exclude (N : Nat) (x y : Branch) :
    ¬ (H.branch N x).Mitchell (H.branch N y) := by
  intro h
  unfold RankExtender.Mitchell at h
  rw [RankExtender.code_eq] at h
  have he := read_ext (H.branch N y).good.toElementary
    ((membership_iff H.ladder.founded (H.branch N y).good _).mp h)
  by_cases hn : x = y
  · subst x
    exact H.start.diagonal 0 (Branch.many N y) he
  · exact H.start.separated 0 0 (Branch.separate N hn) he

theorem cantor (N : Nat) : CantorFamily (H.branch N) :=
  ⟨H.branch_injective N,H.branch_exclude N,H.branch_continuous N,H.branch_decode N⟩
end I2

/-- For any fixed rank below the height of the original extender,
a Cantor family of pairwise Mitchell-incomparable extenders agrees with
its ultrapower map there, with precisely the same critical point. -/
theorem local_perfect_antichain {lam : V.{u}} (E₀ : RankExtender lam)
    (α : V.{u}) (hα : α ∈ᵥ lam) :
    ∃ E : Branch → RankExtender lam, CantorFamily E ∧
      ∀ x, (E x).crit = E₀.crit ∧ ∀ z, z ∈ᵥ stage α → J (E x).good z = J E₀.good z := by
  let H := E₀.rankToRank
  obtain ⟨n,hn⟩ := (H.ladder.union α).mp hα
  exact ⟨H.branch n,H.cantor n,fun x => ⟨rfl,fun z hz =>
    H.branch_agrees n x z (stage_mono ((H.ladder.limit n).trans _ hn) z hz)⟩⟩

end Mitchell
