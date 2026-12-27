import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace AlternatingTverberg

open scoped BigOperators

abbrev HMatrix (d N : Nat) := Matrix (Fin (d+1)) (Fin N) ℝ

def homogeneous {d N : Nat} (p : Fin N → Fin d → ℝ) : HMatrix d N :=
  fun i j => Fin.cases 1 (p j) i

noncomputable def eval {d N : Nat} (A : HMatrix d N) (w : Fin (d+1) → ℝ) (i : Fin N) : ℝ :=
  ∑ j, w j * A j i

/-- All ordered maximal minors share a strict orientation. -/
def sameOrientation {d N : Nat} (A : HMatrix d N) (σ : ℝ) : Prop :=
  ∀ f : Fin (d+1) → Fin N, StrictMono f →
    0 < σ * (A.submatrix id f).det

/-- A linear form on homogeneous coordinates cannot alternate its strict
sign on d+2 ordered columns with one strict orientation. -/
theorem no_strict_alternation {d N : Nat} (A : HMatrix d N) (σ : ℝ)
    (hA : sameOrientation A σ) (w : Fin (d+1) → ℝ)
    (f : Fin (d+2) → Fin N) (hf : StrictMono f) (τ : ℝ)
    (hs : ∀ j : Fin (d+2), 0 < τ * (-1:ℝ)^(j:Nat) * eval A w (f j)) : False := by
  let M₀ : Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
    fun i j => Fin.cases 0 (fun k => A k (f j)) i
  let C : Fin (d+2) → ℝ := Fin.cases 0 w
  let M : Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
    M₀.updateRow 0 (fun j => eval A w (f j))
  have hm : (fun j => eval A w (f j)) = ∑ k, (C k) • M₀ k := by
    funext j
    simp [eval,Fin.sum_univ_succ,C,M₀,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hd : M.det = 0 := by
    unfold M
    rw [hm,Matrix.det_updateRow_sum]
    simp [C]
  have hminor (j : Fin (d+2)) :
      M.submatrix Fin.succ j.succAbove = A.submatrix id (f ∘ j.succAbove) := by
    ext i k
    change M i.succ (j.succAbove k) = A i (f (j.succAbove k))
    have hh : M i.succ = M₀ i.succ := Matrix.updateRow_ne (Fin.succ_ne_zero i)
    rw [hh]
    rfl
  have hzero : (∑ j : Fin (d+2),
      (-1:ℝ)^(j:Nat) * eval A w (f j) * (A.submatrix id (f ∘ j.succAbove)).det) = 0 := by
    rw [Matrix.det_succ_row_zero] at hd
    simpa only [hminor,show ∀ j, M 0 j = eval A w (f j) from fun j => by simp [M]] using hd
  have hp : 0 < ∑ j : Fin (d+2),
      (τ * σ) * ((-1:ℝ)^(j:Nat) * eval A w (f j) * (A.submatrix id (f ∘ j.succAbove)).det) := by
    apply Finset.sum_pos
    · intro j _
      have hb := hA (f ∘ j.succAbove) (hf.comp (Fin.strictMono_succAbove j))
      calc
        _ = (τ * (-1:ℝ)^(j:Nat) * eval A w (f j)) *
              (σ * (A.submatrix id (f ∘ j.succAbove)).det) := by ring
        _ > 0 := mul_pos (hs j) hb
    · exact Finset.univ_nonempty
  rw [← Finset.mul_sum,hzero,mul_zero] at hp
  exact (lt_irrefl 0) hp

/-- A block is successful if it contains two opposite strict signs; zero
values elsewhere are allowed. -/
def successful {r N : Nat} (g : Fin N → ℝ) (B : Fin r → Fin N) : Prop :=
  (∃ a, 0 < g (B a)) ∧ (∃ b, g (B b) < 0)

def orderedBlocks {m r N : Nat} (B : Fin m → Fin r → Fin N) : Prop :=
  ∀ i j, i < j → ∀ x y, B i x < B j y

private theorem pick_alternating {d N r : Nat} (g : Fin N → ℝ)
    (B : Fin (d+1) → Fin r → Fin N) (hB : orderedBlocks B)
    (hs : ∀ i, successful g (B i)) :
    ∃ f : Fin (d+2) → Fin N, StrictMono f ∧
      ∃ τ : ℝ, ∀ j : Fin (d+2), 0 < τ * (-1:ℝ)^(j:Nat) * g (f j) := by
  classical
  let e : Fin (d+1) := Fin.last d
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hs e
  have hxy : B e x ≠ B e y := by
    intro hh
    have he := congrArg g hh
    rw [he] at hx
    exact (lt_asymm hx hy)
  obtain ⟨p,q,ρ,hpq,hp,hq⟩ :
      ∃ p q : Fin r, ∃ ρ : ℝ, B e p < B e q ∧
        0 < ρ*g (B e p) ∧ 0 < (-ρ)*g (B e q) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,y,1,h,by simpa using hx, by simpa using neg_pos.mpr hy⟩
    · exact ⟨y,x,-1,h,by simpa using neg_pos.mpr hy,by simpa using hx⟩
  let τ := ρ * (-1:ℝ)^d
  have hsign (i : Nat) : τ*(-1:ℝ)^i = ρ ∨ τ*(-1:ℝ)^i = -ρ := by
    have hs (k : Nat) : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 := by
      induction k with
      | zero => simp
      | succ k ih => rcases ih with h | h <;> simp [pow_succ,h]
    rcases hs d with h | h <;> rcases hs i with h' | h' <;> simp [τ,h,h']
  have hsel (i : Fin d) : ∃ k, 0 < τ*(-1:ℝ)^(i:Nat)*g (B i.castSucc k) := by
    rcases hsign (i:Nat) with h | h
    · by_cases hh : 0 < ρ
      · obtain ⟨a,ha⟩ := (hs i.castSucc).1
        exact ⟨a,by rw [h]; exact mul_pos hh ha⟩
      · have hr : ρ < 0 := by
          have hnon : ρ ≠ 0 := fun he => by simp [he] at hp
          exact lt_of_le_of_ne (le_of_not_gt hh) hnon
        obtain ⟨a,ha⟩ := (hs i.castSucc).2
        exact ⟨a,by rw [h]; exact mul_pos_of_neg_of_neg hr ha⟩
    · by_cases hh : 0 < -ρ
      · obtain ⟨a,ha⟩ := (hs i.castSucc).1
        exact ⟨a,by rw [h]; exact mul_pos hh ha⟩
      · have hr : -ρ < 0 := by
          have hnon : -ρ ≠ 0 := fun he => by simp [he] at hq
          exact lt_of_le_of_ne (le_of_not_gt hh) hnon
        obtain ⟨a,ha⟩ := (hs i.castSucc).2
        exact ⟨a,by rw [h]; exact mul_pos_of_neg_of_neg hr ha⟩
  choose sel hsel using hsel
  let f₀ : Fin (d+1) → Fin N := Fin.lastCases (B e p) (fun i => B i.castSucc (sel i))
  let f : Fin (d+2) → Fin N := Fin.lastCases (B e q) f₀
  have hcast₀ (i : Fin d) : f₀ i.castSucc = B i.castSucc (sel i) := Fin.lastCases_castSucc ..
  have hlast₀ : f₀ (Fin.last d) = B e p := Fin.lastCases_last ..
  have hcast (i : Fin (d+1)) : f i.castSucc = f₀ i := Fin.lastCases_castSucc ..
  have hlast : f (Fin.last (d+1)) = B e q := Fin.lastCases_last ..
  refine ⟨f,?_,τ,?_⟩
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i =>
        rw [hcast,hlast]
        induction i using Fin.lastCases with
        | last => exact hlast₀ ▸ hpq
        | cast i =>
          rw [hcast₀]
          exact hB _ _ (Fin.castSucc_lt_last _) _ _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i =>
        rw [hcast,hcast]
        have h' : i < j := by simpa using hij
        induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => exact (lt_irrefl _ h').elim
          | cast i => rw [hcast₀,hlast₀]; exact hB _ _ (Fin.castSucc_lt_last _) _ _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact (not_lt_of_ge (Fin.le_last _) h').elim
          | cast i => rw [hcast₀,hcast₀]; exact hB _ _ h' _ _
  · intro j
    have hpow : (-1:ℝ)^d * (-1:ℝ)^d = 1 := by
      rw [← mul_pow]
      simp
    induction j using Fin.lastCases with
    | last =>
      rw [hlast]
      change 0 < (ρ*(-1:ℝ)^d)*(-1:ℝ)^(d+1)*g (B e q)
      have he : (ρ*(-1:ℝ)^d)*(-1:ℝ)^(d+1) = -ρ := by
        rw [pow_succ]
        calc
          _ = ρ*((-1:ℝ)^d * (-1:ℝ)^d)*(-1) := by ring
          _ = _ := by rw [hpow]; ring
      rw [he]
      exact hq
    | cast j =>
      rw [hcast]
      induction j using Fin.lastCases with
      | last =>
        rw [hlast₀]
        change 0 < (ρ*(-1:ℝ)^d)*(-1:ℝ)^d*g (B e p)
        rw [mul_assoc ρ,hpow,mul_one]
        exact hp
      | cast j =>
        rw [hcast₀]
        exact hsel j

/-- Deterministic geometry endpoint: at most d of any ordered disjoint
blocks contain two opposite nonzero values of a single affine form. -/
theorem successful_blocks_card_le {d N r m : Nat} (A : HMatrix d N) (σ : ℝ)
    (hA : sameOrientation A σ) (w : Fin (d+1) → ℝ)
    (B : Fin m → Fin r → Fin N) (hB : orderedBlocks B)
    (S : Finset (Fin m)) (hs : ∀ i ∈ S, successful (eval A w) (B i)) :
    S.card ≤ d := by
  by_contra h
  have hc : d+1 ≤ S.card := by omega
  let F : Fin (d+1) → Fin m := fun i => S.orderEmbOfFin rfl (Fin.castLE hc i)
  have hF : StrictMono F := (S.orderEmbOfFin rfl).strictMono.comp (Fin.strictMono_castLE hc)
  have hm i : F i ∈ S := S.orderEmbOfFin_mem _ _
  obtain ⟨f,hf,τ,hτ⟩ := pick_alternating (eval A w) (B ∘ F)
    (fun i j hij x y => hB _ _ (hF hij) x y) (fun i => hs _ (hm i))
  exact no_strict_alternation A σ hA w f hf τ hτ

end AlternatingTverberg

#print axioms AlternatingTverberg.successful_blocks_card_le
