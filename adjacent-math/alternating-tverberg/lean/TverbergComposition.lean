import AlternationGeometry
import TverbergSeparation

namespace AlternatingTverberg

open scoped BigOperators Classical

def rainbowBlocks {r m N : ℕ} (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N) : Prop :=
  ∀ b j, c (B b j) = j

noncomputable def cyclicColor {r N : ℕ} (hr : 0 < r) (i : Fin N) : Fin r :=
  ⟨i.val % r, Nat.mod_lt _ hr⟩

def cyclicBlocks {r m N : ℕ} (h : m * r ≤ N) (b : Fin m) (j : Fin r) : Fin N :=
  ⟨b.val * r + j.val, by
    calc
      b.val * r + j.val < b.val * r + r := Nat.add_lt_add_left j.isLt _
      _ = (b.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * r := Nat.mul_le_mul_right _ b.isLt
      _ ≤ N := h⟩

theorem cyclicBlocks_ordered {r m N : ℕ} (h : m * r ≤ N) :
    orderedBlocks (cyclicBlocks h) := by
  intro i j hij x y
  change i.val * r + x.val < j.val * r + y.val
  calc
    i.val * r + x.val < i.val * r + r := Nat.add_lt_add_left x.isLt _
    _ = (i.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ j.val * r := Nat.mul_le_mul_right r hij
    _ ≤ j.val * r + y.val := Nat.le_add_right _ _

theorem cyclicBlocks_rainbow {r m N : ℕ} (hr : 0 < r) (h : m * r ≤ N) :
    rainbowBlocks (cyclicColor hr) (cyclicBlocks h) := by
  intro b j
  apply Fin.ext
  simp [cyclicColor, cyclicBlocks, Nat.add_mod, Nat.mod_eq_of_lt j.isLt]

noncomputable def blend {r h : ℕ} (a : Fin r → Fin h → ℝ) (X : Fin r → ℝ) : Fin h → ℝ :=
  fun k => ∑ j, X j * a j k

theorem eval_blend {r d N : ℕ} (A : HMatrix d N) (a : Fin r → Fin (d+1) → ℝ)
    (X : Fin r → ℝ) (i : Fin N) :
    eval A (blend a X) i = ∑ j, X j * eval A (a j) i := by
  unfold eval blend
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

noncomputable def rowSize {r N : ℕ} (v : Fin N → Fin r → ℝ) (i : Fin N) : ℝ :=
  ∑ j, |v i j|

noncomputable def normalizedRows {r N : ℕ} (v : Fin N → Fin r → ℝ) :
    Fin N → Fin r → ℝ := fun i j => v i j / rowSize v i

theorem rowSize_pos {r N : ℕ} (v : Fin N → Fin r → ℝ) (c : Fin N → Fin r)
    (hp : ∀ i, 0 < v i (c i)) (i : Fin N) : 0 < rowSize v i := by
  exact lt_of_lt_of_le (abs_pos.mpr (ne_of_gt (hp i)))
    (Finset.single_le_sum (f := fun j => |v i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ (c i)))

theorem normalizedRows_properties {r N : ℕ} (v : Fin N → Fin r → ℝ) (c : Fin N → Fin r)
    (hp : ∀ i, 0 < v i (c i)) (hs : ∀ i, ∑ j, v i j = 0) (i : Fin N) :
    (∑ j, normalizedRows v i j) = 0 ∧ (∑ j, |normalizedRows v i j|) = 1 ∧
      0 < normalizedRows v i (c i) := by
  have h := rowSize_pos v c hp i
  refine ⟨?_, ?_, div_pos (hp i) h⟩
  · simp_rw [normalizedRows,  div_eq_mul_inv, ← Finset.sum_mul, hs i, zero_mul]
  · simp_rw [normalizedRows, abs_div, abs_of_pos h,  div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt h)

noncomputable def dotRows {r N : ℕ} (v : Fin N → Fin r → ℝ) (X : Fin r → ℝ) (i : Fin N) : ℝ :=
  ∑ j, X j * v i j

theorem normalized_success_iff {r N : ℕ} (v : Fin N → Fin r → ℝ) (c : Fin N → Fin r)
    (hp : ∀ i, 0 < v i (c i)) (X : Fin r → ℝ) (B : Fin r → Fin N) :
    successful (dotRows (normalizedRows v) X) B ↔ successful (dotRows v X) B := by
  have h (i : Fin N) : dotRows (normalizedRows v) X i = dotRows v X i / rowSize v i := by
    simp_rw [dotRows, normalizedRows, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  unfold successful
  simp_rw [h]
  constructor
  · rintro ⟨⟨a, ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a, (div_pos_iff_of_pos_right (rowSize_pos v c hp _)).mp ha⟩,
      ⟨b, (div_neg_iff.mp hb).elim (fun h => ((not_lt_of_ge (rowSize_pos v c hp _).le) h.2).elim) And.left⟩⟩
  · rintro ⟨⟨a, ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a, div_pos ha (rowSize_pos v c hp _)⟩,
      ⟨b, div_neg_of_neg_of_pos hb (rowSize_pos v c hp _)⟩⟩

/-- A pointwise budget for successful blocks also bounds their total expected number. -/
theorem sum_block_success_le {Ω : Type*} [Fintype Ω] {m d : ℕ}
    (μ : Ω → ℝ) (hn : ∀ ω, 0 ≤ μ ω) (hμ : ∑ ω, μ ω = 1)
    (E : Ω → Fin m → Prop) [DecidableRel E]
    (hd : ∀ ω, (Finset.univ.filter (E ω)).card ≤ d) :
    (∑ b, ∑ ω, if E ω b then μ ω else 0) ≤ d := by
  rw [Finset.sum_comm]
  calc
    (∑ ω, ∑ b, if E ω b then μ ω else 0)
        = ∑ ω, ((Finset.univ.filter (E ω)).card : ℝ) * μ ω := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [← Finset.sum_filter]
          simp
    _ ≤ ∑ ω, (d : ℝ) * μ ω := by
        exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hd ω) (hn ω)
    _ = d := by rw [← Finset.mul_sum, hμ, mul_one]

/-- The remaining probabilistic hypothesis, shared across all blocks. -/
def UniformBlockLaw : Prop :=
  ∀ {r m N : ℕ}, 0 < r → ∀ (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N),
    rainbowBlocks c B → ∀ (u : Fin N → Fin r → ℝ),
    (∀ i, (∑ j, u i j) = 0) → (∀ i, (∑ j, |u i j|) = 1) →
    (∀ i, 0 < u i (c i)) →
    ∃ M : ℕ, ∃ μ : Fin M → ℝ, ∃ X : Fin M → Fin r → ℝ,
      (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω) = 1 ∧
      ∀ b, 1/32 < ∑ ω, if successful (dotRows u (X ω)) (B b) then μ ω else 0

theorem common_point_with_block_law (law : UniformBlockLaw)
    {r d m N : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N)
    (ho : orderedBlocks B) (hc : rainbowBlocks c B) (hm : 32*d ≤ m) :
    CommonPoint x c := by
  classical
  by_contra hno
  obtain ⟨a, ha, hp⟩ := (finite_separation_iff hr x c).mp hno
  let v : Fin N → Fin r → ℝ := fun i j => eval (homogeneous x) (a j) i
  have hpv (i : Fin N) : 0 < v i (c i) := hp i
  have hsv (i : Fin N) : ∑ j, v i j = 0 := by
    change (∑ j, ∑ k, a j k * (homogeneous x) k i) = 0
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ha, zero_mul]
    exact Finset.sum_const_zero
  have hn i := normalizedRows_properties v c hpv hsv i
  obtain ⟨M, μ, X, hnμ, hμ, hl⟩ :=
    law hr c B hc (normalizedRows v) (fun i => (hn i).1) (fun i => (hn i).2.1) (fun i => (hn i).2.2)
  let E (ω : Fin M) (b : Fin m) := successful (dotRows (normalizedRows v) (X ω)) (B b)
  have hcard (ω : Fin M) : (Finset.univ.filter (E ω)).card ≤ d := by
    apply successful_blocks_card_le (homogeneous x) σ hx (blend a (X ω)) B ho
    intro b hb
    have ht := (normalized_success_iff v c hpv (X ω) (B b)).mp (Finset.mem_filter.mp hb).2
    have he : eval (homogeneous x) (blend a (X ω)) = dotRows v (X ω) := by
      funext i
      exact eval_blend _ _ _ _
    rw [he]
    exact ht
  have hu := sum_block_success_le μ hnμ hμ E hcard
  have hmpos : 0 < m := by omega
  have hl' : (m : ℝ) * (1/32) < ∑ b, ∑ ω, if E ω b then μ ω else 0 := by
    simpa using (Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin m)))
      (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩)
      (fun b _ => hl b))
  have hmd : (32 : ℝ) * d ≤ m := by exact_mod_cast hm
  linarith

theorem alternating_common_point_with_block_law (law : UniformBlockLaw)
    {r d N : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (hN : (32*d)*r ≤ N) : CommonPoint x (cyclicColor hr) :=
  common_point_with_block_law law hr hd x σ hx (cyclicColor hr) (cyclicBlocks hN)
    (cyclicBlocks_ordered hN) (cyclicBlocks_rainbow hr hN) (Nat.le_refl _)

#print axioms alternating_common_point_with_block_law

end AlternatingTverberg
