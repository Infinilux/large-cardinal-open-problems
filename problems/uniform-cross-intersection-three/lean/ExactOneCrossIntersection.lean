/-
Uniformly cross-intersecting families, intersection size `ℓ = 1`:
the exact maximum of `|𝒜| * |ℬ|`.

Source: `problems/uniform-cross-intersection-three/paper/ExactThreeCrossIntersection.md`
in Infinilux/xiaoti-kuangzuo.  That note proves, for `ℓ ∈ {1,2,3}` and
`n ≥ ℓ`, that the maximum product is `2^(n-r) * C(r,ℓ)` with
`r = min(n, 2ℓ)`, together with a classification of all extremal pairs.

Scope of this file: only the `ℓ = 1` maximum value, which separates cleanly
from the `ℓ = 3` framework.  For `n ≥ 1` the formula gives `2^(n-1)`.
We prove the upper bound by the affine-hull dimension argument of §1 of the
source (specialised to `ℓ = 1`, where no discrete gap lemma is needed):
with `d, e` the dimensions of the direction spaces of the two families,
orthogonality gives `d + e ≤ n - 1`, and a Boolean family in an affine hull
of dimension `d` has at most `2^d` members (proved here by splitting on a
coordinate).  Sharpness is shown by the extremal pair
`𝒜 = {A : i₀ ∈ A}`, `ℬ = {{i₀}}`.

Not formalised: the classification of all extremal pairs (the block template
of §3 of the source, including the two exceptional `ℓ = 1` block shapes),
and the cases `ℓ = 2, 3`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open Finset Submodule

namespace ExactOneCrossIntersection

variable {n : ℕ}

/-- Characteristic vector of a subset of `Fin n`. -/
def vec (S : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ S then 1 else 0

/-- Standard dot product on `Fin n → ℝ`. -/
def dot (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

theorem dot_vec_vec (A B : Finset (Fin n)) : dot (vec A) (vec B) = (A ∩ B).card := by
  unfold dot vec
  have hterm : ∀ i : Fin n, (if i ∈ A then (1:ℝ) else 0) * (if i ∈ B then 1 else 0)
      = if i ∈ A ∩ B then 1 else 0 := by
    intro i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_boole]
  norm_cast
  congr 1
  ext j
  simp

theorem dot_add_left (x y z : Fin n → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_sub_left (x y z : Fin n → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_add_right (x y z : Fin n → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_right (x y z : Fin n → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_left (r : ℝ) (x y : Fin n → ℝ) : dot (r • x) y = r * dot x y := by
  simp [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot_smul_right (r : ℝ) (x y : Fin n → ℝ) : dot x (r • y) = r * dot x y := by
  simp [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_zero_left (y : Fin n → ℝ) : dot 0 y = 0 := by simp [dot]
theorem dot_zero_right (x : Fin n → ℝ) : dot x 0 = 0 := by simp [dot]

theorem eq_zero_of_dot_self_eq_zero {x : Fin n → ℝ} (h : dot x x = 0) : x = 0 := by
  funext i
  have hsum : ∑ j, x j * x j = 0 := h
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j))).mp hsum i (Finset.mem_univ i)
  simp [Pi.zero_apply, mul_self_eq_zero] at this ⊢
  exact this

/-- Direction space of a family, based at `a₀`. -/
def dirSpace (𝒜 : Finset (Finset (Fin n))) (a₀ : Finset (Fin n)) :
    Submodule ℝ (Fin n → ℝ) :=
  span ℝ {x | ∃ a ∈ 𝒜, x = vec a - vec a₀}

/-- A Boolean family in an affine hull of dimension `d` has at most `2^d`
members.  Proof by splitting on a coordinate where the family is not
constant; each half lies in a hyperplane section of the direction space. -/
theorem card_le_two_pow_finrank_dirSpace :
    ∀ d : ℕ, ∀ (𝒜 : Finset (Finset (Fin n))) (a₀ : Finset (Fin n)), a₀ ∈ 𝒜 →
      Module.finrank ℝ (dirSpace 𝒜 a₀) = d → 𝒜.card ≤ 2 ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro 𝒜 a₀ ha₀ hd
    by_cases hconst : ∀ a ∈ 𝒜, a = a₀
    · have : 𝒜 ⊆ {a₀} := fun a ha => Finset.mem_singleton.mpr (hconst a ha)
      calc 𝒜.card ≤ ({a₀} : Finset (Finset (Fin n))).card := Finset.card_le_card this
        _ = 1 := Finset.card_singleton a₀
        _ ≤ 2 ^ d := Nat.one_le_two_pow
    · push Not at hconst
      obtain ⟨a₁, ha₁, hne⟩ := hconst
      obtain ⟨i, hi⟩ : ∃ i, (i ∈ a₁ ∧ i ∉ a₀) ∨ (i ∈ a₀ ∧ i ∉ a₁) := by
        by_contra h
        push Not at h
        exact hne (Finset.ext fun i => by
          have := h i
          tauto)
      set 𝒜₀ := 𝒜.filter (fun a => i ∉ a) with h𝒜₀
      set 𝒜₁ := 𝒜.filter (fun a => i ∈ a) with h𝒜₁
      have hcard : 𝒜.card = 𝒜₀.card + 𝒜₁.card := by
        rw [h𝒜₀, h𝒜₁]
        exact (Finset.card_filter_add_card_filter_not
          (s := 𝒜) (p := fun a => i ∈ a)).symm.trans (add_comm _ _)
      -- Each half has direction dimension `< d`.
      have key : ∀ (𝒞 : Finset (Finset (Fin n))) (c : Finset (Fin n)), c ∈ 𝒞 →
          (∀ a ∈ 𝒞, a ∈ 𝒜) → (∀ a ∈ 𝒞, (i ∈ a) ↔ (i ∈ c)) →
          𝒞.card ≤ 2 ^ (d - 1) := by
        intro 𝒞 c hc hsub hmem
        have hle : dirSpace 𝒞 c ≤ dirSpace 𝒜 a₀ ⊓ LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
          rw [dirSpace, span_le]
          rintro x ⟨a, ha, rfl⟩
          constructor
          · have h1 : vec a - vec a₀ ∈ dirSpace 𝒜 a₀ :=
              subset_span ⟨a, hsub a ha, rfl⟩
            have h2 : vec c - vec a₀ ∈ dirSpace 𝒜 a₀ :=
              subset_span ⟨c, hsub c hc, rfl⟩
            have : vec a - vec c = (vec a - vec a₀) - (vec c - vec a₀) := by abel
            rw [this]
            exact Submodule.sub_mem _ h1 h2
          · show (LinearMap.proj i) (vec a - vec c) = 0
            simp only [LinearMap.proj_apply, Pi.sub_apply]
            have : vec a i = vec c i := by
              unfold vec
              rw [if_congr (hmem a ha) rfl rfl]
            rw [this, sub_self]
        have hlt : dirSpace 𝒜 a₀ ⊓ LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) < dirSpace 𝒜 a₀ := by
          refine lt_of_le_of_ne inf_le_left (fun heq => ?_)
          have hmemU : vec a₁ - vec a₀ ∈ dirSpace 𝒜 a₀ :=
            subset_span ⟨a₁, ha₁, rfl⟩
          have hker : vec a₁ - vec a₀ ∈ LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
            have : vec a₁ - vec a₀ ∈ dirSpace 𝒜 a₀ ⊓ LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
              rw [heq]; exact hmemU
            exact this.2
          simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply] at hker
          unfold vec at hker
          rcases hi with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> simp [h1, h0] at hker
        have hfin : Module.finrank ℝ (dirSpace 𝒞 c) < d := by
          calc Module.finrank ℝ (dirSpace 𝒞 c)
              ≤ Module.finrank ℝ ↥(dirSpace 𝒜 a₀ ⊓ LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) :=
                Submodule.finrank_mono hle
            _ < Module.finrank ℝ (dirSpace 𝒜 a₀) := Submodule.finrank_lt_finrank_of_lt hlt
            _ = d := hd
        calc 𝒞.card ≤ 2 ^ Module.finrank ℝ (dirSpace 𝒞 c) :=
              ih _ hfin 𝒞 c hc rfl
          _ ≤ 2 ^ (d - 1) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.le_sub_one_of_lt hfin)
      have hdpos : 0 < d := by
        by_contra h
        interval_cases d
        · -- `d = 0` contradicts the existence of `a₁ ≠ a₀` via `key` applied
          -- to a half; simpler: the direction space contains a nonzero vector.
          have hmemU : vec a₁ - vec a₀ ∈ dirSpace 𝒜 a₀ :=
            subset_span ⟨a₁, ha₁, rfl⟩
          have hne' : vec a₁ - vec a₀ ≠ 0 := by
            intro hzero
            apply hne
            ext j
            have := congrFun hzero j
            simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
            unfold vec at this
            by_cases hj : j ∈ a₁ <;> by_cases hj0 : j ∈ a₀ <;> simp [hj, hj0] at this ⊢
          have : Module.finrank ℝ (dirSpace 𝒜 a₀) ≠ 0 := by
            intro h0
            rw [Submodule.finrank_eq_zero] at h0
            rw [h0] at hmemU
            exact hne' ((Submodule.mem_bot ℝ).mp hmemU)
          exact this hd
      have h0 : 𝒜₀.card ≤ 2 ^ (d - 1) := by
        rcases hi with ⟨-, hi0⟩ | ⟨-, hi0⟩
        · exact key 𝒜₀ a₀ (Finset.mem_filter.mpr ⟨ha₀, hi0⟩)
            (fun a ha => (Finset.mem_filter.mp ha).1)
            (fun a ha => by
              have := (Finset.mem_filter.mp ha).2
              simp [this, hi0])
        · exact key 𝒜₀ a₁ (Finset.mem_filter.mpr ⟨ha₁, hi0⟩)
            (fun a ha => (Finset.mem_filter.mp ha).1)
            (fun a ha => by
              have := (Finset.mem_filter.mp ha).2
              simp [this, hi0])
      have h1 : 𝒜₁.card ≤ 2 ^ (d - 1) := by
        rcases hi with ⟨hi1, -⟩ | ⟨hi1, -⟩
        · exact key 𝒜₁ a₁ (Finset.mem_filter.mpr ⟨ha₁, hi1⟩)
            (fun a ha => (Finset.mem_filter.mp ha).1)
            (fun a ha => by
              have := (Finset.mem_filter.mp ha).2
              simp [this, hi1])
        · exact key 𝒜₁ a₀ (Finset.mem_filter.mpr ⟨ha₀, hi1⟩)
            (fun a ha => (Finset.mem_filter.mp ha).1)
            (fun a ha => by
              have := (Finset.mem_filter.mp ha).2
              simp [this, hi1])
      calc 𝒜.card = 𝒜₀.card + 𝒜₁.card := hcard
        _ ≤ 2 ^ (d - 1) + 2 ^ (d - 1) := Nat.add_le_add h0 h1
        _ = 2 ^ d := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hdpos)
            simp [pow_succ]
            ring

/-- Upper bound for `ℓ = 1`: if every `A ∈ 𝒜`, `B ∈ ℬ` meet in exactly one
point, then `|𝒜| * |ℬ| ≤ 2^(n-1)`. -/
theorem card_mul_card_le (𝒜 ℬ : Finset (Finset (Fin n)))
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).card = 1) :
    𝒜.card * ℬ.card ≤ 2 ^ (n - 1) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  rcases ℬ.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  have hdot : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, dot (vec A) (vec B) = 1 := by
    intro A hA B hB
    rw [dot_vec_vec, h A hA B hB]
    norm_num
  set U := dirSpace 𝒜 a₀ with hU
  set W := dirSpace ℬ b₀ with hW
  -- Orthogonality: every `u ∈ U` is orthogonal to `vec b₀` and to every `w ∈ W`.
  have hortho : ∀ u ∈ U, dot u (vec b₀) = 0 ∧ ∀ w ∈ W, dot u w = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      constructor
      · rw [dot_sub_left, hdot a ha b₀ hb₀, hdot a₀ ha₀ b₀ hb₀, sub_self]
      · intro w hw
        induction hw using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, hb, rfl⟩ := hy
          rw [dot_sub_left, dot_sub_right, dot_sub_right,
            hdot a ha b hb, hdot a ha b₀ hb₀, hdot a₀ ha₀ b hb, hdot a₀ ha₀ b₀ hb₀]
          norm_num
        | zero => exact dot_zero_right _
        | add y z _ _ ihy ihz => rw [dot_add_right, ihy, ihz, add_zero]
        | smul r y _ ihy => rw [dot_smul_right, ihy, mul_zero]
    | zero => exact ⟨dot_zero_left _, fun w _ => dot_zero_left w⟩
    | add x y _ _ ihx ihy =>
      refine ⟨by rw [dot_add_left, ihx.1, ihy.1, add_zero], fun w hw => ?_⟩
      rw [dot_add_left, ihx.2 w hw, ihy.2 w hw, add_zero]
    | smul r x _ ihx =>
      refine ⟨by rw [dot_smul_left, ihx.1, mul_zero], fun w hw => ?_⟩
      rw [dot_smul_left, ihx.2 w hw, mul_zero]
  -- `vec b₀ ∉ W`, since `vec a₀` is orthogonal to `W` but not to `vec b₀`.
  have hb₀W : vec b₀ ∉ W := by
    intro hmem
    have horth : ∀ w ∈ W, dot (vec a₀) w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        rw [dot_sub_right, hdot a₀ ha₀ b hb, hdot a₀ ha₀ b₀ hb₀, sub_self]
      | zero => exact dot_zero_right _
      | add y z _ _ ihy ihz => rw [dot_add_right, ihy, ihz, add_zero]
      | smul r y _ ihy => rw [dot_smul_right, ihy, mul_zero]
    have horth' := horth (vec b₀) hmem
    rw [hdot a₀ ha₀ b₀ hb₀] at horth'
    norm_num at horth'
  set V := W ⊔ span ℝ {vec b₀} with hV
  have hUV : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxU : x ∈ U := hx.1
    have hxV : x ∈ V := hx.2
    obtain ⟨w, hw, t, ht, hsum⟩ := Submodule.mem_sup.mp hxV
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ht
    have : dot x x = 0 := by
      calc dot x x = dot x (w + t) := by rw [hsum]
        _ = dot x w + r * dot x (vec b₀) := by
            rw [dot_add_right, ← hr, dot_smul_right]
        _ = 0 := by rw [(hortho x hxU).2 w hw, (hortho x hxU).1]; simp
    rw [eq_zero_of_dot_self_eq_zero this]
    exact Submodule.zero_mem _
  have hWV : W ⊓ span ℝ {vec b₀} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx.2
    by_cases hr0 : r = 0
    · rw [← hr, hr0]
      simp
    · exfalso
      apply hb₀W
      have : vec b₀ = r⁻¹ • x := by
        rw [← hr]
        simp [smul_smul, hr0]
      rw [this]
      exact Submodule.smul_mem _ _ hx.1
  have hb₀ne : vec b₀ ≠ 0 := by
    intro hzero
    have := hdot a₀ ha₀ b₀ hb₀
    rw [hzero, dot_zero_right] at this
    norm_num at this
  -- Dimension count: `d + (e + 1) ≤ n`.
  have hdimV : Module.finrank ℝ V = Module.finrank ℝ W + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (span ℝ {vec b₀})
    rw [hWV, finrank_bot, finrank_span_singleton hb₀ne] at h
    omega
  have hdim : Module.finrank ℝ U + Module.finrank ℝ W + 1 ≤ n := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hUV, finrank_bot, hdimV] at h
    have hle : Module.finrank ℝ ↥(U ⊔ V) ≤ n := by
      calc Module.finrank ℝ ↥(U ⊔ V) ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
        _ = n := by simp [Module.finrank_fintype_fun_eq_card]
    omega
  have h𝒜 : 𝒜.card ≤ 2 ^ Module.finrank ℝ U :=
    card_le_two_pow_finrank_dirSpace _ 𝒜 a₀ ha₀ rfl
  have hℬ : ℬ.card ≤ 2 ^ Module.finrank ℝ W :=
    card_le_two_pow_finrank_dirSpace _ ℬ b₀ hb₀ rfl
  calc 𝒜.card * ℬ.card ≤ 2 ^ Module.finrank ℝ U * 2 ^ Module.finrank ℝ W :=
        Nat.mul_le_mul h𝒜 hℬ
    _ = 2 ^ (Module.finrank ℝ U + Module.finrank ℝ W) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (n - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Sharpness: for `n ≥ 1` the bound `2^(n-1)` is attained, e.g. by
`𝒜 = {A : i₀ ∈ A}` and `ℬ = {{i₀}}`. -/
theorem exists_extremal (hn : 0 < n) :
    ∃ 𝒜 ℬ : Finset (Finset (Fin n)),
      (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).card = 1) ∧ 𝒜.card * ℬ.card = 2 ^ (n - 1) := by
  obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨(Finset.univ.erase i₀).powerset.image (insert i₀), {{i₀}}, ?_, ?_⟩
  · intro A hA B hB
    simp only [Finset.mem_singleton] at hB
    subst hB
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hA
    have : insert i₀ s ∩ {i₀} = {i₀} := by
      ext j
      simp
    rw [this, Finset.card_singleton]
  · have hinj : Set.InjOn (insert i₀) ((Finset.univ.erase i₀).powerset : Set (Finset (Fin n))) := by
      intro s hs t ht hst
      simp only [Finset.coe_powerset, Set.mem_setOf_eq] at hs ht
      have hs' : i₀ ∉ s := fun h => by
        have := hs h
        simp at this
      have ht' : i₀ ∉ t := fun h => by
        have := ht h
        simp at this
      have := congrArg (fun u => u.erase i₀) hst
      simpa [Finset.erase_insert hs', Finset.erase_insert ht'] using this
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton, mul_one]

/-- The exact maximum for `ℓ = 1`, `n ≥ 1`: `P₁(n) = 2^(n-1)`, as the
greatest element of the set of attainable products. -/
theorem isGreatest_max_product (hn : 0 < n) :
    IsGreatest {m | ∃ 𝒜 ℬ : Finset (Finset (Fin n)),
      (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).card = 1) ∧ 𝒜.card * ℬ.card = m}
      (2 ^ (n - 1)) := by
  constructor
  · obtain ⟨𝒜, ℬ, h, hcard⟩ := exists_extremal hn
    exact ⟨𝒜, ℬ, h, hcard⟩
  · rintro m ⟨𝒜, ℬ, h, rfl⟩
    exact card_mul_card_le 𝒜 ℬ h

end ExactOneCrossIntersection
