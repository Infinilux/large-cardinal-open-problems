/- Peralta–Saavedra, Problem 10.1；对应 SharpMatrixModulus.md。 -/
module
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

open scoped ComplexConjugate
open ContinuousLinearMap Metric Set InnerProductSpace

namespace Mm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y
local notation "Op" => H →L[ℂ] H

private theorem mm_orth_sq {ξ y : H} (hξ : ‖ξ‖=1) (hy : ⟪ξ,y⟫=0) (u : ℂ) :
    ‖u • ξ + y‖^2 = ‖u‖^2 + ‖y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  simp [inner_smul_left,hy,norm_smul,hξ]

private theorem mm_op_sq {A : Op} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖A x‖^2 ≤ c*‖x‖^2) : ‖A‖ ≤ Real.sqrt c := by
  apply A.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have hh : ‖A x‖^2 ≤ (Real.sqrt c * ‖x‖)^2 := by
    rw [mul_pow, Real.sq_sqrt hc]; exact h x
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hh

-- 取 Hermitian 部分的最小 Rayleigh 方向。
private theorem mm_min_dir [FiniteDimensional ℂ H] [CompleteSpace H] [Nontrivial H] (A : Op) :
    ∃ ξ : H, ‖ξ‖=1 ∧
      (A+A.adjoint) ξ = ((2*(⟪ξ,A ξ⟫).re : ℝ):ℂ) • ξ ∧
      ∀ x : H, (⟪ξ,A ξ⟫).re * ‖x‖^2 ≤ (⟪x,A x⟫).re := by
  let B := A+A.adjoint
  have hB : IsSelfAdjoint B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [B, add_comm]
  have hp : ProperSpace H := FiniteDimensional.proper ℂ H
  obtain ⟨x,hx⟩ := exists_norm_eq H (zero_le_one : (0:ℝ) ≤ 1)
  have hs : (sphere (0:H) 1).Nonempty := ⟨x, by simpa using hx⟩
  obtain ⟨ξ,hξ,hm⟩ := (isCompact_sphere (0:H) 1).exists_isMinOn hs B.reApplyInnerSelf_continuous.continuousOn
  have hξ' : ‖ξ‖=1 := by simpa using hξ
  have hr (x : H) : B.reApplyInnerSelf x = 2*(⟪x,A x⟫).re := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    change (⟪A x + A.adjoint x,x⟫).re = _
    rw [inner_add_left, A.adjoint_inner_left, Complex.add_re]
    have hh := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) x (A x))
    simp only [Complex.conj_re] at hh
    linarith
  have he := hB.eq_smul_self_of_isLocalExtrOn (Or.inl (show IsMinOn B.reApplyInnerSelf
      (sphere (0:H) ‖ξ‖) ξ from hξ'.symm ▸ hm).isLocalMinOn)
  refine ⟨ξ,hξ',?_,fun y => ?_⟩
  · simpa [ContinuousLinearMap.rayleighQuotient, hξ', hr, B] using he
  · by_cases hy : y=0
    · simp [hy]
    let z := ((‖y‖:ℂ)⁻¹) • y
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hz : ‖z‖=1 := by simp [z,norm_smul, Complex.norm_real, hn]
    have hh := hm (show z ∈ sphere (0:H) 1 from by simpa using hz)
    have hq : B.rayleighQuotient z = B.rayleighQuotient y :=
      B.rayleigh_smul y (by exact_mod_cast inv_ne_zero hn)
    have hdiv : B.reApplyInnerSelf ξ ≤ B.reApplyInnerSelf y / ‖y‖^2 := by
      change B.reApplyInnerSelf z / ‖z‖^2 = B.reApplyInnerSelf y / ‖y‖^2 at hq
      rw [hz,one_pow,div_one] at hq
      exact hh.trans_eq hq
    have h := (le_div_iff₀ (sq_pos_of_ne_zero hn)).mp hdiv
    rw [hr,hr] at h
    linarith

-- Schur 修正的标量恒等式：用 d 代替 β² 后交叉项恰消去。
private theorem mm_cancel (p u q : ℂ) (d : ℝ) (hd : 0 < d) :
    ‖p*u-q‖^2 + d*‖u+(conj p/(d:ℂ))*q‖^2 =
      (‖p‖^2+d)*(‖u‖^2+‖q‖^2/d) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    add_zero]
  field_simp
  ring

private theorem mm_scalar (α : ℂ) :
    α * conj (1+α) + ((1-‖α‖^2 : ℝ):ℂ) = 1+α := by
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;>
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring


private theorem mm_split (ξ x : H) (hξ : ‖ξ‖=1) :
    ∃ u : ℂ, ∃ y : H, x=u•ξ+y ∧ ⟪ξ,y⟫=0 := by
  refine ⟨⟪ξ,x⟫, x-⟪ξ,x⟫•ξ, by abel, ?_⟩
  simp [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hξ]

/-- 恒等算子的精确反极点构造，包含非正规收缩算子。 -/
public theorem mm_identity [FiniteDimensional ℂ H] [CompleteSpace H] [Nontrivial H]
    (A : Op) (hA : ‖A‖ ≤ 1) :
    ∃ V : Op, ‖V‖=1 ∧ ‖(1:Op)-V‖=2 ∧ ‖A-V‖ ≤ Real.sqrt (4-‖(1:Op)-A‖^2) := by
  obtain ⟨ξ,hξ,heig,hmin⟩ := mm_min_dir A
  let α := ⟪ξ,A ξ⟫
  let b := A ξ-α•ξ
  let p := 1+α
  let d := 1-‖α‖^2
  let τ := conj p / (d:ℂ)
  let L := ‖p‖^2+d
  have hAb : A ξ = α•ξ+b := by dsimp [b]; abel
  have hb : ⟪ξ,b⟫=0 := by simp [b,α,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hξ]
  have hb' : ⟪b,ξ⟫=0 := by rw [← inner_conj_symm,hb]; simp
  have hα : ‖b‖^2 ≤ d := by
    have h := mm_orth_sq hξ hb α
    rw [← hAb] at h
    have hAx : ‖A ξ‖≤1 := (A.le_opNorm ξ).trans (by simpa [hξ] using hA)
    dsimp [d]; nlinarith [norm_nonneg (A ξ),norm_nonneg b]
  have hd : 0 ≤ d := (sq_nonneg _).trans hα
  have hαeq : ((2*α.re:ℝ):ℂ)=α+conj α := by apply Complex.ext <;> simp; ring
  have hAdj : A.adjoint ξ = conj α • ξ-b := calc
    _ = (A+A.adjoint) ξ-A ξ := by simp
    _ = _ := by rw [heig, ← show α=⟪ξ,A ξ⟫ from rfl,hαeq,hAb,add_smul]; abel
  have hrel (y : H) (hy : ⟪ξ,y⟫=0) : ⟪ξ,A y⟫ = -⟪b,y⟫ := by
    rw [← A.adjoint_inner_left,hAdj,inner_sub_left,inner_smul_left,hy,mul_zero,zero_sub]
  let V : Op := A - p • rankOne ℂ ξ ξ + rankOne ℂ ξ b - rankOne ℂ b ξ - τ • rankOne ℂ b b
  have hVξ : V ξ = -ξ := by
    simp only [V,sub_apply,add_apply,smul_apply,rankOne_apply,hb',
      zero_smul,smul_zero,add_zero,sub_zero,inner_self_eq_norm_sq_to_K,hξ]
    rw [hAb]; dsimp [p]; module
  have hVy (y : H) (hy : ⟪ξ,y⟫=0) :
      V y = A y + ⟪b,y⟫ • ξ - (τ*⟪b,y⟫)•b := by
    simp [V,hy,smul_smul]
  have hVo (y : H) (hy : ⟪ξ,y⟫=0) : ⟪ξ,V y⟫=0 := by
    rw [hVy y hy,inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,
      hrel y hy,inner_self_eq_norm_sq_to_K,hξ,hb]
    simp
  have hAcontract (x : H) : ‖A x‖ ≤ ‖x‖ :=
    (A.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  -- Schur 补保持收缩性：选输入首坐标 r，使输出首坐标模长恰为 |r|。
  have hVcontract (y : H) (hy : ⟪ξ,y⟫=0) : ‖V y‖ ≤ ‖y‖ := by
    let q := ⟪b,y⟫
    let r := -τ*q
    have hr : α*r-q = -(p/(d:ℂ))*q ∧ ‖α*r-q‖=‖r‖ := by
      by_cases hd0 : d=0
      · have hb0 : b=0 := norm_eq_zero.mp (by nlinarith [hα,norm_nonneg b])
        simp [r,q,τ,hd0,hb0]
      · have hcoe : (d:ℂ) ≠ 0 := by exact_mod_cast hd0
        have h : α*conj p+(d:ℂ)=p := mm_scalar α
        have hh : α*r-q = -(p/(d:ℂ))*q := by
          dsimp [r,τ]
          field_simp
          linear_combination -q*h
        exact ⟨hh,by rw [hh]; simp [r,τ]⟩
    have hW : A (r•ξ+y) = (α*r-q)•ξ+V y := by
      rw [map_add,map_smul,hAb,hVy y hy]
      dsimp [q,r]; module
    have hle := hAcontract (r•ξ+y)
    rw [hW] at hle
    have hh : ‖(α*r-q)•ξ+V y‖^2 ≤ ‖r•ξ+y‖^2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [mm_orth_sq hξ (hVo y hy),mm_orth_sq hξ hy,hr.2] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hVle : ‖V‖ ≤ 1 := by
    apply V.opNorm_le_bound zero_le_one
    intro x
    obtain ⟨u,y,hx,hy⟩ := mm_split ξ x hξ
    rw [hx,map_add,map_smul,hVξ,one_mul,smul_neg,← neg_smul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [mm_orth_sq hξ (hVo y hy),mm_orth_sq hξ hy,norm_neg]
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hVcontract y hy)
    linarith
  have hv1 : ‖V‖=1 := le_antisymm hVle (by
    have h := V.le_opNorm ξ
    simpa [hVξ,hξ] using h)
  have hI : ‖(1:Op)-V‖=2 := by
    refine le_antisymm ((norm_sub_le _ _).trans (by have h : ‖(1:Op)‖=1 := norm_id; rw [h,hv1]; norm_num)) ?_
    have h := ((1:Op)-V).le_opNorm ξ
    change ‖ξ-V ξ‖ ≤ ‖(1:Op)-V‖*‖ξ‖ at h
    simpa [hVξ,← two_smul ℂ ξ,norm_smul,hξ] using h
  have hLp : L = 2*(1+α.re) := by
    dsimp [L,p,d]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im]
    ring
  have hL : 0 ≤ L := add_nonneg (sq_nonneg _) hd
  have hdiff : ‖A-V‖ ≤ Real.sqrt L := mm_op_sq hL (fun x => by
    obtain ⟨u,y,hx,hy⟩ := mm_split ξ x hξ
    let q := ⟪b,y⟫
    have hxy : (A-V) x = (p*u-q)•ξ+(u+τ*q)•b := by
      rw [sub_apply,hx,map_add,map_smul,map_add,map_smul,hAb,hVξ,hVy y hy]
      dsimp [p,q]; module
    have hh : ‖(A-V) x‖^2 = ‖p*u-q‖^2+‖b‖^2*‖u+τ*q‖^2 := by
      rw [hxy,norm_add_sq (𝕜 := ℂ)]
      simp [norm_smul,hξ,inner_smul_left,inner_smul_right,hb,mul_pow]
      ring
    rw [hh,hx,mm_orth_sq hξ hy]
    by_cases hd0 : d=0
    · have hb0 : b=0 := norm_eq_zero.mp (by nlinarith [hα,norm_nonneg b])
      simp only [q,hb0,inner_zero_left,sub_zero,norm_mul,norm_zero,mul_pow,add_zero,L,hd0]
      rw [mul_add]
      nlinarith [mul_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖y‖)]
    · have hdpos : 0<d := lt_of_le_of_ne hd (Ne.symm hd0)
      have hq : ‖q‖^2 ≤ d*‖y‖^2 := by
        have hq' : ‖q‖ ≤ ‖b‖*‖y‖ := norm_inner_le_norm b y
        have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hq'
        rw [mul_pow] at h
        exact h.trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
      calc
        _ ≤ ‖p*u-q‖^2+d*‖u+τ*q‖^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (sq_nonneg _))
        _ = L*(‖u‖^2+‖q‖^2/d) := mm_cancel p u q d hdpos
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl ((div_le_iff₀ hdpos).mpr (by
          simpa [mul_comm] using hq))) hL)
  have hL4 : 0 ≤ 4-L := by
    have h : ‖α‖≤1 := (norm_inner_le_norm ξ (A ξ)).trans (by simpa [hξ] using hAcontract ξ)
    have h' : α.re ≤ ‖α‖ := Complex.re_le_norm _
    rw [hLp]; dsimp [α] at h'; linarith
  have hbound : ‖(1:Op)-A‖ ≤ Real.sqrt (4-L) := mm_op_sq hL4 (fun x => by
    change ‖x-A x‖^2 ≤ (4-L)*‖x‖^2
    rw [norm_sub_sq (𝕜 := ℂ),hLp]
    have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hAcontract x)
    have hm := hmin x
    dsimp [α] at *
    nlinarith)
  refine ⟨V,hv1,hI,hdiff.trans (Real.sqrt_le_sqrt ?_)⟩
  have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hbound
  rw [Real.sq_sqrt hL4] at hsq
  linarith


/-- 单位球极端点的中点判据（实凸意义）。 -/
@[expose] public def mm_extreme (A : Op) : Prop :=
  ‖A‖ ≤ 1 ∧ ∀ B C : Op, ‖B‖ ≤ 1 → ‖C‖ ≤ 1 → B+C=(2:ℂ)•A → B=A

-- 有限维算子球的极端点必为等距算子；不等距则沿最小奇向量作双侧扰动。
private theorem mm_extreme_isometry [FiniteDimensional ℂ H] [CompleteSpace H] [Nontrivial H]
    {A : Op} (hA : mm_extreme A) : ∀ x, ‖A x‖=‖x‖ := by
  let B := A.adjoint ∘L A
  have hB : B.adjoint=B := by simp [B]
  obtain ⟨ξ,hξ,he,hmin⟩ := mm_min_dir B
  have hξ0 : ξ≠0 := by intro h; simp [h] at hξ
  have hi (x : H) : ⟪x,B x⟫ = (‖A x‖:ℂ)^2 := by
    simp [B, A.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  have hBξ : B ξ = ((‖A ξ‖^2:ℝ):ℂ)•ξ := by
    rw [hB,add_apply,hi,← Complex.ofReal_pow,Complex.ofReal_re,← two_smul ℂ (B ξ),
      Complex.ofReal_mul,Complex.ofReal_ofNat,mul_smul] at he
    exact smul_right_injective H (by norm_num : (2:ℂ)≠0) he
  have hAc (x : H) : ‖A x‖≤‖x‖ :=
    (A.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hA.1 (norm_nonneg x))
  have hrle : ‖A ξ‖≤1 := hξ ▸ hAc ξ
  suffices hr : ‖A ξ‖=1 by
    intro x
    apply le_antisymm (hAc x)
    have hh := hmin x
    rw [hi,hi,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re,hr,one_pow,one_mul] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  by_contra hr
  let r := ‖A ξ‖
  have hr' : r<1 := lt_of_le_of_ne hrle hr
  have hv : ∃ v : H, ‖v‖=1 ∧ A ξ=(r:ℂ)•v ∧
      ∀ y : H, ⟪ξ,y⟫=0 → ⟪v,A y⟫=0 := by
    by_cases h : A ξ=0
    · let S := A.toLinearMap.range
      have hS : S≠⊤ := by
        intro hS
        have hj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hS)
        exact hξ0 (hj (by simpa using h))
      have hO : Sᗮ≠⊥ := fun hh => hS ((Submodule.orthogonal_eq_bot_iff (K := S)).mp hh)
      obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO
      let v' := ((‖v‖:ℂ)⁻¹)•v
      refine ⟨v',by simp [v',norm_smul,Complex.norm_real,hv0],by simp [r,h],?_⟩
      intro y _
      have hh : ⟪A y,v⟫=0 := (Submodule.mem_orthogonal S v).mp hv _ ⟨y,rfl⟩
      have hh' : ⟪v,A y⟫=0 := by rw [← inner_conj_symm,hh]; simp
      simp [v',inner_smul_left,hh']
    · let v := ((r:ℂ)⁻¹)•A ξ
      have hr0 : r≠0 := norm_ne_zero_iff.mpr h
      refine ⟨v,by simp [v,r,norm_smul,Complex.norm_real,h],?_ ,?_⟩
      · change A ξ = (r:ℂ) • (r:ℂ)⁻¹ • A ξ
        rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hr0),one_smul]
      · intro y hy
        have h' : ⟪A ξ,A y⟫=0 := by
          rw [← A.adjoint_inner_left]
          change ⟪B ξ,y⟫ = 0
          rw [hBξ,inner_smul_left,hy,mul_zero]
        simp [v,inner_smul_left,h']
  obtain ⟨v,hv,hAv,hvo⟩ := hv
  let ε := (1-r)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  let R : Op := rankOne ℂ v ξ
  have hR (s : ℝ) (hs : |r+s|≤1) : ‖A+(s:ℂ)•R‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    obtain ⟨u,y,hx,hy⟩ := mm_split ξ x hξ
    have heq : (A+(s:ℂ)•R) x = (((r+s:ℝ):ℂ)*u)•v + A y := by
      rw [hx,add_apply,smul_apply,map_add,map_smul,hAv]
      simp [R,inner_add_right,inner_smul_right,hy,inner_self_eq_norm_sq_to_K,hξ,smul_smul]
      module
    rw [heq,one_mul,hx]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [mm_orth_sq hv (hvo y hy),mm_orth_sq hξ hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    have hh := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hs
    have hh' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hAc y)
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖u‖)]
  have hp : ‖A+(ε:ℂ)•R‖≤1 := hR ε (abs_le.mpr (by constructor <;> dsimp [ε] <;> linarith [norm_nonneg (A ξ)]))
  have hm : ‖A+((-ε:ℝ):ℂ)•R‖≤1 := hR (-ε) (abs_le.mpr (by constructor <;> dsimp [ε] <;> linarith [norm_nonneg (A ξ)]))
  have heq := hA.2 _ _ hp hm (by push_cast; module)
  have hzero : (ε:ℂ)•R=0 := add_left_cancel (heq.trans (add_zero A).symm)
  have hR0 : R=0 := (smul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hε.ne')
  have hh := congrArg (fun U : Op => U ξ) hR0
  simp [R,inner_self_eq_norm_sq_to_K,hξ] at hh
  simp [hh] at hv

/-- 左乘幺正算子严格保持算子范数。 -/
private theorem mm_iso_norm (U : H ≃ₗᵢ[ℂ] H) (A : Op) :
    ‖U.toLinearIsometry.toContinuousLinearMap ∘L A‖=‖A‖ := by
  apply le_antisymm
  · exact opNorm_le_bound _ (norm_nonneg _) fun x => by simpa using A.le_opNorm x
  · exact opNorm_le_bound _ (norm_nonneg _) fun x => by simpa using (U.toLinearIsometry.toContinuousLinearMap ∘L A).le_opNorm x

/-- 任意幺正元 u 的精确反极点估计。 -/
public theorem mm_unitary [FiniteDimensional ℂ H] [CompleteSpace H] [Nontrivial H]
    (U : H ≃ₗᵢ[ℂ] H) (A : Op) (hA : ‖A‖≤1) :
    ∃ V : Op, ‖V‖=1 ∧ ‖U.toLinearIsometry.toContinuousLinearMap - V‖=2 ∧
      ‖A-V‖ ≤ Real.sqrt (4-‖U.toLinearIsometry.toContinuousLinearMap-A‖^2) := by
  let A' := U.symm.toLinearIsometry.toContinuousLinearMap ∘L A
  obtain ⟨V,hv,hI,h⟩ := mm_identity A' ((mm_iso_norm U.symm A).trans_le hA)
  have hA' : U.toLinearIsometry.toContinuousLinearMap ∘L A'=A := by ext x; simp [A']
  have he : U.toLinearIsometry.toContinuousLinearMap ∘L (1:Op)=U.toLinearIsometry.toContinuousLinearMap := by ext x; rfl
  have hsub (B C : Op) : U.toLinearIsometry.toContinuousLinearMap ∘L (B-C) =
      (U.toLinearIsometry.toContinuousLinearMap ∘L B)-(U.toLinearIsometry.toContinuousLinearMap ∘L C) := by ext x; simp
  have h₁ := mm_iso_norm U (1-V)
  have h₂ := mm_iso_norm U (1-A')
  have h₃ := mm_iso_norm U (A'-V)
  rw [hsub,he] at h₁
  rw [hsub,he,hA'] at h₂
  rw [hsub,hA'] at h₃
  rw [← h₂,← h₃] at h
  exact ⟨U.toLinearIsometry.toContinuousLinearMap ∘L V,(mm_iso_norm U V).trans hv,h₁.trans hI,h⟩

/-- 原问题的上界：任意有限维复算子代数单位球极端点。 -/
public theorem mm_extreme_modulus [FiniteDimensional ℂ H] [Nontrivial H]
    (U A : Op) (hu : mm_extreme U) (hA : ‖A‖≤1) :
    ∃ V : Op, ‖V‖=1 ∧ ‖U-V‖=2 ∧ ‖A-V‖≤Real.sqrt (4-‖U-A‖^2) := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let f : H →ₗᵢ[ℂ] H := ⟨U.toLinearMap,mm_extreme_isometry hu⟩
  let e := LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp f.injective)
  have he : e.toLinearIsometry.toContinuousLinearMap=U := by ext x; rfl
  simpa only [he] using mm_unitary e A hA


-- 单位算子是实际极端点；平行四边形恒等式排除非平凡中点。
public theorem mm_one_extreme [Nontrivial H] : mm_extreme (1:Op) := by
  refine ⟨(show ‖(1:Op)‖=1 from norm_id).le, ?_⟩
  intro B C hB hC he
  ext x
  have hh := DFunLike.congr_fun he x
  change B x+C x=(2:ℂ)•x at hh
  have h := parallelogram_law_with_norm ℂ (B x) (C x)
  rw [hh,norm_smul] at h
  have hn₂ : ‖(2:ℂ)‖=2 := by norm_num
  rw [hn₂] at h
  have h₁ : ‖B x‖^2≤‖x‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((B.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg x)))
  have h₂ : ‖C x‖^2≤‖x‖^2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((C.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hC (norm_nonneg x)))
  have hBC : B x=C x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (B x-C x)]))
  rw [← hBC,← two_smul ℂ (B x)] at hh
  exact smul_right_injective H (by norm_num : (2:ℂ)≠0) hh

-- 一维精确例：单位圆上距离 1 为 ε 的点只有唯一反极点 −1。
private theorem mm_scalar_sharp (ε : ℝ) (he₀ : 0≤ε) (he₂ : ε≤2) :
    ∃ a : ℂ, ‖a‖=1 ∧ ‖1-a‖=ε ∧
      ∀ v : ℂ, ‖v‖=1 → ‖1-v‖=2 → ‖a-v‖=Real.sqrt (4-ε^2) := by
  let c : ℝ := 1-ε^2/2
  have hc : c^2≤1 := by dsimp [c]; nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he₂)]
  let a : ℂ := ⟨c,Real.sqrt (1-c^2)⟩
  have ha : a.re^2+a.im^2=1 := by
    change c^2+Real.sqrt (1-c^2)^2=1
    rw [Real.sq_sqrt (sub_nonneg.mpr hc)]; ring
  have ha' : ‖a‖=1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← pow_two,← pow_two,one_pow]; exact ha)
  have ht : ‖(1:ℂ)-a‖^2=ε^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,← pow_two]
    change (1-c)^2+(0-a.im)^2=ε^2
    change c^2+a.im^2=1 at ha
    dsimp [c] at *
    nlinarith
  refine ⟨a,ha',(sq_eq_sq₀ (norm_nonneg _) he₀).mp ht,fun v hv hdist => ?_⟩
  have h₁ : v.re^2+v.im^2=1 := by have hh := Complex.normSq_eq_norm_sq v; rw [Complex.normSq_apply,hv,← pow_two,← pow_two] at hh; simpa using hh
  have h₂ : (1-v.re)^2+(0-v.im)^2=4 := by
    have hh : Complex.normSq (1-v)=4 := by rw [Complex.normSq_eq_norm_sq,hdist]; norm_num
    simpa only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,← pow_two] using hh
  have hre : v.re = -1 := by nlinarith
  have him : v.im=0 := by rw [hre] at h₁; nlinarith
  have hv' : v = -1 := Complex.ext (by simpa using hre) (by simpa using him)
  rw [hv']
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he₂)]),← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,← pow_two]
  change c^2+a.im^2=1 at ha
  change (c- -1)^2+(a.im- -0)^2=4-ε^2
  dsimp [c] at *
  nlinarith

private theorem mm_scalar_op (V : ℂ →L[ℂ] ℂ) : V = (V 1)•(1:ℂ →L[ℂ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := V.map_smul z (1:ℂ)
  change V (z*1) = z*V 1 at h
  change V z = V 1*z
  simpa [mul_comm] using h

/-- 最优性已在真正的一维矩阵（复线性算子）上达到；任一反极点
到此收缩算子的距离都不小于、事实上等于 sqrt(4−ε²)。 -/
public theorem mm_optimal (ε : ℝ) (he₀ : 0≤ε) (he₂ : ε≤2) :
    ∃ A : ℂ →L[ℂ] ℂ, mm_extreme (1:ℂ →L[ℂ] ℂ) ∧ ‖A‖=1 ∧ ‖1-A‖=ε ∧
      ∀ V : ℂ →L[ℂ] ℂ, ‖V‖=1 → ‖1-V‖=2 → ‖A-V‖=Real.sqrt (4-ε^2) := by
  obtain ⟨a,ha,hd,h⟩ := mm_scalar_sharp ε he₀ he₂
  have hI : ‖(1:ℂ →L[ℂ] ℂ)‖=1 := norm_id
  let A : ℂ →L[ℂ] ℂ := a•1
  have hsub (s t : ℂ) : ‖s•(1:ℂ →L[ℂ] ℂ)-t•1‖=‖s-t‖ := calc
    _ = ‖(s-t)•(1:ℂ →L[ℂ] ℂ)‖ := congrArg norm (sub_smul s t (1:ℂ →L[ℂ] ℂ)).symm
    _ = _ := by rw [norm_smul,hI,mul_one]
  have hsub1 (t : ℂ) : ‖(1:ℂ →L[ℂ] ℂ)-t•1‖=‖1-t‖ := by simpa only [one_smul] using hsub 1 t
  refine ⟨A,mm_one_extreme,by simp [A,norm_smul,hI,ha],?_ ,?_⟩
  · exact (hsub1 a).trans hd
  · intro V hv hV
    let v := V 1
    have hV' : V=v•1 := mm_scalar_op V
    have hv' : ‖v‖=1 := by rwa [hV',norm_smul,hI,mul_one] at hv
    have hd' : ‖1-v‖=2 := (hsub1 v).symm.trans (hV' ▸ hV)
    change ‖a•(1:ℂ →L[ℂ] ℂ)-V‖=_
    rw [hV']
    exact (hsub a v).trans (h v hv' hd')


/-- 中点判据与真实的实标量限制算子球极端点完全等价。 -/
public theorem mm_extreme_iff_real (U : Op) : mm_extreme U ↔
    (show RestrictScalars ℝ ℂ Op from U) ∈ ({x : RestrictScalars ℝ ℂ Op | ‖x‖≤1} : Set _).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  constructor
  · intro h
    refine ⟨h.1, fun B hB C hC he => ?_⟩
    obtain ⟨p,q,hp,hq,hpq,he⟩ := he
    let B' := RestrictScalars.addEquiv ℝ ℂ Op B
    let C' := RestrictScalars.addEquiv ℝ ℂ Op C
    have he' : (p:ℂ)•B'+(q:ℂ)•C'=U := he
    let d := min p q
    have hd : 0<d := lt_min hp hq
    have hdp : d≤p := min_le_left _ _
    have hdq : d≤q := min_le_right _ _
    have hball (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
        ‖(a:ℂ)•B'+(b:ℂ)•C'‖≤1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      have hB' : ‖B'‖≤1 := hB
      have hC' : ‖C'‖≤1 := hC
      nlinarith [mul_le_mul_of_nonneg_left hB' ha,mul_le_mul_of_nonneg_left hC' hb]
    have hh := h.2 ((↑(p+d):ℂ)•B'+(↑(q-d):ℂ)•C')
      ((↑(p-d):ℂ)•B'+(↑(q+d):ℂ)•C')
      (hball _ _ (by linarith) (by linarith) (by linarith))
      (hball _ _ (by linarith) (by linarith) (by linarith)) (by rw [← he']; push_cast; module)
    have hh' : (d:ℂ)•(B'-C')=0 := calc
      _ = ((↑(p+d):ℂ)•B'+(↑(q-d):ℂ)•C')-((p:ℂ)•B'+(q:ℂ)•C') := by push_cast; module
      _ = 0 := by rw [hh,he',sub_self]
    have hBC : B'=C' := sub_eq_zero.mp ((smul_eq_zero.mp hh').resolve_left (by exact_mod_cast hd.ne'))
    change B'=U
    rw [← he',← hBC,← add_smul,← Complex.ofReal_add,hpq,Complex.ofReal_one,one_smul]
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun B C hB hC he => h B hB C hC ?_⟩
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    change ((1/2:ℝ):ℂ)•B+((1/2:ℝ):ℂ)•C=U
    rw [← smul_add,he,smul_smul]
    norm_num

/-- 原文 UDSP 模数上界，使用标准 real extremePoints 与实际反极点。 -/
public theorem mm_udsp [FiniteDimensional ℂ H] [Nontrivial H]
    (U A : Op) (hU : (show RestrictScalars ℝ ℂ Op from U) ∈
      ({x : RestrictScalars ℝ ℂ Op | ‖x‖≤1} : Set _).extremePoints ℝ)
    (hA : ‖A‖≤1) (ε : ℝ) (he₀ : 0≤ε) (he : ε≤‖U-A‖) :
    ∃ V : Op, ‖V‖=1 ∧ ‖U-V‖=2 ∧ ‖A-V‖≤2-(2-Real.sqrt (4-ε^2)) := by
  obtain ⟨V,hv,hUV,hm⟩ := mm_extreme_modulus U A ((mm_extreme_iff_real U).mpr hU) hA
  rw [sub_sub_cancel]
  exact ⟨V,hv,hUV,hm.trans (Real.sqrt_le_sqrt (by nlinarith [(sq_le_sq₀ he₀ (norm_nonneg _)).mpr he]))⟩

end Mm
