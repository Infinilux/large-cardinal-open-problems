/- Peralta–Saavedra, Problem 10.13；对应 FirstSphereDualFaceCriterion.md。 -/
module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Metric Function
namespace Fs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- 第一球及其偏心率 κ(x)，均使用原空间的实际范数。 -/
@[expose] public def fs_first (x : X) : Set X := {y | ‖y‖ = 1 ∧ ‖x-y‖ = 2}
@[expose] public noncomputable def fs_kappa (x : X) : ℝ :=
  sSup ((fun y => ‖x+y‖) '' fs_first x)

/-- 单位向量的规范对偶面 J(x)。 -/
@[expose] public def fs_j (x : X) : Set (StrongDual ℝ X) :=
  {f | ‖f‖ = 1 ∧ f x = 1}

private theorem fs_bound {x : X} {f : StrongDual ℝ X} (hx : ‖x‖ = 1)
    (hf : ‖f‖ = 1) : -1 ≤ f x ∧ f x ≤ 1 := by
  have h := f.le_opNorm x
  rw [Real.norm_eq_abs, hf, hx, one_mul] at h
  exact abs_le.mp h

private theorem fs_first_nonempty {x : X} (hx : ‖x‖ = 1) :
    (fs_first x).Nonempty := by
  refine ⟨-x, ?_⟩
  change ‖-x‖ = 1 ∧ ‖x - -x‖ = 2
  rw [norm_neg, hx, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
  norm_num

private theorem fs_j_nonempty {x : X} (hx : ‖x‖ = 1) :
    (fs_j x).Nonempty := by
  obtain ⟨f,hf,hfx⟩ := exists_dual_vector ℝ x (by rw [hx]; norm_num)
  exact ⟨f,hf,hfx.trans hx⟩

omit [NormedSpace ℝ X] in
private theorem fs_bounds {x y : X} (hx : ‖x‖ = 1) (hy : y ∈ fs_first x) :
    ‖x+y‖ ≤ 2 := by
  have h := norm_add_le x y
  rwa [hx, hy.1, one_add_one_eq_two] at h

private theorem fs_kappa_attains [FiniteDimensional ℝ X] {x : X} (hx : ‖x‖ = 1) :
    ∃ y ∈ fs_first x, fs_kappa x = ‖x+y‖ := by
  have hC : IsCompact (fs_first x) := by
    rw [show fs_first x = sphere 0 1 ∩ {y : X | ‖x-y‖ = 2} by
      ext y; simp [fs_first]]
    exact (isCompact_sphere (0:X) 1).inter_right
      (isClosed_eq (continuous_const.sub continuous_id).norm continuous_const)
  obtain ⟨y,hy,hmax⟩ := hC.exists_isMaxOn (fs_first_nonempty hx)
    (continuous_const.add continuous_id).norm.continuousOn
  exact ⟨y,hy, IsGreatest.csSup_eq ⟨⟨y,hy,rfl⟩, by
    rintro _ ⟨z,hz,rfl⟩; exact hmax hz⟩⟩

/-- 有限维时“上确界为 2”确实要求存在同时达到两侧距离 2 的单位向量。 -/
public theorem fs_kappa_iff [FiniteDimensional ℝ X] {x : X} (hx : ‖x‖ = 1) :
    fs_kappa x = 2 ↔ ∃ y, ‖y‖ = 1 ∧ ‖x-y‖ = 2 ∧ ‖x+y‖ = 2 := by
  constructor
  · intro h
    obtain ⟨y,hy,hk⟩ := fs_kappa_attains hx
    exact ⟨y,hy.1,hy.2,hk.symm.trans h⟩
  · rintro ⟨y,hy,hd,hs⟩
    exact IsGreatest.csSup_eq ⟨⟨y,⟨hy,hd⟩,hs⟩, by
      rintro _ ⟨z,hz,rfl⟩; exact fs_bounds hx hz⟩

private theorem fs_j_compact [FiniteDimensional ℝ X] (x : X) : IsCompact (fs_j x) := by
  rw [show fs_j x = sphere (0 : StrongDual ℝ X) 1 ∩ {f | f x = 1} by
    ext f; simp [fs_j]]
  exact (isCompact_sphere _ _).inter_right
    (isClosed_eq ((ContinuousLinearMap.apply ℝ ℝ x).continuous) continuous_const)

private theorem fs_diam_iff [FiniteDimensional ℝ X] {x : X} (hx : ‖x‖ = 1) :
    diam (fs_j x) = 2 ↔ ∃ f ∈ fs_j x, ∃ g ∈ fs_j x, ‖f-g‖ = 2 := by
  have hC := fs_j_compact x
  have hn := fs_j_nonempty hx
  have hu : diam (fs_j x) ≤ 2 := diam_le_of_forall_dist_le (by norm_num) fun f hf g hg => by
    rw [dist_eq_norm]
    have h := norm_sub_le f g
    rwa [hf.1,hg.1,one_add_one_eq_two] at h
  constructor
  · intro h
    let d : StrongDual ℝ X × StrongDual ℝ X → ℝ := fun p => dist p.1 p.2
    have hc : Continuous d := continuous_dist
    obtain ⟨p,hp,hm⟩ := (hC.prod hC).exists_isMaxOn (hn.prod hn) hc.continuousOn
    have hmax (q : StrongDual ℝ X × StrongDual ℝ X) (hq : q ∈ fs_j x ×ˢ fs_j x) :
        dist q.1 q.2 ≤ dist p.1 p.2 := hm hq
    have hl : diam (fs_j x) ≤ dist p.1 p.2 := by
      apply diam_le_of_forall_dist_le dist_nonneg
      intro f hf g hg
      exact hmax (f,g) ⟨hf,hg⟩
    have hp1 : p.1 ∈ fs_j x := hp.1
    have hp2 : p.2 ∈ fs_j x := hp.2
    have hr : dist p.1 p.2 ≤ diam (fs_j x) := dist_le_diam_of_mem hC.isBounded hp1 hp2
    have he : dist p.1 p.2 = 2 := (le_antisymm hr hl).trans h
    exact ⟨p.1,hp1,p.2,hp2,(dist_eq_norm _ _).symm.trans he⟩
  · rintro ⟨f,hf,g,hg,h⟩
    have hh : dist f g ≤ diam (fs_j x) := dist_le_diam_of_mem hC.isBounded hf hg
    rw [dist_eq_norm,h] at hh
    linarith

/-- Hahn–Banach 的两个支撑函数对应两侧球距离。 -/
private theorem fs_two_supports {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : ‖x-y‖ = 2) (hs : ‖x+y‖ = 2) :
    ∃ f ∈ fs_j x, ∃ g ∈ fs_j x, f y = 1 ∧ g y = -1 := by
  obtain ⟨f,hf,hfa⟩ := exists_dual_vector ℝ (x+y) (by rw [hs]; norm_num)
  obtain ⟨g,hg,hga⟩ := exists_dual_vector ℝ (x-y) (by rw [hd]; norm_num)
  rw [map_add,hs] at hfa
  rw [map_sub,hd] at hga
  change f x + f y = (2:ℝ) at hfa
  change g x - g y = (2:ℝ) at hga
  have hfx := fs_bound hx hf
  have hfy := fs_bound hy hf
  have hgx := fs_bound hx hg
  have hgy := fs_bound hy hg
  exact ⟨f,⟨hf,by linarith [hfx.2,hfy.2]⟩,
    g,⟨hg,by linarith [hgx.2,hgy.1]⟩,by linarith [hfx.2,hfy.2],by linarith [hgx.2,hgy.1]⟩

private theorem fs_norm_attains [FiniteDimensional ℝ X] {x : X} (hx : ‖x‖ = 1)
    (f : StrongDual ℝ X) : ∃ y, ‖y‖ = 1 ∧ ‖f y‖ = ‖f‖ := by
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0:X) 1).exists_isMaxOn
    (show (sphere (0:X) 1).Nonempty from ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩)
    f.continuous.norm.continuousOn
  have h : sSup ((fun z => ‖f z‖) '' sphere 0 1) = ‖f y‖ :=
    IsGreatest.csSup_eq ⟨⟨y,hy,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm hz⟩
  exact ⟨y,mem_sphere_zero_iff_norm.mp hy, h.symm.trans f.sSup_sphere_eq_norm⟩

/-- 有限维精确判据：κ(x)=2 当且仅当 J(x) 的实际对偶范数直径为 2。 -/
public theorem fs_dual_face_criterion [FiniteDimensional ℝ X] {x : X} (hx : ‖x‖ = 1) :
    fs_kappa x = 2 ↔ diam (fs_j x) = 2 := by
  rw [fs_kappa_iff hx,fs_diam_iff hx]
  constructor
  · rintro ⟨y,hy,hd,hs⟩
    obtain ⟨f,hf,g,hg,hfy,hgy⟩ := fs_two_supports hx hy hd hs
    have hl := (f-g).le_opNorm y
    rw [hy,mul_one,sub_apply,hfy,hgy] at hl
    have hu := norm_sub_le f g
    rw [hf.1,hg.1] at hu
    refine ⟨f,hf,g,hg,?_⟩
    norm_num at hl
    linarith
  · rintro ⟨f,hf,g,hg,hd⟩
    obtain ⟨y,hy,h⟩ := fs_norm_attains hx (f-g)
    rw [hd,sub_apply,Real.norm_eq_abs] at h
    have bf := fs_bound hy hf.1
    have bg := fs_bound hy hg.1
    have ht : f y - g y = 2 ∨ f y - g y = -2 := by
      rcases le_or_gt 0 (f y-g y) with hp|hn
      · exact Or.inl (by rwa [abs_of_nonneg hp] at h)
      · exact Or.inr (by rw [abs_of_neg hn] at h; linarith)
    have cert (p q : StrongDual ℝ X) (hp : p ∈ fs_j x) (hq : q ∈ fs_j x)
        (hpy : p y = 1) (hqy : q y = -1) :
        ‖x-y‖ = 2 ∧ ‖x+y‖ = 2 := by
      have h1 := q.le_opNorm (x-y)
      have h2 := p.le_opNorm (x+y)
      rw [hq.1,one_mul,map_sub,hq.2,hqy] at h1
      rw [hp.1,one_mul,map_add,hp.2,hpy] at h2
      have h3 := norm_sub_le x y
      have h4 := norm_add_le x y
      rw [hx,hy] at h3 h4
      norm_num at h1 h2
      exact ⟨by linarith,by linarith⟩
    rcases ht with h|h
    · exact ⟨y,hy,cert f g hf hg (by linarith [bf.2,bg.1]) (by linarith [bf.2,bg.1])⟩
    · exact ⟨y,hy,cert g f hg hf (by linarith [bf.1,bg.2]) (by linarith [bf.1,bg.2])⟩

/-- 光滑点恰有一个规范泛函。 -/
@[expose] public def fs_smooth (x : X) : Prop := (fs_j x).Subsingleton

/-- 二维单位球为平行四边形，等价于实际的 ℓ¹² 线性等距类型。 -/
@[expose] public def fs_parallelogram (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Nonempty (WithLp 1 (ℝ × ℝ) ≃ₗᵢ[ℝ] X)

private theorem fs_l1_coords {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : ‖x-y‖ = 2) (hs : ‖x+y‖ = 2) (a b : ℝ) :
    ‖a • x + b • y‖ = |a| + |b| := by
  obtain ⟨f,hf,g,hg,hfy,hgy⟩ := fs_two_supports hx hy hd hs
  have hu := norm_add_le (a • x) (b • y)
  rw [norm_smul,norm_smul,hx,hy,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one] at hu
  have h1 := f.le_opNorm (a • x+b • y)
  have h2 := g.le_opNorm (a • x+b • y)
  rw [hf.1,one_mul,map_add,map_smul,map_smul,hf.2,hfy,smul_eq_mul,smul_eq_mul,mul_one,mul_one,Real.norm_eq_abs] at h1
  rw [hg.1,one_mul,map_add,map_smul,map_smul,hg.2,hgy,smul_eq_mul,smul_eq_mul,mul_one,mul_neg_one,Real.norm_eq_abs] at h2
  apply le_antisymm hu
  rcases le_or_gt 0 a with ha|ha <;> rcases le_or_gt 0 b with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]
    exact (le_abs_self _).trans h1
  · rw [abs_of_nonneg ha,abs_of_neg hb]
    simpa [sub_eq_add_neg] using (le_abs_self (a + -b)).trans h2
  · rw [abs_of_neg ha,abs_of_nonneg hb]
    linarith [(neg_le_abs (a + -b)).trans h2]
  · rw [abs_of_neg ha,abs_of_neg hb]
    linarith [(neg_le_abs (a+b)).trans h1]

private theorem fs_para_of_pair [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = 2)
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : ‖x-y‖ = 2) (hs : ‖x+y‖ = 2) : fs_parallelogram X := by
  let L : ℝ × ℝ →ₗ[ℝ] X :=
    ((LinearMap.id (R := ℝ)).smulRight x).coprod ((LinearMap.id (R := ℝ)).smulRight y)
  let F : WithLp 1 (ℝ × ℝ) →ₗᵢ[ℝ] X := {
    toLinearMap := L.comp (WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).toLinearMap
    norm_map' := fun u => by
      change ‖u.fst • x + u.snd • y‖ = ‖u‖
      rw [fs_l1_coords hx hy hd hs,WithLp.prod_norm_eq_of_L1,Real.norm_eq_abs,Real.norm_eq_abs] }
  have hdim : Module.finrank ℝ (WithLp 1 (ℝ × ℝ)) = Module.finrank ℝ X := by
    rw [(WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).finrank_eq,Module.finrank_prod,hX,
      Module.finrank_self,one_add_one_eq_two]
  exact ⟨LinearIsometryEquiv.ofSurjective F
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp F.injective)⟩

private theorem fs_para_coords (h : fs_parallelogram X) :
    ∃ x y : X, (∀ a b : ℝ, ‖a • x + b • y‖ = |a|+|b|) ∧
      ∀ z : X, ∃ a b : ℝ, z = a • x+b • y := by
  obtain ⟨e⟩ := h
  let u : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1,0)
  let v : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (0,1)
  have he (a b : ℝ) : a • u+b • v = WithLp.toLp 1 (a,b) := by
    apply WithLp.ofLp_injective
    ext <;> simp [u,v]
  refine ⟨e u,e v, ?_, ?_⟩
  · intro a b
    rw [← map_smul,← map_smul,← map_add,e.norm_map,he,WithLp.prod_norm_eq_of_L1]
    rfl
  · intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    refine ⟨w.fst,w.snd,?_⟩
    rw [← map_smul,← map_smul,← map_add,he]
    rfl

private theorem fs_mul_bound (a c : ℝ) (hc : |c| ≤ 1) : a*c ≤ |a| :=
  (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left hc (abs_nonneg a))

/-- ℓ¹² 中两坐标皆非零的单位向量光滑；轴上的非光滑点有两侧反极点。 -/
private theorem fs_para_property (h : fs_parallelogram X) {z : X} (hz : ‖z‖ = 1)
    (hn : ¬ fs_smooth z) : ∃ y, ‖y‖ = 1 ∧ ‖z-y‖ = 2 ∧ ‖z+y‖ = 2 := by
  obtain ⟨x,y,hN,hR⟩ := fs_para_coords h
  obtain ⟨a,b,rfl⟩ := hR z
  have hx : ‖x‖ = 1 := by simpa using hN 1 0
  have hy : ‖y‖ = 1 := by simpa using hN 0 1
  have hab : |a|+|b| = 1 := (hN a b).symm.trans hz
  by_cases ha : a = 0
  · subst a
    refine ⟨x,hx,?_,?_⟩
    · have h : ‖(-1:ℝ) • x + b • y‖ = 2 := by rw [hN]; simp at hab; norm_num [hab]
      simpa [neg_one_smul,sub_eq_add_neg,add_comm] using h
    · have h : ‖(1:ℝ) • x + b • y‖ = 2 := by rw [hN]; simp at hab; norm_num [hab]
      simpa [add_comm] using h
  by_cases hb : b = 0
  · subst b
    refine ⟨y,hy,?_,?_⟩
    · have h : ‖a • x + (-1:ℝ) • y‖ = 2 := by rw [hN]; simp at hab; norm_num [hab]
      simpa [neg_one_smul,sub_eq_add_neg] using h
    · have h : ‖a • x + (1:ℝ) • y‖ = 2 := by rw [hN]; simp at hab; norm_num [hab]
      simpa using h
  exfalso
  apply hn
  intro f hf g hg
  have eqs (p : StrongDual ℝ X) (hp : p ∈ fs_j (a • x + b • y)) :
      a*p x = |a| ∧ b*p y = |b| := by
    have h1 := p.le_opNorm x
    have h2 := p.le_opNorm y
    rw [hp.1,hx,one_mul,Real.norm_eq_abs] at h1
    rw [hp.1,hy,one_mul,Real.norm_eq_abs] at h2
    have ht := hp.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
    exact ⟨by linarith [fs_mul_bound a (p x) h1,fs_mul_bound b (p y) h2],
      by linarith [fs_mul_bound a (p x) h1,fs_mul_bound b (p y) h2]⟩
  have ef := eqs f hf
  have eg := eqs g hg
  have hfx : f x = g x := mul_left_cancel₀ ha (ef.1.trans eg.1.symm)
  have hfy : f y = g y := mul_left_cancel₀ hb (ef.2.trans eg.2.symm)
  ext w
  obtain ⟨c,d,rfl⟩ := hR w
  simp [hfx,hfy]

/-- 实平面的完整分类：每个非光滑点的最大第一球偏心率为 2，
当且仅当空间光滑或单位球为平行四边形。 -/
public theorem fs_plane_classification (hX : Module.finrank ℝ X = 2) :
    (∀ x : X, ‖x‖ = 1 → ¬ fs_smooth x → fs_kappa x = 2) ↔
    (∀ x : X, ‖x‖ = 1 → fs_smooth x) ∨ fs_parallelogram X := by
  let : FiniteDimensional ℝ X := FiniteDimensional.of_finrank_pos (by rw [hX]; norm_num)
  constructor
  · intro h
    by_cases hs : ∀ x : X, ‖x‖ = 1 → fs_smooth x
    · exact Or.inl hs
    push Not at hs
    obtain ⟨x,hx,hn⟩ := hs
    obtain ⟨y,hy,hd,hs⟩ := (fs_kappa_iff hx).mp (h x hx hn)
    exact Or.inr (fs_para_of_pair hX hx hy hd hs)
  · rintro (h|h) x hx hn
    · exact (hn (h x hx)).elim
    · exact (fs_kappa_iff hx).mpr (fs_para_property h hx hn)

end Fs
