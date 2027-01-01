/-
形式化范围：原文 Theorem 1（无限扇无 narrow subsystem）的抽象版。
扇的具体构造只通过以下数据进入：高度 ht、有限阶段 r、锥高界 h，
及原文性质 (2)（后代高度达到 h(x) 则阶段严格增大）、阶段沿链单调、
前驱集为链。subsystem 只用原文 (1) 的成对相干性、非空层、宽度界；
narrow 指 θ⁺<λ，λ 正则不可数。完全按原文路线：取 σ=max(ω,θ⁺) 长
分离层列（后层高于前层所有 h 值），其上取 β，计数观察迫使同一
y∈S_β 下有无限多个层点，阶段沿此链严格递增又被 r(y) 界住，矛盾。
§3–§5 walk 树与 stationary 障碍、Theorem 3、Corollary 4/5 见同目录
NarrowWalk.lean。未做：扇 F 本身的构造与 (2) 的验证（以 Fan 结构字段为假设进入）。
-/
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

open Cardinal Ordinal Set

namespace Nsw

universe u

/-- 扇形树抽象：原文 §2 中 F 的高度、引入阶段、锥高界，
及证明实际用到的三条性质。(2) 即 `jump`。 -/
structure Fan (T : Type u) [PartialOrder T] (lam : Cardinal.{u}) where
  ht : T → Ordinal.{u}
  r : T → ℕ
  h : T → Ordinal.{u}
  /-- 前驱集为链：同在 y 之下者按高度可比。 -/
  tree : ∀ x z y : T, x ≤ y → z ≤ y → ht x < ht z → x ≤ z
  /-- 阶段沿链单调。 -/
  r_mono : ∀ x y : T, x ≤ y → r x ≤ r y
  /-- 原文 (2)：非根 x 的后代 z 高度达到 h x，则阶段严格增大。 -/
  jump : ∀ x z : T, 0 < ht x → x ≤ z → h x ≤ ht z → r x < r z
  h_lt : ∀ x : T, h x < lam.ord

/-- 宽度 ≤θ 的 subsystem：无界指标集、非空层、原文 (1) 成对相干。 -/
structure Subsys {T : Type u} [PartialOrder T] {lam : Cardinal.{u}}
    (F : Fan T lam) (θ : Cardinal.{u}) where
  I : Set Ordinal.{u}
  S : Ordinal.{u} → Set T
  I_lt : ∀ α ∈ I, α < lam.ord
  unbounded : ∀ γ < lam.ord, ∃ α ∈ I, γ < α
  nonempty : ∀ α ∈ I, (S α).Nonempty
  ht_eq : ∀ α ∈ I, ∀ x ∈ S α, F.ht x = α
  width : ∀ α ∈ I, #(S α) ≤ θ
  coh : ∀ α ∈ I, ∀ β ∈ I, α < β → ∃ x ∈ S α, ∃ y ∈ S β, x ≤ y

variable {T : Type u} [PartialOrder T] {lam θ σ : Cardinal.{u}}

/-- 原文 §1 计数观察：σ>θ 时，β 层单点 y 之下有无限多个层点。 -/
theorem exists_fiber (F : Fan T lam) (U : Subsys F θ)
    {ι : Type u} [Infinite ι] (hι : θ < #ι)
    (α : ι → Ordinal.{u}) (hα : ∀ ξ, α ξ ∈ U.I)
    {β : Ordinal.{u}} (hβ : β ∈ U.I) (hαβ : ∀ ξ, α ξ < β) :
    ∃ y ∈ U.S β, ∃ J : Set ι, J.Infinite ∧ ∀ ξ ∈ J, ∃ x ∈ U.S (α ξ), x ≤ y := by
  have hc : ∀ ξ, ∃ x ∈ U.S (α ξ), ∃ y ∈ U.S β, x ≤ y :=
    fun ξ => U.coh _ (hα ξ) _ hβ (hαβ ξ)
  choose x hx y hy hxy using hc
  obtain ⟨y₀, hJ⟩ := exists_infinite_fiber (fun ξ => (⟨y ξ, hy ξ⟩ : U.S β))
    ((U.width β hβ).trans_lt hι)
  refine ⟨y₀.1, y₀.2, _, Set.infinite_coe_iff.mp hJ, fun ξ hξ => ⟨x ξ, hx ξ, ?_⟩⟩
  have : y ξ = y₀.1 := congrArg Subtype.val hξ
  exact this ▸ hxy ξ

/-- 抽象版 Theorem 1 核心：θ<σ<λ、σ 无限时无宽度 ≤θ 的 subsystem。 -/
theorem no_subsys (hlam : lam.IsRegular) (hθσ : θ < σ) (hσ : ℵ₀ ≤ σ)
    (hσlam : σ < lam) (F : Fan T lam) (U : Subsys F θ) : False := by
  -- 分离层列的指标类型，基数恰为 σ
  have hιcard : #(σ.ord.ToType) = σ := mk_ord_toType σ
  haveI : Infinite σ.ord.ToType := infinite_iff.mpr (hσ.trans_eq hιcard.symm)
  -- 每步可选：高于此前各层及其全部 h 值的新层
  have hex : ∀ ξ : σ.ord.ToType, ∀ p : ∀ η, η < ξ → {α // α ∈ U.I},
      ∃ α ∈ U.I, 0 < α ∧ ∀ η (hη : η < ξ),
        (p η hη).1 < α ∧ ∀ x ∈ U.S (p η hη).1, F.h x < α := by
    intro ξ p
    set B := ⨆ η : {η // η < ξ},
      max (p η.1 η.2).1 (⨆ x : U.S (p η.1 η.2).1, F.h x.1) with hB
    have hBlt : B < lam.ord := by
      apply iSup_lt_of_lt_cof _ _
      · rw [hlam.cof_ord]
        exact (mk_Iio_lt ξ (by rw [hιcard, type_toType])).trans (hιcard.trans_lt hσlam)
      · intro η
        apply max_lt (U.I_lt _ (p η.1 η.2).2)
        apply iSup_lt_of_lt_cof _ _
        · rw [hlam.cof_ord]
          exact (U.width _ (p η.1 η.2).2).trans_lt (hθσ.trans hσlam)
        · intro x
          exact F.h_lt x.1
    obtain ⟨α, hαI, hα⟩ := U.unbounded (B + 1)
      ((isSuccLimit_ord hlam.aleph0_le).isSuccPrelimit.add_one_lt hBlt)
    refine ⟨α, hαI, ((zero_le : (0 : Ordinal) ≤ B).trans_lt ((lt_add_one B).trans hα)), fun η hη => ?_⟩
    have hle : max (p η hη).1 (⨆ x : U.S (p η hη).1, F.h x.1) ≤ B :=
      le_ciSup Ordinal.bddAbove_of_small (⟨η, hη⟩ : {η // η < ξ})
    constructor
    · exact (le_max_left _ _).trans_lt (hle.trans_lt (lt_add_one B |>.trans hα))
    · intro x hx
      exact (le_ciSup Ordinal.bddAbove_of_small (⟨x, hx⟩ : U.S (p η hη).1)).trans
        ((le_max_right _ _).trans (hle.trans (lt_add_one B).le)) |>.trans_lt hα
  -- 超限递归得分离层列 a
  let step : ∀ ξ : σ.ord.ToType, (∀ η, η < ξ → {α // α ∈ U.I}) → {α // α ∈ U.I} :=
    fun ξ p => ⟨Classical.choose (hex ξ p), (Classical.choose_spec (hex ξ p)).1⟩
  have hstep : ∀ ξ p, 0 < (step ξ p).1 ∧ ∀ η (hη : η < ξ),
      (p η hη).1 < (step ξ p).1 ∧ ∀ x ∈ U.S (p η hη).1, F.h x < (step ξ p).1 :=
    fun ξ p => (Classical.choose_spec (hex ξ p)).2
  let a : σ.ord.ToType → {α // α ∈ U.I} := WellFounded.fix wellFounded_lt step
  have ha : ∀ ξ, a ξ = step ξ (fun η _ => a η) :=
    fun ξ => WellFounded.fix_eq _ _ ξ
  have ha0 : ∀ ξ, 0 < (a ξ).1 := fun ξ => ha ξ ▸ (hstep ξ _).1
  have hsep : ∀ η ξ, η < ξ → (a η).1 < (a ξ).1 ∧
      ∀ x ∈ U.S (a η).1, F.h x < (a ξ).1 :=
    fun η ξ hη => ha ξ ▸ (hstep ξ _).2 η hη
  -- 层列之上取 β
  have hsup : (⨆ ξ, (a ξ).1) < lam.ord := by
    apply iSup_lt_of_lt_cof _ _
    · rw [hlam.cof_ord, hιcard]; exact hσlam
    · intro ξ; exact U.I_lt _ (a ξ).2
  obtain ⟨β, hβI, hβ⟩ := U.unbounded ((⨆ ξ, (a ξ).1) + 1)
    ((isSuccLimit_ord hlam.aleph0_le).isSuccPrelimit.add_one_lt hsup)
  have hαβ : ∀ ξ, (a ξ).1 < β :=
    fun ξ => (le_ciSup Ordinal.bddAbove_of_small ξ).trans_lt ((lt_add_one (⨆ ξ, (a ξ).1)).trans hβ)
  -- 计数观察：同一 y 之下无限多层
  obtain ⟨y, hy, J, hJ, hJy⟩ := exists_fiber F U (hθσ.trans_eq hιcard.symm)
    (fun ξ => (a ξ).1) (fun ξ => (a ξ).2) hβI hαβ
  choose x hx hxy using fun ξ : J => hJy ξ.1 ξ.2
  -- 阶段在 J 上严格递增、被 r y 界住，故 J 有限，矛盾
  have hstage : ∀ ξ η : J, ξ.1 < η.1 → F.r (x ξ) < F.r (x η) := by
    intro ξ η hξη
    have hle : x ξ ≤ x η := F.tree _ _ y (hxy ξ) (hxy η) (by
      rw [U.ht_eq _ (a ξ.1).2 _ (hx ξ), U.ht_eq _ (a η.1).2 _ (hx η)]
      exact (hsep ξ.1 η.1 hξη).1)
    apply F.jump _ _ _ hle
    · rw [U.ht_eq _ (a η.1).2 _ (hx η)]
      exact ((hsep ξ.1 η.1 hξη).2 _ (hx ξ)).le
    · rw [U.ht_eq _ (a ξ.1).2 _ (hx ξ)]; exact ha0 ξ.1
  -- 阶段映射在 J 上单射、像含于有限集 Iic (r y)，故 J 有限，矛盾
  classical
  set f : σ.ord.ToType → ℕ := fun ξ => if hξ : ξ ∈ J then F.r (x ⟨ξ, hξ⟩) else 0 with hf
  have hfin : J.Finite := by
    apply Set.Finite.of_finite_image (s := J) (f := f)
    · apply Set.Finite.subset (Set.finite_Iic (F.r y))
      rintro n ⟨ξ, hξ, rfl⟩
      simp only [hf, dif_pos hξ, Set.mem_Iic]
      exact F.r_mono _ _ (hxy ⟨ξ, hξ⟩)
    · intro ξ hξ η hη h
      simp only [hf, dif_pos hξ, dif_pos hη] at h
      by_contra hne
      rcases lt_trichotomy ξ η with hlt | heq | hgt
      · exact absurd h (ne_of_lt (hstage ⟨ξ, hξ⟩ ⟨η, hη⟩ hlt))
      · exact hne heq
      · exact absurd h.symm (ne_of_lt (hstage ⟨η, hη⟩ ⟨ξ, hξ⟩ hgt))
  exact hJ hfin

/-- 原文 Theorem 1 抽象版：λ 正则不可数、θ⁺<λ（narrow）时
扇形树无宽度 ≤θ 的 subsystem。取 σ=max(ω,θ⁺)。 -/
theorem no_narrow_subsys (hlam : lam.IsRegular) (hlam' : ℵ₀ < lam)
    (hnarrow : Order.succ θ < lam) (F : Fan T lam) (U : Subsys F θ) : False :=
  no_subsys hlam
    (Order.lt_succ θ |>.trans_le (le_max_right _ _)) (le_max_left _ _)
    (max_lt hlam' hnarrow) F U

end Nsw
