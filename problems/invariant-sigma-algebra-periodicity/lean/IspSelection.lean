/-
形式化范围：原文 §1 选择引理 (P)。CH 以假设编码：指标集 `ι` 带线性序、
每个初始段 `{β | β ≤ α}` 可数（原文 `ω₁`），`Y` 由 `ι` 双射枚举，
截面零测的 Borel 集由 `ι` 枚举（原文 CH 下该族基数 `≤ 2^ℵ₀ = ℵ₁`）。
双边移位 `S` 的保测同胚性抽象为可测等价 `e` 加 `MeasurePreserving e μ μ`
（原文测度记 `λ`；`Y = 2^ℕ`、`Z = 2^ℤ` 与乘积测度本身不需要）；
周期点集零测（原文可数故零测，此处取最弱形式）；枚举族截面零测，
(P) 中 `M` 截面可测且零测（原文 Borel 集截面）。
结论：选出 `z α` 非周期且其轨道避开所有 `β ≤ α` 的 `(N β)_{y α}`，
`X` 每截面恰为一条非周期轨道，且 (P)：每个截面零测 Borel 集只碰
可数多个截面。
未做：§1 对偶断言 (H)（需遍历性与截面积分）、§2 测度构造、§3 不变
σ-代数刻画。
-/
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

open MeasureTheory Set

namespace Isp

variable {Y Z ι : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [LinearOrder ι]
  {μ : Measure Z} {e : Z ≃ᵐ Z}

/-- 截面 `N_y = {z | (y, z) ∈ N}`。 -/
def isp_sec (N : Set (Y × Z)) (y : Y) : Set Z := Prod.mk y ⁻¹' N

/-- 周期点：某非零次迭代回到自身。 -/
def isp_per (e : Z ≃ᵐ Z) (z : Z) : Prop := ∃ n : ℤ, n ≠ 0 ∧ (e.toEquiv ^ n) z = z

/-- 双边轨道 `{eⁿz | n ∈ ℤ}`。 -/
def isp_orb (e : Z ≃ᵐ Z) (z : Z) : Set Z := Set.range fun n : ℤ => (e.toEquiv ^ n) z

/-- 保测同胚的整数次迭代仍保测（原文 `S` 保测，故各 `S⁻ⁿ` 保测）。 -/
theorem isp_pres_zpow (he : MeasurePreserving e μ μ) (n : ℤ) :
    MeasurePreserving ⇑(e.toEquiv ^ n) μ μ := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa [Equiv.Perm.coe_pow] using he.iterate k
  · have h : MeasurePreserving ⇑e.symm μ μ := MeasurePreserving.symm e he
    simpa [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow] using h.iterate k

/-- 非周期点的整条轨道无周期点。 -/
theorem isp_orb_nonper {a w : Z} (ha : ¬ isp_per e a) (hw : w ∈ isp_orb e a) :
    ¬ isp_per e w := by
  obtain ⟨n, rfl⟩ := hw
  rintro ⟨m, hm, h⟩
  apply ha
  refine ⟨m, hm, (e.toEquiv ^ n).injective ?_⟩
  have : (e.toEquiv ^ n) ((e.toEquiv ^ m) a) = (e.toEquiv ^ m) ((e.toEquiv ^ n) a) := by
    simp [← Equiv.Perm.mul_apply, ← zpow_add, add_comm m n]
  rw [this, h]

/-- §1 选择引理 (P)：CH 枚举假设下选 `z α` 并组装 `X`。 -/
theorem isp_exists_selection {y : ι → Y} {N : ι → Set (Y × Z)}
    (hμ : μ univ ≠ 0) (he : MeasurePreserving e μ μ)
    (hper : μ {z | isp_per e z} = 0)
    (hι : ∀ α : ι, {β : ι | β ≤ α}.Countable) (hy : Function.Bijective y)
    (hN : ∀ β y', μ (isp_sec (N β) y') = 0)
    (hNsurj : ∀ M : Set (Y × Z), MeasurableSet M →
      (∀ y', MeasurableSet (isp_sec M y') ∧ μ (isp_sec M y') = 0) → ∃ β, N β = M) :
    ∃ z : ι → Z, ∃ X : Set (Y × Z),
      (∀ α, ¬ isp_per e (z α)) ∧
      (∀ α β, β ≤ α → ∀ n : ℤ, (e.toEquiv ^ n) (z α) ∉ isp_sec (N β) (y α)) ∧
      (∀ α, isp_sec X (y α) = isp_orb e (z α)) ∧
      (∀ α, (isp_sec X (y α)).Nonempty ∧ ∀ w ∈ isp_sec X (y α), ¬ isp_per e w) ∧
      ∀ M : Set (Y × Z), MeasurableSet M →
        (∀ y', MeasurableSet (isp_sec M y') ∧ μ (isp_sec M y') = 0) →
        {y' | (isp_sec X y' ∩ isp_sec M y').Nonempty}.Countable := by
  -- 逐 `α` 选点：坏集为周期点与可数多个零测截面的迭代原像之并，仍零测。
  have key : ∀ α, ∃ a : Z, ¬ isp_per e a ∧
      ∀ β, β ≤ α → ∀ n : ℤ, (e.toEquiv ^ n) a ∉ isp_sec (N β) (y α) := by
    intro α
    set B := {z | isp_per e z} ∪
      ⋃ β ∈ {β | β ≤ α}, ⋃ n : ℤ, ⇑(e.toEquiv ^ n) ⁻¹' isp_sec (N β) (y α)
    have hB0 : μ B = 0 := by
      apply measure_union_null hper
      rw [measure_biUnion_null_iff (hι α)]
      intro β _
      rw [measure_iUnion_null_iff]
      intro n
      exact (isp_pres_zpow he n).preimage_null (hN β (y α))
    obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
      by_contra h
      have h : ∀ a, a ∈ B := fun a => by by_contra ha; exact h ⟨a, ha⟩
      exact hμ (le_antisymm
        (hB0 ▸ measure_mono (μ := μ) (s := univ) (t := B) (fun z _ => h z)) bot_le)
    refine ⟨a, fun hp => ha (Or.inl hp), fun β hβ n hn => ha (Or.inr ?_)⟩
    exact mem_biUnion hβ (mem_iUnion_of_mem n hn)
  choose z hz_per hz_av using key
  -- `X` 在 `y α` 处的截面恰为 `z α` 的轨道（`y` 单射）。
  have hsec : ∀ α, isp_sec {p | ∃ α, ∃ n : ℤ, p = (y α, (e.toEquiv ^ n) (z α))} (y α)
      = isp_orb e (z α) := by
    intro α
    ext w
    constructor
    · rintro ⟨β, n, h⟩
      have hβα : β = α := hy.injective (Prod.ext_iff.1 h).1.symm
      exact ⟨n, by rw [← hβα]; exact (Prod.ext_iff.1 h).2.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨α, n, rfl⟩
  refine ⟨z, {p | ∃ α, ∃ n : ℤ, p = (y α, (e.toEquiv ^ n) (z α))}, hz_per, hz_av, hsec, ?_, ?_⟩
  · intro α
    rw [hsec α]
    exact ⟨⟨z α, 0, by simp⟩, fun w hw => isp_orb_nonper (hz_per α) hw⟩
  · -- (P)：`M = N β` 时只有 `α < β` 的截面可能被碰，初始段可数。
    intro M hM hsecM
    obtain ⟨β, rfl⟩ := hNsurj M hM hsecM
    apply Countable.mono _ (((hι β).mono (s₁ := {α : ι | α < β}) (fun α h => le_of_lt h)).image y)
    rintro y' ⟨w, hwX, hwN⟩
    obtain ⟨α, rfl⟩ := hy.surjective y'
    refine ⟨α, ?_, rfl⟩
    by_contra hαβ
    rw [hsec α] at hwX
    obtain ⟨n, rfl⟩ := hwX
    exact hz_av α β (le_of_not_gt hαβ) n hwN

end Isp
