import Mathlib.Topology.Constructions
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Clopen
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Seq 类在连续二元运算下封闭

形式化范围：小题狂做 `problems/sequential-generalized-borel-functions` 原文 §2
（有限连续运算保持顺序生成）的二元情形，及原文点名的切换运算推论。

`sgb_Seq lam` 是原文 `Seq_λ(X,Y)` 的归纳定义：含全部连续函数，且在指标集为
基数 κ（κ 无限正则、κ ≤ λ）的逐点收敛极限下封闭。指标集以良序线性序编码，
其基数恰为 κ；逐点收敛即每点处 `Tendsto · atTop (𝓝 ·)`。

证明完全按原文路线：逐坐标推进。先固定一个连续输入、对另一输入的生成过程
归纳（原文的「最小性」即归纳原理）；再固定已生成的第二输入、对第一输入的
生成过程归纳。极限步只用 H 的连续性推出复合逐点收敛，不同步不同长度的
序列、不假设构造秩相同。

§3 指示函数生成、§4 分划与主定理、§5 推广与 Q8.3 在 `SgbMain`；
n 元运算只证二元（原文 n 元由逐坐标归纳同理，配对推论可迭代得到有限元情形）。
-/

open Filter Topology

universe u

/-- 原文 `Seq_λ(X,Y)`：连续函数在正则基数 κ ≤ λ 的逐点极限下的最小闭包。 -/
inductive sgb_Seq {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (lam : Cardinal.{u}) : (X → Y) → Prop where
  /-- 连续函数属于 Seq。 -/
  | cont {f : X → Y} : Continuous f → sgb_Seq lam f
  /-- 指标集基数为无限正则 κ ≤ λ 的逐点极限属于 Seq。 -/
  | lim {ι : Type u} [LinearOrder ι] [IsWellOrder ι (· < ·)] [Nonempty ι]
      {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκlam : κ ≤ lam)
      (hmk : Cardinal.mk ι = κ) {g : ι → X → Y} {f : X → Y}
      (hg : ∀ i, sgb_Seq lam (g i))
      (hlim : ∀ x, Tendsto (fun i => g i x) atTop (𝓝 (f x))) : sgb_Seq lam f

variable {X Y₁ Y₂ Z : Type u} [TopologicalSpace X] [TopologicalSpace Y₁]
  [TopologicalSpace Y₂] [TopologicalSpace Z] {lam : Cardinal.{u}}

/-- 第一步：第一输入连续、第二输入在 Seq 中，则连续二元复合在 Seq 中。
对第二输入的生成过程归纳，即原文对第 k+1 个坐标用最小性。 -/
theorem sgb_seq_binop_cont_left {c : X → Y₁} (hc : Continuous c)
    {g : X → Y₂} (hg : sgb_Seq lam g) {H : Y₁ × Y₂ → Z} (hH : Continuous H) :
    sgb_Seq lam fun x => H (c x, g x) := by
  induction hg with
  | cont hg => exact .cont (hH.comp (hc.prodMk hg))
  | lim hκ hκlam hmk _ hlim ih =>
    refine .lim hκ hκlam hmk ih fun x => ?_
    exact (hH.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hlim x))

/-- 主定理（原文 §2 二元情形）：Seq 类在连续二元运算下封闭。
对第一输入的生成过程归纳，连续情形即第一步。 -/
theorem sgb_seq_binop {f : X → Y₁} (hf : sgb_Seq lam f)
    {g : X → Y₂} (hg : sgb_Seq lam g) {H : Y₁ × Y₂ → Z} (hH : Continuous H) :
    sgb_Seq lam fun x => H (f x, g x) := by
  induction hf with
  | cont hf => exact sgb_seq_binop_cont_left hf hg hH
  | lim hκ hκlam hmk _ hlim ih =>
    refine .lim hκ hκlam hmk ih fun x => ?_
    exact (hH.tendsto _).comp ((hlim x).prodMk_nhds tendsto_const_nhds)

/-- 推论：与连续映射后复合保持 Seq（原文 §4 一元情形的用法）。 -/
theorem sgb_seq_comp_cont {f : X → Y₁} (hf : sgb_Seq lam f)
    {H : Y₁ → Z} (hH : Continuous H) : sgb_Seq lam (H ∘ f) := by
  induction hf with
  | cont hf => exact .cont (hH.comp hf)
  | lim hκ hκlam hmk _ hlim ih =>
    exact .lim hκ hκlam hmk ih fun x => (hH.tendsto _).comp (hlim x)

/-- 推论：配对保持 Seq。 -/
theorem sgb_seq_pair {f : X → Y₁} (hf : sgb_Seq lam f)
    {g : X → Y₂} (hg : sgb_Seq lam g) : sgb_Seq lam fun x => (f x, g x) :=
  sgb_seq_binop hf hg continuous_id

/-- 原文二点空间 `2` 在宇宙 `u` 中的实现：离散拓扑。 -/
instance : TopologicalSpace (ULift.{u} Bool) := ⊥

instance : DiscreteTopology (ULift.{u} Bool) := ⟨rfl⟩

/-- 原文切换运算 `S : 2 × Y × Y → Y` 连续：2 离散，两块开闭，
限制为坐标投影。 -/
theorem sgb_continuous_switch {Y : Type u} [TopologicalSpace Y] :
    Continuous fun p : (ULift.{u} Bool × Y) × Y => if p.1.1 = ⟨true⟩ then p.1.2 else p.2 := by
  -- 集合 {p | p.1.1 = ⟨true⟩} 开闭，故边界为空，`Continuous.if` 的相容条件真空成立。
  have hcl : IsClopen {p : (ULift.{u} Bool × Y) × Y | p.1.1 = ⟨true⟩} :=
    (isClopen_discrete ({⟨true⟩} : Set (ULift.{u} Bool))).preimage (continuous_fst.comp continuous_fst)
  refine Continuous.if (p := fun p : (ULift.{u} Bool × Y) × Y => p.1.1 = ⟨true⟩) ?_
    (continuous_snd.comp continuous_fst) continuous_snd
  intro a ha
  rw [hcl.frontier_eq] at ha
  exact (Set.notMem_empty a ha).elim

/-- 推论（原文 §2 点名）：切换保持 Seq——`c, u, v ∈ Seq` 则
`x ↦ if c x = ⟨true⟩ then u x else v x` 在 Seq 中。 -/
theorem sgb_seq_switch {Y : Type u} [TopologicalSpace Y]
    {c : X → ULift.{u} Bool} (hc : sgb_Seq lam c) {u v : X → Y}
    (hu : sgb_Seq lam u) (hv : sgb_Seq lam v) :
    sgb_Seq lam fun x => if c x = ⟨true⟩ then u x else v x :=
  sgb_seq_binop (sgb_seq_pair hc hu) hv sgb_continuous_switch
