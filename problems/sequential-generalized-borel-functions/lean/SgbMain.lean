import SeqBinopClosure
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

/-!
# 顺序极限生成广义 Borel 函数（原文 §3–§5）

小题狂做 `problems/sequential-generalized-borel-functions` 原文 §3 指示函数生成、
§4 分划函数与主定理两向、§5 奇异 λ 推广与 Q8.3。§2 在 `SeqBinopClosure`。

外部引用（唯一一处，具名假设 `sgb_Mlam`）：原文引 source（Motto Ros–Pitton）
Theorem 2.1 刻画 `M_λ` 空间——X、Y 有大小 ≤ λ 的开闭基，且 Y 可嵌入有界拓扑
空间 λ^λ、柱体分划给出量化阶段。此处把该刻画的结论打包为假设
`sgb_Mlam lam μ X Y`（开闭基 + μ 个阶段的分划量化），其余全部真证。
主定理取 μ = λ（λ 正则）；§5 奇异情形取 μ = cf(λ)，同一证明。

证明按原文路线：§3 对并的基数归纳（共尾序列截断 + cf 极限），§4 分划函数
同样归纳，量化阶段逼近 Borel 函数；反向用开闭集原像的最终正确性公式。
-/

open Filter Topology Cardinal Set

attribute [local instance] Classical.propDecidable

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {lam : Cardinal.{u}}

/-- λ⁺-Borel 代数：开集在补与 ≤ λ 大小的并下生成的最小类。 -/
inductive sgb_Borel (lam : Cardinal.{u}) : Set X → Prop where
  | ofOpen {A : Set X} : IsOpen A → sgb_Borel lam A
  | compl {A : Set X} : sgb_Borel lam A → sgb_Borel lam Aᶜ
  | union {ι : Type u} (hι : #ι ≤ lam) (A : ι → Set X)
      (hA : ∀ i, sgb_Borel lam (A i)) : sgb_Borel lam (⋃ i, A i)

/-- λ⁺-Borel 可测：开集原像 Borel。 -/
def sgb_BorelMeas (lam : Cardinal.{u}) (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → sgb_Borel lam (f ⁻¹' U)

/-- 开闭基大小 ≤ λ（原文 §3 的 X 假设，source Theorem 2.1 给出）。 -/
def sgb_ClopenBasis (lam : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), (∀ U ∈ B, IsClopen U) ∧ #B ≤ lam ∧
    ∀ U : Set X, IsOpen U → ∃ 𝒰 ⊆ B, ⋃₀ 𝒰 = U

/-- 指示函数 `1_A : X → 2`（经典可判定性，故 noncomputable；非构造实例）。 -/
noncomputable def sgb_ind (A : Set X) : X → ULift.{u} Bool :=
  fun x => if x ∈ A then ⟨true⟩ else ⟨false⟩

theorem sgb_ind_apply_mem {A : Set X} {x : X} (hx : x ∈ A) : sgb_ind A x = ⟨true⟩ :=
  if_pos hx

theorem sgb_ind_apply_notMem {A : Set X} {x : X} (hx : x ∉ A) : sgb_ind A x = ⟨false⟩ :=
  if_neg hx

/-- 开闭集指示函数连续。 -/
theorem sgb_continuous_ind {A : Set X} (hA : IsClopen A) : Continuous (sgb_ind A) := by
  refine Continuous.if (p := fun x => x ∈ A) ?_ continuous_const continuous_const
  intro a ha
  rw [Set.setOf_mem_eq, hA.frontier_eq] at ha
  exact (Set.notMem_empty a ha).elim

/-- 补集指示函数由否定得到（§3 有限运算封闭）。 -/
theorem sgb_seq_ind_compl {A : Set X} (h : sgb_Seq lam (sgb_ind A)) :
    sgb_Seq lam (sgb_ind Aᶜ) := by
  have hneg : Continuous fun b : ULift.{u} Bool => (⟨!b.down⟩ : ULift.{u} Bool) :=
    continuous_of_discreteTopology
  have := sgb_seq_comp_cont h hneg
  convert this using 1
  funext x
  by_cases hx : x ∈ A <;> simp [sgb_ind, hx]

/-- 二元并指示函数由析取得到。 -/
theorem sgb_seq_ind_union {A B : Set X} (hA : sgb_Seq lam (sgb_ind A))
    (hB : sgb_Seq lam (sgb_ind B)) : sgb_Seq lam (sgb_ind (A ∪ B)) := by
  have hor : Continuous fun p : ULift.{u} Bool × ULift.{u} Bool =>
      (⟨p.1.down || p.2.down⟩ : ULift.{u} Bool) := continuous_of_discreteTopology
  have := sgb_seq_binop hA hB hor
  convert this using 1
  funext x
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [sgb_ind, hx, hy]

/-- 有限并指示函数（对 Finset 归纳）。 -/
theorem sgb_seq_ind_finset_union {ι : Type u} (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, sgb_Seq lam (sgb_ind (A i))) :
    sgb_Seq lam (sgb_ind (⋃ i ∈ s, A i)) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact .cont (by rw [show sgb_ind (∅ : Set X) = fun _ => ⟨false⟩ from funext fun x => sgb_ind_apply_notMem (Set.notMem_empty x)]; exact continuous_const)
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert]
    exact sgb_seq_ind_union (hA a) ih

/-- 共尾阶段工具：δ 无限、δ ≤ λ 时，δ.ord.ToType 有共尾子集 s，
#s = cf(δ) 正则且 ≤ λ；阶段截断 Iio t 的基数 < δ。
返回 s 与其性质，供 §3、§4 共用。 -/
theorem sgb_exists_cofinal_stage {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (hδlam : δ ≤ lam) :
    ∃ s : Set δ.ord.ToType, IsCofinal s ∧ (#s).IsRegular ∧ #s ≤ lam ∧
      ∀ t : δ.ord.ToType, #(Set.Iio t) < δ := by
  obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq δ.ord.ToType
  have hcof : Order.cof δ.ord.ToType = δ.ord.cof := Ordinal.cof_toType _
  refine ⟨s, hs, ?_, ?_, fun t => ?_⟩
  · rw [hscard, hcof]
    exact Cardinal.isRegular_cof (isSuccLimit_ord hδ)
  · rw [hscard, hcof]
    exact (Ordinal.cof_le_card δ.ord).trans (by rw [Cardinal.card_ord]; exact hδlam)
  · have h := Cardinal.mk_Iio_lt (α := δ.ord.ToType) t (by simp)
    rwa [Cardinal.mk_ord_toType] at h


/-- 无限基数的初始序数无最大元。 -/
theorem sgb_exists_gt {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (t : δ.ord.ToType) :
    ∃ t' : δ.ord.ToType, t < t' := by
  have h1 : Order.succ (Ordinal.typein (α := δ.ord.ToType) (· < ·) t) < δ.ord :=
    (isSuccLimit_ord hδ).succ_lt (Ordinal.typein_lt_self t)
  refine ⟨Ordinal.enum (· < ·) (α := δ.ord.ToType)
    ⟨Order.succ (Ordinal.typein (α := δ.ord.ToType) (· < ·) t),
      by
        simp only [Set.mem_Iio]
        rw [show Ordinal.type (· < · : δ.ord.ToType → δ.ord.ToType → Prop) = δ.ord from
          Ordinal.type_toType δ.ord]
        exact h1⟩, ?_⟩
  rw [← Ordinal.typein_lt_typein (α := δ.ord.ToType) (r := (· < ·)), Ordinal.typein_enum]
  exact Order.lt_succ _

/-- §3 核心：G 在 ≤ λ 大小的并下封闭。对并的基数 δ 强归纳：
有限情形有限并；无限情形取共尾阶段 B_t（t ∈ s，#s = cf δ），
每阶段并的基数 < δ 用归纳假设，指示函数逐点最终常值，cf 极限即全并。 -/
theorem sgb_seq_ind_union_le : ∀ δ : Cardinal.{u}, δ ≤ lam →
    ∀ (ι : Type u), #ι ≤ δ → ∀ A : ι → Set X,
      (∀ i, sgb_Seq lam (sgb_ind (A i))) → sgb_Seq lam (sgb_ind (⋃ i, A i)) := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | _ δ ih =>
    intro hδlam ι hι A hA
    by_cases hfin : #ι < ℵ₀
    · haveI : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hfin
      haveI : Fintype ι := Fintype.ofFinite ι
      simpa using sgb_seq_ind_finset_union Finset.univ A hA
    · -- 无限情形：搬运到 δ' = #ι 的初始序数上
      set δ' := #ι with hδ'
      have hδ'ge : ℵ₀ ≤ δ' := not_lt.mp hfin
      obtain ⟨s, hscof, hsreg, hslam, hstage⟩ :=
        sgb_exists_cofinal_stage (δ := δ') hδ'ge (hι.trans hδlam)
      obtain ⟨e⟩ : Nonempty (ι ≃ δ'.ord.ToType) :=
        Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType])
      set A' : δ'.ord.ToType → Set X := fun t => A (e.symm t) with hA'
      have hunion : (⋃ t, A' t) = ⋃ i, A i := by
        ext x
        simp only [hA', Set.mem_iUnion]
        constructor
        · rintro ⟨t, ht⟩; exact ⟨e.symm t, ht⟩
        · rintro ⟨i, hi⟩; exact ⟨e i, by simpa using hi⟩
      rw [← hunion]
      -- 阶段并 B t = ⋃_{i < t} A' i，基数 < δ' ≤ δ，用归纳假设
      have hB : ∀ t : δ'.ord.ToType,
          sgb_Seq lam (sgb_ind (⋃ i : Set.Iio t, A' i.1)) := by
        intro t
        exact ih _ ((hstage t).trans_le hι) (((hstage t).le.trans hι).trans hδlam) _ le_rfl _
          (fun i => hA (e.symm i.1))
      haveI : Nonempty δ'.ord.ToType := by
        rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
        exact ne_of_gt (aleph0_pos.trans_le hδ'ge)
      obtain ⟨t₀, ht₀s, -⟩ := hscof (Classical.arbitrary δ'.ord.ToType)
      haveI : Nonempty s := ⟨⟨t₀, ht₀s⟩⟩
      refine sgb_Seq.lim hsreg hslam rfl (fun t => hB t.1) fun x => ?_
      by_cases hx : x ∈ ⋃ t, A' t
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        -- 共尾性给出阶段 t₃ ∈ s 且 i < t₃（先取 > i 的元再共尾放大）
        obtain ⟨t₁, ht₁s, ht₁⟩ := hscof i
        obtain ⟨t₂, ht₂⟩ := sgb_exists_gt hδ'ge t₁
        obtain ⟨t₃, ht₃s, ht₃⟩ := hscof t₂
        have hi3 : i < t₃ := (ht₁.trans_lt ht₂).trans_le ht₃
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [eventually_ge_atTop (⟨t₃, ht₃s⟩ : s)] with t ht
        rw [sgb_ind_apply_mem (Set.mem_iUnion.mpr ⟨i, hi⟩), sgb_ind_apply_mem]
        exact Set.mem_iUnion.mpr ⟨⟨i, hi3.trans_le ht⟩, hi⟩
      · refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards with t
        rw [sgb_ind_apply_notMem hx, sgb_ind_apply_notMem]
        exact fun h => hx (Set.mem_iUnion.mpr
          (let ⟨i, hi⟩ := Set.mem_iUnion.mp h; ⟨i.1, hi⟩))

/-- §3 结论：X 有 ≤ λ 开闭基时，每个 λ⁺-Borel 集的指示函数在 Seq 中。
开集是 ≤ λ 个基本开闭集的并；补与 ≤ λ 并由上面封闭性。 -/
theorem sgb_seq_ind_of_borel (hX : sgb_ClopenBasis lam X) {A : Set X}
    (hA : sgb_Borel lam A) : sgb_Seq lam (sgb_ind A) := by
  induction hA with
  | ofOpen hA =>
    obtain ⟨B, hBcl, hBlam, hBbasis⟩ := hX
    obtain ⟨𝒰, h𝒰B, h𝒰⟩ := hBbasis _ hA
    have hcard : #𝒰 ≤ lam := (Cardinal.mk_le_mk_of_subset h𝒰B).trans hBlam
    have h := sgb_seq_ind_union_le lam le_rfl 𝒰 hcard (fun i => i.1)
      (fun i => .cont (sgb_continuous_ind (hBcl i.1 (h𝒰B i.2))))
    rw [← h𝒰, Set.sUnion_eq_iUnion]; exact h
  | compl _ ih => exact sgb_seq_ind_compl ih
  | union hι A _ ih => exact sgb_seq_ind_union_le lam le_rfl _ hι A ih

/-- §4 分划函数：x ∈ A i 时取 y i，无处属时取默认值 y*（选择公理取指标，
两两不交保证值与选择无关，见下面两条刻画）。 -/
noncomputable def sgb_piecewise {I : Type u} (A : I → Set X) (y : I → Y) (y' : Y) :
    X → Y :=
  fun x => if h : ∃ i, x ∈ A i then y h.choose else y'

theorem sgb_piecewise_apply {I : Type u} {A : I → Set X} (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    {y : I → Y} {y' : Y} {i : I} {x : X} (hx : x ∈ A i) :
    sgb_piecewise A y y' x = y i := by
  unfold sgb_piecewise
  rw [dif_pos ⟨i, hx⟩]
  have hch := (⟨i, hx⟩ : ∃ i, x ∈ A i).choose_spec
  by_cases h : (⟨i, hx⟩ : ∃ i, x ∈ A i).choose = i
  · rw [h]
  · exact absurd hx (Set.disjoint_left.mp (hdisj h) hch)

theorem sgb_piecewise_apply_notMem {I : Type u} {A : I → Set X} {y : I → Y} {y' : Y}
    {x : X} (hx : ∀ i, x ∉ A i) : sgb_piecewise A y y' x = y' := by
  unfold sgb_piecewise
  rw [dif_neg (by push_neg; exact hx)]

/-- 有限分划：逐片切换（原文 §4 有限情形）。对 Finset 归纳，
指标取子类型 ↥s。 -/
theorem sgb_seq_piecewise_finset (hX : sgb_ClopenBasis lam X) {I : Type u}
    (s : Finset I) (A : I → Set X) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hborel : ∀ i, sgb_Borel lam (A i)) (y : I → Y) (y' : Y) :
    sgb_Seq lam (sgb_piecewise (fun i : s => A i.1) (fun i => y i.1) y') := by
  induction s using Finset.induction with
  | empty =>
    have : sgb_piecewise (fun i : (∅ : Finset I) => A i.1) (fun i => y i.1) y'
        = fun _ => y' := by
      funext x
      exact sgb_piecewise_apply_notMem (fun i _ => Finset.notMem_empty i.1 i.2)
    rw [this]
    exact .cont continuous_const
  | insert a s has ih =>
    have hdisj' : Pairwise (fun i j : s => Disjoint (A i.1) (A j.1)) :=
      fun i j hij => hdisj (fun h => hij (Subtype.ext h))
    have heq : sgb_piecewise (fun i : ↥(insert a s) => A i.1) (fun i => y i.1) y'
        = fun x => if sgb_ind (A a) x = ⟨true⟩ then y a
            else sgb_piecewise (fun i : s => A i.1) (fun i => y i.1) y' x := by
      funext x
      by_cases hxa : x ∈ A a
      · rw [sgb_ind_apply_mem hxa, if_pos rfl]
        exact sgb_piecewise_apply
          (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
          (i := ⟨a, Finset.mem_insert_self a s⟩) hxa
      · rw [sgb_ind_apply_notMem hxa, if_neg (by simp)]
        by_cases hx : ∃ i ∈ s, x ∈ A i
        · obtain ⟨i, his, hxi⟩ := hx
          rw [sgb_piecewise_apply
                (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
                (i := ⟨i, Finset.mem_insert_of_mem his⟩) hxi,
              sgb_piecewise_apply hdisj' (i := ⟨i, his⟩) hxi]
        · rw [sgb_piecewise_apply_notMem, sgb_piecewise_apply_notMem]
          · intro i; exact fun h => hx ⟨i.1, i.2, h⟩
          · intro i
            by_cases hia : i.1 = a
            · rw [hia]; exact hxa
            · exact fun h => hx ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia, h⟩
    rw [heq]
    exact sgb_seq_switch (sgb_seq_ind_of_borel hX (hborel a))
      (.cont continuous_const) ih

/-- §4 分划断言：≤ λ 片两两不交的 Borel 分划、任意赋值，分划函数在 Seq 中。
对片数基数强归纳，有限情形切换，无限情形共尾截断 + cf 极限（同 §3）。 -/
theorem sgb_seq_piecewise (hX : sgb_ClopenBasis lam X) :
    ∀ δ : Cardinal.{u}, δ ≤ lam → ∀ (I : Type u), #I ≤ δ →
      ∀ (A : I → Set X), Pairwise (fun i j => Disjoint (A i) (A j)) → (∀ i, sgb_Borel lam (A i)) →
      ∀ (y : I → Y) (y' : Y), sgb_Seq lam (sgb_piecewise A y y') := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | _ δ ih =>
    intro hδlam I hI A hdisj hborel y y'
    by_cases hfin : #I < ℵ₀
    · haveI : Finite I := Cardinal.lt_aleph0_iff_finite.mp hfin
      haveI : Fintype I := Fintype.ofFinite I
      have h := sgb_seq_piecewise_finset hX Finset.univ A hdisj hborel y y'
      convert h using 1
      funext x
      by_cases hx : ∃ i, x ∈ A i
      · obtain ⟨i, hi⟩ := hx
        rw [sgb_piecewise_apply hdisj hi,
          sgb_piecewise_apply (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
            (i := ⟨i, Finset.mem_univ i⟩) hi]
      · push_neg at hx
        rw [sgb_piecewise_apply_notMem hx]
        exact (sgb_piecewise_apply_notMem (fun i : ↥Finset.univ => hx i.1)).symm
    · set δ' := #I with hδ'
      have hδ'ge : ℵ₀ ≤ δ' := not_lt.mp hfin
      obtain ⟨s, hscof, hsreg, hslam, hstage⟩ :=
        sgb_exists_cofinal_stage (δ := δ') hδ'ge (hI.trans hδlam)
      obtain ⟨e⟩ : Nonempty (I ≃ δ'.ord.ToType) :=
        Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType])
      set A' : δ'.ord.ToType → Set X := fun t => A (e.symm t) with hA'
      set y'' : δ'.ord.ToType → Y := fun t => y (e.symm t) with hy''
      have hdisj' : Pairwise (fun i j => Disjoint (A' i) (A' j)) :=
        fun i j hij => hdisj (fun h => hij (e.symm.injective h))
      have heq : sgb_piecewise A y y' = sgb_piecewise A' y'' y' := by
        funext x
        by_cases hx : ∃ i, x ∈ A i
        · obtain ⟨i, hi⟩ := hx
          rw [sgb_piecewise_apply hdisj hi,
            sgb_piecewise_apply hdisj' (i := e i) (by simpa [hA'] using hi)]
          simp [hy'']
        · push_neg at hx
          rw [sgb_piecewise_apply_notMem hx,
            sgb_piecewise_apply_notMem (fun t => hx (e.symm t))]
      rw [heq]
      have hstageSeq : ∀ t : δ'.ord.ToType, sgb_Seq lam
          (sgb_piecewise (fun i : Set.Iio t => A' i.1) (fun i => y'' i.1) y') := by
        intro t
        exact ih _ ((hstage t).trans_le hI) (((hstage t).le.trans hI).trans hδlam)
          _ le_rfl _ (fun i j hij => hdisj' (fun h => hij (Subtype.ext h)))
          (fun i => hborel (e.symm i.1)) _ _
      haveI : Nonempty δ'.ord.ToType := by
        rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
        exact ne_of_gt (aleph0_pos.trans_le hδ'ge)
      obtain ⟨t₀, ht₀s, -⟩ := hscof (Classical.arbitrary δ'.ord.ToType)
      haveI : Nonempty s := ⟨⟨t₀, ht₀s⟩⟩
      refine sgb_Seq.lim hsreg hslam rfl (fun t => hstageSeq t.1) fun x => ?_
      by_cases hx : ∃ i, x ∈ A' i
      · obtain ⟨i, hi⟩ := hx
        obtain ⟨t₁, ht₁s, ht₁⟩ := hscof i
        obtain ⟨t₂, ht₂⟩ := sgb_exists_gt hδ'ge t₁
        obtain ⟨t₃, ht₃s, ht₃⟩ := hscof t₂
        have hi3 : i < t₃ := (ht₁.trans_lt ht₂).trans_le ht₃
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [eventually_ge_atTop (⟨t₃, ht₃s⟩ : s)] with t ht
        have hi4 : i < t.1 := hi3.trans_le (show t₃ ≤ t.1 from ht)
        rw [sgb_piecewise_apply hdisj' hi,
          sgb_piecewise_apply (fun i j hij => hdisj' (fun h => hij (Subtype.ext h)))
            (i := ⟨i, hi4⟩) hi]
      · push_neg at hx
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards with t
        rw [sgb_piecewise_apply_notMem hx]
        exact (sgb_piecewise_apply_notMem (fun i : Set.Iio t.1 => hx i.1)).symm

/-- 具名外部假设（source Theorem 2.1 的 M_λ 刻画结论）：X、Y 有 ≤ λ 开闭基，
Y 有 μ 个阶段的分划量化（每阶段 ≤ λ 片开集分划、代表元、阶段足够细时
含 y 的片含于 y 的任意开邻域）。原文中 μ = λ、片为 λ^λ 柱体与 Y 的交；
§5 奇异情形 μ = cf(λ)、片为球覆盖差分分划。本文件不证此刻画本身。 -/
def sgb_Mlam (lam μ : Cardinal.{u}) (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  sgb_ClopenBasis lam X ∧ sgb_ClopenBasis lam Y ∧ μ.IsRegular ∧ μ ≤ lam ∧
    ∃ P : μ.ord.ToType → Set (Set Y), ∃ rep : ∀ α, P α → Y,
      (∀ α, Pairwise (fun V W : P α => Disjoint V.1 W.1)) ∧
      (∀ α, ⋃₀ P α = Set.univ) ∧
      (∀ α, #(P α) ≤ lam) ∧
      (∀ α (V : P α), V.1.Nonempty → rep α V ∈ V.1) ∧
      (∀ α (V : P α), IsOpen V.1) ∧
      (∀ (y : Y) (U : Set Y), IsOpen U → y ∈ U →
        ∃ α, ∀ β ≥ α, ∀ V : P β, y ∈ V.1 → V.1 ⊆ U)

/-- 主定理正向（原文 §4 后半）：Borel 函数是量化分划函数的 μ 极限，
每阶段分划函数由分划断言在 Seq 中。 -/
theorem sgb_seq_of_borelMeas {μ : Cardinal.{u}} (hM : sgb_Mlam lam μ X Y)
    [Nonempty Y] {f : X → Y} (hf : sgb_BorelMeas lam f) : sgb_Seq lam f := by
  obtain ⟨hX, -, hμreg, hμlam, P, rep, hdisj, hcover, hcard, hrep, hopen, hfine⟩ := hM
  set g : μ.ord.ToType → X → Y := fun α =>
    sgb_piecewise (fun V : P α => f ⁻¹' V.1) (fun V => rep α V) (Classical.arbitrary Y)
  have hg : ∀ α, sgb_Seq lam (g α) := by
    intro α
    refine sgb_seq_piecewise hX lam le_rfl _ (hcard α) _ ?_ ?_ _ _
    · intro V W hVW
      exact Set.disjoint_left.mpr fun x hxV hxW =>
        Set.disjoint_left.mp (hdisj α hVW) hxV hxW
    · intro V
      exact hf V.1 (hopen α V)
  haveI : Nonempty μ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
    exact ne_of_gt hμreg.pos
  refine sgb_Seq.lim hμreg hμlam (Cardinal.mk_ord_toType μ) hg fun x => ?_
  rw [tendsto_nhds]
  intro U hUopen hxU
  obtain ⟨α₀, hα₀⟩ := hfine (f x) U hUopen hxU
  filter_upwards [eventually_ge_atTop α₀] with β hβ
  have hcell : ∃ V ∈ P β, f x ∈ V := by
    have : f x ∈ ⋃₀ P β := by rw [hcover β]; exact Set.mem_univ _
    exact Set.mem_sUnion.mp this
  obtain ⟨V, hV, hfxV⟩ := hcell
  have hdisjβ : Pairwise (fun V W : P β => Disjoint (f ⁻¹' V.1) (f ⁻¹' W.1)) :=
    fun V W hVW => Set.disjoint_left.mpr fun x hxV hxW =>
      Set.disjoint_left.mp (hdisj β hVW) hxV hxW
  have hgx : g β x = rep β ⟨V, hV⟩ :=
    sgb_piecewise_apply hdisjβ (i := ⟨V, hV⟩) hfxV
  show g β x ∈ U
  rw [hgx]
  exact hα₀ β hβ ⟨V, hV⟩ hfxV (hrep β ⟨V, hV⟩ ⟨f x, hfxV⟩)

/-- Borel 代数在 ≤ λ 交下封闭（补-并-补）。 -/
theorem sgb_borel_iInter {ι : Type u} (hι : #ι ≤ lam) (A : ι → Set X)
    (hA : ∀ i, sgb_Borel lam (A i)) : sgb_Borel lam (⋂ i, A i) := by
  have h : sgb_Borel lam (⋃ i, (A i)ᶜ) :=
    sgb_Borel.union hι _ (fun i => (hA i).compl)
  have heq : (⋃ i, (A i)ᶜ)ᶜ = ⋂ i, A i := by
    ext x
    simp
  have h2 := h.compl
  rwa [heq] at h2

/-- 主定理反向（原文 §4 末）：Seq 函数 Borel 可测。连续函数显然；
κ 极限用开闭集 V 的最终正确性公式
f⁻¹(V) = ⋃_α ⋂_{β≥α} g_β⁻¹(V)，开集再写成 ≤ λ 个基本开闭集的并。 -/
theorem sgb_borelMeas_of_seq (hY : sgb_ClopenBasis lam Y) {f : X → Y}
    (hf : sgb_Seq lam f) : sgb_BorelMeas lam f := by
  induction hf with
  | cont hf =>
    intro U hU
    exact sgb_Borel.ofOpen (hf.isOpen_preimage U hU)
  | @lim ι _ _ _ κ hκ hκlam hmk g f hg hlim ih =>
    intro U hUopen
    obtain ⟨B, hBcl, hBlam, hBbasis⟩ := hY
    obtain ⟨𝒰, h𝒰B, h𝒰⟩ := hBbasis U hUopen
    have hcard : #𝒰 ≤ lam := (Cardinal.mk_le_mk_of_subset h𝒰B).trans hBlam
    have hpre : f ⁻¹' U = ⋃ V : 𝒰, f ⁻¹' V.1 := by
      rw [← h𝒰]
      ext x
      simp [Set.mem_sUnion]
    rw [hpre]
    refine sgb_Borel.union hcard _ fun V => ?_
    -- 开闭集 V 的最终正确性公式
    have hformula : f ⁻¹' V.1 = ⋃ α, ⋂ β : {β // α ≤ β}, (g β.1) ⁻¹' V.1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hx
        have hev : ∀ᶠ β in atTop, g β x ∈ V.1 :=
          hlim x ((hBcl V.1 (h𝒰B V.2)).isOpen.mem_nhds hx)
        obtain ⟨α, hα⟩ := eventually_atTop.mp hev
        exact ⟨α, fun β => hα β.1 β.2⟩
      · rintro ⟨α, hα⟩
        exact (hBcl V.1 (h𝒰B V.2)).isClosed.mem_of_tendsto (hlim x)
          (eventually_atTop.mpr ⟨α, fun β hβ => hα ⟨β, hβ⟩⟩)
    rw [hformula]
    refine sgb_Borel.union (hmk ▸ hκlam) _ fun α => ?_
    refine sgb_borel_iInter ?_ _ fun β => ih β.1 V.1 (hBcl V.1 (h𝒰B V.2)).isOpen
    exact (Cardinal.mk_subtype_le _).trans (hmk ▸ hκlam)

/-- 主定理（原文 §1，抽象版）：在 M_λ 刻画假设下，
Seq_λ(X,Y) = λ⁺-Borel 可测函数。μ = λ 得原文正则情形，
μ = cf(λ) 得 §5 奇异情形。 -/
theorem sgb_main {μ : Cardinal.{u}} (hM : sgb_Mlam lam μ X Y) (f : X → Y) :
    sgb_Seq lam f ↔ sgb_BorelMeas lam f := by
  constructor
  · exact sgb_borelMeas_of_seq hM.2.1
  · intro hf
    by_cases hY : Nonempty Y
    · haveI := hY
      exact sgb_seq_of_borelMeas hM hf
    · -- Y 空则 X 空，f 连续
      haveI : IsEmpty X := ⟨fun x => hY ⟨f x⟩⟩
      refine sgb_Seq.cont ?_
      rw [continuous_def]
      intro s _
      have : f ⁻¹' s = ∅ := Set.eq_empty_of_isEmpty _
      rw [this]
      exact isOpen_empty

/-- §5 奇异情形：μ = cf(λ) 时同一主定理（量化阶段数降为共尾度，
cf(λ) 正则由 `Cardinal.isRegular_cof`；原文球覆盖分划给出此假设包）。 -/
theorem sgb_main_singular (hlam : ℵ₀ ≤ lam)
    (hM : sgb_Mlam lam lam.ord.cof X Y) (f : X → Y) :
    sgb_Seq lam f ↔ sgb_BorelMeas lam f :=
  sgb_main hM f

/-- §5 注记的障碍：连通空间到离散 2 的 Seq 函数必常值
（连续函数常值，极限保持）。 -/
theorem sgb_seq_const_of_connected [ConnectedSpace X] {f : X → ULift.{u} Bool}
    (hf : sgb_Seq lam f) : ∀ x y, f x = f y := by
  suffices h : ∀ g : X → ULift.{u} Bool, sgb_Seq lam g → ∀ x y, g x = g y from h f hf
  intro g hg
  induction hg with
  | @cont g hf =>
    intro x y
    have hcl : IsClopen (g ⁻¹' {g x}) :=
      (isClopen_discrete {g x}).preimage hf
    have huniv := hcl.eq_univ ⟨x, rfl⟩
    have hy : y ∈ g ⁻¹' {g x} := huniv.symm ▸ Set.mem_univ y
    exact hy.symm
  | lim _ _ _ _ hlim ih =>
    intro x y
    have heq : (fun i => ‹_ → X → ULift.{u} Bool› i x) = (fun i => ‹_ → X → ULift.{u} Bool› i y) :=
      funext fun i => ih i x y
    exact tendsto_nhds_unique (hlim x) (heq ▸ hlim y)

/-- §5 注记：无开闭基条件时推广为假——连通 X 上非平凡 Borel 集的
指示函数 Borel 可测但不在 Seq 中。 -/
theorem sgb_connected_counterexample [ConnectedSpace X] (hlam : ℵ₀ ≤ lam)
    {A : Set X} (hA : sgb_Borel lam A) (hne : A.Nonempty) (hne2 : Aᶜ.Nonempty) :
    sgb_BorelMeas lam (sgb_ind A) ∧ ¬ sgb_Seq lam (sgb_ind A) := by
  constructor
  · intro U _
    have heq : sgb_ind A ⁻¹' U
        = (if (⟨true⟩ : ULift.{u} Bool) ∈ U then A else ∅)
          ∪ (if (⟨false⟩ : ULift.{u} Bool) ∈ U then Aᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ A <;> simp [sgb_ind, hx]
    rw [heq]
    have h2 : #(ULift.{u} Bool) ≤ lam := by
      have hmk : #(ULift.{u} Bool) = 2 := by simp
      rw [hmk]
      exact (by norm_num : (2 : Cardinal) ≤ ℵ₀).trans hlam
    have hunion := sgb_Borel.union (X := X) h2
      (fun b : ULift.{u} Bool => if b = ⟨true⟩ then
        (if (⟨true⟩ : ULift.{u} Bool) ∈ U then A else ∅)
        else (if (⟨false⟩ : ULift.{u} Bool) ∈ U then Aᶜ else ∅)) ?_
    · convert hunion using 1
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (h | h)
        · exact ⟨⟨true⟩, by simpa using h⟩
        · exact ⟨⟨false⟩, by simpa using h⟩
      · rintro ⟨⟨b⟩, h⟩
        cases b
        · exact Or.inr (by simpa using h)
        · exact Or.inl (by simpa using h)
    · intro ⟨b⟩
      cases b
      · rw [if_neg (by simp)]
        split
        · exact hA.compl
        · exact sgb_Borel.ofOpen isOpen_empty
      · rw [if_pos rfl]
        split
        · exact hA
        · exact sgb_Borel.ofOpen isOpen_empty
  · intro hseq
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := hne2
    have h := sgb_seq_const_of_connected hseq x y
    rw [sgb_ind_apply_mem hx, sgb_ind_apply_notMem hy] at h
    exact absurd h (by simp)

/-- κ.ord.ToType 的最小元（序数 0 对应元）。 -/
noncomputable def sgb_ordBot {κ : Cardinal.{u}} (hκ : κ.IsRegular) : κ.ord.ToType :=
  Ordinal.enum (· < ·) (α := κ.ord.ToType) ⟨0, by
    simp only [Set.mem_Iio]
    rw [show Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) = κ.ord from
      Ordinal.type_toType κ.ord]
    exact hκ.ord_pos⟩

theorem sgb_ordBot_le {κ : Cardinal.{u}} (hκ : κ.IsRegular) (α : κ.ord.ToType) :
    sgb_ordBot hκ ≤ α := by
  rw [← Ordinal.typein_le_typein' κ.ord]
  simp [sgb_ordBot, Ordinal.typein_enum]

/-- §5 Q8.3：p : Fin_λ → κ，p(d) = max(d ∩ κ)（κ 外坐标忽略，空交取最小元），
保序且共尾；κ 序列沿 p 重指标得收敛的 Fin_λ 网。坐标经 typein 识别：
t ∈ λ.ord.ToType 对应序数 typein t < λ.ord，落在 κ 内当且仅当 typein t < κ.ord。 -/
noncomputable def sgb_finLamCoord {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    lam.ord.ToType → κ.ord.ToType :=
  fun t =>
    if h : Ordinal.typein (α := lam.ord.ToType) (· < ·) t < κ.ord then
      Ordinal.enum (· < ·) (α := κ.ord.ToType) ⟨Ordinal.typein (α := lam.ord.ToType) (· < ·) t, by
        simp only [Set.mem_Iio]
        rwa [show Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) = κ.ord from
          Ordinal.type_toType κ.ord]⟩
    else sgb_ordBot hκ

noncomputable def sgb_finLamMap {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    Finset lam.ord.ToType → κ.ord.ToType :=
  fun d =>
    if h : (d.image (sgb_finLamCoord (lam := lam) hκ)).Nonempty
    then (d.image (sgb_finLamCoord (lam := lam) hκ)).max' h else sgb_ordBot hκ

theorem sgb_finLamMap_monotone {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    Monotone (sgb_finLamMap (lam := lam) hκ) := by
  intro d e hde
  unfold sgb_finLamMap
  split_ifs with hd he he
  · apply Finset.max'_le
    intro a ha
    exact Finset.le_max' _ _ (Finset.image_subset_image hde ha)
  · exact absurd (hd.mono (Finset.image_subset_image hde)) he
  · exact sgb_ordBot_le hκ _
  · exact le_rfl

theorem sgb_finLamMap_cofinal {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκlam : κ ≤ lam)
    (α : κ.ord.ToType) : ∃ d : Finset lam.ord.ToType,
      α ≤ sgb_finLamMap (lam := lam) hκ d := by
  -- d = {α 对应序数在 λ.ord.ToType 中的元}，则 p(d) = α
  have hαlt : Ordinal.typein (α := κ.ord.ToType) (· < ·) α < lam.ord :=
    (Ordinal.typein_lt_self α).trans_le (Cardinal.ord_le_ord.mpr hκlam)
  set t : lam.ord.ToType := Ordinal.enum (· < ·) (α := lam.ord.ToType) ⟨Ordinal.typein (α := κ.ord.ToType) (· < ·) α, by
    simp only [Set.mem_Iio]
    rwa [show Ordinal.type (· < · : lam.ord.ToType → lam.ord.ToType → Prop) = lam.ord from
      Ordinal.type_toType lam.ord]⟩ with ht
  refine ⟨{t}, ?_⟩
  have hφ : sgb_finLamCoord (lam := lam) hκ t = α := by
    unfold sgb_finLamCoord
    rw [dif_pos (by rw [ht, Ordinal.typein_enum]; exact Ordinal.typein_lt_self α)]
    have htypein : Ordinal.typein (α := lam.ord.ToType) (· < ·) t
        = Ordinal.typein (α := κ.ord.ToType) (· < ·) α := by
      rw [ht, Ordinal.typein_enum]
    have hsub : (⟨Ordinal.typein (α := lam.ord.ToType) (· < ·) t, by
          simp only [Set.mem_Iio]
          rw [show Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) = κ.ord from
            Ordinal.type_toType κ.ord, htypein]
          exact Ordinal.typein_lt_self α⟩ :
        Set.Iio (Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop)))
        = ⟨Ordinal.typein (α := κ.ord.ToType) (· < ·) α, by
          simp only [Set.mem_Iio]
          rw [show Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) = κ.ord from
            Ordinal.type_toType κ.ord]
          exact Ordinal.typein_lt_self α⟩ :=
      Subtype.ext htypein
    rw [hsub]
    exact Ordinal.enum_typein (· < ·) α
  refine le_of_eq ?_
  show α = sgb_finLamMap (lam := lam) hκ {t}
  unfold sgb_finLamMap
  simp only [Finset.image_singleton]
  rw [dif_pos (Finset.singleton_nonempty _), Finset.max'_singleton]
  exact hφ.symm

/-- Q8.3 重指标：κ 序列收敛 ⇒ 沿 p 的 Fin_λ 网收敛。 -/
theorem sgb_tendsto_finLam_comp {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκlam : κ ≤ lam)
    {g : κ.ord.ToType → Y} {L : Y} (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (g ∘ sgb_finLamMap (lam := lam) hκ) atTop (𝓝 L) :=
  hg.comp (tendsto_atTop_atTop_of_monotone (sgb_finLamMap_monotone hκ)
    (sgb_finLamMap_cofinal hκ hκlam))
