/-
二项边理想 v-数两公式整题形式化 · 剖面层。
覆盖：§1–§2 定义（nice、下横截、局部可容许）、Lemma 1、
§3 边界剖面构造与 Lemma 2（保留剖面 ⟺ 满足余部条件的割集，
nice 与合并的对应；标号在重命名意义下唯一，B、I、F_i、R 均可回收）。
分量 V_i 以其特征性质抽象（非空、两两不交、覆盖 V∖S、内部连通、
分量间无边），实际 G−S 的连通分支满足之，结论因此适用于原文设定。
-/
import BevnBase

namespace BinomialEdgeIdealVNumbers

open SimpleGraph Finset

/-- 固定割集 `S` 与 `G−S` 的分量族（以特征性质给出）。 -/
structure BevnSetup (V ι : Type) [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] where
  G : SimpleGraph V
  S : Finset V
  comp : ι → Finset V
  hS : IsCutset G S
  hcomp_ne : ∀ i, (comp i).Nonempty
  hcomp_disj : ∀ i j, i ≠ j → Disjoint (comp i) (comp j)
  hcomp_sub : ∀ i, comp i ⊆ Sᶜ
  hcomp_cover : ∀ x ∉ S, ∃ i, x ∈ comp i
  hcomp_conn : ∀ i, Conn G ↑(comp i)
  hcomp_noedge : ∀ i j, i ≠ j → ∀ x ∈ comp i, ∀ y ∈ comp j, ¬ G.Adj x y

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (σ : BevnSetup V ι)

namespace BevnSetup

theorem comp_unique {i j : ι} {x : V} (hi : x ∈ σ.comp i)
    (hj : x ∈ σ.comp j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (σ.hcomp_disj i j h) hi hj

theorem not_mem_S_of_mem_comp {i : ι} {x : V} (hx : x ∈ σ.comp i) :
    x ∉ σ.S := by
  have := σ.hcomp_sub i hx
  simpa using this

/-- 分量 `G_i` 完全（§1 的 `𝒦`）。 -/
def completeComp (i : ι) : Prop :=
  ∀ x ∈ σ.comp i, ∀ y ∈ σ.comp i, x ≠ y → σ.G.Adj x y

/-- `R` 关于 `S` nice（§1）：`G−R` 的分支不同时交两个 `V_i`。 -/
def Nice (R : Finset V) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ σ.comp i, x ∉ R → ∀ y ∈ σ.comp j, y ∉ R →
    ¬ Reach σ.G (↑R)ᶜ x y

/-- 下横截（§1 式 (1)）。 -/
def LowerTransversal (U : Finset V) : Prop :=
  U ⊆ σ.Sᶜ ∧ ∀ R : Finset V, IsCutset σ.G R → σ.Nice R → R ≠ σ.S →
    (R ∩ U).Nonempty

/-- 局部可容许（§2）：非完全分量上为连通支配集，完全分量任意。 -/
def LocalAdm (U : Finset V) : Prop :=
  U ⊆ σ.Sᶜ ∧ ∀ i, ¬ σ.completeComp i →
    IsCDSWithin σ.G ↑(σ.comp i) (U ∩ σ.comp i)

/-- 避开 `S` 的路径留在出发分量内。 -/
theorem reach_comp_of_avoid_S {X : Set V} {i : ι} {a b : V}
    (r : Reach σ.G X a b) (ha : a ∈ σ.comp i)
    (hX : ∀ w ∈ X, w ∉ σ.S) :
    b ∈ σ.comp i ∧ Reach σ.G (↑(σ.comp i) ∩ X) a b := by
  induction r with
  | refl haX => exact ⟨ha, Reach.refl ⟨ha, haX⟩⟩
  | @step a c b haX hcX h r ih =>
      obtain ⟨j, hj⟩ := σ.hcomp_cover c (hX c hcX)
      have hji : j = i := by
        by_contra hne
        exact σ.hcomp_noedge i j (Ne.symm hne) a ha c hj h
      subst hji
      obtain ⟨hb, hr⟩ := ih hj
      exact ⟨hb, Reach.step ⟨ha, haX⟩ ⟨hj, hcX⟩ h hr⟩

/-- Lemma 1（§2）：每个下横截局部可容许。 -/
theorem localAdm_of_lowerTransversal {U : Finset V}
    (hU : σ.LowerTransversal U) : σ.LocalAdm U := by
  classical
  refine ⟨hU.1, fun i hi => ?_⟩
  -- 对 G_i 用连通支配刻画；交割集由分离引理提升到全图
  apply cdsWithin_of_meets_cutsets (Finset.coe_subset.mpr Finset.inter_subset_right)
    (σ.hcomp_conn i)
  · -- G_i 非完全给出不相邻点对
    simp only [completeComp, not_forall, not_imp] at hi
    obtain ⟨a, ha, b, hb, habne, hab⟩ := hi
    exact ⟨a, ha, b, hb, habne, hab⟩
  · intro T hT hTne
    obtain ⟨hTA, ⟨a₀, ha₀comp, ha₀T⟩, hTcut⟩ := hT
    set D := σ.S ∪ T with hD
    have hsurv : a₀ ∉ D := by
      simp only [hD, Finset.mem_union, not_or]
      exact ⟨σ.not_mem_S_of_mem_comp ha₀comp, ha₀T⟩
    obtain ⟨D', hD'D, hD'cut, hD'sep⟩ := exists_cutsetWithin_separating
      (A := Set.univ) (Set.subset_univ _)
      ⟨a₀, Set.mem_univ a₀, hsurv⟩
      (fun a b => a ∉ D ∧ b ∉ D ∧ ¬ Reach σ.G (↑D)ᶜ a b)
      (by rintro a b ⟨ha, hb, hsep⟩
          exact ⟨Set.mem_univ a, ha, Set.mem_univ b, hb, by simpa [Set.diff_eq] using hsep⟩)
    have hD'cut' : IsCutset σ.G D' := isCutsetWithin_univ.mp hD'cut
    have hsep' : ∀ a b, a ∉ D → b ∉ D → ¬ Reach σ.G (↑D)ᶜ a b →
        ¬ Reach σ.G (↑D')ᶜ a b := by
      intro a b ha hb h
      have := hD'sep a b ⟨ha, hb, h⟩
      simpa [Set.diff_eq] using this
    -- T ⊆ D'：T 中点在 G_i 内分隔的邻居在全图 D 外仍分隔
    have hTD' : T ⊆ D' := by
      intro x hxT
      by_contra hxD'
      obtain ⟨y, z, hycomp, hyT, hzcomp, hzT, hadjy, hadjz, hnr⟩ :=
        hTcut x hxT
      have hyD : y ∉ D := by
        simp only [hD, Finset.mem_union, not_or]
        exact ⟨σ.not_mem_S_of_mem_comp hycomp, hyT⟩
      have hzD : z ∉ D := by
        simp only [hD, Finset.mem_union, not_or]
        exact ⟨σ.not_mem_S_of_mem_comp hzcomp, hzT⟩
      have hnrD : ¬ Reach σ.G (↑D)ᶜ y z := by
        intro hr
        obtain ⟨-, hr'⟩ := σ.reach_comp_of_avoid_S hr hycomp
          (fun w hw hwS => hw (by
            simp only [hD, Finset.coe_union, Set.mem_union, Finset.mem_coe]
            exact Or.inl hwS))
        refine hnr (hr'.mono (fun w hw => ?_))
        obtain ⟨hw1, hw2⟩ := hw
        refine ⟨hw1, fun hwT => hw2 ?_⟩
        simp only [hD, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inr hwT
      exact hsep' y z hyD hzD hnrD
        ((Reach.of_adj (by simpa using fun h => hyD (hD'D h))
          (by simpa using hxD') hadjy.symm).trans
          (Reach.of_adj (by simpa using hxD')
            (by simpa using fun h => hzD (hD'D h)) hadjz))
    -- D' nice
    have hnice : σ.Nice D' := by
      intro i' j' hij x hxcomp hxD' y hycomp hyD' hr
      have hxD : x ∉ D := by
        simp only [hD, Finset.mem_union, not_or]
        refine ⟨σ.not_mem_S_of_mem_comp hxcomp, fun hxT => hxD' (hTD' hxT)⟩
      have hyD : y ∉ D := by
        simp only [hD, Finset.mem_union, not_or]
        refine ⟨σ.not_mem_S_of_mem_comp hycomp, fun hyT => hyD' (hTD' hyT)⟩
      have hnrD : ¬ Reach σ.G (↑D)ᶜ x y := by
        intro hrD
        obtain ⟨hyi', -⟩ := σ.reach_comp_of_avoid_S hrD hxcomp
          (fun w hw hwS => hw (by
            simp only [hD, Finset.coe_union, Set.mem_union, Finset.mem_coe]
            exact Or.inl hwS))
        exact hij (σ.comp_unique hycomp hyi').symm
      exact hsep' x y hxD hyD hnrD hr
    -- D' ≠ S 且交 U，交点落在 T ∩ U_i
    have hD'S : D' ≠ σ.S := by
      obtain ⟨t, ht⟩ := hTne
      intro h
      have htS : t ∈ σ.S := h ▸ hTD' ht
      exact σ.not_mem_S_of_mem_comp (hTA ht) htS
    obtain ⟨x, hx⟩ := hU.2 D' hD'cut' hnice hD'S
    obtain ⟨hxD', hxU⟩ := Finset.mem_inter.mp hx
    have hxS : x ∉ σ.S := by
      have := hU.1 hxU
      simpa using this
    have hxT : x ∈ T := by
      have := hD'D hxD'
      simp only [hD, Finset.mem_union] at this
      rcases this with h | h
      · exact absurd h hxS
      · exact h
    exact ⟨x, Finset.mem_inter.mpr ⟨hxT,
      Finset.mem_inter.mpr ⟨hxU, hTA hxT⟩⟩⟩

end BevnSetup

/-- §3 边界剖面：`B ⊆ S` 存活旧割点、活跃指标 `I`、块标号
（划分 `Π` 以标号函数给出，标号在重命名意义下唯一）。 -/
structure BevnProfile {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (σ : BevnSetup V ι) where
  α : Type
  [instDecEqα : DecidableEq α]
  B : Finset V
  I : Finset ι
  label : ι ⊕ V → α

namespace BevnProfile

variable {σ : BevnSetup V ι} (p : BevnProfile σ)

/-- 强制存活集 `F_i`（§3 式 (3)）。 -/
noncomputable def F (i : ι) : Finset V :=
  if i ∈ p.I then
    @Finset.filter V (fun x => ∀ y ∈ p.B, σ.G.Adj x y →
      p.label (Sum.inl i) = p.label (Sum.inr y)) (Classical.decPred _)
      (σ.comp i)
  else ∅

/-- 块 `P` 的拟存活分支 `Y_P`（§3 步骤 4），以标号 `q` 索引。 -/
def Y (q : p.α) : Set V :=
  {x | (x ∈ p.B ∧ p.label (Sum.inr x) = q) ∨
    ∃ i ∈ p.I, p.label (Sum.inl i) = q ∧ x ∈ p.F i}

/-- 剖面确定的删除集 `R`（§3 步骤 5）。 -/
noncomputable def R : Finset V :=
  @Finset.filter V (fun x => ∀ q, x ∉ p.Y q) (Classical.decPred _)
    Finset.univ

/-- 剖面 nice（§3）：投影划分 `Π̂` 的块均为单点。 -/
def Nice : Prop :=
  ∀ i ∈ p.I, ∀ j ∈ p.I, p.label (Sum.inl i) = p.label (Sum.inl j) → i = j

/-- 保留剖面（§3 步骤 1–5 的全部检查）。 -/
def Retained : Prop :=
  p.B ⊆ σ.S ∧
  (∀ i, ¬ σ.completeComp i → i ∈ p.I) ∧
  (p.I.Nonempty ∨ p.B.Nonempty) ∧
  (∀ x ∈ p.B, ∀ y ∈ p.B, Reach σ.G ↑p.B x y →
    p.label (Sum.inr x) = p.label (Sum.inr y)) ∧
  (∀ i ∈ p.I, (p.F i).Nonempty ∧ Conn σ.G ↑(p.F i)) ∧
  (∀ q, (∃ i ∈ p.I, p.label (Sum.inl i) = q) ∨
      (∃ x ∈ p.B, p.label (Sum.inr x) = q) → Conn σ.G (p.Y q)) ∧
  (∀ x ∈ p.R, ∃ q r, q ≠ r ∧ (∃ y ∈ p.Y q, σ.G.Adj x y) ∧
    (∃ z ∈ p.Y r, σ.G.Adj x z))

theorem mem_F {i : ι} (hi : i ∈ p.I) {x : V} :
    x ∈ p.F i ↔ x ∈ σ.comp i ∧ ∀ y ∈ p.B, σ.G.Adj x y →
      p.label (Sum.inl i) = p.label (Sum.inr y) := by
  simp [F, hi]

theorem not_mem_R_iff {x : V} : x ∉ p.R ↔ ∃ q, x ∈ p.Y q := by
  classical
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_not]

theorem mem_Y_label_inl {i : ι} (hi : i ∈ p.I) {x : V} (hx : x ∈ p.F i) :
    x ∈ p.Y (p.label (Sum.inl i)) :=
  Or.inr ⟨i, hi, rfl, hx⟩

theorem mem_Y_label_inr {x : V} (hx : x ∈ p.B) :
    x ∈ p.Y (p.label (Sum.inr x)) :=
  Or.inl ⟨hx, rfl⟩

/-- 活跃分量余部恰为 `F_i`；非活跃分量全删（Lemma 2 回收）。 -/
theorem F_eq_comp_sdiff_R (hp : p.Retained) {i : ι} (hi : i ∈ p.I) :
    p.F i = σ.comp i \ p.R := by
  ext x
  constructor
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨((p.mem_F hi).mp hx).1, ?_⟩
    rw [p.not_mem_R_iff]
    exact ⟨_, p.mem_Y_label_inl hi hx⟩
  · intro hx
    obtain ⟨hxcomp, hxR⟩ := Finset.mem_sdiff.mp hx
    rw [p.not_mem_R_iff] at hxR
    obtain ⟨q, hq⟩ := hxR
    rcases hq with ⟨hxB, -⟩ | ⟨j, hj, -, hxF⟩
    · exact absurd (hp.1 hxB) (σ.not_mem_S_of_mem_comp hxcomp)
    · have hji : j = i :=
        σ.comp_unique ((p.mem_F hj).mp hxF).1 hxcomp
      rwa [hji] at hxF

theorem comp_subset_R_of_not_mem_I (hp : p.Retained) {i : ι} (hi : i ∉ p.I) :
    σ.comp i ⊆ p.R := by
  intro x hxcomp
  by_contra hxR
  rw [p.not_mem_R_iff] at hxR
  obtain ⟨q, hq⟩ := hxR
  rcases hq with ⟨hxB, -⟩ | ⟨j, hj, -, hxF⟩
  · exact σ.not_mem_S_of_mem_comp hxcomp (hp.1 hxB)
  · exact hi (σ.comp_unique hxcomp ((p.mem_F hj).mp hxF).1 ▸ hj)

theorem mem_B_iff (hp : p.Retained) {x : V} (hxS : x ∈ σ.S) : x ∈ p.B ↔ x ∉ p.R := by
  constructor
  · intro hxB
    rw [p.not_mem_R_iff]
    exact ⟨_, p.mem_Y_label_inr hxB⟩
  · intro hxR
    rw [p.not_mem_R_iff] at hxR
    obtain ⟨q, hq⟩ := hxR
    rcases hq with ⟨hxB, -⟩ | ⟨j, hj, -, hxF⟩
    · exact hxB
    · exact absurd hxS
        (σ.not_mem_S_of_mem_comp ((p.mem_F hj).mp hxF).1)

/-- 不同块之间无边（§3 步骤 4）。 -/
theorem label_eq_of_adj_mem_Y (hp : p.Retained) {q r : p.α} {x z : V}
    (hx : x ∈ p.Y q) (hz : z ∈ p.Y r) (hadj : σ.G.Adj x z) : q = r := by
  rcases hx with ⟨hxB, hxq⟩ | ⟨i, hi, hiq, hxF⟩ <;>
    rcases hz with ⟨hzB, hzr⟩ | ⟨j, hj, hjr, hzF⟩
  · rw [← hxq, ← hzr]
    exact hp.2.2.2.1 x hxB z hzB (Reach.of_adj hxB hzB hadj)
  · rw [← hxq, ← hjr]
    exact (((p.mem_F hj).mp hzF).2 x hxB hadj.symm).symm
  · rw [← hiq, ← hzr]
    exact ((p.mem_F hi).mp hxF).2 z hzB hadj
  · by_cases hij : i = j
    · subst hij; rw [← hiq, ← hjr]
    · exact absurd hadj (σ.hcomp_noedge i j hij x
        ((p.mem_F hi).mp hxF).1 z ((p.mem_F hj).mp hzF).1)

theorem label_eq_of_reach_mem_Y (hp : p.Retained) {q r : p.α} {x y : V}
    (hr : Reach σ.G (↑p.R)ᶜ x y) (hx : x ∈ p.Y q) (hy : y ∈ p.Y r) :
    q = r := by
  induction hr with
  | refl _ =>
      -- 同一点属于两块则标号相等：由无跨边论证的退化情形
      rcases hx with ⟨hxB, hxq⟩ | ⟨i, hi, hiq, hxF⟩ <;>
        rcases hy with ⟨hyB, hyr⟩ | ⟨j, hj, hjr, hyF⟩
      · rw [← hxq, ← hyr]
      · exact absurd (hp.1 hxB)
          (σ.not_mem_S_of_mem_comp ((p.mem_F hj).mp hyF).1)
      · exact absurd (hp.1 hyB)
          (σ.not_mem_S_of_mem_comp ((p.mem_F hi).mp hxF).1)
      · have hij : i = j :=
          σ.comp_unique ((p.mem_F hi).mp hxF).1 ((p.mem_F hj).mp hyF).1
        subst hij; rw [← hiq, ← hjr]
  | @step a c b ha hc h r ih =>
      have hcR : c ∉ p.R := by simpa using hc
      rw [p.not_mem_R_iff] at hcR
      obtain ⟨s, hs⟩ := hcR
      have hqs : q = s := p.label_eq_of_adj_mem_Y hp hx hs h
      rw [← hqs] at hs
      exact ih hs hy

theorem conn_Y_of_mem (hp : p.Retained) {q : p.α} {x : V}
    (hx : x ∈ p.Y q) : Conn σ.G (p.Y q) := by
  apply hp.2.2.2.2.2.1
  rcases hx with ⟨hxB, hxq⟩ | ⟨i, hi, hiq, -⟩
  · exact Or.inr ⟨x, hxB, hxq⟩
  · exact Or.inl ⟨i, hi, hiq⟩

theorem reach_of_mem_Y (hp : p.Retained) {q : p.α} {x y : V}
    (hx : x ∈ p.Y q) (hy : y ∈ p.Y q) : Reach σ.G (↑p.R)ᶜ x y :=
  ((p.conn_Y_of_mem hp hx) x hx y hy).mono (fun w hw => by
    simp only [Set.mem_compl_iff, Finset.mem_coe]
    rw [p.not_mem_R_iff]
    exact ⟨q, hw⟩)

/-- Lemma 2 正向：保留剖面给出割集，余部满足条件。 -/
theorem isCutset_R (hp : p.Retained) : IsCutset σ.G p.R := by
  constructor
  · -- 非空划分给出存活点
    intro hR
    rcases hp.2.2.1 with ⟨i, hi⟩ | ⟨x, hxB⟩
    · obtain ⟨x, hxF⟩ := (hp.2.2.2.2.1 i hi).1
      have hxR : x ∉ p.R := by
        rw [p.not_mem_R_iff]
        exact ⟨_, p.mem_Y_label_inl hi hxF⟩
      exact hxR (hR ▸ Finset.mem_univ x)
    · have hxR : x ∉ p.R := by
        rw [p.not_mem_R_iff]
        exact ⟨_, p.mem_Y_label_inr hxB⟩
      exact hxR (hR ▸ Finset.mem_univ x)
  · intro x hxR
    obtain ⟨q, r, hqr, ⟨y, hy, hadjy⟩, ⟨z, hz, hadjz⟩⟩ := hp.2.2.2.2.2.2 x hxR
    refine ⟨y, z, ?_, ?_, hadjy, hadjz, fun hr => hqr
      (p.label_eq_of_reach_mem_Y hp hr hy hz)⟩
    · rw [p.not_mem_R_iff]; exact ⟨q, hy⟩
    · rw [p.not_mem_R_iff]; exact ⟨r, hz⟩

/-- Lemma 2：剖面 nice ⟺ `R` nice。 -/
theorem nice_iff (hp : p.Retained) : p.Nice ↔ σ.Nice p.R := by
  constructor
  · intro hnice i j hij x hxcomp hxR y hycomp hyR hr
    have hi : i ∈ p.I := by
      by_contra hi
      exact hxR (p.comp_subset_R_of_not_mem_I hp hi hxcomp)
    have hj : j ∈ p.I := by
      by_contra hj
      exact hyR (p.comp_subset_R_of_not_mem_I hp hj hycomp)
    have hxF : x ∈ p.F i := by
      rw [p.F_eq_comp_sdiff_R hp hi]
      exact Finset.mem_sdiff.mpr ⟨hxcomp, hxR⟩
    have hyF : y ∈ p.F j := by
      rw [p.F_eq_comp_sdiff_R hp hj]
      exact Finset.mem_sdiff.mpr ⟨hycomp, hyR⟩
    exact hij (hnice i hi j hj
      (p.label_eq_of_reach_mem_Y hp hr (p.mem_Y_label_inl hi hxF)
        (p.mem_Y_label_inl hj hyF)))
  · intro hnice i hi j hj hlabel
    by_contra hij
    obtain ⟨x, hxF⟩ := (hp.2.2.2.2.1 i hi).1
    obtain ⟨y, hyF⟩ := (hp.2.2.2.2.1 j hj).1
    have hxcomp := ((p.mem_F hi).mp hxF).1
    have hycomp := ((p.mem_F hj).mp hyF).1
    have hxR : x ∉ p.R := by
      rw [p.not_mem_R_iff]; exact ⟨_, p.mem_Y_label_inl hi hxF⟩
    have hyR : y ∉ p.R := by
      rw [p.not_mem_R_iff]; exact ⟨_, p.mem_Y_label_inl hj hyF⟩
    refine hnice i j hij x hxcomp hxR y hycomp hyR ?_
    have hy' : y ∈ p.Y (p.label (Sum.inl i)) := by
      rw [hlabel]; exact p.mem_Y_label_inl hj hyF
    exact p.reach_of_mem_Y hp (p.mem_Y_label_inl hi hxF) hy'

/-- Lemma 2：标号相同 ⟺ 两分量余部在新图中合并。 -/
theorem label_eq_iff_merge (hp : p.Retained) {i j : ι}
    (hi : i ∈ p.I) (hj : j ∈ p.I) :
    p.label (Sum.inl i) = p.label (Sum.inl j) ↔
      ∃ x ∈ σ.comp i, x ∉ p.R ∧ ∃ y ∈ σ.comp j, y ∉ p.R ∧
        Reach σ.G (↑p.R)ᶜ x y := by
  constructor
  · intro hlabel
    obtain ⟨x, hxF⟩ := (hp.2.2.2.2.1 i hi).1
    obtain ⟨y, hyF⟩ := (hp.2.2.2.2.1 j hj).1
    have hy' : y ∈ p.Y (p.label (Sum.inl i)) := by
      rw [hlabel]; exact p.mem_Y_label_inl hj hyF
    refine ⟨x, ((p.mem_F hi).mp hxF).1, ?_, y, ((p.mem_F hj).mp hyF).1, ?_,
      p.reach_of_mem_Y hp (p.mem_Y_label_inl hi hxF) hy'⟩
    · rw [p.not_mem_R_iff]; exact ⟨_, p.mem_Y_label_inl hi hxF⟩
    · rw [p.not_mem_R_iff]; exact ⟨_, p.mem_Y_label_inl hj hyF⟩
  · rintro ⟨x, hxcomp, hxR, y, hycomp, hyR, hr⟩
    have hxF : x ∈ p.F i := by
      rw [p.F_eq_comp_sdiff_R hp hi]
      exact Finset.mem_sdiff.mpr ⟨hxcomp, hxR⟩
    have hyF : y ∈ p.F j := by
      rw [p.F_eq_comp_sdiff_R hp hj]
      exact Finset.mem_sdiff.mpr ⟨hycomp, hyR⟩
    exact p.label_eq_of_reach_mem_Y hp hr (p.mem_Y_label_inl hi hxF)
      (p.mem_Y_label_inl hj hyF)

end BevnProfile


namespace BevnSetup

/-- Lemma 2 反向：余部满足条件的割集来自唯一（标号重命名意义下）
保留剖面；`B = S∖R`、`I` 为余部非空指标、`F_i = V_i∖R` 均回收。
实质点是式 (3) 的反包含：`F_i` 中被删点的一切存活邻居落在同一
分支，与割集性矛盾，故 `F_i` 中点被迫存活。 -/
theorem exists_profile_of_cutset (R : Finset V) (hR : IsCutset σ.G R)
    (hrem : ∀ i, ¬ σ.completeComp i →
      (σ.comp i \ R).Nonempty ∧ Conn σ.G ↑(σ.comp i \ R)) :
    ∃ p : BevnProfile σ, p.Retained ∧ p.R = R ∧ p.B = σ.S \ R ∧
      (∀ i, i ∈ p.I ↔ (σ.comp i \ R).Nonempty) ∧
      ∀ i ∈ p.I, p.F i = σ.comp i \ R := by
  classical
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∉ R := by
    by_contra hc
    push_neg at hc
    exact hR.1 (Finset.eq_univ_of_forall hc)
  -- 余部恒连通：非完全由假设，完全由完全性
  have hconn_rem : ∀ i, Conn σ.G ↑(σ.comp i \ R) := by
    intro i
    by_cases hi : σ.completeComp i
    · intro a ha b hb
      obtain ⟨hacomp, haR⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hbcomp, hbR⟩ := Finset.mem_sdiff.mp hb
      by_cases hab : a = b
      · subst hab; exact Reach.refl ha
      · exact Reach.of_adj ha hb (hi a hacomp b hbcomp hab)
    · exact (hrem i hi).2
  set α := (σ.G.induce (↑R)ᶜ).ConnectedComponent with hα
  set mk : ∀ x : V, x ∉ R → α :=
    fun x hx => (σ.G.induce (↑R)ᶜ).connectedComponentMk ⟨x, by simpa using hx⟩
    with hmk
  have mk_eq_iff {x y : V} (hx : x ∉ R) (hy : y ∉ R) :
      mk x hx = mk y hy ↔ Reach σ.G (↑R)ᶜ x y := by
    show (σ.G.induce (↑R)ᶜ).connectedComponentMk ⟨x, hx⟩ =
        (σ.G.induce (↑R)ᶜ).connectedComponentMk ⟨y, hy⟩ ↔
        Reach σ.G (↑R)ᶜ x y
    rw [ConnectedComponent.eq]
    exact (Reach.iff_induce (G := σ.G) (A := (↑R)ᶜ) (a := x) (b := y) hx hy).symm
  set B := σ.S \ R with hB
  set I := Finset.univ.filter (fun i => (σ.comp i \ R).Nonempty) with hI
  set label : ι ⊕ V → α := Sum.elim
    (fun i => if h : (σ.comp i \ R).Nonempty then
      mk h.choose (Finset.mem_sdiff.mp h.choose_spec).2 else mk s₀ hs₀)
    (fun x => if h : x ∉ R then mk x h else mk s₀ hs₀) with hlabel
  set p : BevnProfile σ := ⟨α, B, I, label⟩ with hp
  have hI_iff : ∀ i, i ∈ p.I ↔ (σ.comp i \ R).Nonempty := by
    intro i
    show i ∈ I ↔ (σ.comp i \ R).Nonempty
    simp [hI]
  have label_inr {x : V} (hx : x ∉ R) :
      p.label (Sum.inr x) = mk x hx := by
    show (if h : x ∉ R then mk x h else mk s₀ hs₀) = mk x hx
    rw [dif_pos hx]
  have label_inl {i : ι} {x : V} (hx : x ∈ σ.comp i \ R) :
      p.label (Sum.inl i) = mk x (Finset.mem_sdiff.mp hx).2 := by
    have hne : (σ.comp i \ R).Nonempty := ⟨x, hx⟩
    show (if h : (σ.comp i \ R).Nonempty then
        mk h.choose (Finset.mem_sdiff.mp h.choose_spec).2
        else mk s₀ hs₀) = mk x (Finset.mem_sdiff.mp hx).2
    rw [dif_pos hne, mk_eq_iff (Finset.mem_sdiff.mp hne.choose_spec).2
      (Finset.mem_sdiff.mp hx).2]
    exact ((hconn_rem i) _ hne.choose_spec _ hx).mono
      (fun w hw => by
        simp only [Set.mem_compl_iff, Finset.mem_coe]
        exact (Finset.mem_sdiff.mp hw).2)
  -- F_i = V_i ∖ R（式 (3) 两包含）
  have hF : ∀ i ∈ p.I, p.F i = σ.comp i \ R := by
    intro i hi
    ext x
    rw [p.mem_F hi]
    constructor
    · rintro ⟨hxcomp, hxF⟩
      refine Finset.mem_sdiff.mpr ⟨hxcomp, fun hxR => ?_⟩
      obtain ⟨y, z, hyR, hzR, hadjy, hadjz, hnr⟩ := hR.2 x hxR
      -- y、z 的标号都等于 label i，故同分支，矛盾
      have hlab : ∀ w : V, ∀ hwR : w ∉ R, σ.G.Adj x w →
          mk w hwR = p.label (Sum.inl i) := by
        intro w hwR hadjw
        by_cases hwS : w ∈ σ.S
        · have hwB : w ∈ p.B := Finset.mem_sdiff.mpr ⟨hwS, hwR⟩
          rw [← label_inr hwR]
          exact (hxF w hwB hadjw).symm
        · obtain ⟨j, hj⟩ := σ.hcomp_cover w hwS
          have hji : j = i := by
            by_contra hne
            exact σ.hcomp_noedge i j (Ne.symm hne) x hxcomp w hj hadjw
          subst hji
          exact (label_inl (Finset.mem_sdiff.mpr ⟨hj, hwR⟩)).symm
      exact hnr ((mk_eq_iff hyR hzR).mp
        ((hlab y hyR hadjy).trans (hlab z hzR hadjz).symm))
    · intro hx
      obtain ⟨hxcomp, hxR⟩ := Finset.mem_sdiff.mp hx
      refine ⟨hxcomp, fun y hyB hadjy => ?_⟩
      have hyR : y ∉ R := (Finset.mem_sdiff.mp hyB).2
      rw [label_inl hx, label_inr hyR, mk_eq_iff hxR hyR]
      exact Reach.of_adj hxR hyR hadjy
  -- Y_q 恰为标号 q 的存活点集
  have hY_mem : ∀ {q : α} {x : V}, x ∈ p.Y q → ∃ hxR : x ∉ R, mk x hxR = q := by
    intro q x hx
    rcases hx with ⟨hxB, hxq⟩ | ⟨i, hi, hiq, hxF⟩
    · have hxR : x ∉ R := (Finset.mem_sdiff.mp hxB).2
      exact ⟨hxR, by rw [← label_inr hxR]; exact hxq⟩
    · have hxR : x ∉ R := by
        have := hxF
        rw [hF i hi] at this
        exact (Finset.mem_sdiff.mp this).2
      refine ⟨hxR, ?_⟩
      rw [← hiq]
      exact (label_inl (by rw [← hF i hi]; exact hxF)).symm
  have hY_of : ∀ {x : V} (hxR : x ∉ R), x ∈ p.Y (mk x hxR) := by
    intro x hxR
    by_cases hxS : x ∈ σ.S
    · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxS, hxR⟩, label_inr hxR⟩
    · obtain ⟨i, hi⟩ := σ.hcomp_cover x hxS
      have hiI : i ∈ p.I := (hI_iff i).mpr
        ⟨x, Finset.mem_sdiff.mpr ⟨hi, hxR⟩⟩
      exact Or.inr ⟨i, hiI, label_inl (Finset.mem_sdiff.mpr ⟨hi, hxR⟩),
        by rw [hF i hiI]; exact Finset.mem_sdiff.mpr ⟨hi, hxR⟩⟩
  have hpR : p.R = R := by
    ext x
    constructor
    · intro hx
      by_contra hxR
      exact (p.not_mem_R_iff.mpr ⟨mk x hxR, hY_of hxR⟩) hx
    · intro hxR
      by_contra hx
      rw [p.not_mem_R_iff] at hx
      obtain ⟨q, hq⟩ := hx
      exact (hY_mem hq).1 hxR
  refine ⟨p, ⟨Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpR, rfl,
    hI_iff, hF⟩
  · intro i hi
    exact (hI_iff i).mpr (hrem i hi).1
  · by_cases hsS : s₀ ∈ σ.S
    · exact Or.inr ⟨s₀, Finset.mem_sdiff.mpr ⟨hsS, hs₀⟩⟩
    · obtain ⟨i, hi⟩ := σ.hcomp_cover s₀ hsS
      exact Or.inl ⟨i, (hI_iff i).mpr ⟨s₀, Finset.mem_sdiff.mpr ⟨hi, hs₀⟩⟩⟩
  · intro x hxB y hyB hr
    have hxR : x ∉ R := (Finset.mem_sdiff.mp hxB).2
    have hyR : y ∉ R := (Finset.mem_sdiff.mp hyB).2
    rw [label_inr hxR, label_inr hyR, mk_eq_iff hxR hyR]
    exact hr.mono (fun w hw => by
      simp only [Set.mem_compl_iff, Finset.mem_coe]
      exact (Finset.mem_sdiff.mp hw).2)
  · intro i hi
    rw [hF i hi]
    exact ⟨(hI_iff i).mp hi, hconn_rem i⟩
  · intro q _
    intro a ha b hb
    obtain ⟨haR, haq⟩ := hY_mem ha
    obtain ⟨hbR, hbq⟩ := hY_mem hb
    have hr : Reach σ.G (↑R)ᶜ a b :=
      (mk_eq_iff haR hbR).mp (haq.trans hbq.symm)
    refine hr.restrict (fun w hw => ?_)
    have hwR : w ∉ R := by
      have := hw.mem_right
      simpa using this
    have hwm : mk w hwR = q := by
      rw [← haq, mk_eq_iff hwR haR]
      exact hw.symm
    -- w ∈ Y q：由标号刻画
    by_cases hwS : w ∈ σ.S
    · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hwS, hwR⟩,
        by rw [label_inr hwR]; exact hwm⟩
    · obtain ⟨i, hi⟩ := σ.hcomp_cover w hwS
      have hiI : i ∈ p.I := (hI_iff i).mpr
        ⟨w, Finset.mem_sdiff.mpr ⟨hi, hwR⟩⟩
      exact Or.inr ⟨i, hiI,
        by rw [label_inl (Finset.mem_sdiff.mpr ⟨hi, hwR⟩)]; exact hwm,
        by rw [hF i hiI]; exact Finset.mem_sdiff.mpr ⟨hi, hwR⟩⟩
  · intro x hx
    rw [hpR] at hx
    obtain ⟨y, z, hyR, hzR, hadjy, hadjz, hnr⟩ := hR.2 x hx
    exact ⟨mk y hyR, mk z hzR,
      fun h => hnr ((mk_eq_iff hyR hzR).mp h),
      ⟨y, hY_of hyR, hadjy⟩, ⟨z, hY_of hzR, hadjz⟩⟩

/-- 桥（§3 末）：局部可容许支撑与之不交的每个割集都出现在
保留剖面清单中。 -/
theorem exists_profile_of_localAdm_disjoint {U R : Finset V}
    (hU : σ.LocalAdm U) (hR : IsCutset σ.G R) (hdisj : Disjoint R U) :
    ∃ p : BevnProfile σ, p.Retained ∧ p.R = R ∧ (p.Nice ↔ σ.Nice R) := by
  obtain ⟨p, hp, hpR, -, -, -⟩ := σ.exists_profile_of_cutset R hR (fun i hi => by
    obtain ⟨hconn, hne⟩ := conn_diff_of_cdsWithin (hU.2 i hi)
      (Disjoint.mono_right Finset.inter_subset_left hdisj)
    rw [← Finset.coe_sdiff] at hconn hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩, hconn⟩)
  exact ⟨p, hp, hpR, by rw [← hpR]; exact p.nice_iff hp⟩

end BevnSetup

end BinomialEdgeIdealVNumbers
