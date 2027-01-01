module

public import MaximalHereditary
public import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
open Set Filter Topology
open scoped Topology
namespace Amorocho

/-- 离散可数乘积的子空间前缀柱集。 -/
def mh_Cyl {α : Type*} {P : Set (ℕ → α)} (a : P) (d : ℕ) : Set P :=
  {b | ∀ n < d, b.val n = a.val n}

theorem mh_cyl_clopen {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {P : Set (ℕ → α)} (a : P) (d : ℕ) : IsClopen (mh_Cyl a d) := by
  have he : mh_Cyl a d = ⋂ i : Fin d, (fun b : P => b.val i.val) ⁻¹' {a.val i.val} := by
    ext b
    simp only [mh_Cyl,mem_ofPred_eq,mem_iInter,mem_preimage,mem_singleton_iff]
    exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  rw [he]
  exact ⟨isClosed_iInter fun i => (isClosed_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val),
    isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage ((continuous_apply i.val).comp continuous_subtype_val)⟩

/-- 任意开邻域中包含某一有限初段柱集，而不必使用非有限坐标。 -/
theorem mh_cyl_basis {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {P : Set (ℕ → α)} (a : P) {U : Set P} :
    U ∈ 𝓝 a ↔ ∃ d, mh_Cyl a d ⊆ U := by
  constructor
  · intro hU
    obtain ⟨V,hV,hVU⟩ := (mem_nhds_subtype P a U).mp hU
    rw [nhds_pi,Filter.mem_pi'] at hV
    obtain ⟨I,t,ht,hsub⟩ := hV
    obtain ⟨d,hd⟩ := mh_fin_bounded I
    refine ⟨d,fun b hb => hVU (hsub ?_)⟩
    intro i hi
    rw [show b.val i = a.val i from hb i (Finset.mem_range.mp (hd hi))]
    exact mem_of_mem_nhds (ht i)
  · rintro ⟨d,hd⟩
    exact mem_of_superset ((mh_cyl_clopen a d).2.mem_nhds (by intro n _; rfl)) hd

/-- 柱集为闭邻域基，故局部紧性恰为每点有紧柱邻域。 -/
theorem mh_lc_cyl_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (P : Set (ℕ → α)) :
    LocallyCompactSpace P ↔ ∀ a : P, ∃ d, IsCompact (mh_Cyl a d) := by
  constructor
  · intro h a
    obtain ⟨K,hK,hKa⟩ := exists_compact_mem_nhds a
    obtain ⟨d,hd⟩ := (mh_cyl_basis a).mp hKa
    exact ⟨d,hK.of_isClosed_subset (mh_cyl_clopen a d).1 hd⟩
  · intro h
    refine ⟨fun a U hU => ?_⟩
    obtain ⟨d,hd⟩ := h a
    obtain ⟨e,he⟩ := (mh_cyl_basis a).mp hU
    have hsub (i : ℕ) (hi : i ≤ max d e) : mh_Cyl a (max d e) ⊆ mh_Cyl a i :=
      fun b hb n hn => hb n (hn.trans_le hi)
    exact ⟨mh_Cyl a (max d e),(mh_cyl_basis a).mpr ⟨_,Subset.rfl⟩,
      (hsub e (le_max_right _ _)).trans he,hd.of_isClosed_subset (mh_cyl_clopen a _).1 (hsub d (le_max_left _ _))⟩

theorem mh_same_pfx {a b : mh_Space} {d : ℕ} :
    mh_pfx b d = mh_pfx a d ↔ ∀ n < d, b n = a n := by
  constructor
  · intro h n hn
    have he := Finset.ext_iff.mp h n
    simp [mh_mem_pfx,hn] at he
    cases hb : b n <;> cases ha : a n <;> simp_all
  · exact mh_pfx_eq b a d

/-- 阻塞编码是到 Baire 空间的闭嵌入；紧性由各离散坐标的有限范围判定。 -/
theorem mh_compact_code_iff {W : Set (Finset ℕ)} (hW : mh_Her W)
    {C : Set {a : mh_Space // mh_Max W a}} (hC : IsClosed C) :
    IsCompact C ↔ ∀ n, ((fun b => mh_code W b n) '' C).Finite := by
  let e := mh_homeomorph W hW
  have hE : IsClosedEmbedding (mh_code W) :=
    (mh_branch_closed W).isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  rw [hE.isEmbedding.isCompact_iff,Pi.isCompact_iff_of_isClosed (hE.isClosedMap _ hC)]
  simp only [isCompact_iff_finite,image_image,Function.eval]

/-- 最小见证长度有界当且仅当某个统一长度已阻塞所有遗漏数字。 -/
theorem mh_code_bound {W : Set (Finset ℕ)} (hW : mh_Her W)
    (C : Set {a : mh_Space // mh_Max W a}) (n m : ℕ) :
    (∀ b ∈ C, mh_code W b n ≤ m+1) ↔
      ∀ b ∈ C, b.val n = false → insert n (mh_pfx b.val m) ∉ W := by
  constructor
  · intro h b hb hn
    have hne : mh_code W b n ≠ 0 := fun h => Bool.false_ne_true
      (hn.symm.trans ((mh_code_zero W b n).mp h))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    obtain ⟨_,hN,_⟩ := (mh_code_pos W b n k).mp hk
    have hk' := h b hb
    rw [hk] at hk'
    exact fun hh => hN (hW (Finset.insert_subset_insert _ (mh_pfx_mono b.val (by omega))) hh)
  · intro h b hb
    cases hk : mh_code W b n with
    | zero => omega
    | succ k =>
      obtain ⟨hn,_,hM⟩ := (mh_code_pos W b n k).mp hk
      by_contra! hh
      exact h b hb hn (hM m (by omega))

theorem mh_compact_membership_iff {W : Set (Finset ℕ)} (hW : mh_Her W)
    (a : {a : mh_Space // mh_Max W a}) (d : ℕ) :
    IsCompact (mh_Cyl (P := {a : mh_Space | mh_Max W a}) a d) ↔ ∀ n, ∃ m, ∀ b : {b : mh_Space // mh_Max W b},
      mh_pfx b.val d = mh_pfx a.val d → b.val n = false → insert n (mh_pfx b.val m) ∉ W := by
  rw [mh_compact_code_iff hW (mh_cyl_clopen (P := {a : mh_Space | mh_Max W a}) a d).1]
  constructor
  · intro h n
    obtain ⟨m,hm⟩ := (h n).bddAbove
    refine ⟨m,fun b hb => (mh_code_bound hW (mh_Cyl (P := {a : mh_Space | mh_Max W a}) a d) n m).mp ?_ b ((mh_same_pfx.mp hb))⟩
    exact fun b hb => (hm ⟨b,hb,rfl⟩).trans (Nat.le_succ m)
  · intro h n
    obtain ⟨m,hm⟩ := h n
    have hbound := (mh_code_bound hW (mh_Cyl (P := {a : mh_Space | mh_Max W a}) a d) n m).mpr
      (fun b hb => hm b (mh_same_pfx.mpr hb))
    exact Set.finite_iff_bddAbove.mpr ⟨m+1,by rintro _ ⟨b,hb,rfl⟩; exact hbound b hb⟩

/-- 纸稿定理4：极大成员空间的局部紧性，等价于邻域内逐坐标统一有限阻塞。 -/
theorem mh_lc_iff {W : Set (Finset ℕ)} (hW : mh_Her W) :
    LocallyCompactSpace {a : mh_Space // mh_Max W a} ↔
      ∀ a : mh_Space, mh_Max W a → ∃ d, ∀ n, ∃ m, ∀ b : mh_Space, mh_Max W b →
        mh_pfx b d = mh_pfx a d → b n = false → insert n (mh_pfx b m) ∉ W := by
  change LocallyCompactSpace ({a : mh_Space | mh_Max W a} : Set mh_Space) ↔ _
  rw [mh_lc_cyl_iff (P := {a : mh_Space | mh_Max W a})]
  constructor
  · intro h a ha
    obtain ⟨d,hd⟩ := h ⟨a,ha⟩
    refine ⟨d,fun n => ?_⟩
    obtain ⟨m,hm⟩ := (mh_compact_membership_iff hW ⟨a,ha⟩ d).mp hd n
    exact ⟨m,fun b hb => hm ⟨b,hb⟩⟩
  · intro h a
    obtain ⟨d,hd⟩ := h a.val a.property
    refine ⟨d,(mh_compact_membership_iff hW a d).mpr (fun n => ?_)⟩
    obtain ⟨m,hm⟩ := hd n
    exact ⟨m,fun b => hm b.val b.property⟩

theorem mh_closed_lc_iff {G : Set mh_Space} (hc : IsClosed G) (hh : mh_CHer G) :
    LocallyCompactSpace {a : mh_Space // mh_Maximal G a} ↔
      ∀ a : mh_Space, mh_Maximal G a → ∃ d, ∀ n, ∃ m, ∀ b : mh_Space, mh_Maximal G b →
        mh_pfx b d = mh_pfx a d → b n = false → insert n (mh_pfx b m) ∉ mh_W G := by
  let e : {a : mh_Space // mh_Maximal G a} ≃ₜ {a : mh_Space // mh_Max (mh_W G) a} :=
    Homeomorph.setCongr (s := {a : mh_Space | mh_Maximal G a}) (t := {a : mh_Space | mh_Max (mh_W G) a})
      (Set.ext fun a => (mh_max_iff hc hh a).symm)
  rw [e.locallyCompactSpace_iff,mh_lc_iff (mh_W_her hh)]
  simp only [mh_max_iff hc hh]

/-- 固定邻域和统一界的判定完全退化为有限集证据检验。 -/
theorem mh_bound_finite_iff {W : Set (Finset ℕ)} (hW : mh_Her W) (a : mh_Space) (d n m : ℕ) :
    (∀ b : mh_Space, mh_Max W b → mh_pfx b d = mh_pfx a d → b n = false →
      insert n (mh_pfx b m) ∉ W) ↔
      ∀ F : Finset ℕ, F ⊆ Finset.range (max d (max (n+1) m)) →
        F ∩ Finset.range d = mh_pfx a d → n ∉ F →
        (∃ H ∈ W, H ∩ Finset.range (max d (max (n+1) m)) = F ∧
          ∀ e < max d (max (n+1) m), e ∉ F → insert e H ∉ W) →
          insert n (F ∩ Finset.range m) ∉ W := by
  let D := max d (max (n+1) m)
  have hd : d ≤ D := by simp [D]
  have hm : m ≤ D := by omega
  have hn : n < D := by omega
  constructor
  · intro h F _ hF hN hH
    obtain ⟨b,hb,hp⟩ := (mh_prefix_iff hW D F).mpr hH
    have hbn : b n = false := by
      cases he : b n
      · rfl
      · exact False.elim (hN (hp ▸ (mh_mem_pfx b D n).mpr ⟨hn,he⟩))
    rw [← hp,mh_pfx_inter b hm]
    exact h b hb (by rw [← hp,mh_pfx_inter b hd] at hF; exact hF) hbn
  · intro h b hb hp hn'
    let F := mh_pfx b D
    have hH := (mh_prefix_iff hW D F).mp ⟨b,hb,rfl⟩
    have hF : F ⊆ Finset.range D := fun i hi => Finset.mem_range.mpr ((mh_mem_pfx b D i).mp hi).1
    have hnd : n ∉ F := by simp [F,mh_mem_pfx,hn',hn]
    have hfd : F ∩ Finset.range d = mh_pfx a d := (mh_pfx_inter b hd).trans hp
    simpa [F,mh_pfx_inter b hm] using h F hF hfd hnd hH


/-- 任意自然数树的无死枝性、节点后继与锥。 -/
def mh_Pruned (T : mh_Tree) : Prop :=
  ∀ l (p : Fin l → ℕ), T l p ↔ ∃ c : ℕ → ℕ, mh_Path T c ∧ ∀ i : Fin l, c i.val = p i
def mh_Succ (T : mh_Tree) {l : ℕ} (q : Fin l → ℕ) : Set ℕ :=
  {j | T (l+1) (Fin.snoc q j)}
def mh_Level (T : mh_Tree) {k : ℕ} (p : Fin k → ℕ) (l : ℕ) : Set (Fin l → ℕ) :=
  {q | ∃ h : k ≤ l, T l q ∧ ∀ i : Fin k, q (i.castLE h) = p i}
def mh_Cone (T : mh_Tree) {k : ℕ} (p : Fin k → ℕ) : Set (ℕ → ℕ) :=
  {c | mh_Path T c ∧ ∀ i : Fin k, c i.val = p i}

theorem mh_cone_closed (T : mh_Tree) {k : ℕ} (p : Fin k → ℕ) : IsClosed (mh_Cone T p) := by
  have he : mh_Cone T p = {c | mh_Path T c} ∩ ⋂ i : Fin k, {c : ℕ → ℕ | c i.val = p i} := by
    ext c; simp [mh_Cone]
  rw [he]
  exact (mh_path_closed T).inter (isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.val))

theorem mh_pruned_prefix {T : mh_Tree} (hT : mh_Pruned T) {k l : ℕ} (h : k ≤ l)
    {q : Fin l → ℕ} (hq : T l q) : T k (fun i : Fin k => q (i.castLE h)) := by
  obtain ⟨c,hc,hq⟩ := (hT l q).mp hq
  exact (hT k _).mpr ⟨c,hc,fun i => hq (i.castLE h)⟩

/-- 每个节点的后继有限，从根锥逐层归纳给出所有层有限。 -/
theorem mh_level_finite {T : mh_Tree} (hT : mh_Pruned T) {k : ℕ} (p : Fin k → ℕ)
    (h : ∀ l, ∀ q ∈ mh_Level T p l, (mh_Succ T q).Finite) :
    ∀ l, k ≤ l → (mh_Level T p l).Finite := by
  intro l hl
  induction l,hl using Nat.le_induction with
  | base =>
    refine (finite_singleton p).subset ?_
    rintro q ⟨hk,_,hq⟩
    exact mem_singleton_iff.mpr (funext fun i => hq i)
  | succ l hl ih =>
    have hf : (⋃ q ∈ mh_Level T p l, (fun j : ℕ => (Fin.snoc q j : Fin (l+1) → ℕ)) '' mh_Succ T q).Finite :=
      ih.biUnion fun q hq => (h l q hq).image _
    apply hf.subset
    rintro r ⟨hr,ht,he⟩
    let q := Fin.init r
    have hq : q ∈ mh_Level T p l := by
      refine ⟨hl,?_,?_⟩
      · exact mh_pruned_prefix hT (Nat.le_succ l) ht
      · intro i; exact he i
    refine mem_iUnion₂.mpr ⟨q,hq,r (Fin.last l),?_,Fin.snoc_init_self r⟩
    change T (l+1) (Fin.snoc (Fin.init r) (r (Fin.last l)))
    simpa only [Fin.snoc_init_self] using ht

/-- 纸稿引理3：实际枝锥紧，当且仅当锥中全部节点有有限个紧接后继。 -/
theorem mh_compact_cone_iff {T : mh_Tree} (hT : mh_Pruned T) {k : ℕ} (p : Fin k → ℕ) :
    IsCompact (mh_Cone T p) ↔ ∀ l, ∀ q ∈ mh_Level T p l, (mh_Succ T q).Finite := by
  constructor
  · intro h l q hq
    obtain ⟨hkl,hqt,hqp⟩ := hq
    refine (isCompact_iff_finite.mp (h.image (continuous_apply l))).subset ?_
    intro j hj
    obtain ⟨c,hc,h⟩ := (hT (l+1) (Fin.snoc q j)).mp hj
    refine ⟨c,⟨hc,fun i => ?_⟩,?_⟩
    · have hi := h (i.castLE hkl).castSucc
      rw [Fin.snoc_castSucc] at hi
      exact hi.trans (hqp i)
    · simpa only [Fin.snoc_last,Fin.val_last] using h (Fin.last l)
  · intro h
    rw [Pi.isCompact_iff_of_isClosed (mh_cone_closed T p)]
    intro n
    apply isCompact_iff_finite.mpr
    by_cases hn : n < k
    · refine (finite_singleton (p ⟨n,hn⟩)).subset ?_
      rintro _ ⟨c,hc,rfl⟩
      exact hc.2 ⟨n,hn⟩
    · have hkl : k ≤ n+1 := by omega
      have hf := (mh_level_finite hT p h (n+1) hkl).image (fun q => q (Fin.last n))
      refine hf.subset ?_
      rintro _ ⟨c,hc,rfl⟩
      exact ⟨fun i => c i.val,⟨hkl,hc.1 _,fun i => hc.2 i⟩,rfl⟩

/-- 枝空间中的柱集紧性就是环境 Baire 空间中相应锥的紧性。 -/
theorem mh_cyl_cone_iff (T : mh_Tree) (a : {c : ℕ → ℕ // mh_Path T c}) (d : ℕ) :
    IsCompact (mh_Cyl (P := {c | mh_Path T c}) a d) ↔
      IsCompact (mh_Cone T (fun i : Fin d => a.val i.val)) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' mh_Cyl (P := {c | mh_Path T c}) a d =
      mh_Cone T (fun i : Fin d => a.val i.val) := by
    ext c
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨b.property,fun i => hb i.val i.isLt⟩
    · intro h
      exact ⟨⟨c,h.1⟩,fun i hi => h.2 ⟨i,hi⟩,rfl⟩
  rw [he]

/-- 纸稿式(5)：无死枝树的枝空间局部紧当且仅当每个枝有一个有限分支锥。 -/
theorem mh_tree_lc_iff {T : mh_Tree} (hT : mh_Pruned T) :
    LocallyCompactSpace {c : ℕ → ℕ // mh_Path T c} ↔
      ∀ c : ℕ → ℕ, mh_Path T c → ∃ k, ∀ l, ∀ q ∈ mh_Level T (fun i : Fin k => c i.val) l,
        (mh_Succ T q).Finite := by
  change LocallyCompactSpace ({c | mh_Path T c} : Set (ℕ → ℕ)) ↔ _
  rw [mh_lc_cyl_iff]
  constructor
  · intro h c hc
    obtain ⟨k,hk⟩ := h ⟨c,hc⟩
    exact ⟨k,(mh_compact_cone_iff hT _).mp ((mh_cyl_cone_iff T ⟨c,hc⟩ k).mp hk)⟩
  · intro h c
    obtain ⟨k,hk⟩ := h c.val c.property
    exact ⟨k,(mh_cyl_cone_iff T c k).mpr ((mh_compact_cone_iff hT _).mpr hk)⟩

/-- 将无死枝树判据用于原问题给出的显式有限阻塞树。 -/
theorem mh_closed_lc_tree {G : Set mh_Space} (hc : IsClosed G) (hh : mh_CHer G) :
    LocallyCompactSpace {a : mh_Space // mh_Maximal G a} ↔
      ∀ c : ℕ → ℕ, mh_Branch (mh_W G) c → ∃ k, ∀ l,
        ∀ q ∈ mh_Level (fun _ p => mh_T (mh_W G) p) (fun i : Fin k => c i.val) l,
          (mh_Succ (fun _ p => mh_T (mh_W G) p) q).Finite := by
  rw [(mh_closed_max_homeomorph G hc hh).locallyCompactSpace_iff]
  exact mh_tree_lc_iff (fun _ _ => mh_tree_pruned (mh_W_her hh))

end Amorocho
