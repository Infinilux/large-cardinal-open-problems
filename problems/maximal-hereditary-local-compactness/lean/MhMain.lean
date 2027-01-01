/-
整合收尾：消去接口假设 `mh_h7`。
上半（MaximalTree / LocalCompactness：Theorem 2 同胚、判据 (5)）与
下半（MhComplexity / MhReduction：§4 上界与 Π¹₁-完全、§5）在此接合：
两套 T_W 有限测试定义逐项等价（`mh_node_iff_inTree`），由此证原文 (7)
`mh_h7` 本身，并给出无接口版结论。外部引用仅两处具名明示：
Kechris 良基树集 Π¹₁-完全（`mh_Pi11Complete` 定义中）、
§5 零维 Polish 表示（`mh_ext_zeroDimPolish`）。
-/
import LocalCompactness
import MhReduction

namespace MaximalHereditary

/-! ## 两套 d(p) 与有限测试的对齐 -/

/-- filter 形式与交 range 形式相同。 -/
theorem mh_filter_lt_eq_inter (F : Finset ℕ) (m : ℕ) :
    F.filter (· < m) = F ∩ Finset.range m := by
  ext x
  simp [Finset.mem_filter, Finset.mem_inter, Finset.mem_range]

/-- 列表坐标：`p[n]` 与 `getD` 相同。 -/
theorem mh_getElem_eq_getD (p : List ℕ) {n : ℕ} (hn : n < p.length) :
    p[n]'hn = p.getD n 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rfl

/-- 两套 d(p) 相同：foldr 版 `mh_d` = sup 版 `mh_bound`。 -/
theorem mh_d_eq_bound (p : List ℕ) : mh_d p = mh_bound p := by
  -- foldr 的上下界刻画
  have hle : ∀ (l : List ℕ) (t s : ℕ), t ≤ s →
      (∀ a ∈ l, a - 1 ≤ s) →
      l.foldr (fun a acc => max (a - 1) acc) t ≤ s := by
    intro l
    induction l with
    | nil => intro t s ht _; exact ht
    | cons a l ih =>
      intro t s ht ha
      simp only [List.foldr_cons]
      exact max_le (ha a (by simp))
        (ih t s ht (fun b hb => ha b (List.mem_cons_of_mem a hb)))
  have hge_t : ∀ (l : List ℕ) (t : ℕ),
      t ≤ l.foldr (fun a acc => max (a - 1) acc) t := by
    intro l
    induction l with
    | nil => intro t; exact le_rfl
    | cons a l ih =>
      intro t
      simp only [List.foldr_cons]
      exact le_trans (ih t) (le_max_right _ _)
  have hge_mem : ∀ (l : List ℕ) (t : ℕ) {a : ℕ}, a ∈ l →
      a - 1 ≤ l.foldr (fun a acc => max (a - 1) acc) t := by
    intro l
    induction l with
    | nil => intro t a ha; simp at ha
    | cons b l ih =>
      intro t a ha
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_max_left _ _
      · exact le_trans (ih t ha) (le_max_right _ _)
  apply le_antisymm
  · -- mh_d ≤ mh_bound
    refine hle p p.length (mh_bound p) (mh_length_le_bound p) ?_
    intro a ha
    obtain ⟨n, hn, hna⟩ := List.mem_iff_getElem.mp ha
    have hget : p.getD n 0 = a := by
      rw [← mh_getElem_eq_getD p hn, hna]
    rw [← hget]
    exact mh_sub_one_le_bound hn
  · -- mh_bound ≤ mh_d
    unfold mh_bound mh_d
    refine sup_le (hge_t p p.length) ?_
    refine Finset.sup_le fun n hn => ?_
    rw [Finset.mem_range] at hn
    refine hge_mem p p.length ?_
    rw [← mh_getElem_eq_getD p hn]
    exact List.getElem_mem hn

/-- 两套 T_W 有限测试等价：自带版 `mh_node` = 上半版 `mh_inTree`
（码 W 对应族 `mh_codeSet W`）。逐项对齐：filter 与 ∩range、
`p[n]` 与 getD、坐标值 m+1 与 p[n]-1 / p[n]-2。 -/
theorem mh_node_iff_inTree (W : Finset ℕ → Bool) (p : List ℕ) :
    mh_node W p ↔ mh_inTree (mh_codeSet W) p := by
  have hmem : ∀ F : Finset ℕ, (W F = true) ↔ F ∈ mh_codeSet W :=
    fun F => Iff.rfl
  have hnot : ∀ F : Finset ℕ, (W F = false) ↔ F ∉ mh_codeSet W := by
    intro F
    cases h : W F <;> simp [mh_codeSet, h]
  unfold mh_node mh_inTree
  rw [mh_d_eq_bound] -- mh_node 侧的 mh_d 换成 mh_bound
  constructor
  · rintro ⟨F, H, -, hHF, hH, hblock, hzero, hsucc⟩
    refine ⟨F, H, (hmem H).mp hH, ?_, ?_, ?_, ?_⟩
    · rw [← mh_filter_lt_eq_inter]; exact hHF
    · intro e he heF
      exact (hnot _).mp (hblock e he heF)
    · intro n hn
      rw [← mh_getElem_eq_getD p hn]
      exact hzero n hn
    · intro n hn m hm
      have hpn : p[n]'hn = m + 1 := by
        rw [mh_getElem_eq_getD p hn]; exact hm
      obtain ⟨h1, h2⟩ := hsucc n hn (by omega)
      constructor
      · rw [← mh_filter_lt_eq_inter]
        have : p[n]'hn - 1 = m := by omega
        rw [this] at h1
        exact (hnot _).mp h1
      · intro hm0
        rw [← mh_filter_lt_eq_inter]
        have : p[n]'hn - 2 = m - 1 := by omega
        rw [this] at h2
        exact (hmem _).mp (h2 (by omega))
  · rintro ⟨F, H, hH, hHF, hblock, hzero, hsucc⟩
    have hFsub : F ⊆ Finset.range (mh_bound p) := by
      intro i hi
      have : i ∈ H ∩ Finset.range (mh_bound p) := hHF ▸ hi
      exact (Finset.mem_inter.mp this).2
    refine ⟨F, H, hFsub, ?_, (hmem H).mpr hH, ?_, ?_, ?_⟩
    · rw [mh_filter_lt_eq_inter]; exact hHF
    · intro e he heF
      exact (hnot _).mpr (hblock e he heF)
    · intro n hn
      rw [mh_getElem_eq_getD p hn]
      exact hzero n hn
    · intro n hn hpos
      have hget : p.getD n 0 = (p[n]'hn - 1) + 1 := by
        rw [← mh_getElem_eq_getD p hn]; omega
      obtain ⟨h1, h2⟩ := hsucc n hn (p[n]'hn - 1) hget
      constructor
      · rw [mh_filter_lt_eq_inter]
        exact (hnot _).mpr h1
      · intro hgt
        rw [mh_filter_lt_eq_inter]
        have : p[n]'hn - 1 - 1 = p[n]'hn - 2 := by omega
        rw [this] at h2
        exact (hmem _).mpr (h2 (by omega))


/-! ## (7) 本身：接口消去 -/

/-- 两种 G^max 子类型同胚：`mh_Max ℕ S`（下半）与 `↥(mh_max S)`（上半），
恒等映射（`mh_G` 与 `G` 同式，极大元自带成员性）。 -/
def mh_maxHomeomorph (S : Set (Finset ℕ)) : mh_Max ℕ S ≃ₜ mh_max S where
  toFun x := ⟨x.1, x.2.2⟩
  invFun x := ⟨x.1, x.2.1, x.2⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- ℕ 的子集无限 ⟺ 任意大元素存在。 -/
theorem mh_not_finite_iff_unbounded {A : Set ℕ} :
    ¬ A.Finite ↔ ∀ b, ∃ j ≥ b, j ∈ A := by
  constructor
  · intro h b
    by_contra hcon
    push Not at hcon
    exact h ((Set.finite_Iio b).subset
      (fun j hj => lt_of_not_ge (fun hge => hcon j hge hj)))
  · intro h hfin
    obtain ⟨b, hb⟩ := hfin.bddAbove
    obtain ⟨j, hj, hjA⟩ := h (b + 1)
    have := hb hjA
    omega

/-- **原文 (7)**：W ∉ LCMax ⟺ B(T_W) 有坏 branch。
判据 (5) 否定形式 + 两套节点定义等价 + 后继无限对齐；
原接口假设 `mh_h7` 在此证出、消去。 -/
theorem mh_h7 : ∀ W : mh_HerCode, W ∉ mh_LCMax ↔ ∃ c, mh_badBranch W.1 c := by
  intro W
  have hW := W.2
  have hnode : ∀ q : List ℕ,
      mh_node W.1 q ↔ q ∈ (mh_tree (mh_codeSet W.1) hW).nodes :=
    fun q => mh_node_iff_inTree W.1 q
  have hsucc : ∀ q : List ℕ,
      (∀ b, ∃ j ≥ b, mh_node W.1 (q ++ [j])) ↔
        ¬ (successors (mh_tree (mh_codeSet W.1) hW) q).Finite := by
    intro q
    rw [mh_not_finite_iff_unbounded]
    exact forall_congr' fun b => exists_congr fun j =>
      and_congr_right fun _ => hnode (q ++ [j])
  have hLC : LocallyCompactSpace (mh_Max ℕ (mh_codeSet W.1)) ↔
      LocallyCompactSpace (mh_max (mh_codeSet W.1)) :=
    mh_homeo_locallyCompact_iff (mh_maxHomeomorph _)
  constructor
  · intro hnotin
    have hnotLC : ¬ LocallyCompactSpace (mh_max (mh_codeSet W.1)) :=
      fun h => hnotin (hLC.mpr h)
    rw [mh_locallyCompact_iff_tree hW] at hnotLC
    push Not at hnotLC
    obtain ⟨c, hc, hbad⟩ := hnotLC
    have hc' : ∀ k, branchPrefix c k ∈ (mh_tree (mh_codeSet W.1) hW).nodes := hc
    refine ⟨c, fun k => ⟨(hnode _).mpr (hc' k), ?_⟩⟩
    obtain ⟨q, hq, hpre, hfin⟩ := hbad k
    exact ⟨q, hpre, (hnode q).mpr hq, (hsucc q).mpr hfin⟩
  · rintro ⟨c, hc⟩ hmem
    have hLCmax : LocallyCompactSpace (mh_max (mh_codeSet W.1)) := hLC.mp hmem
    rw [mh_locallyCompact_iff_tree hW] at hLCmax
    have hcbranch : c ∈ mh_branch (mh_codeSet W.1) hW :=
      fun k => (hnode _).mp (hc k).1
    obtain ⟨k, hk⟩ := hLCmax c hcbranch
    obtain ⟨-, q, hpre, hqnode, hsucc'⟩ := hc k
    exact (hsucc q).mp hsucc' (hk q ((hnode q).mp hqnode) hpre)

/-! ## 无接口版结论 -/

/-- **上界**（无接口版）：LCMax 补集解析。 -/
theorem mh_compl_LCMax_analytic' : mh_IsAnalytic mh_LCMaxᶜ :=
  mh_compl_LCMax_analytic mh_h7

/-- **Theorem 5**（无接口版）：LCMax Π¹₁-完全
（良基树集完全性为 Kechris §27 外部引用，见 `mh_Pi11Complete` 定义）。 -/
theorem mh_LCMax_pi11Complete' : mh_Pi11Complete mh_LCMax :=
  mh_LCMax_pi11Complete mh_h7

end MaximalHereditary
