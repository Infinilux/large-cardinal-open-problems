module

public import E0OmegaUniformization
public import Mathlib.Topology.ClopenBox
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.SetAlgebra

/-! # E₀^ω 的余瘠薄截面反例：测度局部化
对应 Kechris–Wolman 纸稿 §3。沿 Haar 平移逼近，直接用独立尾的
碰撞事件和 Fubini 代替从条件分布中选取原子。 -/

@[expose] public section

namespace E0OmegaUniformization

open Set Filter TopologicalSpace MeasureTheory E1Uniformization
open scoped Topology symmDiff ENNReal

local notation "μ₀" => E_haar X
local instance : IsProbabilityMeasure μ₀ := E_haar_prob X
local instance : (μ₀).IsAddHaarMeasure := E_haar_group X
local instance : Countable (Clopens X) := (Clopens.countable_iff_secondCountable).mpr inferInstance

/-- Haar 测度下可测集可被开闭集按对称差逼近。 -/
theorem M_approx {D : Set X} (hD : MeasurableSet D) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Clopens X, (μ₀).real ((q : Set X) ∆ D) < ε := by
  let C : Set (Set X) := {s | IsClopen s}
  have hC : IsSetAlgebra C := ⟨isClopen_empty,fun _ h => h.compl,fun _ _ h k => h.union k⟩
  obtain ⟨q,hq,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ₀)
    hC.isSetRing ⟨{univ},countable_singleton _,by simp [C,isClopen_univ],by simp⟩
    (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    hD (ENNReal.ofReal_pos.mpr hε)
  exact ⟨⟨q,hq⟩,by
    have e := (ENNReal.toReal_lt_toReal (measure_ne_top μ₀ _) ENNReal.ofReal_ne_top).mpr h
    change (μ₀ (q ∆ D)).toReal < ε
    simpa only [ENNReal.toReal_ofReal hε.le] using e⟩

/-- 开闭集在零元的某个开邻域平移下不变（紧空间的管状引理）。 -/
theorem M_stable (q : Clopens X) :
    ∃ W : Set X, IsOpen W ∧ 0 ∈ W ∧
      ∀ x v, v ∈ W → (x+v ∈ q ↔ x ∈ q) := by
  let U : Set (X × X) := {p | p.1+p.2 ∈ q ↔ p.1 ∈ q}
  have e : U = (((fun p : X × X => p.1+p.2) ⁻¹' (q : Set X)) ∩ Prod.fst ⁻¹' q) ∪
      ((((fun p : X × X => p.1+p.2) ⁻¹' (q : Set X))ᶜ) ∩ (Prod.fst ⁻¹' q)ᶜ) := by
    ext p; simp [U]; tauto
  have hU : IsOpen U := by
    rw [e]
    have h₁ := q.2.preimage (continuous_fst.add continuous_snd)
    have h₂ := q.2.preimage (continuous_fst : Continuous (Prod.fst : X × X → X))
    exact (h₁.2.inter h₂.2).union (h₁.1.isOpen_compl.inter h₂.1.isOpen_compl)
  obtain ⟨_,W,_,hW,hs,ht,hsub⟩ := generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set X))
    (isCompact_singleton (x := (0 : X))) hU (by rintro ⟨x,v⟩ ⟨_,hv⟩; simp at hv; simp [U,hv])
  exact ⟨W,hW,ht (by simp),fun x v hv => (show (x,v) ∈ U from hsub ⟨hs trivial,hv⟩)⟩

/-- 开闭集只依赖有限个完整行。 -/
theorem M_prefix (q : Clopens X) :
    ∃ N : ℕ, ∀ M ≥ N, ∃ V : Clopens (Fin M → Y),
      ∀ x : X, x∈q ↔ (O_cut M x).1 ∈ V := by
  obtain ⟨W,hW,h0,hs⟩ := M_stable q
  obtain ⟨N,hN⟩ := O_prefix hW h0
  refine ⟨N,fun M hM => ?_⟩
  obtain ⟨T,_,hT,ht⟩ := hN M hM
  let e := (O_cut (A := Y) M).symm
  let V : Set (Fin M → Y) := (fun u => e (u,0)) ⁻¹' q
  have hV : IsClopen V := q.2.preimage (e.continuous.comp (continuous_id.prodMk continuous_const))
  refine ⟨⟨V,hV⟩,fun x => ?_⟩
  let z := e ((O_cut M x).1,0)
  have hv : x-z ∈ W := ht (by
    have eqh : (O_cut M (x-z)).1 = (O_cut M (0:X)).1 := by
      funext i
      change x i - z i = 0
      have h : z i = x i := by simp [z,e,O_cut,i.isLt]
      simp [h]
    change (O_cut M (x-z)).1 ∈ T
    rwa [eqh])
  have h := hs z (x-z) hv
  simpa [V,z,e,sub_eq_add_neg,add_left_comm,add_comm,add_assoc] using h

/-- 把尾部平移嵌入整个积群。 -/
def M_lift (N : ℕ) (v : X) : X := fun i => if i<N then 0 else v (i-N)

theorem M_lift_cont (N : ℕ) : Continuous (M_lift N) := continuous_pi fun i => by
  by_cases h : i<N
  · simpa [M_lift,h] using (continuous_const : Continuous (fun _ : X => (0:Y)))
  · simpa [M_lift,h] using (continuous_apply (A := fun _ : ℕ => Y) (i-N))

theorem M_lift_add (N : ℕ) (v w : X) : M_lift N (v+w) = M_lift N v + M_lift N w := by
  funext i; by_cases h : i<N <;> simp [M_lift,h]

theorem M_lift_flat (N : ℕ) (l : L) : O_act (O_tail N l) = M_lift N (O_flat l) := by
  funext i j
  by_cases h : i<N
  · simp [O_act,O_tail,M_lift,h]
  · have e := O_tail_apply N l (i-N) j
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at e
    simpa [M_lift,h] using e

/-- 正测 Borel 集在某个开闭集里的相对密度大于 7/8。 -/
theorem M_density {D : Set X} (hD : MeasurableSet D) (hp : 0 < μ₀ D) :
    ∃ q : Clopens X, (μ₀).real ((q : Set X) \ D) < (μ₀).real q / 8 := by
  have hp' : 0 < (μ₀).real D := by
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top μ₀ _)
  obtain ⟨q,hq⟩ := M_approx hD (show 0 < (μ₀).real D / 32 by positivity)
  have h₁ : (μ₀).real ((q : Set X) \ D) ≤ (μ₀).real ((q : Set X) ∆ D) :=
    measureReal_mono (by intro x hx; exact Or.inl hx)
  have h₂ : (μ₀).real D ≤ (μ₀).real q + (μ₀).real ((q : Set X) ∆ D) :=
    (measureReal_mono (show D ⊆ (q : Set X) ∪ ((q : Set X) ∆ D) from by
      intro x hx; by_cases h:x∈q
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hx,h⟩))).trans (measureReal_union_le _ _)
  exact ⟨q,by linarith⟩

/-- 同一个枚举项在正测开闭区域上达到高相对概率；
在固定有限行的开条件内，两次平移比较得到统一 1/4 误差。 -/
theorem M_localize {f : X → ℕ → Y} (hf : Measurable f) (hi : O_inv f) :
    ∃ (N : ℕ) (V : Clopens (Fin N → Y)), let r := (fun x : X => (O_cut N x).1) ⁻¹' V
      0 < μ₀ r ∧ ∀ l : L,
        (μ₀).real {x : X | x ∈ r ∧ f x 0 ≠ f (x+M_lift N (O_flat l)) 0} ≤ (μ₀).real r / 4 := by
  let D (k : ℕ) : Set (G × X) := {p | f (p.2 + O_act p.1) 0 = f p.2 k}
  have hD (k : ℕ) : MeasurableSet (D k) := measurableSet_eq_fun
    ((measurable_pi_apply 0).comp (hf.comp (continuous_snd.add (O_act_cont.comp continuous_fst)).measurable))
    ((measurable_pi_apply k).comp (hf.comp measurable_snd))
  let C (q : Clopens X) (k : ℕ) : Set G :=
    {g | (μ₀).real ((q : Set X) \ Prod.mk g ⁻¹' D k) < (μ₀).real q / 8}
  have hC (q : Clopens X) (k : ℕ) : MeasurableSet (C q k) := by
    let S := (Prod.snd ⁻¹' (q : Set X)) \ D k
    have hs : MeasurableSet S := (q.2.2.measurableSet.preimage measurable_snd).diff (hD k)
    have hmeas : Measurable (fun g : G => μ₀ (Prod.mk g ⁻¹' S)) := measurable_measure_prodMk_left hs
    have hreal : Measurable (fun g : G => (μ₀).real (Prod.mk g ⁻¹' S)) := ENNReal.measurable_toReal.comp hmeas
    have e : C q k = {g : G | (μ₀).real (Prod.mk g ⁻¹' S) < (μ₀).real q / 8} := rfl
    rw [e]
    exact measurableSet_lt hreal measurable_const
  have hc : (⋃ (q : Clopens X) (k : ℕ), C q k) = univ := eq_univ_of_forall fun g => by
    have cov : (⋃ k, Prod.mk g ⁻¹' D k) = univ := eq_univ_of_forall fun x => by
      obtain ⟨k,hk⟩ := (show f (x+O_act g) 0 ∈ range (f x) from (hi x _ (O_orbit g x)).symm ▸ mem_range_self 0)
      exact mem_iUnion.mpr ⟨k,hk.symm⟩
    obtain ⟨k,hp⟩ : ∃ k, 0 < μ₀ (Prod.mk g ⁻¹' D k) := by
      by_contra! h
      have hz := measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h k)
      rw [cov,measure_univ] at hz
      exact one_ne_zero hz
    obtain ⟨q,hq⟩ := M_density ((hD k).preimage measurable_prodMk_left) hp
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨k,hq⟩⟩
  obtain ⟨q,k,hnot⟩ : ∃ (q : Clopens X) (k : ℕ), ¬ IsMeagre (C q k) := by
    by_contra! h
    exact not_isMeagre_of_isGδ_of_dense IsGδ.univ dense_univ (hc ▸ isMeagre_iUnion fun q => isMeagre_iUnion (h q))
  obtain ⟨U,hU,hUn,he⟩ := O_open_approx (hC q k).baireMeasurableSet hnot
  obtain ⟨g₀,hg₀⟩ := hUn
  obtain ⟨N₁,h₁⟩ := O_prefix hU hg₀
  obtain ⟨N₂,h₂⟩ := M_prefix q
  let N := max N₁ N₂
  obtain ⟨W,_,hgW,hW⟩ := h₁ N (le_max_left ..)
  obtain ⟨V,hV⟩ := h₂ N (le_max_right ..)
  let O : Set G := {g | (O_cut N g).1 = (O_cut N g₀).1}
  have hO : IsOpen O := by
    change IsOpen ((fun g : G => (O_cut N g).1) ⁻¹' {(O_cut N g₀).1})
    exact (isOpen_discrete _).preimage (continuous_fst.comp (O_cut N).continuous)
  have hOn : O.Nonempty := ⟨g₀,rfl⟩
  have hg (g : G) (h : g∈O) : g ∈ U := hW (show (O_cut N g).1 ∈ W from h.symm ▸ hgW)
  let c : Fin N → Y := (O_cut N (O_act g₀)).1
  let R : Clopens (Fin N → Y) := ⟨(Homeomorph.addRight (-c)) ⁻¹' (V : Set _),
    V.2.preimage (Homeomorph.addRight (-c)).continuous⟩
  let r : Set X := (fun x => (O_cut N x).1) ⁻¹' R
  have hr (g : G) (h : g∈O) : r = (fun x => x + -O_act g) ⁻¹' (q : Set X) := by
    ext x
    change (O_cut N x).1 + -c ∈ V ↔ x + -O_act g ∈ q
    rw [hV]
    have e : (O_cut N (O_act g)).1 = c := by
      funext i j
      change g i j = g₀ i j
      exact congrArg (fun z : Z => z j) (congrFun (show (O_cut N g).1=(O_cut N g₀).1 from h) i)
    change (O_cut N x).1 + -c ∈ V ↔ (O_cut N x).1 + - (O_cut N (O_act g)).1 ∈ V
    rw [e]
  have hμ (g : G) (h : g∈O) : (μ₀).real r = (μ₀).real q := by
    rw [hr g h,MeasureTheory.measureReal_def,MeasureTheory.measureReal_def]
    congr 1
    exact measure_preimage_add_right μ₀ (-O_act g) _
  have hp : 0 < μ₀ r := by
    obtain ⟨g,hg',hc'⟩ := (dense_of_mem_residual he).inter_open_nonempty O hO hOn
    have hc0 := hc' (hg g hg')
    change (μ₀).real ((q : Set X) \ Prod.mk g ⁻¹' D k) < (μ₀).real q / 8 at hc0
    have hpq : 0 < (μ₀).real q / 8 := lt_of_le_of_lt measureReal_nonneg hc0
    have hpos : 0 < (μ₀).real r := by rw [hμ g hg']; linarith
    by_contra! hn
    rw [measureReal_def, nonpos_iff_eq_zero.mp hn,ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨N,R,hp,fun l => ?_⟩
  let τ := O_tail N l
  let e := Homeomorph.addRight τ
  have ht := (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually he
  obtain ⟨g,hg',ha,hb⟩ := (dense_of_mem_residual (he.and ht)).inter_open_nonempty O hO hOn
  have hτ : g+τ ∈ O := by
    change (O_cut N (g+τ)).1 = (O_cut N g₀).1
    rw [← hg']
    funext i
    change g i + O_tail N l i = g i
    rw [O_tail_zero]; simp
  have hA := ha (hg g hg')
  have hB := hb (hg (g+τ) hτ)
  let A := (q : Set X) \ Prod.mk g ⁻¹' D k
  let B := (q : Set X) \ Prod.mk (g+τ) ⁻¹' D k
  have hs : {x : X | x∈r ∧ f x 0 ≠ f (x+M_lift N (O_flat l)) 0} ⊆
      (fun x => x + -O_act g) ⁻¹' (A ∪ B) := by
    rintro x ⟨hx,hn⟩
    have hq : x + -O_act g ∈ q := by
      rw [hr g hg'] at hx; exact hx
    by_contra hh
    have a : f x 0 = f (x + -O_act g) k := by
      by_contra h
      exact hh (Or.inl ⟨hq,by simpa [D] using h⟩)
    have b : f (x+M_lift N (O_flat l)) 0 = f (x + -O_act g) k := by
      by_contra h
      exact hh (Or.inr ⟨hq,by simpa [D,O_act_add,τ,M_lift_flat,add_assoc] using h⟩)
    exact hn (a.trans b.symm)
  have hpre : (μ₀).real ((fun x => x + -O_act g) ⁻¹' (A ∪ B)) = (μ₀).real (A ∪ B) := by
    simp only [measureReal_def,measure_preimage_add_right]
  have hle := (measureReal_mono hs).trans_eq hpre
  have hsum := measureReal_union_le (μ := μ₀) A B
  change (μ₀).real A < (μ₀).real q / 8 at hA
  change (μ₀).real B < (μ₀).real q / 8 at hB
  rw [hμ g hg']
  linarith


/-- 对有限输出前缀，任意 Haar 尾平移可以被有限位平移任意精确地逼近。
逐位对称差逼近足以控制概率，不需要假设输出具有原子。 -/
theorem M_shift_approx {a : X → Y} (ha : Measurable a) (N m : ℕ) (v : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ l : L,
      (μ₀).real {x : X | ∃ i : Fin m, a (x+M_lift N v) i ≠ a (x+M_lift N (O_flat l)) i} ≤ ε := by
  let D (i : Fin m) : Set X := {x | a x i = 0}
  let δ := ε / (4 * (m+1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD (i : Fin m) : MeasurableSet (D i) :=
    ((measurable_pi_apply i.val).comp ha) (measurableSet_singleton 0)
  choose q hq using fun i => M_approx (hD i) hδ
  choose W hW h0 hs using fun i => M_stable (q i)
  let U := ⋂ i : Fin m, (fun z : X => M_lift N (z-v)) ⁻¹' W i
  have ho : IsOpen U := isOpen_iInter_of_finite fun i => (hW i).preimage
    ((M_lift_cont N).comp (continuous_id.sub continuous_const))
  have hzero : M_lift N (0:X) = 0 := by funext i; simp [M_lift]
  have hv : v ∈ U := mem_iInter.mpr fun i => by
    change M_lift N (v-v) ∈ W i
    rw [sub_self,hzero]
    exact h0 i
  obtain ⟨_,hl,⟨l,rfl⟩⟩ := O_flat_dense.inter_open_nonempty U ho ⟨v,hv⟩
  let F := ⋃ i, ((q i : Set X) ∆ D i)
  have hF : (μ₀).real F ≤ ε / 4 := by
    calc
      _ ≤ ∑ i : Fin m, (μ₀).real ((q i : Set X) ∆ D i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin m, δ := Finset.sum_le_sum fun i _ => (hq i).le
      _ ≤ ε / 4 := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
        dsimp [δ]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < 4*(m+1 : ℝ) by positivity)).mpr
        nlinarith
  let s := M_lift N v
  let t := M_lift N (O_flat l)
  have hstab (i : Fin m) (x : X) : x+s ∈ q i ↔ x+t ∈ q i := by
    have ht : M_lift N (O_flat l-v) ∈ W i := mem_iInter.mp hl i
    have e : x+s+M_lift N (O_flat l-v) = x+t := by
      dsimp [s,t]; rw [add_assoc,← M_lift_add]
      congr 1; abel_nf
    simpa only [e] using (hs i (x+s) _ ht).symm
  have hsub : {x : X | ∃ i : Fin m, a (x+s) i ≠ a (x+t) i} ⊆
      (fun x => x+s) ⁻¹' F ∪ (fun x => x+t) ⁻¹' F := by
    rintro x ⟨i,hi⟩
    by_contra hh
    have hA : x+s ∉ (q i : Set X) ∆ D i := fun h => hh (Or.inl (mem_iUnion.mpr ⟨i,h⟩))
    have hB : x+t ∉ (q i : Set X) ∆ D i := fun h => hh (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have h₁ : x+s ∈ q i ↔ a (x+s) i = 0 := by
      exact ⟨fun h => by_contra fun he => hA (Or.inl ⟨h,he⟩),fun h => by_contra fun he => hA (Or.inr ⟨h,he⟩)⟩
    have h₂ : x+t ∈ q i ↔ a (x+t) i = 0 := by
      exact ⟨fun h => by_contra fun he => hB (Or.inl ⟨h,he⟩),fun h => by_contra fun he => hB (Or.inr ⟨h,he⟩)⟩
    have hiff := h₁.symm.trans ((hstab i x).trans h₂)
    have ez : ∀ a b : ZMod 2, (a=0 ↔ b=0) → a=b := by decide
    exact hi (ez _ _ hiff)
  have he' (w : X) : (μ₀).real ((fun x => x+w) ⁻¹' F) = (μ₀).real F := by
    simp only [measureReal_def,measure_preimage_add_right]
  refine ⟨l,(measureReal_mono hsub).trans ?_⟩
  have hsum := measureReal_union_le (μ := μ₀) ((fun x => x+s) ⁻¹' F) ((fun x => x+t) ⁻¹' F)
  rw [he',he'] at hsum
  exact hsum.trans (by linarith)

/-- 原稿误差估计扩展到任意尾平移：有限输出前缀逐一逼近后，
由下方测度连续性取并。 -/
theorem M_all_shifts {a : X → Y} (ha : Measurable a) (N : ℕ) (r : Set X)
    (h : ∀ l : L, (μ₀).real {x | x∈r ∧ a x ≠ a (x+M_lift N (O_flat l))} ≤ (μ₀).real r / 4)
    (v : X) : μ₀ {x | x∈r ∧ a x ≠ a (x+M_lift N v)} ≤ μ₀ r / 4 := by
  let S (m : ℕ) : Set X := {x | x∈r ∧ ∃ i : Fin m, a x i ≠ a (x+M_lift N v) i}
  have hS (m) : (μ₀).real (S m) ≤ (μ₀).real r / 4 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨l,hl⟩ := M_shift_approx ha N m v hε
    have hsub : S m ⊆
        {x : X | x∈r ∧ a x ≠ a (x+M_lift N (O_flat l))} ∪
          {x : X | ∃ i : Fin m, a (x+M_lift N v) i ≠ a (x+M_lift N (O_flat l)) i} := by
      rintro x ⟨hx,i,hi⟩
      by_cases he : a x = a (x+M_lift N (O_flat l))
      · exact Or.inr ⟨i,fun h' => hi ((congrFun he i).trans h'.symm)⟩
      · exact Or.inl ⟨hx,he⟩
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add (h l) hl))
  have hm : Monotone S := by
    intro a b hab x ⟨hx,i,hi⟩
    exact ⟨hx,⟨i.val,i.isLt.trans_le hab⟩,hi⟩
  have eqv : {x : X | x∈r ∧ a x ≠ a (x+M_lift N v)} = ⋃ m, S m := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      obtain ⟨i,hi⟩ : ∃ i, a x i ≠ a (x+M_lift N v) i := by
        by_contra! h; exact hn (funext h)
      exact mem_iUnion.mpr ⟨i+1,hx,⟨i,Nat.lt_succ_self i⟩,hi⟩
    · intro h
      obtain ⟨m,hx,i,hi⟩ := mem_iUnion.mp h
      exact ⟨hx,fun e => hi (congrFun e i)⟩
  rw [eqv,hm.measure_iUnion]
  refine iSup_le fun m => ?_
  rw [← ofReal_measureReal (μ := μ₀),← ofReal_measureReal (μ := μ₀) (s := r)]
  have ht := ENNReal.ofReal_le_ofReal (hS m)
  simpa only [div_eq_mul_inv,ENNReal.ofReal_mul' (show 0 ≤ (4:ℝ)⁻¹ by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (4:ℝ)),ENNReal.ofReal_ofNat] using ht

/-- Haar 概率的任一行投影仍是 Cantor 群 Haar 概率。 -/
theorem M_eval (i : ℕ) : MeasurePreserving (fun x : X => x i) μ₀ (E_haar Y) := by
  let e : X →+ Y := {toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl}
  have he : Continuous e := continuous_apply i
  have hes : Function.Surjective e := fun y => ⟨fun _ => y,rfl⟩
  have : (Measure.map e μ₀).IsAddHaarMeasure := Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ₀ e he hes
  have : IsProbabilityMeasure (Measure.map e μ₀) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  let := E_haar_prob Y
  let := E_haar_group Y
  exact ⟨he.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (Measure.map e μ₀) _⟩

/-- 原稿的条件碰撞估计：在正测有限行区域内，
独立 Haar 尾转移前后的首个输出相等的概率至少为该区域质量的四分之三。 -/
theorem M_collision {f : X → ℕ → Y} (hf : Measurable f) (hi : O_inv f) :
    ∃ (N : ℕ) (V : Clopens (Fin N → Y)), let r := (fun x : X => (O_cut N x).1) ⁻¹' V
      0 < μ₀ r ∧ 3 * (μ₀).real r / 4 ≤
        ((μ₀).prod μ₀).real {p : X × X | p.1∈r ∧ f p.1 0 = f (p.1+M_lift N p.2) 0} := by
  obtain ⟨N,V,hp,hl⟩ := M_localize hf hi
  let r := (fun x : X => (O_cut N x).1) ⁻¹' (V : Set _)
  let a (x : X) := f x 0
  have ha : Measurable a := (measurable_pi_apply 0).comp hf
  let C : Set (X × X) := {p | a p.1 = a (p.1+M_lift N p.2)}
  have hC : MeasurableSet C := measurableSet_eq_fun (ha.comp measurable_fst)
    (ha.comp (measurable_fst.add ((M_lift_cont N).measurable.comp measurable_snd)))
  let S : Set (X × X) := Prod.fst ⁻¹' r \ C
  have hr : MeasurableSet r := V.2.2.measurableSet.preimage
    (continuous_fst.comp (O_cut N).continuous).measurable
  have hS : MeasurableSet S := (hr.preimage measurable_fst).diff hC
  have hbound : ((μ₀).prod μ₀) S ≤ μ₀ r / 4 := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ _ : X, μ₀ r / 4 ∂μ₀ := lintegral_mono fun v => M_all_shifts ha N r hl v
      _ = _ := by simp [lintegral_const,measure_univ]
  have hprod_r : ((μ₀).prod μ₀) (Prod.fst ⁻¹' r) = μ₀ r := by
    rw [← Set.prod_univ]; simp
  have hb := ENNReal.toReal_mono (by finiteness : μ₀ r / 4 ≠ ∞) hbound
  rw [ENNReal.toReal_div] at hb
  norm_num at hb
  have he := measureReal_inter_add_sdiff₀ (μ := (μ₀).prod μ₀) (s := Prod.fst ⁻¹' r)
    (t := C) hC.nullMeasurableSet
  change ((μ₀).prod μ₀).real (Prod.fst ⁻¹' r ∩ C) + ((μ₀).prod μ₀).real S =
    ((μ₀).prod μ₀).real (Prod.fst ⁻¹' r) at he
  have hprod_real : ((μ₀).prod μ₀).real (Prod.fst ⁻¹' r) = (μ₀).real r :=
    congrArg ENNReal.toReal hprod_r
  rw [hprod_real] at he
  refine ⟨N,V,hp,?_⟩
  change _ ≤ ((μ₀).prod μ₀).real (Prod.fst ⁻¹' r ∩ C)
  change ((μ₀).prod μ₀).real S ≤ (μ₀).real r / 4 at hb
  linarith

/-- 用独立尾的 Fubini 论证代替选择条件分布的原子：若输出始终命中
P′，固定原输入后相等的输出几乎不可能，矛盾于上述正测碰撞。 -/
theorem M_no_uniform {B : Set Y} (hB : IsGδ B) (hd : Dense B) (h0 : E_haar Y B = 0)
    {f : X → ℕ → Y} (hf : Measurable f) (hi : O_inv f) :
    ¬ ∀ x k, (x,f x k) ∈ E_R B := by
  intro h
  obtain ⟨N,V,hp,hcoll⟩ := M_collision hf hi
  let r := (fun x : X => (O_cut N x).1) ⁻¹' (V : Set _)
  let a (x : X) := f x 0
  have ha : Measurable a := (measurable_pi_apply 0).comp hf
  let C : Set (X × X) := {p | a p.1 = a (p.1+M_lift N p.2)}
  have hC : MeasurableSet C := measurableSet_eq_fun (ha.comp measurable_fst)
    (ha.comp (measurable_fst.add ((M_lift_cont N).measurable.comp measurable_snd)))
  have hzero (x : X) : μ₀ (Prod.mk x ⁻¹' C) = 0 := by
    let F (i : ℕ) : Set X := {v | (x (N+i) + v i,a x) ∈ E_Q B}
    have hsub : Prod.mk x ⁻¹' C ⊆ ⋃ i, F i := by
      intro v hv
      have he : a x = a (x+M_lift N v) := hv
      obtain ⟨j,hj,hq⟩ := h (x+M_lift N v) 0 N
      refine mem_iUnion.mpr ⟨j-N,?_⟩
      change (x j + M_lift N v j,a (x+M_lift N v)) ∈ E_Q B at hq
      simpa [F,M_lift,Nat.not_lt.mpr hj,Nat.add_sub_of_le hj,← he] using hq
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    let S := {y : Y | (y,a x) ∈ E_Q B}
    have hs : MeasurableSet S := (E_Q_gdelta hB).measurableSet.preimage (measurable_id.prodMk measurable_const)
    have hnull : E_haar Y S = 0 := (E_Q_section hB hd h0 (a x)).2
    let := E_haar_group Y
    have eqv : μ₀ (F i) = E_haar Y ((fun y => x (N+i)+y) ⁻¹' S) :=
      (M_eval i).measure_preimage (hs.preimage (measurable_const.add measurable_id)).nullMeasurableSet
    rw [eqv,measure_preimage_add,hnull]
  have hprod : ((μ₀).prod μ₀) C = 0 := by rw [Measure.prod_apply hC]; simp [hzero]
  have hnull : ((μ₀).prod μ₀) (Prod.fst ⁻¹' r ∩ C) = 0 := measure_mono_null inter_subset_right hprod
  change 3 * (μ₀).real r / 4 ≤ ((μ₀).prod μ₀).real (Prod.fst ⁻¹' r ∩ C) at hcoll
  have hnull_real : ((μ₀).prod μ₀).real (Prod.fst ⁻¹' r ∩ C) = 0 := by
    change (((μ₀).prod μ₀) (Prod.fst ⁻¹' r ∩ C)).toReal = 0
    rw [hnull,ENNReal.toReal_zero]
  rw [hnull_real] at hcoll
  have hpos : 0 < (μ₀).real r := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  linarith

/-- 原稿剩余 1.15(c) 的完整反例：P′ 是 Borel、E₀^ω 不变且截面余瘠薄，
但不存在 Borel 序列值不变一致化。 -/
theorem M_problem_c :
    ∃ B : Set Y, IsGδ B ∧ Dense B ∧ E_haar Y B = 0 ∧ MeasurableSet (E_R B) ∧
      (∀ x z, O_rel x z → ∀ y, (x,y) ∈ E_R B ↔ (z,y) ∈ E_R B) ∧
      (∀ x, IsMeagre {y : Y | (x,y) ∉ E_R B}) ∧
      ∀ f : X → ℕ → Y, Measurable f → O_inv f → ¬ ∀ x k, (x,f x k) ∈ E_R B := by
  obtain ⟨B,hB,hd,h0⟩ := E_dense_null
  obtain ⟨_,hR,_,_,hm⟩ := E_test hB hd h0
  refine ⟨B,hB,hd,h0,hR,?_,hm,fun f hf hi => M_no_uniform hB hd h0 hf hi⟩
  intro x z h y
  have e (n : ℕ) : (x n,y) ∈ E_Q B ↔ (z n,y) ∈ E_Q B := O_Q_inv B (h n) y
  change (∀ m, ∃ n ≥ m, (x n,y) ∈ E_Q B) ↔ (∀ m, ∃ n ≥ m, (z n,y) ∈ E_Q B)
  simp only [e]


/-- 同一个 B 及原稿两个互补测试关系同时见证 1.15(b)、(c) 失败。 -/
theorem M_problem_bc :
    ∃ B : Set Y, IsGδ B ∧ Dense B ∧ E_haar Y B = 0 ∧
      MeasurableSet (E_P B) ∧ MeasurableSet (E_R B) ∧ (E_P B)ᶜ = E_R B ∧
      (∀ x z, O_rel x z → ∀ y, (x,y) ∈ E_P B ↔ (z,y) ∈ E_P B) ∧
      (∀ x, E_haar Y {y : Y | (x,y) ∉ E_P B} = 0) ∧
      (∀ x, IsMeagre {y : Y | (x,y) ∉ E_R B}) ∧
      ∀ f : X → ℕ → Y, Measurable f → O_inv f →
        (¬ ∀ x k, (x,f x k) ∈ E_P B) ∧ (¬ ∀ x k, (x,f x k) ∈ E_R B) := by
  obtain ⟨B,hB,hd,h0⟩ := E_dense_null
  obtain ⟨hP,hR,_,hp,hr⟩ := E_test hB hd h0
  refine ⟨B,hB,hd,h0,hP,hR,E_compl B,?_,hp,hr,fun f hf hi =>
    ⟨O_no_uniform hB hd h0 hf hi,M_no_uniform hB hd h0 hf hi⟩⟩
  intro x z h y
  have e (n : ℕ) : (x n,y) ∈ E_Q B ↔ (z n,y) ∈ E_Q B := O_Q_inv B (h n) y
  change (∃ m, ∀ n ≥ m, (x n,y) ∉ E_Q B) ↔ (∃ m, ∀ n ≥ m, (z n,y) ∉ E_Q B)
  simp only [e]

end E0OmegaUniformization
