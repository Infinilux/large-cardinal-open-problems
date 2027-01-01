module

public import E1Uniformization
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Topology.MetricSpace.PiNat

/-! # E₀^ω 的类别型不变可数一致化反例
对应 Kechris–Wolman 猜想 1.15(c)，纸稿 §2。
复用 E₁ 版本中的 Cantor 群、稠密零测 Gδ 集和测试关系 Q、P、P′。 -/

@[expose] public section

namespace E0OmegaUniformization

open Set Filter TopologicalSpace MeasureTheory E1Uniformization
open scoped Topology

abbrev Z := ℕ →₀ ZMod 2
abbrev G := ℕ → Z
abbrev L := (ℕ × ℕ) →₀ ZMod 2

instance : TopologicalSpace Z := ⊥
instance : DiscreteTopology Z := ⟨rfl⟩
instance : MeasurableSpace Z := ⊤
instance : DiscreteMeasurableSpace Z := ⟨fun _ => trivial⟩
instance : BorelSpace Z := DiscreteMeasurableSpace.toBorelSpace
instance : IsTopologicalAddGroup Z := isTopologicalAddGroup_of_discreteTopology

/-- 每行有限支撑的平移。 -/
def O_act (g : G) : X := fun i j => g i j

theorem O_act_add (g h : G) : O_act (g+h) = O_act g + O_act h := by
  funext i j
  rfl

theorem O_act_cont : Continuous O_act :=
  continuous_pi fun i => (continuous_of_discreteTopology (f := fun z : Z => (z : Y))).comp
    (continuous_apply i)

def O_rel (x z : X) : Prop :=
  ∀ i, ∃ N, ∀ j ≥ N, x i j = z i j

def O_inv (f : X → ℕ → Y) : Prop :=
  ∀ x z, O_rel x z → range (f x) = range (f z)

theorem O_orbit (g : G) (x : X) : O_rel x (x + O_act g) := by
  intro i
  obtain ⟨N,hN⟩ := (g i).support.bddAbove
  refine ⟨N+1,fun j hj => ?_⟩
  have hz : g i j = 0 := Finsupp.notMem_support_iff.mp fun hm =>
    (Nat.not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self N) hj)) (hN hm)
  change x i j = x i j + g i j
  simp [hz]

/-- 分离前 N 行与整个尾部，仍用真实积拓扑。 -/
def O_cut {A : Type*} [TopologicalSpace A] (N : ℕ) :
    (ℕ → A) ≃ₜ (Fin N → A) × (ℕ → A) where
  toFun x := (fun i => x i, fun i => x (N+i))
  invFun p i := if h : i < N then p.1 ⟨i,h⟩ else p.2 (i-N)
  left_inv x := by
    funext i
    by_cases h : i<N
    · simp [h]
    · simp [h,Nat.add_sub_of_le (Nat.le_of_not_gt h)]
  right_inv p := by
    apply Prod.ext
    · funext i; simp [i.isLt]
    · funext i; simp [Nat.not_lt_of_ge (Nat.le_add_right N i)]
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := continuous_pi fun i => by
    by_cases h : i<N
    · simp only [dite_eq_left h]
      exact (continuous_apply (⟨i,h⟩ : Fin N)).comp continuous_fst
    · simp only [dite_eq_right h]
      exact (continuous_apply (i-N)).comp continuous_snd

/-- 任意点的积开邻域可以缩成前有限行的开条件；且可扩大前缀长度。 -/
theorem O_prefix {A : Type*} [TopologicalSpace A] {U : Set (ℕ → A)} (hU : IsOpen U)
    {x : ℕ → A} (hx : x ∈ U) :
    ∃ N : ℕ, ∀ M ≥ N, ∃ V : Set (Fin M → A), IsOpen V ∧ (O_cut M x).1 ∈ V ∧
      ((fun t => (O_cut M t).1) ⁻¹' V) ⊆ U := by
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hU x hx
  obtain ⟨N,hN⟩ := I.bddAbove
  refine ⟨N+1,fun M hM => ?_⟩
  let V : Set (Fin M → A) := {t | ∀ i : Fin M, i.val ∈ I → t i ∈ u i}
  have ht : V = ⋂ i : Fin M, ⋂ (_ : i.val ∈ I), (fun t : Fin M → A => t i) ⁻¹' u i := by
    ext t; simp [V]
  refine ⟨V,?_,fun i hi => (hu i hi).2,?_⟩
  · rw [ht]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun hi =>
      (hu i hi).1.preimage (continuous_apply i)
  · intro t h
    apply hsub
    intro i hi
    exact h ⟨i,lt_of_lt_of_le (Nat.lt_succ_of_le (hN hi)) hM⟩ hi

/-- 全局有限位平移组成可数稠密子群；这里只需稠密性及显式群运算。 -/
def O_flat (l : L) : X := fun i j => l (i,j)

theorem O_flat_dense : DenseRange O_flat := by
  have hf : DenseRange (fun l : L => (l : ℕ × ℕ → ZMod 2)) := by
    apply dense_iff_inter_open.mpr
    intro U hU hUn
    obtain ⟨x,hx⟩ := hUn
    obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hU x hx
    let d : ℕ × ℕ → ZMod 2 := fun i => if i∈I then x i else 0
    let l : L := Finsupp.onFinset I d fun i hi => by_contra fun hn => hi (by simp [d,hn])
    refine ⟨l,hsub (fun i hi => ?_),mem_range_self l⟩
    have e : i ∈ I := hi
    simpa [l,d,e] using (hu i hi).2
  exact Homeomorph.piCurry.surjective.denseRange.comp hf Homeomorph.piCurry.continuous

/-- 取给定有限位平移为尾部平移，前 N 行为零。 -/
noncomputable def O_tail (N : ℕ) (l : L) : G := fun i =>
  if i < N then 0 else l.comapDomain (Prod.mk (i-N)) (fun _ _ _ _ h => (Prod.mk.inj h).2)

theorem O_tail_zero (N : ℕ) (l : L) (i : Fin N) : O_tail N l i = 0 := by simp [O_tail,i.isLt]

theorem O_tail_apply (N : ℕ) (l : L) (i j : ℕ) :
    O_act (O_tail N l) (N+i) j = O_flat l i j := by
  simp [O_act,O_tail,O_flat,Nat.not_lt_of_ge (Nat.le_add_right N i),Finsupp.comapDomain_apply]


/-- 非瘠薄 Baire 集在一个非空开集上余瘠薄。 -/
private theorem O_open_approx {A : Type*} [TopologicalSpace A] {D : Set A}
    (hb : BaireMeasurableSet D) (hn : ¬ IsMeagre D) :
    ∃ U : Set A, IsOpen U ∧ U.Nonempty ∧ (∀ᶠ x in residual A, x ∈ U → x ∈ D) := by
  obtain ⟨U,hu,he⟩ := hb.residualEq_isOpen
  refine ⟨U,hu,?_,(show ∀ᶠ x in residual A, x∈D ↔ x∈U from he).mono fun _ h => h.mpr⟩
  by_contra h
  apply hn
  have he' := not_nonempty_iff_eq_empty.mp h
  exact mem_of_superset he (fun x hx => by
    change x∈D ↔ x∈U at hx
    simpa [he'] using hx)

/-- 可数稠密平移下模瘠薄集不变的 Baire 集满足零一律。 -/
theorem O_zero_one (D : Set X) (hb : BaireMeasurableSet D)
    (h : ∀ l : L, ∀ᶠ x in residual X, x ∈ D ↔ x + O_flat l ∈ D) :
    D ∈ residual X ∨ Dᶜ ∈ residual X := by
  by_contra! hn
  obtain ⟨U,hu,hUn,hd⟩ := O_open_approx hb hn.2
  obtain ⟨V,hv,hVn,he⟩ := O_open_approx hb.compl (by simpa [IsMeagre] using hn.1)
  obtain ⟨x,hx⟩ := hUn
  have hdense : DenseRange (fun l : L => x + O_flat l) :=
    (Homeomorph.addLeft x).surjective.denseRange.comp O_flat_dense (Homeomorph.addLeft x).continuous
  obtain ⟨_,⟨l,rfl⟩,hl⟩ := (show (range (fun l : L => x + O_flat l) ∩ V).Nonempty from
    inter_comm V _ ▸ hdense.inter_open_nonempty V hv hVn)
  let e := Homeomorph.addRight (O_flat l)
  have hr : ∀ᶠ z in residual X, e z ∈ V → e z ∉ D :=
    (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually he
  have ht := (hd.and hr).and (h l)
  have op : IsOpen (U ∩ e ⁻¹' V) := hu.inter (hv.preimage e.continuous)
  obtain ⟨z,⟨hz,hz'⟩,⟨hzD,hzE⟩,hzI⟩ :=
    (dense_of_mem_residual ht).inter_open_nonempty _ op ⟨x,hx,hl⟩
  exact hzE hz' (hzI.mp (hzD hz))

/-- 逐位应用零一律，使尾部的 Borel 输出余瘠薄地恒定。 -/
theorem O_const (a : X → Y) (ha : Measurable a)
    (h : ∀ l : L, ∀ᶠ x in residual X, a x = a (x + O_flat l)) :
    ∃ y : Y, ∀ᶠ x in residual X, a x = y := by
  have hb (m : ℕ) : ∃ b : ZMod 2, ∀ᶠ t in residual X, a t m = b := by
    let D := {t : X | a t m = 0}
    have hD : MeasurableSet D := (measurable_pi_apply m).comp ha (measurableSet_singleton 0)
    rcases O_zero_one D hD.baireMeasurableSet (fun l => (h l).mono fun t ht => by simp [D,ht]) with h0 | h1
    · exact ⟨0,h0⟩
    · have e : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact ⟨1,mem_of_superset h1 fun t ht => e _ ht⟩
  choose y hy using hb
  refine ⟨y,(eventually_countable_forall.mpr hy).mono fun t ht => funext ht⟩

/-- 局部化：在固定有限行的一个非空开条件上，首个输出在任意有限位
尾部平移下模瘠薄集不变。使用原稿同一个枚举项与两次平移比较。 -/
theorem O_localize {f : X → ℕ → Y} (hf : Measurable f) (hi : O_inv f) :
    ∃ (N : ℕ) (V : Set (Fin N → Y)), IsOpen V ∧ V.Nonempty ∧
      ∀ l : L, ∀ᶠ x in residual X, (O_cut N x).1 ∈ V →
        f x 0 = f (x + O_act (O_tail N l)) 0 := by
  let a (p : G × X) := f (p.2 + O_act p.1) 0
  let b (k : ℕ) (p : G × X) := f p.2 k
  let D (k : ℕ) : Set (G × X) := {p | a p = b k p}
  have hD (k : ℕ) : MeasurableSet (D k) :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp
      (hf.comp (continuous_snd.add (O_act_cont.comp continuous_fst)).measurable))
      ((measurable_pi_apply k).comp (hf.comp measurable_snd))
  have cover : (⋃ k, D k) = univ := eq_univ_of_forall fun ⟨g,x⟩ => by
    have hr := hi x (x+O_act g) (O_orbit g x)
    obtain ⟨k,hk⟩ := (show f (x+O_act g) 0 ∈ range (f x) from hr.symm ▸ mem_range_self 0)
    exact mem_iUnion.mpr ⟨k,hk.symm⟩
  obtain ⟨k,hk⟩ : ∃ k, ¬ IsMeagre (D k) := by
    by_contra! h
    exact not_isMeagre_of_isGδ_of_dense IsGδ.univ dense_univ (cover ▸ isMeagre_iUnion h)
  obtain ⟨U,hu,hUn,he⟩ := O_open_approx (hD k).baireMeasurableSet hk
  obtain ⟨⟨g₀,x₀⟩,hx⟩ := hUn
  obtain ⟨P,Q,hP,hQ,hg₀,hx₀,hPQ⟩ := isOpen_prod_iff.mp hu g₀ x₀ hx
  obtain ⟨Ng,hNg⟩ := O_prefix hP hg₀
  obtain ⟨Nx,hNx⟩ := O_prefix hQ hx₀
  let N := max Ng Nx
  obtain ⟨W,_,hgW,hW⟩ := hNg N (le_max_left ..)
  obtain ⟨V,hV,hxV,hVQ⟩ := hNx N (le_max_right ..)
  let O : Set G := {g | (O_cut N g).1 = (O_cut N g₀).1}
  let q : Set X := (fun x => (O_cut N x).1) ⁻¹' V
  have hO : IsOpen O := by
    change IsOpen ((fun g : G => (O_cut N g).1) ⁻¹' {(O_cut N g₀).1})
    exact (isOpen_discrete _).preimage (continuous_fst.comp (O_cut N).continuous)
  have hOn : O.Nonempty := ⟨g₀,rfl⟩
  have hp : O ×ˢ q ⊆ U := by
    rintro ⟨g,x⟩ ⟨hg,hx⟩
    exact hPQ ⟨hW (show (O_cut N g).1 ∈ W from hg.symm ▸ hgW),hVQ hx⟩
  have hm : IsMeagre (O ×ˢ q \ D k) :=
    mem_of_superset he fun p hp' => fun h => h.2 (hp' (hp h.1))
  have hgood := E_KU_sections _ hm
  have hdgood : ∀ᶠ g in residual G, g∈O → ∀ᶠ x in residual X, x∈q → a (g,x)=b k (g,x) :=
    hgood.mono fun g hg hgo => mem_of_superset hg fun x hx hh => by
      by_contra hn
      exact hx ⟨⟨hgo,hh⟩,hn⟩
  let c : Fin N → Y := (O_cut N (O_act g₀)).1
  let R : Set (Fin N → Y) := (Homeomorph.addRight (-c)) ⁻¹' V
  have hR : IsOpen R := hV.preimage (Homeomorph.addRight (-c)).continuous
  refine ⟨N,R,hR,⟨(O_cut N x₀).1+c,by simpa [R] using hxV⟩,fun l => ?_⟩
  let τ := O_tail N l
  let eg := Homeomorph.addRight τ
  have h2 := (tendsto_residual_of_isOpenMap eg.continuous eg.isOpenMap).eventually hdgood
  obtain ⟨g,hg,h₁,h₂⟩ := (dense_of_mem_residual (hdgood.and h2)).inter_open_nonempty O hO hOn
  have hτ : g+τ ∈ O := by
    change (O_cut N (g+τ)).1 = (O_cut N g₀).1
    rw [← hg]
    funext i
    change g i + τ i = g i
    change g i + O_tail N l i = g i
    rw [O_tail_zero]; simp
  have eqv : ∀ᶠ x in residual X, x∈q →
      f (x+O_act g) 0 = f (x+O_act g+O_act τ) 0 :=
    ((h₁ hg).and (h₂ hτ)).mono fun x ⟨e₁,e₂⟩ hx => by
      specialize e₁ hx
      specialize e₂ hx
      change f (x+O_act g) 0 = f x k at e₁
      change f (x+O_act (g+τ)) 0 = f x k at e₂
      rw [O_act_add,← add_assoc] at e₂
      exact e₁.trans e₂.symm
  let ex := Homeomorph.addRight (- O_act g)
  have ee := (tendsto_residual_of_isOpenMap ex.continuous ex.isOpenMap).eventually eqv
  refine ee.mono fun z hz hzr => ?_
  have hc : (O_cut N (O_act g)).1 = c := by
    funext i j
    change g i j = g₀ i j
    exact congrArg (fun z : Z => z j) (congrFun (show (O_cut N g).1 = (O_cut N g₀).1 from hg) i)
  have hzq : ex z ∈ q := by
    change (O_cut N (z + -O_act g)).1 ∈ V
    change (O_cut N z).1 + - (O_cut N (O_act g)).1 ∈ V
    rwa [hc]
  simpa [ex] using hz hzq


/-- 分离有限行后，尾部有限位平移恰为尾空间内的同一个平移。 -/
private theorem O_cut_tail (N : ℕ) (u : Fin N → Y) (t : X) (l : L) :
    (O_cut N).symm (u,t) + O_act (O_tail N l) = (O_cut N).symm (u,t+O_flat l) := by
  funext i j
  by_cases h : i<N
  · have hz := O_tail_zero N l ⟨i,h⟩
    change (if h' : i<N then u ⟨i,h'⟩ else t (i-N)) j + (O_tail N l i) j =
      (if h' : i<N then u ⟨i,h'⟩ else (t+O_flat l) (i-N)) j
    simp [h,hz]
  · have hz := O_tail_apply N l (i-N) j
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at hz
    change (if h' : i<N then u ⟨i,h'⟩ else t (i-N)) j + O_act (O_tail N l) i j =
      (if h' : i<N then u ⟨i,h'⟩ else (t+O_flat l) (i-N)) j
    simp [h,hz]

/-- §2：用类别局部化证明余零截面 P 的一致化不可能。
在固定的有限行参数上，首个输出与整个尾部无关（模瘠薄集）。 -/
theorem O_no_uniform {B : Set Y} (hB : IsGδ B) (hd : Dense B) (h0 : E_haar Y B = 0)
    {f : X → ℕ → Y} (hf : Measurable f) (hi : O_inv f) :
    ¬ ∀ x k, (x,f x k) ∈ E_P B := by
  intro h
  obtain ⟨N,V,hV,hVn,hl⟩ := O_localize hf hi
  let A (l : L) : Set X := {x | (O_cut N x).1 ∈ V ∧ f x 0 ≠ f (x+O_act (O_tail N l)) 0}
  have hm (l : L) : IsMeagre (A l) := mem_of_superset (hl l) fun x hx hn => hn.2 (hx hn.1)
  let e := (O_cut (A := Y) N).symm
  have hKU (l : L) :
      ∀ᶠ u in residual (Fin N → Y), IsMeagre (Prod.mk u ⁻¹' (e ⁻¹' A l)) :=
    E_KU_sections _ ((hm l).preimage_of_isOpenMap e.continuous e.isOpenMap)
  obtain ⟨u,hu,hu'⟩ :=
    (dense_of_mem_residual (eventually_countable_forall.mpr hKU)).inter_open_nonempty V hV hVn
  let a (t : X) := f (e (u,t)) 0
  have ha : Measurable a := (measurable_pi_apply 0).comp
    (hf.comp (e.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
  have hinv (l : L) : ∀ᶠ t in residual X, a t = a (t+O_flat l) := by
    refine mem_of_superset (hu' l) fun t ht => ?_
    change a t = a (t+O_flat l)
    by_contra hn
    apply ht
    change (O_cut N (e (u,t))).1 ∈ V ∧ f (e (u,t)) 0 ≠ f (e (u,t)+O_act (O_tail N l)) 0
    rw [Homeomorph.apply_symm_apply,O_cut_tail]
    exact ⟨hu,hn⟩
  obtain ⟨y,hey⟩ := O_const a ha hinv
  have hqy (i : ℕ) : ∀ᶠ t in residual X, (t i,y) ∈ E_Q B := by
    have hQ : ∀ᶠ z in residual Y, (z,y) ∈ E_Q B :=
      mem_of_superset (E_Q_section hB hd h0 y).1 fun z hz => by simpa using hz
    exact (tendsto_residual_of_isOpenMap (continuous_apply (A := fun _ : ℕ => Y) i) (isOpenMap_eval i)).eventually hQ
  obtain ⟨t,ht,hqt⟩ := (dense_of_mem_residual (hey.and (eventually_countable_forall.mpr hqy))).nonempty
  let x := e (u,t)
  have hr : (x,f x 0) ∈ E_R B := by
    intro m
    refine ⟨N+m,Nat.le_add_left _ _,?_⟩
    have hx : x (N+m) = t m := by simp [x,e,O_cut,Nat.not_lt_of_ge (Nat.le_add_right N m)]
    have hh : f x 0 = y := ht
    change (x (N+m),f x 0) ∈ E_Q B
    rw [hx,hh]
    exact hqt m
  exact (show (x,f x 0) ∈ (E_P B)ᶜ from (E_compl B).symm ▸ hr) (h x 0)

/-- 每一行有限差分都能由 Q 定义中的有限支撑平移吸收。 -/
theorem O_Q_inv (B : Set Y) {x z : Y} (h : ∃ N, ∀ i ≥ N, x i = z i) (y : Y) :
    (x,y) ∈ E_Q B ↔ (z,y) ∈ E_Q B := by
  obtain ⟨N,hN⟩ := h
  have aux : ∀ a b : Y, (∀ i ≥ N, a i = b i) → (a,y) ∈ E_Q B → (b,y) ∈ E_Q B := by
    intro a b he ha l
    have hz : b - a + E_h l ∈ range E_h := by
      rw [E_h_range]
      refine ⟨max N l.1,fun i hi => ?_⟩
      change b i - a i + E_h l i = 0
      rw [← he i ((le_max_left ..).trans hi)]
      simp [E_h,Nat.not_lt.mpr ((le_max_right ..).trans hi)]
    obtain ⟨k,hk⟩ := hz
    have heq : a + E_h k = b + E_h l := by rw [hk]; abel
    change b + E_h l + y ∈ B
    rw [← heq]
    exact ha k
  exact ⟨aux x z hN,aux z x fun i hi => (hN i hi).symm⟩

/-- 猜想 1.15(b) 的 E₀^ω 反例：真实 Borel E₀^ω 不变关系具有余零截面，
却没有任何 Borel 序列值不变一致化。 -/
theorem O_problem_b :
    ∃ B : Set Y, IsGδ B ∧ Dense B ∧ E_haar Y B = 0 ∧ MeasurableSet (E_P B) ∧
      (∀ x z, O_rel x z → ∀ y, (x,y) ∈ E_P B ↔ (z,y) ∈ E_P B) ∧
      (∀ x, E_haar Y {y : Y | (x,y) ∉ E_P B} = 0) ∧
      ∀ f : X → ℕ → Y, Measurable f → O_inv f → ¬ ∀ x k, (x,f x k) ∈ E_P B := by
  obtain ⟨B,hB,hd,h0⟩ := E_dense_null
  obtain ⟨hP,_,_,hm,_⟩ := E_test hB hd h0
  refine ⟨B,hB,hd,h0,hP,?_,hm,fun f hf hi => O_no_uniform hB hd h0 hf hi⟩
  intro x z h y
  have e (n : ℕ) : (x n,y) ∈ E_Q B ↔ (z n,y) ∈ E_Q B := O_Q_inv B (h n) y
  change (∃ m, ∀ n ≥ m, (x n,y) ∉ E_Q B) ↔ (∃ m, ∀ n ≥ m, (z n,y) ∉ E_Q B)
  simp only [e]

end E0OmegaUniformization
