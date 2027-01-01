module

public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.GetD
public import Mathlib.Basic.Countable.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Hu–Luo Q7.1：MA 下稠密集的 Katětov 吸收 -/

@[expose] public section
namespace KatetovMA

open Set Filter List Function
open scoped Topology

universe u v

/-- 任意指标族 I 版本的 σ-centered Martin 公理。
r 表示加强关系，取有向集即可（其向上闭包给出过滤器）。 -/
def K_MA_family (I : Type u) : Prop :=
  ∀ (P : Type v) (r : P → P → Prop), (∀ p, r p p) → (∀ ⦃p q t⦄, r p q → r q t → r p t) →
    (∀ ⦃p q⦄, r p q → r q p → p = q) →
    (∃ c : P → ℕ, ∀ j (s : Finset P), (∀ p ∈ s, c p = j) →
      ∃ q, ∀ p ∈ s, r q p) →
    ∀ d : I → Set P, (∀ i p, ∃ q ∈ d i, r q p) →
    ∃ G : Set P, (∀ p ∈ G, ∀ q ∈ G, ∃ t ∈ G, r t p ∧ r t q) ∧
      ∀ i, ∃ p ∈ G, p ∈ d i

abbrev K_MA (Q : Type u) : Prop := K_MA_family.{u,v} (Q ⊕ ℕ)

open Cardinal

/-- 通常的基数有界 σ-centered Martin 公理。 -/
def K_MA_card (κ : Cardinal.{u}) : Prop :=
  ∀ I : Type u, #I ≤ κ → K_MA_family.{u,v} I

/-- 有限 stem 加有限约束：新位置满足旧条件的全部约束。 -/
private def K_le {D Q : Type*} (d : D) (g : ℕ → D → Q → Prop)
    (p q : List D × Finset Q) : Prop :=
  q.1 <+: p.1 ∧ q.2 ⊆ p.2 ∧
    ∀ m, q.1.length ≤ m → m < p.1.length → ∀ c ∈ q.2, g m (p.1.getD m d) c

private theorem K_prefix_get {D : Type*} {s t : List D} (h : s <+: t) (d : D)
    {n : ℕ} (hn : n < s.length) : s.getD n d = t.getD n d := by
  rw [List.getD_eq_getElem _ _ hn,List.getD_eq_getElem _ _ (hn.trans_le h.length_le)]
  exact h.getElem hn

/-- 在实际 MA 条件中对每个位置同时满足有限约束，可将每个单独约束最终永久满足。 -/
theorem K_eventual {Q : Type u} {D : Type v} [Countable D]
    (ma : K_MA.{u,max u v} Q) (d₀ : D) (g : ℕ → D → Q → Prop)
    (hg : ∀ n (s : Finset Q), ∃ d, ∀ c ∈ s, g n d c) :
    ∃ t : ℕ → D, ∀ c, ∃ N, ∀ n ≥ N, g n (t n) c := by
  classical
  let P := List D × Finset Q
  let r := K_le d₀ g
  have hre : ∀ p, r p p := fun p => ⟨List.prefix_rfl,Finset.Subset.rfl,by omega⟩
  have htr : ∀ ⦃p q t⦄, r p q → r q t → r p t := by
    intro p q s hp hq
    refine ⟨hq.1.trans hp.1,hq.2.1.trans hp.2.1,fun n hn hn' c hc => ?_⟩
    by_cases h : n < q.1.length
    · rw [← K_prefix_get hp.1 d₀ h]
      exact hq.2.2 n hn h c hc
    · exact hp.2.2 n (by omega) hn' c (hq.2.1 hc)
  have han : ∀ ⦃p q⦄, r p q → r q p → p=q := fun p q h k =>
    Prod.ext (k.1.eq_of_length_le h.1.length_le) (Finset.Subset.antisymm k.2.1 h.2.1)
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (List D)
  have hcent : ∃ c : P → ℕ, ∀ j (s : Finset P), (∀ p ∈ s, c p = j) →
      ∃ q, ∀ p ∈ s, r q p := by
    refine ⟨fun p => f p.1,fun j s h => ?_⟩
    by_cases hs : s.Nonempty
    · obtain ⟨p,hp⟩ := hs
      refine ⟨(p.1,s.biUnion Prod.snd),fun q hq => ?_⟩
      have he : q.1 = p.1 := hf ((h q hq).trans (h p hp).symm)
      refine ⟨he ▸ List.prefix_rfl,?_,?_⟩
      · intro c hc
        exact Finset.mem_biUnion.mpr ⟨q,hq,hc⟩
      · intro m hm hm' c hc
        simp [he] at hm hm'
        omega
    · exact ⟨([],∅),fun p hp => (hs ⟨p,hp⟩).elim⟩
  let Dn : Q ⊕ ℕ → Set P := Sum.elim
    (fun c => {p | c ∈ p.2}) (fun n => {p | n < p.1.length})
  have hd : ∀ i p, ∃ q ∈ Dn i, r q p := by
    intro i p
    cases i with
    | inl c =>
      refine ⟨(p.1,insert c p.2),by simp [Dn],List.prefix_rfl,
        Finset.subset_insert _ _,?_⟩
      intro m hm hm' c hc
      dsimp at hm'
      omega
    | inr n =>
      let l := List.ofFn fun i : Fin (n+1) => (hg (p.1.length+i) p.2).choose
      refine ⟨(p.1++l,p.2),by simp [Dn,l]; omega,List.prefix_append _ _,Finset.Subset.rfl,?_⟩
      intro m hm hm' c hc
      have hi : m-p.1.length < n+1 := by simpa [l] using (show m-p.1.length < l.length from by simp at hm'; omega)
      rw [List.getD_eq_getElem _ _ hm',List.getElem_append_right hm]
      simp only [l,List.getElem_ofFn]
      have he : p.1.length+(m-p.1.length)=m := Nat.add_sub_of_le hm
      simpa only [he] using (hg (p.1.length+(m-p.1.length)) p.2).choose_spec c hc
  obtain ⟨G,hG,hmeet⟩ := ma P r hre htr han hcent Dn hd
  choose p hp hp' using (fun n : ℕ => hmeet (Sum.inr n))
  refine ⟨fun n => (p n).1.getD n d₀,fun c => ?_⟩
  obtain ⟨q,hq,hc⟩ := hmeet (Sum.inl c)
  refine ⟨q.1.length,fun n hn => ?_⟩
  obtain ⟨s,_,hsp,hsq⟩ := hG _ (hp n) q hq
  have hlen : n < (p n).1.length := hp' n
  change g n ((p n).1.getD n d₀) c
  rw [K_prefix_get hsp.1 d₀ hlen]
  exact hsq.2.2 n hn (hlen.trans_le hsp.1.length_le) c hc

variable {ι : Type u} {X : ι → Type v} [∀ i, MetricSpace (X i)]

/-- 孤立点稠密；利用有限坐标圆柱实现 MA 的有限约束。 -/
theorem K_approx (ma : K_MA.{u,max u v} (ι × ℕ))
    (D : Set (∀ i, X i)) (hD : D.Countable) (hd : Dense D) (d₀ : D)
    (hi : ∀ i, Dense {x : X i | IsOpen ({x} : Set (X i))})
    (e : ℕ → ∀ i, X i) :
    ∃ t : ℕ → D, ∀ i (k : ℕ), ∃ N, ∀ n ≥ N,
      IsOpen ({(t n).1 i} : Set (X i)) ∧ dist ((t n).1 i) (e n i) < 1/((k:ℝ)+1) := by
  classical
  let : Countable D := hD.to_subtype
  let g (n : ℕ) (d : D) (c : ι × ℕ) :=
    IsOpen ({d.1 c.1} : Set (X c.1)) ∧ dist (d.1 c.1) (e n c.1) < 1/((c.2:ℝ)+1)
  have hf (n : ℕ) (s : Finset (ι × ℕ)) : ∃ d, ∀ c ∈ s, g n d c := by
    let k := s.sup Prod.snd
    let ε : ℝ := 1/((k:ℝ)+1)
    have hε : 0<ε := by dsimp [ε]; positivity
    have hpoint (i : ι) : ∃ x : X i, IsOpen ({x} : Set (X i)) ∧ dist x (e n i) < ε := by
      obtain ⟨x,hx,ho⟩ := (hi i).inter_open_nonempty _ Metric.isOpen_ball
        ⟨e n i,Metric.mem_ball_self hε⟩
      exact ⟨x,ho,hx⟩
    choose x hx hb using hpoint
    have hU : IsOpen (Set.pi (↑(s.image Prod.fst)) fun i => {x i}) :=
      isOpen_set_pi (Finset.finite_toSet _) (fun i _ => hx i)
    obtain ⟨a,ha,haD⟩ := hd.inter_open_nonempty _ hU ⟨x,by simp⟩
    refine ⟨⟨a,haD⟩,fun c hc => ?_⟩
    have he : a c.1 = x c.1 := ha c.1 (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
    change IsOpen ({a c.1} : Set (X c.1)) ∧ dist (a c.1) (e n c.1) < _
    rw [he]
    refine ⟨hx _,(hb _).trans_le ?_⟩
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ (Finset.le_sup hc : c.2 ≤ k)
  obtain ⟨t,ht⟩ := K_eventual ma d₀ g hf
  exact ⟨t,fun i k => ht (i,k)⟩

/-- 逐项趋近且后者最终为孤立点时，前者的任意子列的导集包含于后者的导集。 -/
theorem K_derived_approx {Y : Type*} [MetricSpace Y] (f g : ℕ → Y) (S : Set ℕ)
    (h : ∀ ε > (0:ℝ), ∃ N, ∀ n ≥ N, IsOpen ({g n} : Set Y) ∧ dist (g n) (f n)<ε) :
    derivedSet (f '' S) ⊆ derivedSet (g '' S) := by
  intro z hz
  have hz' : ¬ IsOpen ({z} : Set Y) := by
    intro ho
    obtain ⟨y,hy,hyz⟩ := accPt_iff_nhds.mp hz {z} (ho.mem_nhds (by simp))
    exact hyz hy.1
  rw [mem_derivedSet,accPt_iff_nhds]
  intro U hU
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
  let A := f '' (S ∩ Set.Iio N)
  let B := f '' (S ∩ Set.Ici N)
  have hA : A.Finite := ((Set.finite_Iio N).subset Set.inter_subset_right).image _
  have he : f '' S = A ∪ B := by
    rw [← Set.image_union]
    congr 1
    ext n
    by_cases hn : n < N
    · simp [hn]
    · simp [hn,Nat.le_of_not_lt hn]
  rw [he,derivedSet_union] at hz
  have hzB : z ∈ derivedSet B := hz.resolve_left fun h => hA.not_infinite (Set.Infinite.of_accPt h)
  obtain ⟨y,hy,_⟩ := accPt_iff_nhds.mp hzB (Metric.ball z (ε/2))
    (Metric.ball_mem_nhds z (by positivity))
  obtain ⟨n,hn,rfl⟩ := hy.2
  have hng := hN n hn.2
  refine ⟨g n,⟨hεU ?_,⟨n,hn.1,rfl⟩⟩,?_⟩
  · have ht := dist_triangle (g n) (f n) z
    have hf : dist (f n) z < ε/2 := hy.1
    exact Metric.mem_ball.mpr (by linarith [hng.2])
  · intro hh
    exact hz' (hh ▸ hng.1)

/-- 理想的坐标投影。 -/
def K_proj {D : Set (∀ i, X i)} (i : ι) (B : Set D) : Set (X i) :=
  (fun x : D => x.1 i) '' B

/-- 原稿的全坐标收缩定理：MA 给出 D* 到 D 的收缩，
任意子集的逆像在每个坐标上均不会产生新的极限点。 -/
theorem K_retract (ma : K_MA.{u,max u v} (ι × ℕ))
    {D E : Set (∀ i, X i)} (hD : D.Countable) (hE : E.Countable) (hd : Dense D)
    (hDE : D ⊆ E)
    (hi : ∀ i, Dense {x : X i | IsOpen ({x} : Set (X i))}) :
    ∃ r : E → D, (∀ x : D, r ⟨x.1,hDE x.2⟩ = x) ∧
      ∀ (B : Set D) i, derivedSet (K_proj i (r ⁻¹' B)) ⊆ derivedSet (K_proj i B) := by
  classical
  by_cases hne : E.Nonempty
  · obtain ⟨d,_,hdD⟩ := hd.inter_open_nonempty univ isOpen_univ (hne.mono (subset_univ _))
    let : Countable E := hE.to_subtype
    let : Nonempty E := hne.to_subtype
    obtain ⟨e,he⟩ := exists_surjective_nat E
    obtain ⟨t,ht⟩ := K_approx ma D hD hd ⟨d,hdD⟩ hi (fun n => (e n).1)
    let n (x : E) := (he x).choose
    have hn (x : E) : e (n x) = x := (he x).choose_spec
    let r (x : E) : D := if h : x.1 ∈ D then ⟨x.1,h⟩ else t (n x)
    refine ⟨r,fun x => by simp [r,x.2],fun B i => ?_⟩
    let S := {n | t n ∈ B}
    let f (n : ℕ) := (e n).1 i
    let g (n : ℕ) := (t n).1 i
    have hsub : K_proj i (r ⁻¹' B) ⊆ K_proj i B ∪ f '' S := by
      rintro z ⟨x,hx,rfl⟩
      change r x ∈ B at hx
      by_cases hxD : x.1 ∈ D
      · exact Or.inl ⟨⟨x.1,hxD⟩,by simpa [r,hxD] using hx,rfl⟩
      · exact Or.inr ⟨n x,by simpa [r,hxD,S] using hx,by simp [f,hn]⟩
    intro z hz
    have h := derivedSet_mono _ _ hsub hz
    rw [derivedSet_union] at h
    rcases h with h | h
    · exact h
    · apply derivedSet_mono (g '' S) _
      · rintro z ⟨m,hm,rfl⟩
        exact ⟨t m,hm,rfl⟩
      · apply K_derived_approx f g S _ h
        intro ε hε
        obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N,hN⟩ := ht i k
        exact ⟨N,fun m hm => ⟨(hN m hm).1,(hN m hm).2.trans hk⟩⟩
  · have hempty : ∀ x : E, False := fun x => hne ⟨x.1,x.2⟩
    refine ⟨fun x => (hempty x).elim,fun x => (hempty ⟨x.1,hDE x.2⟩).elim,fun B i => ?_⟩
    have he : K_proj i ((fun x : E => (hempty x).elim : E → D) ⁻¹' B) = ∅ := by
      ext z
      simp only [K_proj,Set.mem_image,Set.mem_empty_iff_false]
      exact ⟨fun ⟨x,_,_⟩ => hempty x,False.elim⟩
    rw [he]
    intro z hz
    obtain ⟨_,h,_⟩ := accPt_iff_nhds.mp hz univ univ_mem
    exact h.2.elim

/-- 坐标理想 J_D 与 Katětov 序，使用真实导集。 -/
def K_small {D : Set (∀ i, X i)} (B : Set D) : Prop :=
  ∀ i, (derivedSet (K_proj i B)).Finite

theorem K_small_mono {D : Set (∀ i, X i)} {B C : Set D}
    (h : B ⊆ C) (hC : K_small C) : K_small B :=
  fun i => Set.Finite.subset (hC i) (derivedSet_mono _ _ (Set.image_mono h))

theorem K_small_finite {D : Set (∀ i, X i)} {B : Set D} (h : B.Finite) : K_small B := by
  intro i
  have he : derivedSet (K_proj i B) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (h.image _).not_infinite (Set.Infinite.of_accPt hz)
  rw [he]
  exact Set.finite_empty

theorem K_small_union {D : Set (∀ i, X i)} {B C : Set D}
    (hB : K_small B) (hC : K_small C) : K_small (B ∪ C) := by
  intro i
  change (derivedSet ((fun x : D => x.1 i) '' (B ∪ C))).Finite
  rw [Set.image_union,derivedSet_union]
  exact (hB i).union (hC i)

def K_kat (D E : Set (∀ i, X i)) : Prop :=
  ∃ r : E → D, ∀ B, K_small B → K_small (r ⁻¹' B)

theorem K_reduce (ma : K_MA.{u,max u v} (ι × ℕ))
    {D E : Set (∀ i, X i)} (hD : D.Countable) (hE : E.Countable) (hd : Dense D)
    (hi : ∀ i, Dense {x : X i | IsOpen ({x} : Set (X i))}) :
    K_kat D E := by
  obtain ⟨r,_,hr⟩ := K_retract ma hD (hD.union hE) hd Set.subset_union_left hi
  let f (x : E) := r ⟨x.1,Or.inr x.2⟩
  refine ⟨f,fun B hB i => Set.Finite.subset (hB i) ?_⟩
  have hs : K_proj i (f ⁻¹' B) ⊆ K_proj i (r ⁻¹' B) := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨⟨x.1,Or.inr x.2⟩,hx,rfl⟩
  exact (derivedSet_mono _ _ hs).trans (hr B i)

/-- Hu–Luo Q7.1 的 MA 方向：任意两可数稠密集的全坐标理想 Katětov 等价。 -/
theorem K_ma_collapse (ma : K_MA.{u,max u v} (ι × ℕ))
    {D E : Set (∀ i, X i)} (hD : D.Countable) (hE : E.Countable)
    (hd : Dense D) (he : Dense E)
    (hi : ∀ i, Dense {x : X i | IsOpen ({x} : Set (X i))}) :
    K_kat D E ∧ K_kat E D :=
  ⟨K_reduce ma hD hE hd hi,K_reduce ma hE hD he hi⟩

/-- 指标集至多 ℵ₁ 时，通常的 MA_{ℵ₁}(σ-centered) 即给出原文结论。 -/
theorem K_ma_aleph_one (ma : K_MA_card.{u,max u v} ℵ₁) (hι : #ι ≤ ℵ₁)
    {D E : Set (∀ i, X i)} (hD : D.Countable) (hE : E.Countable)
    (hd : Dense D) (he : Dense E)
    (hi : ∀ i, Dense {x : X i | IsOpen ({x} : Set (X i))}) :
    K_kat D E ∧ K_kat E D := by
  apply K_ma_collapse _ hD hE hd he hi
  apply ma
  have h : (ℵ₀ : Cardinal.{u}) ≤ ℵ₁ := Cardinal.aleph0_lt_aleph_one.le
  calc
    #((ι × ℕ) ⊕ ℕ) = #ι * ℵ₀ + ℵ₀ := by simp [Cardinal.mk_sum,Cardinal.mk_prod]
    _ ≤ ℵ₁ * ℵ₁ + ℵ₁ := add_le_add (mul_le_mul' hι h) h
    _ = ℵ₁ := by rw [Cardinal.mul_eq_max h h,max_self,Cardinal.add_eq_max h,max_self]

end KatetovMA
