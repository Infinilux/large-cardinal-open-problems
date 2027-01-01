module

public import CoordinateHitUnbounded
public import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Tactic.Choose

@[expose] public section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace Cieslak
local instance (n : ℕ) : TopologicalSpace (Fin n) := ⊥
local instance (n : ℕ) : DiscreteTopology (Fin n) := ⟨rfl⟩

/-- 严格使用原排版的 y(n)，不同于前两定理的 y(k)。 -/
def lh_H {F : ℕ → ℕ} (I : hi_Part) (y : hi_X F) : Set (hi_X F) :=
  {x | ∃ N, ∀ n ≥ N, ∃ k ∈ Ico (I.a n) (I.a (n+1)), (x k).val = (y n).val}
def lh_Ideal {F : ℕ → ℕ} (P : Set (hi_X F)) : Prop :=
  ∃ q : ℕ → hi_Part × hi_X F, P ⊆ ⋃ i, lh_H (q i).1 (q i).2

abbrev lh_F (n : ℕ) := n+2
def lh_Top (n : ℕ) : Finset (Fin (lh_F n)) := {⟨n,by dsimp [lh_F]; omega⟩,⟨n+1,by dsimp [lh_F]; omega⟩}
abbrev lh_K := hi_K lh_Top
def lh_embed (x : lh_K) : hi_X lh_F := fun n => (x n).val

theorem lh_top_card (n : ℕ) : (lh_Top n).card = 2 := by
  have h : (⟨n,by dsimp [lh_F]; omega⟩ : Fin (lh_F n)) ≠ ⟨n+1,by dsimp [lh_F]; omega⟩ :=
    fun he => by have hv := congrArg Fin.val he; change n = n+1 at hv; omega
  simp [lh_Top,h,Finset.card_insert_of_notMem]

theorem lh_top_lb (x : lh_K) (n : ℕ) : n ≤ (lh_embed x n).val := by
  have h := (x n).property
  change (x n).val ∈ ({⟨n,by dsimp [lh_F]; omega⟩,⟨n+1,by dsimp [lh_F]; omega⟩} : Finset (Fin (lh_F n))) at h
  rw [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h
  · exact (congrArg Fin.val h).symm ▸ le_rfl
  · exact (congrArg Fin.val h).symm ▸ Nat.le_succ _

/-- 区间边界比 n 超前的量单调。 -/
theorem lh_shift_mono (I : hi_Part) : Monotone (fun n => I.a n - n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := I.mono (Nat.lt_succ_self n)
  change I.a n < I.a (n+1) at h
  omega

/-- 每个固定尾部仅有有限个相容初始段。 -/
theorem lh_tail_count (y : hi_X lh_F) (d N : ℕ) :
    ({x : lh_K | ∀ n ≥ N, (lh_embed x (n+d)).val = (y n).val}).Countable := by
  classical
  let T := {x : lh_K | ∀ n ≥ N, (lh_embed x (n+d)).val = (y n).val}
  let f (x : T) (i : Fin (N+d)) := x.val i.val
  have hf : Injective f := by
    intro x z h
    apply Subtype.ext
    funext k
    by_cases hk : k < N+d
    · exact congrFun h ⟨k,hk⟩
    · have hkd : d ≤ k := by omega
      have hn : N ≤ k-d := by omega
      have hx := x.property (k-d) hn
      have hz := z.property (k-d) hn
      rw [Nat.sub_add_cancel hkd] at hx hz
      exact Subtype.ext (Fin.ext (hx.trans hz.symm))
  exact hf.countable

/-- literal 生成集在顶端二选乘积中的迹至多可数。 -/
theorem lh_gen_count (I : hi_Part) (y : hi_X lh_F) :
    ({x : lh_K | lh_embed x ∈ lh_H I y}).Countable := by
  classical
  by_cases h : ∃ n, 2 ≤ I.a n - n
  · obtain ⟨n,hn⟩ := h
    have he : {x : lh_K | lh_embed x ∈ lh_H I y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨N,hN⟩
      let m := max n N
      have hm : 2 ≤ I.a m - m := hn.trans (lh_shift_mono I (le_max_left ..))
      obtain ⟨k,hk,hxy⟩ := hN m (le_max_right ..)
      have hx := lh_top_lb x k
      have hy := (y m).isLt
      change (y m).val < m+2 at hy
      have hlo := hk.1
      omega
    rw [he]; exact countable_empty
  · push Not at h
    have he : ∃ d N : ℕ, ∀ n ≥ N, I.a n = n+d := by
      by_cases h1 : ∃ n, I.a n - n = 1
      · obtain ⟨N,hN⟩ := h1
        refine ⟨1,N,fun n hn => ?_⟩
        have hm := lh_shift_mono I hn
        change I.a N - N ≤ I.a n - n at hm
        rw [hN] at hm
        have := h n; have := I.le_a n; omega
      · push Not at h1
        exact ⟨0,0,fun n _ => by have := h1 n; have := h n; have := I.le_a n; omega⟩
    obtain ⟨d,N,hN⟩ := he
    apply (countable_iUnion (lh_tail_count y d)).mono
    rintro x ⟨M,hM⟩
    refine mem_iUnion.mpr ⟨max N M,fun n hn => ?_⟩
    obtain ⟨k,hk,he⟩ := hM n ((le_max_right ..).trans hn)
    have hstart := hN n ((le_max_left ..).trans hn)
    have hend := hN (n+1) ((le_max_left ..).trans (hn.trans (Nat.le_succ _)))
    have hk' : k = n+d := by have := hk.1; have := hk.2; omega
    rw [← hk']; exact he

/-- 纸稿 literal 限制理想的精确等式（包含所有子集）。 -/
theorem lh_ideal_eq (P : Set lh_K) : lh_Ideal (lh_embed '' P) ↔ P.Countable := by
  constructor
  · rintro ⟨q,hq⟩
    refine (countable_iUnion fun i => lh_gen_count (q i).1 (q i).2).mono (fun x hx => ?_)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hq ⟨x,hx,rfl⟩)
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro hP
    by_cases h : P.Nonempty
    · obtain ⟨f,hf⟩ := hP.exists_eq_range h
      refine ⟨fun n => (⟨id,rfl,strictMono_id⟩,lh_embed (f n)), ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rw [hf] at hx
      obtain ⟨n,rfl⟩ := hx
      exact mem_iUnion.mpr ⟨n,0,fun k _ => ⟨k,⟨le_rfl,Nat.lt_succ_self _⟩,rfl⟩⟩
    · rw [not_nonempty_iff_eq_empty.mp h,image_empty]
      exact ⟨fun _ => (⟨id,rfl,strictMono_id⟩,fun n => ⟨0,by dsimp [lh_F]; omega⟩),empty_subset _⟩

/-- Cantor 空间不可数（对任意拟枚举作逐坐标反转）。 -/
theorem lh_cantor_uncountable : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f,hf⟩ := countable_iff_exists_surjective.mp h
  obtain ⟨n,hn⟩ := hf (fun n => !(f n n))
  have h := congrFun hn n
  cases he : f n n <;> simp [he] at h

theorem lh_K_uncountable : ¬ (univ : Set lh_K).Countable := by
  classical
  let e (n : ℕ) : Bool ≃ {z // z ∈ lh_Top n} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,lh_top_card]; decide)
  have hi : Injective (fun x : ℕ → Bool => fun n => e n (x n)) :=
    fun x y h => funext fun n => (e n).injective (congrFun h n)
  intro hu
  let _ : Countable lh_K := countable_univ_iff.mp hu
  exact lh_cantor_uncountable hi.countable

theorem lh_K_positive : ¬ lh_Ideal (lh_embed '' (univ : Set lh_K)) := fun h =>
  lh_K_uncountable ((lh_ideal_eq _).mp h)
theorem lh_K_bstar : lh_embed '' (univ : Set lh_K) ⊆ hi_BStar lh_F := by
  rintro _ ⟨x,_,rfl⟩ m
  exact (eventually_ge_atTop m).mono fun n hn => hn.trans (lh_top_lb x n)

/-- Cantor 连续单射的像既闭又无孤立点。 -/
theorem lh_cantor_perfect {X : Type} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → Bool) → X} (hf : Continuous f) (hi : Injective f) : Perfect (range f) := by
  refine ⟨(isCompact_range hf).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩ U hU
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds hU)
  obtain ⟨m,_,hm⟩ := hi_cyl_refine hV hxV 0
  let z := Function.update x m (!x m)
  have hz : z ∈ hi_Cyl m x := fun k hk => Function.update_of_ne (ne_of_lt hk) ..
  refine ⟨f z,⟨hVU (hm hz),mem_range_self _⟩,fun he => ?_⟩
  have hn := congrFun (hi he) m
  cases hx : x m <;> simp [z,hx] at hn

theorem lh_range_uncountable {X : Type} {f : (ℕ → Bool) → X} (hi : Injective f) :
    ¬ (range f).Countable := by
  intro h
  let _ : Countable (range f) := h
  let g (x : ℕ → Bool) : range f := ⟨f x,mem_range_self _⟩
  exact lh_cantor_uncountable (show Injective g from fun _ _ he => hi (congrArg Subtype.val he)).countable

theorem lh_perfect_uncountable {X : Type} [TopologicalSpace X] [PolishSpace X]
    {P : Set X} (hP : Perfect P) (hne : P.Nonempty) : ¬ P.Countable := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨f,hf,hc,hi⟩ := hP.exists_nat_bool_injection hne
  exact fun h => lh_range_uncountable hi (h.mono hf)

/-- Borel 完全集定理从实际基座推出：细化 Polish 拓扑使 Borel 集闭，
    然后使用闭集的 Cantor 单射定理，最后回到原拓扑。 -/
theorem lh_borel_perfect {X : Type} [t : TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {P : Set X} (hP : MeasurableSet P) (hu : ¬ P.Countable) :
    ∃ Q : Set X, Perfect Q ∧ Q.Nonempty ∧ Q ⊆ P := by
  have hT2 : @T2Space X t := inferInstance
  obtain ⟨t',ht,hpol,hc,_⟩ := hP.isClopenable
  obtain ⟨f,hsub,hf,hi⟩ := @IsClosed.exists_nat_bool_injection_of_not_countable X t' hpol P hc hu
  have hf' : @Continuous (ℕ → Bool) X _ t f :=
    @Continuous.comp (ℕ → Bool) X X _ t' t f id (@continuous_id_of_le X t' t ht) hf
  exact ⟨range f,@lh_cantor_perfect X t hT2 f hf' hi,range_nonempty _,hsub⟩

abbrev lh_Perf (X : Type) [TopologicalSpace X] := {P : Set X // Perfect P ∧ P.Nonempty}
abbrev lh_Cond := {P : Set lh_K // hi_Borel P ∧ ¬ lh_Ideal (lh_embed '' P)}

/-- 实际 literal 正 Borel 包含序的稠密子序为完美闭集的包含序（Sacks）。 -/
theorem lh_sacks_dense : ∃ e : lh_Perf lh_K ↪ lh_Cond,
    (∀ P Q, (e P).val ⊆ (e Q).val ↔ P.val ⊆ Q.val) ∧
    ∀ P : lh_Cond, ∃ Q : lh_Perf lh_K, (e Q).val ⊆ P.val := by
  let _ : MeasurableSpace lh_K := borel lh_K
  let _ : BorelSpace lh_K := ⟨rfl⟩
  let e (P : lh_Perf lh_K) : lh_Cond := ⟨P.val,P.property.1.closed.measurableSet,
    fun h => lh_perfect_uncountable P.property.1 P.property.2 ((lh_ideal_eq _).mp h)⟩
  refine ⟨⟨e,fun P Q h => Subtype.ext (congrArg (fun q : lh_Cond => q.val) h)⟩,fun _ _ => Iff.rfl,fun P => ?_⟩
  obtain ⟨Q,hQ,hne,hQP⟩ := lh_borel_perfect P.property.1 (fun h => P.property.2 ((lh_ideal_eq _).mpr h))
  exact ⟨⟨Q,hQ,hne⟩,hQP⟩

/-- K 自身是环境空间的闭集。 -/
theorem lh_K_closed : IsClosed (lh_embed '' (univ : Set lh_K)) := by
  have hK : lh_embed '' (univ : Set lh_K) = univ.pi (fun n => (lh_Top n : Set (Fin (lh_F n)))) := by
    ext x; simp only [mem_image,mem_univ,true_and,Set.mem_pi,true_implies]
    exact ⟨by rintro ⟨z,rfl⟩; exact fun n => (z n).property,
      fun hx => ⟨fun n => ⟨x n,hx n⟩,rfl⟩⟩
  rw [hK]; exact isClosed_set_pi fun _ _ => isClosed_discrete _

/-- 二叉分裂前沿的有限指标集。 -/
def lh_front : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (Finset.univ.product (lh_front n)).image (fun p => p.1 :: p.2)
theorem lh_front_length {n : ℕ} {l : List Bool} (h : l ∈ lh_front n) : l.length = n := by
  induction n generalizing l with
  | zero => simpa [lh_front] using congrArg List.length (Finset.mem_singleton.mp h)
  | succ n ih =>
    obtain ⟨⟨a,w⟩,hw,rfl⟩ := Finset.mem_image.mp h
    exact congrArg Nat.succ (ih (Finset.mem_product.mp hw).2)
theorem lh_front_res (x : ℕ → Bool) (n : ℕ) : PiNat.res x n ∈ lh_front n := by
  induction n with
  | zero => simp [lh_front]
  | succ n ih =>
    exact Finset.mem_image.mpr ⟨(x n,PiNat.res x n),Finset.mem_product.mpr ⟨Finset.mem_univ _,ih⟩,rfl⟩

open CantorScheme in
/-- Sacks 融合的有限决定值形式：每轮给任意稠密的带自然数标签的决定族，
    一个完美细化同时被每轮有限个决定条件覆盖；标签由同一个地面函数有界。 -/
theorem lh_fusion_bound {X : Type} [TopologicalSpace X] [PolishSpace X]
    (D : ℕ → ℕ → Set (lh_Perf X))
    (hd : ∀ n (P : lh_Perf X), ∃ m Q, Q ∈ D n m ∧ Q.val ⊆ P.val)
    (P : lh_Perf X) :
    ∃ (Q : lh_Perf X) (g : ℕ → ℕ) (L : ℕ → Finset (ℕ × lh_Perf X)),
      Q.val ⊆ P.val ∧
      ∀ n, (∀ p ∈ L n, p.1 ≤ g n ∧ p.2 ∈ D n p.1) ∧
        Q.val ⊆ ⋃ p ∈ L n, p.2.val := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨u,_,upos',hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have upos := fun n => (upos' n).1
  choose C0 C1 h0 h1 hdisj using
    fun {C : Set X} (hp : Perfect C) (hne : C.Nonempty) {ε : ℝ≥0∞} (hε : 0 < ε) =>
      hp.small_diam_splitting hne hε
  let child (A : lh_Perf X) (n : ℕ) (b : Bool) : lh_Perf X :=
    if b then ⟨C1 A.property.1 A.property.2 (upos (n+1)),
        (h1 _ _ _).1,(h1 _ _ _).2.1⟩
    else ⟨C0 A.property.1 A.property.2 (upos (n+1)),
        (h0 _ _ _).1,(h0 _ _ _).2.1⟩
  have hsub (A : lh_Perf X) (n : ℕ) (b : Bool) : (child A n b).val ⊆ A.val := by
    cases b
    · simpa only [child, Bool.false_eq_true,ite_false] using (h0 A.property.1 A.property.2 (upos (n+1))).2.2.1
    · simpa only [child,ite_true] using (h1 A.property.1 A.property.2 (upos (n+1))).2.2.1
  have hdiam (A : lh_Perf X) (n : ℕ) (b : Bool) : Metric.ediam (child A n b).val ≤ u (n+1) := by
    cases b
    · simpa only [child,Bool.false_eq_true,ite_false] using (h0 A.property.1 A.property.2 (upos (n+1))).2.2.2
    · simpa only [child,ite_true] using (h1 A.property.1 A.property.2 (upos (n+1))).2.2.2
  have hsplit (A : lh_Perf X) (n : ℕ) :
      Disjoint (child A n false).val (child A n true).val := by
    simpa only [child,Bool.false_eq_true,ite_false,ite_true] using hdisj A.property.1 A.property.2 (upos (n+1))
  choose m R hR hRA using hd
  let T : List Bool → lh_Perf X := List.rec P fun b l A => R l.length (child A l.length b)
  let A (l : List Bool) := (T l).val
  have hanti : ClosureAntitone A :=
    Antitone.closureAntitone (fun l b => (hRA l.length (child (T l) l.length b)).trans (hsub (T l) l.length b))
      (fun l => (T l).property.1.closed)
  have hv : VanishingDiam A := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · simp
    rw [eventually_atTop]
    refine ⟨1,fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [PiNat.res_succ]
    have h := (Metric.ediam_mono (hRA (PiNat.res x k).length
      (child (T (PiNat.res x k)) (PiNat.res x k).length (x k)))).trans
      (hdiam (T (PiNat.res x k)) (PiNat.res x k).length (x k))
    change Metric.ediam (R (PiNat.res x k).length (child (T (PiNat.res x k)) (PiNat.res x k).length (x k))).val ≤ u (k+1)
    simpa only [PiNat.res_length] using h
  have hdis : CantorScheme.Disjoint A := by
    rintro l (a | a) (b | b) hab <;> try contradiction
    · exact (hsplit (T l) l.length).mono (hRA _ _) (hRA _ _)
    · exact (hsplit (T l) l.length).symm.mono (hRA _ _) (hRA _ _)
  have hdom (x : ℕ → Bool) : x ∈ (inducedMap A).1 := by
    rw [hanti.map_of_vanishingDiam hv fun l => (T l).property.2]
    exact mem_univ _
  let f (x : ℕ → Bool) := (inducedMap A).2 ⟨x,hdom x⟩
  have hf : Continuous f := by apply hv.map_continuous.comp; fun_prop
  have hinj : Injective f := fun x y h => congrArg Subtype.val (hdis.map_injective h)
  let Q : lh_Perf X := ⟨range f,lh_cantor_perfect hf hinj,range_nonempty _⟩
  let lab : List Bool → ℕ × lh_Perf X
    | [] => (0,P)
    | b :: l => (m l.length (child (T l) l.length b),T (b :: l))
  let L (n : ℕ) := (lh_front (n+1)).image lab
  let g (n : ℕ) := (L n).sup Prod.fst
  refine ⟨Q,g,L, ?_,fun n => ⟨?_,?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact map_mem ⟨x,hdom x⟩ 0
  · intro p hp
    refine ⟨Finset.le_sup hp, ?_⟩
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    have hlen := lh_front_length hl
    cases l with
    | nil => simp at hlen
    | cons b l =>
      have he : l.length = n := Nat.succ.inj hlen
      change T (b :: l) ∈ D n (m l.length (child (T l) l.length b))
      rw [← he]
      exact hR l.length (child (T l) l.length b)
  · rintro _ ⟨x,rfl⟩
    let l := PiNat.res x (n+1)
    refine mem_iUnion.mpr ⟨lab l,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨l,lh_front_res _ _,rfl⟩,?_⟩⟩
    have hm := map_mem (A := A) ⟨x,hdom x⟩ (n+1)
    change f x ∈ (lab l).2.val
    have he : (lab l).2 = T l := by cases l <;> rfl
    rwa [he]

/-- 上面的有限覆盖给出真正的有限 predense 决定条件：
    任意进一步完美细化可与前沿列表中的某条件作共同完美细化。 -/
theorem lh_fusion_predense {X : Type} [TopologicalSpace X] [PolishSpace X]
    (D : ℕ → ℕ → Set (lh_Perf X))
    (hd : ∀ n (P : lh_Perf X), ∃ m Q, Q ∈ D n m ∧ Q.val ⊆ P.val)
    (P : lh_Perf X) :
    ∃ Q : lh_Perf X, Q.val ⊆ P.val ∧ ∃ g : ℕ → ℕ,
      ∀ n (R : lh_Perf X), R.val ⊆ Q.val →
        ∃ m ≤ g n, ∃ T ∈ D n m, ∃ U : lh_Perf X, U.val ⊆ R.val ∧ U.val ⊆ T.val := by
  obtain ⟨Q,g,L,hQP,hL⟩ := lh_fusion_bound D hd P
  refine ⟨Q,hQP,g,fun n R hRQ => ?_⟩
  have h : ∃ p ∈ L n, ¬ (R.val ∩ p.2.val).Countable := by
    by_contra! hn
    have hsub : R.val ⊆ ⋃ p ∈ L n, R.val ∩ p.2.val := by
      intro x hx
      obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp ((hL n).2 (hRQ hx))
      exact mem_iUnion₂.mpr ⟨p,hp,hx,hxp⟩
    exact lh_perfect_uncountable R.property.1 R.property.2
      ((Set.Countable.biUnion (L n).finite_toSet.countable hn).mono hsub)
  obtain ⟨p,hp,hunc⟩ := h
  obtain ⟨U,hU,hne,hUsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (R.property.1.closed.inter p.2.property.1.closed) hunc
  exact ⟨p.1,((hL n).1 p hp).1,p.2,((hL n).1 p hp).2,
    ⟨U,hU,hne⟩,hUsub.trans inter_subset_left,hUsub.trans inter_subset_right⟩

/-- 将融合传回 literal 原 Borel 条件序。
    若每轮稠密族的自然数标签是函数名在该坐标的决定值，
    则一个正细化对全部坐标给出地面界 g：任何进一步条件可细化到标签 ≤ g(n)。 -/
theorem lh_literal_bounding
    (D : ℕ → ℕ → Set lh_Cond)
    (hd : ∀ n (P : lh_Cond), ∃ m Q, Q ∈ D n m ∧ Q.val ⊆ P.val)
    (P : lh_Cond) :
    ∃ Q : lh_Cond, Q.val ⊆ P.val ∧ ∃ g : ℕ → ℕ,
      ∀ n (R : lh_Cond), R.val ⊆ Q.val →
        ∃ m ≤ g n, ∃ T ∈ D n m, ∃ U : lh_Cond, U.val ⊆ R.val ∧ U.val ⊆ T.val := by
  obtain ⟨e,he,heD⟩ := lh_sacks_dense
  let D' n m := {P : lh_Perf lh_K | ∃ T ∈ D n m, (e P).val ⊆ T.val}
  have hD' (n : ℕ) (P : lh_Perf lh_K) : ∃ m Q, Q ∈ D' n m ∧ Q.val ⊆ P.val := by
    obtain ⟨m,T,hT,hTP⟩ := hd n (e P)
    obtain ⟨Q,hQT⟩ := heD T
    exact ⟨m,Q,⟨T,hT,hQT⟩,(he _ _).mp (hQT.trans hTP)⟩
  obtain ⟨P',hP'⟩ := heD P
  obtain ⟨Q,hQP,g,hg⟩ := lh_fusion_predense D' hD' P'
  refine ⟨e Q,((he _ _).mpr hQP).trans hP',g,fun n R hRQ => ?_⟩
  obtain ⟨R',hR'⟩ := heD R
  obtain ⟨m,hm,T,hT,U,hUR,hUT⟩ := hg n R' ((he _ _).mp (hR'.trans hRQ))
  obtain ⟨A,hA,hTA⟩ := hT
  exact ⟨m,hm,A,hA,e U,((he _ _).mpr hUR).trans hR',((he _ _).mpr hUT).trans hTA⟩

end Cieslak
