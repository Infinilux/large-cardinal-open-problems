module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Pointwise
namespace Poor

section Group
variable {G : Type*} [Group G]

/-- 对称集的有限积仍关于取逆封闭。 -/
private theorem poor_pow_inv {S : Set G} (h : S⁻¹ = S) (k : ℕ) : (S^k)⁻¹ = S^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_inv_rev, ih, h, ← pow_succ',pow_succ]

/-- 对称集的有限积并为实际子群。 -/
private def poor_generated (S : Set G) (h : S⁻¹ = S) : Subgroup G where
  carrier := ⋃ n : ℕ, S^n
  one_mem' := mem_iUnion.mpr ⟨0, by simp⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨i+j, ?_⟩
    rw [pow_add]
    exact Set.mul_mem_mul hi hj
  inv_mem' := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, poor_pow_inv h i ▸ Set.inv_mem_inv.mpr hi⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
private theorem poor_countable_dense [SeparableSpace G] {K : Set G} (hK : K.Countable) :
    ∃ D : Subgroup G, (D : Set G).Countable ∧ Dense (D : Set G) ∧ K ⊆ D := by
  obtain ⟨d,hd⟩ := exists_dense_seq G
  let A := K ∪ range d
  let S := A ∪ A⁻¹
  have hS : S⁻¹ = S := by rw [show S = A ∪ A⁻¹ from rfl, union_inv, inv_inv, union_comm]
  let D := poor_generated S hS
  have hAD : A ⊆ D := fun x hx => mem_iUnion.mpr ⟨1, by rw [pow_one]; exact Or.inl hx⟩
  refine ⟨D, ?_, hd.mono (subset_union_right.trans hAD), subset_union_left.trans hAD⟩
  have hAc : A.Countable := hK.union (countable_range d)
  have hSc : S.Countable := hAc.union (by simpa only [image_inv_eq_inv] using hAc.image Inv.inv)
  have hc (n : ℕ) : (S^n).Countable := by
    induction n with
    | zero => change ({(1:G)} : Set G).Countable; exact countable_singleton _
    | succ n ih => rw [pow_succ, ← image2_mul]; exact ih.image2 hSc _
  exact countable_iUnion hc

/-- 有限对称集的有限积落于开集时，将其加厚为同样性质的开邻域。 -/
private theorem poor_open_pow {F : Set G} (hF : IsCompact F) (n : ℕ)
    {U : Set G} (hU : IsOpen U) (hFU : F^n ⊆ U) :
    ∃ V : Set G, IsOpen V ∧ F ⊆ V ∧ V^n ⊆ U := by
  have hk (i : ℕ) : IsCompact (F^i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; exact ih.mul hF
  induction n generalizing U with
  | zero => exact ⟨univ,isOpen_univ,subset_univ _,hFU⟩
  | succ n ih =>
    have hp : (F^n) ×ˢ F ⊆ (fun p : G × G => p.1*p.2) ⁻¹' U := by
      intro p hp
      apply hFU; rw [pow_succ]; exact Set.mul_mem_mul hp.1 hp.2
    obtain ⟨V,W,hV,hW,hFV,hFW,hVW⟩ := generalized_tube_lemma (hk n) hF
      (hU.preimage continuous_mul) hp
    obtain ⟨T,hT,hFT,hTV⟩ := ih hV hFV
    refine ⟨T ∩ W,hT.inter hW,subset_inter hFT hFW,?_⟩
    rw [pow_succ]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hVW (show (x,y) ∈ V ×ˢ W from ⟨hTV (pow_subset_pow_left inter_subset_left hx),hy.2⟩)

end Group

section Fusion
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- 双闭球递归的状态：第一个球保有已知的稠密序列点及其截点。 -/
private structure poor_stage (d : ℕ → X) (k : ℕ) where
  N : ℕ
  j : ℕ
  a : X
  b : X
  r : ℝ
  s : ℝ
  hr : 0 < r
  hs : 0 < s
  small_r : r ≤ (1/2 : ℝ)^k
  small_s : s ≤ (1/2 : ℝ)^k
  hj : j ≤ N
  mark : d j ∈ ball a r

omit [CompleteSpace X] in
private theorem poor_ball {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U)
    {r : ℝ} (hr : 0 < r) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ closedBall x ρ ⊆ U := by
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  exact ⟨min ε r, lt_min hε hr,min_le_right _ _,(closedBall_subset_closedBall (min_le_left _ _)).trans hsub⟩

private theorem poor_nested (a : ℕ → X) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hsmall : ∀ n, r n ≤ (1/2 : ℝ)^n)
    (hnest : ∀ n, closedBall (a (n+1)) (r (n+1)) ⊆ closedBall (a n) (r n)) :
    ∃ x, ∀ n, x ∈ closedBall (a n) (r n) := by
  have ha : Antitone (fun n => closedBall (a n) (r n)) := antitone_nat_of_succ_le hnest
  have hlim : Tendsto (fun n => diam (closedBall (a n) (r n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => diam_nonneg) (fun n => (diam_closedBall (hr n).le).trans (mul_le_mul_of_nonneg_left (hsmall n) (by norm_num))) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul 2
  obtain ⟨x,hx⟩ := nonempty_iInter_of_nonempty_biInter (fun _ => isClosed_closedBall)
    (fun _ => isBounded_closedBall) (fun n => ⟨a n, by
      simp only [mem_iInter]
      exact fun i hi => ha hi (mem_closedBall_self (hr n).le)⟩) hlim
  exact ⟨x,mem_iInter.mp hx⟩

/-- 双分支交替覆盖连续的指标块，同时每一步进入指定稠密开集。 -/
private theorem poor_fusion (d : ℕ → X) (hd : DenseRange d) (S W : ℕ → Set X)
    (hSo : ∀ n, IsOpen (S n)) (hSd : ∀ j n, j ≤ n → d j ∈ S n)
    (hWo : ∀ n, IsOpen (W n)) (hWd : ∀ n, Dense (W n)) :
    ∃ x y, (∀ k, x ∈ W k ∧ y ∈ W k) ∧ ∀ n : ℕ, x ∈ S n ∨ y ∈ S n := by
  classical
  have pick {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) : ∃ j, d j ∈ U := by
    obtain ⟨_,hu,⟨j,rfl⟩⟩ := hd.inter_open_nonempty U ho hne
    exact ⟨j,hu⟩
  let J (a b : ℕ) := ⋂ n ∈ Ico a b, S n
  have hJo (a b) : IsOpen (J a b) := (finite_Ico a b).isOpen_biInter fun n _ => hSo n
  have hJd {j a b} (hja : j ≤ a) : d j ∈ J a b := by
    simp only [J,mem_iInter]
    exact fun n hn => hSd j n (hja.trans hn.1)
  have step (k : ℕ) (p : poor_stage d k) : ∃ q : poor_stage d (k+1), ∃ M,
      p.N < M ∧ M < q.N ∧
      closedBall q.a q.r ⊆ (ball p.a p.r ∩ W k) ∩ J p.N M ∧
      closedBall q.b q.s ⊆ (ball p.b p.s ∩ W k) ∩ J M q.N := by
    let V := ball p.b p.s ∩ W k
    have hV : IsOpen V := isOpen_ball.inter (hWo k)
    obtain ⟨j,hj⟩ := pick hV ((hWd k).inter_open_nonempty _ isOpen_ball
      ⟨p.b,mem_ball_self p.hs⟩)
    let M := max p.N j + 1
    let U := ball p.a p.r ∩ J p.N M
    have hU : IsOpen U := isOpen_ball.inter (hJo _ _)
    have hp : d p.j ∈ U := ⟨p.mark,hJd p.hj⟩
    obtain ⟨i,hi⟩ := pick (hU.inter (hWo k)) ((hWd k).inter_open_nonempty _ hU ⟨_,hp⟩)
    let N := max M i + 1
    obtain ⟨r,hr,hr',hR⟩ := poor_ball (hU.inter (hWo k)) hi
      (show 0 < (1/2:ℝ)^(k+1) by positivity)
    have hj' : d j ∈ V ∩ J M N := ⟨hj,hJd (by dsimp [M]; omega)⟩
    obtain ⟨s,hs,hs',hS⟩ := poor_ball (hV.inter (hJo _ _)) hj'
      (show 0 < (1/2:ℝ)^(k+1) by positivity)
    refine ⟨⟨N,i,d i,d j,r,s,hr,hs,hr',hs',by dsimp [N]; omega,mem_ball_self hr⟩,M,
      by dsimp [M]; omega,by dsimp [N]; omega,fun x hx => ?_,hS⟩
    have hh := hR hx
    exact ⟨⟨hh.1.1,hh.2⟩,hh.1.2⟩
  choose next M h₁ h₂ hA hB using step
  let p : (k : ℕ) → poor_stage d k := fun k => Nat.rec
    ⟨0,0,d 0,d 0,1,1,by norm_num,by norm_num,by simp,by simp,le_rfl,mem_ball_self zero_lt_one⟩
    (fun k p => next k p) k
  have hN : StrictMono (fun k => (p k).N) :=
    strictMono_nat_of_lt_succ fun k => (h₁ k (p k)).trans (h₂ k (p k))
  obtain ⟨x,hx⟩ := poor_nested (fun k => (p k).a) (fun k => (p k).r)
    (fun k => (p k).hr) (fun k => (p k).small_r) fun k =>
      (hA k (p k)).trans (inter_subset_left.trans (inter_subset_left.trans ball_subset_closedBall))
  obtain ⟨y,hy⟩ := poor_nested (fun k => (p k).b) (fun k => (p k).s)
    (fun k => (p k).hs) (fun k => (p k).small_s) fun k =>
      (hB k (p k)).trans (inter_subset_left.trans (inter_subset_left.trans ball_subset_closedBall))
  refine ⟨x,y,fun k => ⟨(hA k (p k) (hx (k+1))).1.2,(hB k (p k) (hy (k+1))).1.2⟩,?_⟩
  intro n
  obtain ⟨k,_,hk,hk'⟩ := hN.tendsto_atTop.exists_le_lt_succ (a := 0) (x := n) (Nat.zero_le n)
  rcases lt_or_ge n (M k (p k)) with hn | hn
  · have hJ := (hA k (p k) (hx (k+1))).2
    exact Or.inl (mem_iInter.mp (mem_iInter.mp hJ n) ⟨hk,hn⟩)
  · have hJ := (hB k (p k) (hy (k+1))).2
    exact Or.inr (mem_iInter.mp (mem_iInter.mp hJ n) ⟨hn,hk'⟩)

end Fusion

section Main
variable {G : Type*} [Group G] [MetricSpace G] [CompleteSpace G] [IsTopologicalGroup G]

/-- 包含可数稠密子群的 Gδ 集含有非瘠密子群。 -/
theorem poor_subgroup_in_Gδ {D : Subgroup G} (hDc : (D : Set G).Countable)
    (hDd : Dense (D : Set G)) {Y : Set G} (hY : IsGδ Y) (hDY : (D : Set G) ⊆ Y) :
    ∃ H : Subgroup G, D ≤ H ∧ (H : Set G) ⊆ Y ∧ ¬ IsMeagre (H : Set G) := by
  classical
  obtain ⟨U,hU,hYU⟩ := hY.eq_iInter_nat
  have hDn (n : ℕ) : (D : Set G) ⊆ U n := hDY.trans (hYU ▸ iInter_subset U n)
  have hDnc : (D : Set G).Nonempty := ⟨1,D.one_mem⟩
  obtain ⟨d,he⟩ := hDc.exists_eq_range hDnc
  have hd : DenseRange d := by change Dense (range d); rwa [← he]
  have hdD (j : ℕ) : d j ∈ D := by change d j ∈ (D : Set G); rw [he]; exact mem_range_self j
  -- 有限前缀加厚，控制 n+1 重积，且加厚集关于取逆对称。
  have step (n : ℕ) : ∃ S : Set G, IsOpen S ∧ S⁻¹ = S ∧ 1 ∈ S ∧
      (∀ j ≤ n, d j ∈ S) ∧ S^(n+1) ⊆ ⋂ i ≤ n, U i := by
    let A := insert 1 (d '' Iic n)
    let F := A ∪ A⁻¹
    have hF : F.Finite := (Set.finite_singleton _ |>.union ((finite_Iic n).image d)).union
      (by simpa [A,← image_inv_eq_inv] using ((finite_Iic n).image d).insert (1:G) |>.image Inv.inv)
    have hFsym : F⁻¹ = F := by dsimp [F]; rw [union_inv,inv_inv,union_comm]
    have hAD : A ⊆ D := by
      rintro x (rfl | hx)
      · exact D.one_mem
      · obtain ⟨j,_,rfl⟩ := hx; exact hdD j
    have hFD : F ⊆ D := union_subset hAD fun x hx => by
      have : x⁻¹ ∈ A := hx
      simpa using D.inv_mem (hAD this)
    have hUn : IsOpen (⋂ i ≤ n, U i) := (finite_Iic n).isOpen_biInter fun i _ => hU i
    have hDU : (D : Set G) ⊆ ⋂ i ≤ n, U i := fun x hx => mem_iInter.mpr fun i => mem_iInter.mpr fun _ => hDn i hx
    obtain ⟨V,hV,hFV,hPow⟩ := poor_open_pow hF.isCompact (n+1) hUn
      ((Subgroup.pow_subset hFD).trans hDU)
    let S := V ∩ V⁻¹
    have hFS : F ⊆ S := fun x hx => ⟨hFV hx,by
      have hx' : x ∈ F⁻¹ := hFsym.symm ▸ hx
      exact Set.mem_inv.mpr (hFV (Set.mem_inv.mp hx'))⟩
    exact ⟨S,hV.inter ((Homeomorph.inv G).continuous.isOpen_preimage _ hV),
      by dsimp [S]; rw [inter_inv,inv_inv,inter_comm],hFS (Or.inl (mem_insert _ _)),
      fun j hj => hFS (Or.inl (mem_insert_of_mem _ ⟨j,hj,rfl⟩)),
      (pow_subset_pow_left inter_subset_left).trans hPow⟩
  choose S hSo hSi hS1 hSd hSp using step
  obtain ⟨u,hu⟩ := Filter.exists_ultrafilter_le (f := (atTop : Filter ℕ))
  let H : Subgroup G :=
    { carrier := {x | ∃ k : ℕ, {n | x ∈ S n ^ k} ∈ (u : Filter ℕ)}
      one_mem' := ⟨0,by simp⟩
      mul_mem' := by
        rintro x y ⟨k,hk⟩ ⟨l,hl⟩
        refine ⟨k+l, Filter.mem_of_superset (inter_mem hk hl) ?_⟩
        intro n hn
        rw [mem_ofPred_eq,pow_add]
        exact Set.mul_mem_mul hn.1 hn.2
      inv_mem' := by
        rintro x ⟨k,hk⟩
        exact ⟨k,Filter.mem_of_superset hk fun n hn => by
          change x⁻¹ ∈ S n ^ k
          rw [← poor_pow_inv (hSi n) k]
          exact Set.inv_mem_inv.mpr hn⟩ }
  have hDH : D ≤ H := by
    intro x hx
    have hx' : x ∈ range d := he ▸ (show x ∈ (D : Set G) from hx)
    obtain ⟨j,rfl⟩ := hx'
    exact ⟨1,hu ((eventually_ge_atTop j).mono fun n hn => by simpa using hSd n j hn)⟩
  have hHY : (H : Set G) ⊆ Y := by
    rintro x ⟨k,hk⟩
    rw [hYU]
    refine mem_iInter.mpr fun i => ?_
    have hk' : ∀ᶠ n in (u : Filter ℕ), x ∈ S n^k := hk
    have hn' : ∀ᶠ n in (u : Filter ℕ), max i k ≤ n := hu (eventually_ge_atTop _)
    obtain ⟨n,hx,hn⟩ := (hk'.and hn').exists
    have hxi := hSp n (pow_subset_pow_right (hS1 n) (by omega : k ≤ n+1) hx)
    exact mem_iInter.mp (mem_iInter.mp hxi i) (by omega)
  refine ⟨H,hDH,hHY,fun hmeagre => ?_⟩
  obtain ⟨C,hCH,hCg,hCd⟩ := mem_residual.mp hmeagre
  obtain ⟨W,hWo,hCW⟩ := hCg.eq_iInter_nat
  have hWd (n) : Dense (W n) := hCd.mono (hCW ▸ iInter_subset W n)
  obtain ⟨x,y,hxy,hcov⟩ := poor_fusion d hd S W hSo (fun j n hn => hSd n j hn) hWo hWd
  have hxc : x ∈ C := hCW ▸ mem_iInter.mpr (fun k => (hxy k).1)
  have hyc : y ∈ C := hCW ▸ mem_iInter.mpr (fun k => (hxy k).2)
  have htop : {n | x ∈ S n} ∪ {n | y ∈ S n} ∈ (u : Filter ℕ) := by
    exact Eventually.of_forall hcov
  rcases u.union_mem_iff.mp htop with h | h
  · exact hCH hxc ⟨1,by simpa using h⟩
  · exact hCH hyc ⟨1,by simpa using h⟩

end Main

section Ideals
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

/-- 具有 Borel 基底的左平移不变 σ-理想（以平移的原像表述）。 -/
structure poor_ideal (I : Set (Set G)) : Prop where
  empty_mem : ∅ ∈ I
  lower : ∀ A ∈ I, ∀ B ⊆ A, B ∈ I
  iUnion_mem : ∀ A : ℕ → Set G, (∀ n, A n ∈ I) → (⋃ n, A n) ∈ I
  translate : ∀ g A, A ∈ I → (fun x => g*x) ⁻¹' A ∈ I
  borel : ∀ A ∈ I, ∃ B ∈ I, A ⊆ B ∧ MeasurableSet B

variable [PolishSpace G]

/-- 先从非瘠密 Borel 包络经可数平移构造稠密 Gδ。 -/
theorem poor_ideal_residual {I : Set (Set G)} (hI : poor_ideal I) :
    (∃ A ∈ I, ¬ IsMeagre A) ↔ ∃ C ∈ I, IsGδ C ∧ Dense C := by
  classical
  constructor
  · rintro ⟨A,hA,hn⟩
    obtain ⟨B,hB,hAB,hBm⟩ := hI.borel A hA
    obtain ⟨O,hOo,hBO⟩ := hBm.baireMeasurableSet.residualEq_isOpen
    have hOne : O.Nonempty := by
      by_contra! h
      exact hn ((show IsMeagre B from eventuallyEqSet_empty.mp (h ▸ hBO)).mono hAB)
    obtain ⟨d,hd⟩ := exists_dense_seq G
    let f (n : ℕ) := Homeomorph.mulLeft (d n)
    have hO : (⋃ n, f n ⁻¹' O) = Set.univ := by
      ext x; simp only [mem_iUnion,mem_univ,iff_true]
      let g := Homeomorph.mulRight x
      obtain ⟨_,hy,⟨n,rfl⟩⟩ := hd.inter_open_nonempty (g ⁻¹' O)
        (hOo.preimage g.continuous) (let ⟨z,hz⟩ := hOne; ⟨g.symm z,by simpa using hz⟩)
      exact ⟨n,hy⟩
    have he (n) : f n ⁻¹' B =ᵇ f n ⁻¹' O :=
      (tendsto_residual_of_isOpenMap (f n).continuous (f n).isOpenMap).eventually hBO
    have hu : (⋃ n, f n ⁻¹' B) ∈ residual G :=
      eventuallyEqSet_univ.mp (hO ▸ EventuallyEqSet.countable_iUnion he)
    obtain ⟨C,hC,hCg,hCd⟩ := mem_residual.mp hu
    exact ⟨C,hI.lower _ (hI.iUnion_mem _ (fun n => hI.translate (d n) B hB)) C hC,hCg,hCd⟩
  · exact fun ⟨C,hC,hg,hd⟩ => ⟨C,hC,not_isMeagre_of_isGδ_of_dense hg hd⟩

/-- 任意可数集均可被扩张成同一理想中的稠密非瘠密子群。 -/
theorem poor_ideal_subgroups {I : Set (Set G)} (hI : poor_ideal I)
    (h : ∃ A ∈ I, ¬ IsMeagre A) {K : Set G} (hK : K.Countable) :
    ∃ H : Subgroup G, K ⊆ H ∧ (H : Set G) ∈ I ∧ Dense (H : Set G) ∧ ¬ IsMeagre (H : Set G) := by
  classical
  obtain ⟨C,hC,hCg,hCd⟩ := (poor_ideal_residual hI).mp h
  obtain ⟨D,hDc,hDd,hKD⟩ := poor_countable_dense hK
  have _ : Countable D := hDc
  let f (d : D) := (Homeomorph.inv G).trans (Homeomorph.mulRight (d : G))
  have hT : Dense (⋂ d : D, f d ⁻¹' C) := dense_iInter_of_Gδ
    (fun d => hCg.preimage (f d).continuous) (fun d => hCd.preimage (f d).isOpenMap)
  obtain ⟨t,ht⟩ := hT.nonempty
  let Y := (fun x => t⁻¹*x) ⁻¹' C
  have hDY : (D : Set G) ⊆ Y := fun d hd => mem_iInter.mp ht ⟨d,hd⟩
  let _ := upgradeIsCompletelyMetrizable G
  obtain ⟨H,hDH,hHY,hH⟩ := poor_subgroup_in_Gδ hDc hDd
    (hCg.preimage (Homeomorph.mulLeft t⁻¹).continuous) hDY
  exact ⟨H,hKD.trans hDH,hI.lower _ (hI.translate t⁻¹ C hC) _ hHY,hDd.mono hDH,hH⟩

/-- 三个等价条件的子群形式；另一个条件见 poor_ideal_residual。 -/
theorem poor_ideal_equivalence {I : Set (Set G)} (hI : poor_ideal I) :
    (∃ A ∈ I, ¬ IsMeagre A) ↔
    ∃ H : Subgroup G, (H : Set G) ∈ I ∧ Dense (H : Set G) ∧ ¬ IsMeagre (H : Set G) := by
  constructor
  · intro h
    obtain ⟨H,_,hH,hD,hN⟩ := poor_ideal_subgroups hI h (K := ∅) countable_empty
    exact ⟨H,hH,hD,hN⟩
  · exact fun ⟨H,hH,_,hN⟩ => ⟨H,hH,hN⟩

end Ideals

section Haar
variable {G : Type*} [Group G] [MeasurableSpace G]

/-- 固定双侧零见证测度，取其 Borel 零包络的所有子集。 -/
def poor_witnessIdeal (μ : Measure G) : Set (Set G) :=
  {A | ∃ B, A ⊆ B ∧ MeasurableSet B ∧ ∀ g h : G, μ ((fun x => g*x*h) ⁻¹' B) = 0}

/-- Haar-null 按原问题的 Borel 包络及概率见证定义。 -/
def poor_haarNull (A : Set G) : Prop :=
  ∃ μ : Measure G, IsProbabilityMeasure μ ∧ A ∈ poor_witnessIdeal μ

omit [MeasurableSpace G] in
/-- 双侧平移零测与双侧平移的原像零测完全相同。 -/
private theorem poor_preimage_eq_image (B : Set G) (g h : G) :
    (fun x => g*x*h) ⁻¹' B = (fun x => g⁻¹*x*h⁻¹) '' B := by
  ext x
  constructor
  · intro hx
    exact ⟨g*x*h,hx,by simp [← mul_assoc]⟩
  · rintro ⟨y,hy,rfl⟩
    change g*(g⁻¹*y*h⁻¹)*h ∈ B
    simpa [← mul_assoc] using hy

theorem poor_haarNull_iff_images (A : Set G) :
    poor_haarNull A ↔ ∃ B, A ⊆ B ∧ MeasurableSet B ∧ ∃ μ : Measure G,
      IsProbabilityMeasure μ ∧ ∀ g h : G, μ ((fun x => g*x*h) '' B) = 0 := by
  constructor
  · rintro ⟨μ,hμ,B,hAB,hBm,hzero⟩
    exact ⟨B,hAB,hBm,μ,hμ,fun g h => by simpa [poor_preimage_eq_image] using hzero g⁻¹ h⁻¹⟩
  · rintro ⟨B,hAB,hBm,μ,hμ,hzero⟩
    exact ⟨μ,hμ,B,hAB,hBm,fun g h => by rw [poor_preimage_eq_image]; exact hzero _ _⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

private theorem poor_witnessIdeal_isIdeal (μ : Measure G) : poor_ideal (poor_witnessIdeal μ) := by
  classical
  refine ⟨⟨∅,Subset.rfl,MeasurableSet.empty,by simp⟩,?_,?_,?_,?_⟩
  · rintro A ⟨B,hAB,hBm,hzero⟩ C hCA
    exact ⟨B,hCA.trans hAB,hBm,hzero⟩
  · intro A hA
    choose B hAB hBm hzero using hA
    exact ⟨⋃ n,B n,iUnion_mono hAB,MeasurableSet.iUnion hBm,fun g h => by
      rw [preimage_iUnion]; exact measure_iUnion_null fun n => hzero n g h⟩
  · rintro a A ⟨B,hAB,hBm,hzero⟩
    refine ⟨(fun x => a*x) ⁻¹' B,preimage_mono hAB,
      hBm.preimage (Homeomorph.mulLeft a).continuous.measurable,fun g h => ?_⟩
    simpa [preimage_preimage,Function.comp_def,mul_assoc] using hzero (a*g) h
  · rintro A ⟨B,hAB,hBm,hzero⟩
    exact ⟨B,⟨B,Subset.rfl,hBm,hzero⟩,hAB,hBm⟩

variable [PolishSpace G]

/-- 每个可数的预先指定集合都可包含于 Haar-null 稠密非瘠密子群。 -/
theorem poor_haarNull_extend {A K : Set G} (hA : poor_haarNull A) (hn : ¬ IsMeagre A)
    (hK : K.Countable) : ∃ H : Subgroup G, K ⊆ H ∧ poor_haarNull (H : Set G) ∧
      Dense (H : Set G) ∧ ¬ IsMeagre (H : Set G) := by
  obtain ⟨μ,hμ,hA⟩ := hA
  obtain ⟨H,hKH,hH,hHd,hHn⟩ := poor_ideal_subgroups (poor_witnessIdeal_isIdeal μ) ⟨A,hA,hn⟩ hK
  exact ⟨H,hKH,⟨μ,hμ,hH⟩,hHd,hHn⟩

/-- Poór Q17 的第一方向等价；右侧正是 Haar-null / meager 分解。 -/
theorem poor_q17 :
    (∃ H : Subgroup G, poor_haarNull (H : Set G) ∧ ¬ IsMeagre (H : Set G)) ↔
    ∃ C : Set G, poor_haarNull C ∧ IsMeagre Cᶜ := by
  constructor
  · rintro ⟨H,⟨μ,hμ,hnull⟩,hme⟩
    obtain ⟨C,hC,hCg,hCd⟩ := (poor_ideal_residual (poor_witnessIdeal_isIdeal μ)).mp ⟨_,hnull,hme⟩
    exact ⟨C,⟨μ,hμ,hC⟩,by simpa [IsMeagre] using residual_of_dense_Gδ hCg hCd⟩
  · rintro ⟨C,⟨μ,hμ,hC⟩,hCm⟩
    have hd : ¬ IsMeagre C := by
      intro h
      exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (by simpa using h.union hCm)
    obtain ⟨H,_,hH,_,hn⟩ := poor_ideal_subgroups (poor_witnessIdeal_isIdeal μ)
      ⟨C,hC,hd⟩ (K := ∅) countable_empty
    exact ⟨H,⟨μ,hμ,hH⟩,hn⟩

end Haar
end Poor
