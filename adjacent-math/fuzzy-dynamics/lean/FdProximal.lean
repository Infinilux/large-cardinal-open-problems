import FdBase
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! Alvarez–López-Martínez Problem 6.1(c) 部分回答（ProximalBaireReduction.md）：
Zadeh 模糊扩张有 dense proximal relation（endograph 度量 d_E）时，
U_{ε,N}=⋃_{n≥N}{(A,B):d_H(f^n A,f^n B)<ε} 在 K(X)^2 中开且稠密；
故 K(X)^2 为 Baire 时 (K(X),f̄) 有 dense proximal relation，X 完全时特别成立。
口径：K(X)=Mathlib 的 NonemptyCompacts X（非空紧集，dist=hausdorffDist）；
proximal relation 取 liminf=0 的等价形式 ∀ε>0 ∀N ∃n≥N, dist<ε；
dense 即 Dense 谓词。Fuzzy 的度量由 d_E 经 Closeds (X×ℝ) 诱导
（基础模块为 noncomputable section，故该实例 noncomputable；其余新定义 computable）。
依赖基础文件 EndographStrongSensitivity（FdBase.lean）。无具名假设。 -/
namespace EndographStrongSensitivity

open Set Metric Filter TopologicalSpace
variable {X : Type*} [MetricSpace X]

/-- K(X)：非空紧子集，Hausdorff 度量。 -/
abbrev fd_K (X : Type*) [MetricSpace X] := NonemptyCompacts X

/-- Fuzzy X 上的 d_E 度量：经 endograph 嵌入 Closeds (X×ℝ) 诱导。 -/
noncomputable instance (priority := low) fd_fuzzyMetric : MetricSpace (Fuzzy X) :=
  letI : EMetricSpace (Fuzzy X) := EMetricSpace.induced
    (fun u => (⟨u.E, u.closed⟩ : Closeds (X × ℝ)))
    (fun u v h => Fuzzy.ext_E u v (congrArg (fun s : Closeds (X × ℝ) => (s : Set (X × ℝ))) h))
    inferInstance
  EMetricSpace.toMetricSpace (fun u v => dE_finite u v)

theorem fd_dist_fuzzy (u v : Fuzzy X) : dist u v = dE u v := rfl

/-- proximal relation：liminf_n dist(g^n·,g^n·)=0 的等价形式。 -/
def fd_Proximal {Y : Type*} [MetricSpace Y] (g : Y → Y) : Set (Y × Y) :=
  {p | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist ((g^[n]) p.1) ((g^[n]) p.2) < ε}

/-- f̄ : K(X) → K(X)，像集映射。 -/
def fd_bar (f : X → X) (hf : Continuous f) : fd_K X → fd_K X :=
  NonemptyCompacts.map f hf

theorem fd_bar_coe (f : X → X) (hf : Continuous f) (A : fd_K X) :
    ((fd_bar f hf A : fd_K X) : Set X) = f '' A := rfl

theorem fd_bar_iterate_coe (f : X → X) (hf : Continuous f) (n : ℕ) (A : fd_K X) :
    (((fd_bar f hf)^[n] A : fd_K X) : Set X) = (f^[n]) '' A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fd_bar_coe, ih, Function.iterate_succ',
      image_image]
    rfl

/-- 开性核心：f̄ 连续。紧集上有限覆盖给出一致邻域尺度（原文路线）。 -/
theorem fd_bar_continuous (f : X → X) (hf : Continuous f) : Continuous (fd_bar f hf) := by
  classical
  rw [continuous_iff_continuousAt]
  intro A
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- 每点 a∈A 取 δ_a 使 f 在其内振幅 <ε/3
  have hpt : ∀ a : A, ∃ δ > 0, ∀ {y : X}, dist y a < δ → dist (f y) (f a) < ε / 3 :=
    fun a => (Metric.continuousAt_iff.mp hf.continuousAt) (ε / 3) (by positivity)
  choose δa hδa_pos hδa using hpt
  obtain ⟨t, ht⟩ := A.isCompact.elim_finite_subcover
    (fun a : A => ball (a : X) (δa a / 2)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hδa_pos _))⟩)
  -- 一致尺度 δ ≤ min_{c∈t} δ_c/2（有限集归纳）
  have hex : ∀ t : Finset A, ∃ δ > 0, ∀ c ∈ t, δ ≤ δa c / 2 := by
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨1, one_pos, fun c hc => absurd hc (Finset.notMem_empty c)⟩
    | insert c t _ ih =>
      obtain ⟨δ, hδ, hle⟩ := ih
      refine ⟨min δ (δa c / 2), lt_min hδ (half_pos (hδa_pos c)), ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle d hd)
  obtain ⟨δ, hδpos, hδle⟩ := hex t
  refine ⟨δ, hδpos, fun {B} hB => ?_⟩
  -- dist B A < δ 即 Hausdorff 距离 < δ
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hB
  have hfin : hausdorffEDist (B : Set X) A ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded B.nonempty A.nonempty
      B.isCompact.isBounded A.isCompact.isBounded
  -- 中心选择：a∈A 落在某覆盖球内
  have hcenter : ∀ a ∈ (A : Set X), ∃ c ∈ t, dist a c < δa c / 2 := by
    intro a ha
    obtain ⟨c, hct, hc⟩ := mem_iUnion₂.mp (ht ha)
    exact ⟨c, hct, mem_ball.mp hc⟩
  have hle : hausdorffDist (f '' B) (f '' A) ≤ 2 * ε / 3 := by
    apply hausdorffDist_le_of_mem_dist (by positivity)
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, hab⟩ := exists_dist_lt_of_hausdorffDist_lt hb hB hfin
      obtain ⟨c, hct, hac⟩ := hcenter a ha
      refine ⟨f c, ⟨c, c.2, rfl⟩, le_of_lt ?_⟩
      apply lt_of_lt_of_le (hδa c (y := b) ?_) (by linarith)
      calc dist b c ≤ dist b a + dist a c := dist_triangle _ _ _
        _ < δ + δa c / 2 := by linarith [hab, hac]
        _ ≤ δa c := by linarith [hδle c hct, hδa_pos c]
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, hct, hac⟩ := hcenter a ha
      obtain ⟨b, hb, hab⟩ := exists_dist_lt_of_hausdorffDist_lt' ha hB hfin
      refine ⟨f b, ⟨b, hb, rfl⟩, le_of_lt ?_⟩
      have hbc : dist b c < δa c := by
        calc dist b c ≤ dist b a + dist a c := dist_triangle _ _ _
          _ < δ + δa c / 2 := by linarith [hab, hac]
          _ ≤ δa c := by linarith [hδle c hct, hδa_pos c]
      calc dist (f a) (f b) ≤ dist (f a) (f c) + dist (f c) (f b) := dist_triangle _ _ _
        _ < ε / 3 + ε / 3 := by
            gcongr
            · exact hδa c (by linarith [hac, hδa_pos c])
            · rw [dist_comm]; exact hδa c hbc
        _ ≤ 2 * ε / 3 := by linarith
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, fd_bar_coe, fd_bar_coe]
  linarith [hle, hε]

/-- χ_K：紧集 K 的特征模糊集，endograph 为零层并 K×[0,1]。 -/
def fd_chi (K : fd_K X) : Fuzzy X where
  E := zeroSlice ∪ (K : Set X) ×ˢ Icc 0 1
  closed := zero_closed.union (K.isCompact.isClosed.prod isClosed_Icc)
  zero := fun _ => Or.inl rfl
  bound := by
    rintro p (h | ⟨-, h2⟩)
    · rw [show p.2 = 0 from h]; norm_num
    · exact h2
  down := by
    intro x a b hp h0 hba
    rcases hp with h | ⟨hx, -, ha⟩
    · exact Or.inl (le_antisymm (hba.trans_eq h) h0)
    · exact Or.inr ⟨hx, h0, hba.trans ha⟩
  normal := by
    obtain ⟨x, hx⟩ := K.nonempty
    exact ⟨x, Or.inr ⟨hx, by norm_num, le_rfl⟩⟩
  support := ⟨K, K.isCompact, by
    rintro p (h | ⟨hx, -⟩) hp
    · exact absurd h hp.ne'
    · exact hx⟩

theorem fd_mem_chi (K : fd_K X) (p : X × ℝ) :
    p ∈ (fd_chi K).E ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ (p.2 = 0 ∨ p.1 ∈ K) := by
  constructor
  · rintro (h | ⟨hx, h0, h1⟩)
    · exact ⟨h.ge, by rw [h]; norm_num, Or.inl h⟩
    · exact ⟨h0, h1, Or.inr hx⟩
  · rintro ⟨h0, h1, h | hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨hx, h0, h1⟩

/-- U_{ε,N} = ⋃_{n≥N} {(A,B) : d_H(f^n A, f^n B) < ε}。 -/
def fd_U (f : X → X) (hf : Continuous f) (ε : ℝ) (N : ℕ) : Set (fd_K X × fd_K X) :=
  ⋃ n ≥ N, {p | dist (((fd_bar f hf)^[n]) p.1) (((fd_bar f hf)^[n]) p.2) < ε}

theorem fd_mem_U {f : X → X} {hf : Continuous f} {ε : ℝ} {N : ℕ} {p : fd_K X × fd_K X} :
    p ∈ fd_U f hf ε N ↔
      ∃ n ≥ N, hausdorffDist ((f^[n]) '' p.1) ((f^[n]) '' p.2) < ε := by
  simp only [fd_U, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, by rwa [TopologicalSpace.NonemptyCompacts.dist_eq, fd_bar_iterate_coe,
      fd_bar_iterate_coe] at h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, by rwa [TopologicalSpace.NonemptyCompacts.dist_eq, fd_bar_iterate_coe,
      fd_bar_iterate_coe]⟩

/-- U_{ε,N} 开：f̄^n 连续，距离函数连续。 -/
theorem fd_U_open (f : X → X) (hf : Continuous f) (ε : ℝ) (N : ℕ) :
    IsOpen (fd_U f hf ε N) := by
  unfold fd_U
  apply isOpen_iUnion
  intro n
  apply isOpen_iUnion
  intro _
  have hc : Continuous fun p : fd_K X × fd_K X =>
      dist (((fd_bar f hf)^[n]) p.1) (((fd_bar f hf)^[n]) p.2) :=
    continuous_dist.comp
      (((fd_bar_continuous f hf).iterate n).comp continuous_fst |>.prodMk
        (((fd_bar_continuous f hf).iterate n).comp continuous_snd))
  exact isOpen_lt hc continuous_const
/-- 稠密性核心构造（原文路线）：χ_K、χ_L 逼近、有限网、K'、L'。 -/
theorem fd_U_dense (f : X → X) (hf : Continuous f)
    (hdense : Dense (fd_Proximal (zadeh f hf))) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    Dense (fd_U f hf ε N) := by
  intro KL
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨K, L⟩ := KL
  -- δ < min(r/4, 1/8) 的具体取法
  set δ := min (r / 8) (1 / 16) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : δ ≤ r / 8 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 16 := min_le_right _ _
  -- 模糊稠密 proximal：u,v 逼近 χ_K,χ_L 且 proximal
  obtain ⟨⟨u, v⟩, hprox, hdist⟩ := Metric.mem_closure_iff.mp (hdense (fd_chi K, fd_chi L)) δ hδ
  rw [Prod.dist_eq] at hdist
  have hu : dE u (fd_chi K) < δ := by
    have h1 : dE (fd_chi K) u < δ := by
      have := lt_of_le_of_lt (le_max_left _ _) hdist
      rwa [fd_dist_fuzzy] at this
    rwa [dE_symm] at h1
  have hv : dE v (fd_chi L) < δ := by
    have h1 : dE (fd_chi L) v < δ := by
      have := lt_of_le_of_lt (le_max_right _ _) hdist
      rwa [fd_dist_fuzzy] at this
    rwa [dE_symm] at h1
  -- 匹配事实 A：k∈K 在 u_{1-δ} 中有 δ-近点
  have hA : ∀ (w : Fuzzy X) (M : fd_K X), dE w (fd_chi M) < δ →
      ∀ k ∈ (M : Set X), ∃ p, dist k p < δ ∧ (p, 1 - δ) ∈ w.E := by
    intro w M hw k hk
    obtain ⟨q, hq, hdistq⟩ := exists_dist_lt_of_hausdorffDist_lt'
      (s := w.E) (t := (fd_chi M).E) ((fd_mem_chi M (k, 1)).mpr ⟨by norm_num, le_rfl, Or.inr hk⟩)
      hw (dE_finite w (fd_chi M))
    rw [Prod.dist_eq] at hdistq
    refine ⟨q.1, by rw [dist_comm]; exact lt_of_le_of_lt (le_max_left _ _) hdistq, ?_⟩
    apply w.down hq (by linarith)
    have h2 := lt_of_le_of_lt (le_max_right _ _) hdistq
    simp only [Real.dist_eq] at h2
    have : 1 - q.2 < δ := by
      have := neg_lt_of_abs_lt h2; linarith [abs_lt.mp h2 |>.1]
    linarith
  -- 匹配事实 B：grade > δ 的点在 δ 内有 M 中点
  have hB : ∀ (w : Fuzzy X) (M : fd_K X), dE w (fd_chi M) < δ →
      ∀ p t, (p, t) ∈ w.E → δ < t → ∃ k ∈ (M : Set X), dist p k < δ := by
    intro w M hw p t hp ht
    obtain ⟨q, hq, hdistq⟩ := exists_dist_lt_of_hausdorffDist_lt hp hw (dE_finite w (fd_chi M))
    rw [Prod.dist_eq] at hdistq
    have h1 := lt_of_le_of_lt (le_max_left _ _) hdistq
    have h2 := lt_of_le_of_lt (le_max_right _ _) hdistq
    simp only [Real.dist_eq] at h2
    have hq2 : 0 < q.2 := by
      have := (abs_lt.mp h2).2; linarith
    obtain ⟨-, -, hq2' | hq1⟩ := (fd_mem_chi M q).mp hq
    · exact absurd hq2' hq2.ne'
    · exact ⟨q.1, hq1, h1⟩
  -- 有限 δ-网与匹配点集 P,Q
  obtain ⟨K0, hK0sub, hK0fin, hK0cover⟩ := K.isCompact.finite_cover_balls hδ
  obtain ⟨L0, hL0sub, hL0fin, hL0cover⟩ := L.isCompact.finite_cover_balls hδ
  choose pK hpK using fun k : K0 => hA u K hu k (hK0sub k.2)
  choose pL hpL using fun k : L0 => hA v L hv k (hL0sub k.2)
  set P : Set X := Set.range pK
  set Q : Set X := Set.range pL
  have hPgrade : ∀ p ∈ P, (p, 1 - δ) ∈ u.E := by
    rintro _ ⟨k, rfl⟩; exact (hpK k).2
  have hQgrade : ∀ q ∈ Q, (q, 1 - δ) ∈ v.E := by
    rintro _ ⟨k, rfl⟩; exact (hpL k).2
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.mp (hK0cover hx)
    exact ⟨pK ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩
  have hQne : Q.Nonempty := by
    obtain ⟨x, hx⟩ := L.nonempty
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.mp (hL0cover hx)
    exact ⟨pL ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩
  -- γ 与时刻 n
  set γ := min ε δ / 2 with hγdef
  have hγ : 0 < γ := by positivity
  have hγε : γ < ε := by
    have : min ε δ ≤ ε := min_le_left _ _
    linarith
  have hγδ : γ ≤ δ / 2 := by
    have : min ε δ ≤ δ := min_le_right _ _
    linarith
  obtain ⟨n, hnN, hn⟩ := hprox γ hγ N
  rw [fd_dist_fuzzy] at hn
  -- 配对引理：grade 1-δ 的点在对方有 grade >1-δ-γ 且 f^n-像 γ-近的点
  have hpair : ∀ w w' : Fuzzy X, dE ((zadeh f hf)^[n] w) ((zadeh f hf)^[n] w') < γ →
      ∀ p, (p, 1 - δ) ∈ w.E →
        ∃ q t, (q, t) ∈ w'.E ∧ 1 - δ - γ < t ∧ dist ((f^[n]) p) ((f^[n]) q) < γ := by
    intro w w' hw p hp
    have hpoint : ((f^[n]) p, 1 - δ) ∈ ((zadeh f hf)^[n] w).E := by
      rw [zadeh_iterate_E]
      exact (mem_zadeh _ _ _).mpr (Or.inr ⟨(p, 1 - δ), hp, rfl, rfl⟩)
    obtain ⟨s, hs, hsdist⟩ := exists_dist_lt_of_hausdorffDist_lt hpoint hw (dE_finite _ _)
    rw [Prod.dist_eq] at hsdist
    have hs1 := lt_of_le_of_lt (le_max_left _ _) hsdist
    have hs2 := lt_of_le_of_lt (le_max_right _ _) hsdist
    simp only [Real.dist_eq] at hs2
    have hst : 1 - δ - γ < s.2 := by
      have := (abs_lt.mp hs2).2; linarith
    rw [zadeh_iterate_E] at hs
    rcases (mem_zadeh _ _ s).mp hs with h0 | ⟨w0, hw0, h1, h2⟩
    · linarith
    · refine ⟨w0.1, s.2, by rwa [← h2], hst, ?_⟩
      rw [h1]; exact hs1
  choose qOf tOf hqOf using fun p : P => hpair u v hn p (hPgrade p p.2)
  choose pOf sOf hpOf using fun q : Q =>
    hpair v u (by rwa [dE_symm]) q (hQgrade q q.2)
  -- K' = P ∪ {p_q}, L' = Q ∪ {q_p}
  set K' : Set X := P ∪ Set.range pOf
  set L' : Set X := Q ∪ Set.range qOf
  haveI : Fintype K0 := hK0fin.fintype
  haveI : Fintype L0 := hL0fin.fintype
  have hK'fin : K'.Finite := (Set.finite_range pK).union (Set.finite_range pOf)
  have hL'fin : L'.Finite := (Set.finite_range pL).union (Set.finite_range qOf)
  let Kk : fd_K X := ⟨⟨K', hK'fin.isCompact⟩, hPne.mono subset_union_left⟩
  let Ll : fd_K X := ⟨⟨L', hL'fin.isCompact⟩, hQne.mono subset_union_left⟩
  have hKkcoe : ((Kk : fd_K X) : Set X) = K' := rfl
  have hLlcoe : ((Ll : fd_K X) : Set X) = L' := rfl
  -- K' 每点 grade >δ，故 δ-近 K；K 每点 2δ-近 P⊆K'
  have hnear : ∀ (w : Fuzzy X) (M : fd_K X), dE w (fd_chi M) < δ →
      ∀ p t, (p, t) ∈ w.E → δ < t → ∃ k ∈ (M : Set X), dist p k ≤ 2 * δ :=
    fun w M hw p t hp ht => by
      obtain ⟨k, hk, h⟩ := hB w M hw p t hp ht
      exact ⟨k, hk, h.le.trans (by linarith)⟩
  have hK'near : ∀ p ∈ K', ∃ k ∈ (K : Set X), dist p k ≤ 2 * δ := by
    rintro p (hp | ⟨q, rfl⟩)
    · exact hnear u K hu p (1 - δ) (hPgrade p hp) (by linarith)
    · exact hnear u K hu _ _ (hpOf q).1 (by have := (hpOf q).2.1; linarith)
  have hL'near : ∀ p ∈ L', ∃ k ∈ (L : Set X), dist p k ≤ 2 * δ := by
    rintro p (hp | ⟨q, rfl⟩)
    · exact hnear v L hv p (1 - δ) (hQgrade p hp) (by linarith)
    · exact hnear v L hv _ _ (hqOf q).1 (by have := (hqOf q).2.1; linarith)
  have hKcover : ∀ k ∈ (K : Set X), ∃ p ∈ K', dist k p ≤ 2 * δ := by
    intro k hk
    obtain ⟨a, ha, hak⟩ := mem_iUnion₂.mp (hK0cover hk)
    refine ⟨pK ⟨a, ha⟩, Or.inl ⟨⟨a, ha⟩, rfl⟩, ?_⟩
    have h1 : dist k a < δ := mem_ball.mp hak
    have h2 : dist a (pK ⟨a, ha⟩) < δ := (hpK ⟨a, ha⟩).1
    calc dist k (pK ⟨a, ha⟩) ≤ dist k a + dist a (pK ⟨a, ha⟩) := dist_triangle _ _ _
      _ ≤ 2 * δ := by linarith
  have hLcover : ∀ k ∈ (L : Set X), ∃ p ∈ L', dist k p ≤ 2 * δ := by
    intro k hk
    obtain ⟨a, ha, hak⟩ := mem_iUnion₂.mp (hL0cover hk)
    refine ⟨pL ⟨a, ha⟩, Or.inl ⟨⟨a, ha⟩, rfl⟩, ?_⟩
    have h1 : dist k a < δ := mem_ball.mp hak
    have h2 : dist a (pL ⟨a, ha⟩) < δ := (hpL ⟨a, ha⟩).1
    calc dist k (pL ⟨a, ha⟩) ≤ dist k a + dist a (pL ⟨a, ha⟩) := dist_triangle _ _ _
      _ ≤ 2 * δ := by linarith
  have hdistK : dist K Kk < r := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, hKkcoe]
    have hle : hausdorffDist (K : Set X) K' ≤ 2 * δ :=
      hausdorffDist_le_of_mem_dist (by linarith) hKcover hK'near
    linarith
  have hdistL : dist L Ll < r := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, hLlcoe]
    have hle : hausdorffDist (L : Set X) L' ≤ 2 * δ :=
      hausdorffDist_le_of_mem_dist (by linarith) hLcover hL'near
    linarith
  -- f^n K' 与 f^n L' 逐点 γ-配对
  have hU : (Kk, Ll) ∈ fd_U f hf ε N := by
    apply fd_mem_U.mpr
    refine ⟨n, hnN, lt_of_le_of_lt ?_ hγε⟩
    show hausdorffDist ((f^[n]) '' K') ((f^[n]) '' L') ≤ γ
    apply hausdorffDist_le_of_mem_dist hγ.le
    · rintro _ ⟨p, hp, rfl⟩
      rcases hp with hp | ⟨q, rfl⟩
      · exact ⟨(f^[n]) (qOf ⟨p, hp⟩), ⟨qOf ⟨p, hp⟩, Or.inr ⟨⟨p, hp⟩, rfl⟩, rfl⟩,
          (hqOf ⟨p, hp⟩).2.2.le⟩
      · exact ⟨(f^[n]) q, ⟨q, Or.inl q.2, rfl⟩, by
          rw [dist_comm]; exact (hpOf q).2.2.le⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases hp with hp | ⟨q, rfl⟩
      · exact ⟨(f^[n]) (pOf ⟨p, hp⟩), ⟨pOf ⟨p, hp⟩, Or.inr ⟨⟨p, hp⟩, rfl⟩, rfl⟩,
          (hpOf ⟨p, hp⟩).2.2.le⟩
      · exact ⟨(f^[n]) q, ⟨q, Or.inl q.2, rfl⟩, by
          rw [dist_comm]; exact (hqOf q).2.2.le⟩
  exact ⟨(Kk, Ll), hU, by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdistK, hdistL⟩⟩

/-- X 完全 ⇒ K(X) 完全：借 Compacts 的完全性，极限集非空（有限 edist）。 -/
theorem fd_K_complete [CompleteSpace X] : CompleteSpace (fd_K X) := by
  apply complete_of_cauchySeq_tendsto
  intro u hu
  have hu' : CauchySeq (fun n => (u n).toCompacts) :=
    NonemptyCompacts.isometry_toCompacts.uniformContinuous.comp_cauchySeq hu
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hu'
  have hKne : (K : Set X).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    obtain ⟨n, hn⟩ := (EMetric.tendsto_atTop.mp hK) 1 one_pos
    have hn := hn n le_rfl
    rw [Compacts.edist_eq, hne] at hn
    change hausdorffEDist ((u n) : Set X) ∅ < 1 at hn
    rw [hausdorffEDist_empty (u n).nonempty] at hn
    exact not_top_lt hn
  refine ⟨⟨K, hKne⟩, ?_⟩
  rw [EMetric.tendsto_atTop] at hK ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hK ε hε
  refine ⟨N, fun n hn => ?_⟩
  have he : edist (u n) (⟨K, hKne⟩ : fd_K X) = edist (u n).toCompacts K := rfl
  rw [he]
  exact hN n hn

/-- Baire 步：proximal relation 包含 ⋂_{k,N} U_{1/(k+1),N}，开稠密可数交稠密。 -/
theorem fd_denseProximal_of_baire (f : X → X) (hf : Continuous f)
    (hdense : Dense (fd_Proximal (zadeh f hf)))
    [BaireSpace (fd_K X × fd_K X)] :
    Dense (fd_Proximal (fd_bar f hf)) := by
  have hsub : (⋂ q : ℕ × ℕ, fd_U f hf (1 / ((q.1 : ℝ) + 1)) q.2) ⊆
      fd_Proximal (fd_bar f hf) := by
    intro p hp ε hε N
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hnN, hn⟩ := fd_mem_U.mp (mem_iInter.mp hp (k, N))
    refine ⟨n, hnN, ?_⟩
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, fd_bar_iterate_coe, fd_bar_iterate_coe]
    exact hn.trans hk
  exact Dense.mono hsub (dense_iInter_of_isOpen
    (fun q => fd_U_open f hf _ _)
    (fun q => fd_U_dense f hf hdense _ (by positivity) _))

/-- X 完全 ⇒ K(X)^2 完全 ⇒ Baire ⇒ dense proximal。 -/
theorem fd_denseProximal_of_complete [CompleteSpace X] (f : X → X) (hf : Continuous f)
    (hdense : Dense (fd_Proximal (zadeh f hf))) :
    Dense (fd_Proximal (fd_bar f hf)) := by
  haveI : CompleteSpace (fd_K X) := fd_K_complete
  exact fd_denseProximal_of_baire f hf hdense

/-- 原文 Proposition 全部结论打包。 -/
theorem fd_problem_6_1c (f : X → X) (hf : Continuous f)
    (hdense : Dense (fd_Proximal (zadeh f hf))) :
    (∀ ε > 0, ∀ N : ℕ, IsOpen (fd_U f hf ε N) ∧ Dense (fd_U f hf ε N)) ∧
    (BaireSpace (fd_K X × fd_K X) → Dense (fd_Proximal (fd_bar f hf))) ∧
    (CompleteSpace X → Dense (fd_Proximal (fd_bar f hf))) := by
  refine ⟨fun ε hε N => ⟨fd_U_open f hf ε N, fd_U_dense f hf hdense ε hε N⟩,
    fun h => ?_, fun h => ?_⟩
  · letI := h
    exact fd_denseProximal_of_baire f hf hdense
  · letI := h
    exact fd_denseProximal_of_complete f hf hdense

#print axioms fd_problem_6_1c

end EndographStrongSensitivity
