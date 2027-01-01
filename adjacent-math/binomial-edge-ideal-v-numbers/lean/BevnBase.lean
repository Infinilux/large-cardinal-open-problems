/-
二项边理想 v-数两公式（CutsetBoundaryProfiles.md）整题形式化 · 基础层。
覆盖：§1 割集约定、§2 分离引理、连通支配集刻画（Lemma 1 的图论核心）、
完全图无非空割集、连通支配集余部连通。
其余部分（Lemma 1、§3 边界剖面 Lemma 2、§4 公式 (5)(7)、§5 边界情形）
在 BevnProfiles / BevnFormulas 中。§5 复杂度计数估计与 §6 有限机检
（诊断性计算，非定理）未形式化，见 BevnFormulas 文件头。
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card

namespace BinomialEdgeIdealVNumbers

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- 在集合 `A` 内部的可达性（归纳定义，便于分离论证）。 -/
inductive Reach (G : SimpleGraph V) (A : Set V) : V → V → Prop
  | refl {a : V} (ha : a ∈ A) : Reach G A a a
  | step {a c b : V} (ha : a ∈ A) (hc : c ∈ A) (h : G.Adj a c)
      (r : Reach G A c b) : Reach G A a b

namespace Reach

theorem mem_left {A : Set V} {a b : V} (r : Reach G A a b) : a ∈ A := by
  cases r with
  | refl ha => exact ha
  | step ha _ _ _ => exact ha

theorem mem_right {A : Set V} {a b : V} (r : Reach G A a b) : b ∈ A := by
  induction r with
  | refl ha => exact ha
  | step _ _ _ _ ih => exact ih

theorem trans {A : Set V} {a b c : V} (r₁ : Reach G A a b)
    (r₂ : Reach G A b c) : Reach G A a c := by
  induction r₁ with
  | refl _ => exact r₂
  | step ha hc h _ ih => exact Reach.step ha hc h (ih r₂)

theorem symm {A : Set V} {a b : V} (r : Reach G A a b) : Reach G A b a := by
  induction r with
  | refl ha => exact Reach.refl ha
  | step ha hc h _ ih =>
      exact ih.trans (Reach.step hc ha h.symm (Reach.refl ha))

theorem mono {A B : Set V} (hAB : A ⊆ B) {a b : V} (r : Reach G A a b) :
    Reach G B a b := by
  induction r with
  | refl ha => exact Reach.refl (hAB ha)
  | step ha hc h _ ih => exact Reach.step (hAB ha) (hAB hc) h ih

theorem of_adj {A : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (h : G.Adj a b) : Reach G A a b :=
  Reach.step ha hb h (Reach.refl hb)

/-- 首次命中分解：避开 `z`，或先在 `A \ {z}` 内到达 `z` 的邻居。 -/
theorem first_hit {A : Set V} {a b z : V} (r : Reach G A a b) (haz : a ≠ z) :
    Reach G (A \ {z}) a b ∨
      ∃ y, y ∈ A \ {z} ∧ G.Adj y z ∧ Reach G (A \ {z}) a y := by
  induction r with
  | refl ha => exact Or.inl (Reach.refl ⟨ha, by simpa using haz⟩)
  | @step a c b ha hc h _ ih =>
      by_cases hcz : c = z
      · subst hcz
        exact Or.inr ⟨a, ⟨ha, by simpa using haz⟩, h,
          Reach.refl ⟨ha, by simpa using haz⟩⟩
      · rcases ih hcz with hr | ⟨y, hy, hadj, hr⟩
        · exact Or.inl (Reach.step ⟨ha, by simpa using haz⟩
            ⟨hc, by simpa using hcz⟩ h hr)
        · exact Or.inr ⟨y, hy, hadj,
            Reach.step ⟨ha, by simpa using haz⟩ ⟨hc, by simpa using hcz⟩ h hr⟩

/-- 路径若全程落在 `Y` 内（由终点条件刻画），则可在 `Y` 内实现。 -/
theorem restrict {A Y : Set V} {a b : V} (r : Reach G A a b)
    (hY : ∀ w, Reach G A a w → w ∈ Y) : Reach G Y a b := by
  induction r with
  | refl ha => exact Reach.refl (hY _ (Reach.refl ha))
  | @step a c b ha hc h r ih =>
      refine Reach.step (hY _ (Reach.refl ha)) (hY _ (Reach.of_adj ha hc h)) h ?_
      exact ih (fun w hr => hY w (Reach.step ha hc h hr))

/-- 与 Mathlib 导出子图可达性的等价（§1 割集约定即此）。 -/
theorem iff_induce {A : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    Reach G A a b ↔ (G.induce A).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · intro r
    induction r with
    | refl _ => exact Reachable.refl _
    | step ha' hc h _ ih =>
        exact (Adj.reachable (show (G.induce A).Adj ⟨_, ha'⟩ ⟨_, hc⟩ from h)).trans
          (ih hc hb)
  · rintro ⟨p⟩
    have aux : ∀ {u v : A}, (G.induce A).Walk u v → Reach G A u.1 v.1 := by
      intro u v p
      induction p with
      | @nil u => exact Reach.refl u.2
      | @cons u w v hadj p ih => exact Reach.step u.2 w.2 hadj ih
    exact aux p

end Reach

/-- 集合 `A` 内部连通：任意两点在 `A` 内可达（`A` 空时空真）。 -/
def Conn (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Reach G A a b

/-- 原文 §1 割集约定（有限集版）：`R ≠ V`，且每个 `x ∈ R` 在
`G[V ∖ R]` 的至少两个不同连通分支中有邻居。含 `R = ∅`。 -/
def IsCutset [Fintype V] (G : SimpleGraph V) (R : Finset V) : Prop :=
  R ≠ Finset.univ ∧
    ∀ x ∈ R, ∃ y z : V, y ∉ R ∧ z ∉ R ∧ G.Adj x y ∧ G.Adj x z ∧
      ¬ Reach G (↑R)ᶜ y z

/-- 环境集 `A` 内部的割集（用于分量 `G_i` 内部，§2 Lemma 1）。 -/
def IsCutsetWithin (G : SimpleGraph V) (A : Set V) (R : Finset V) : Prop :=
  (↑R : Set V) ⊆ A ∧ (∃ a ∈ A, a ∉ R) ∧
    ∀ x ∈ R, ∃ y z : V, y ∈ A ∧ y ∉ R ∧ z ∈ A ∧ z ∉ R ∧
      G.Adj x y ∧ G.Adj x z ∧ ¬ Reach G (A \ ↑R) y z

/-- `A` 内部的连通支配集（§2）：非空、`A` 内连通、支配 `A`。 -/
def IsCDSWithin (G : SimpleGraph V) (A : Set V) (U : Finset V) : Prop :=
  (↑U : Set V) ⊆ A ∧ U.Nonempty ∧ Conn G ↑U ∧
    ∀ v ∈ A, v ∉ U → ∃ u ∈ U, G.Adj v u

theorem isCutsetWithin_univ [Fintype V] {R : Finset V} :
    IsCutsetWithin G Set.univ R ↔ IsCutset G R := by
  constructor
  · rintro ⟨-, ⟨a, -, ha⟩, h⟩
    refine ⟨fun hR => ha (by rw [hR]; exact Finset.mem_univ a), fun x hx => ?_⟩
    obtain ⟨y, z, -, hy, -, hz, h1, h2, h3⟩ := h x hx
    exact ⟨y, z, hy, hz, h1, h2, by simpa [Set.diff_eq] using h3⟩
  · rintro ⟨hR, h⟩
    have : ∃ a, a ∉ R := by
      by_contra hc
      push_neg at hc
      exact hR (Finset.eq_univ_of_forall hc)
    obtain ⟨a, ha⟩ := this
    refine ⟨Set.subset_univ _, ⟨a, Set.mem_univ a, ha⟩, fun x hx => ?_⟩
    obtain ⟨y, z, hy, hz, h1, h2, h3⟩ := h x hx
    exact ⟨y, z, Set.mem_univ y, hy, Set.mem_univ z, hz, h1, h2,
      by simpa [Set.diff_eq] using h3⟩

/-- 分离引理（§2）：给定禁止可达的点对族，在 `D` 内取极小子集
`D'` 仍保持全部分离，则 `D'` 是 `A` 内的割集。 -/
theorem exists_cutsetWithin_separating [Fintype V] {A : Set V} {D : Finset V}
    (hDA : (↑D : Set V) ⊆ A) (hsurv : ∃ a ∈ A, a ∉ D)
    (Forbidden : V → V → Prop)
    (hsep : ∀ a b, Forbidden a b → a ∈ A ∧ a ∉ D ∧ b ∈ A ∧ b ∉ D ∧
      ¬ Reach G (A \ ↑D) a b) :
    ∃ D' : Finset V, D' ⊆ D ∧ IsCutsetWithin G A D' ∧
      ∀ a b, Forbidden a b → ¬ Reach G (A \ ↑D') a b := by
  classical
  -- 保持分离的子集族非空（含 D 本身），取基数极小者
  set P : Finset V → Prop := fun D' =>
    ∀ a b, Forbidden a b → ¬ Reach G (A \ ↑D') a b with hP
  have hPD : P D := fun a b hab => (hsep a b hab).2.2.2.2
  obtain ⟨D', hD'sub, hD'P, hmin⟩ :
      ∃ D' ⊆ D, P D' ∧ ∀ E ⊆ D, P E → D'.card ≤ E.card := by
    have hne : (D.powerset.filter P).Nonempty :=
      ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hPD⟩⟩
    obtain ⟨D', hD'mem, hmin⟩ := Finset.exists_min_image _ Finset.card hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hD'mem
    exact ⟨D', hD'mem.1, hD'mem.2,
      fun E hE hPE => hmin E (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hE, hPE⟩)⟩
  refine ⟨D', hD'sub, ⟨fun x hx => hDA (hD'sub hx), ?_, ?_⟩, hD'P⟩
  · obtain ⟨a, haA, haD⟩ := hsurv
    exact ⟨a, haA, fun ha => haD (hD'sub ha)⟩
  · intro z hz
    -- D' \ {z} 基数更小，故破坏某对分离
    have hcard : (D' \ {z}).card < D'.card := by
      rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hz,
        Finset.card_singleton]
      have : 0 < D'.card := Finset.card_pos.mpr ⟨z, hz⟩
      omega
    have hnotP : ¬ P (D' \ {z}) := by
      intro hP'
      exact absurd (hmin _ (Finset.Subset.trans Finset.sdiff_subset hD'sub) hP')
        (not_le.mpr hcard)
    simp only [hP] at hnotP
    push_neg at hnotP
    obtain ⟨a, b, hab, hr⟩ := hnotP
    obtain ⟨haA, haD, hbA, hbD, -⟩ := hsep a b hab
    have haz : a ≠ z := fun h => haD (h ▸ hD'sub hz)
    have hbz : b ≠ z := fun h => hbD (h ▸ hD'sub hz)
    have hset : (A \ ↑(D' \ {z})) \ {z} = A \ ↑D' := by
      ext w
      simp only [Set.mem_diff, Finset.mem_coe, Finset.mem_sdiff,
        Finset.mem_singleton, Set.mem_singleton_iff, not_and]
      constructor
      · rintro ⟨⟨hwA, hw⟩, hwz⟩
        exact ⟨hwA, fun hwD' => hw hwD' hwz⟩
      · rintro ⟨hwA, hwD'⟩
        exact ⟨⟨hwA, fun hw _ => hwD' hw⟩, fun h => hwD' (h ▸ hz)⟩
    -- 首次/末次命中 z 给出 z 在两个不同分支中的邻居
    rcases hr.first_hit haz with hr' | ⟨y, hy, hadjy, hry⟩
    · rw [hset] at hr'
      exact absurd hr' (hD'P a b hab)
    · rcases (hr.symm.first_hit hbz) with hr' | ⟨w, hw, hadjw, hrw⟩
      · rw [hset] at hr'
        exact absurd hr'.symm (hD'P a b hab)
      · rw [hset] at hy hw hry hrw
        refine ⟨y, w, hy.1, ?_, hw.1, ?_, hadjy.symm, hadjw.symm, fun hrw' => ?_⟩
        · exact fun h => hy.2 (by exact h)
        · exact fun h => hw.2 (by exact h)
        · exact hD'P a b hab ((hry.trans hrw').trans hrw.symm)


/-- 两点集内的可达必为边。 -/
theorem Reach.adj_of_subset_pair {X : Set V} {a b : V} (r : Reach G X a b)
    (hX : X ⊆ {a, b}) (hab : a ≠ b) : G.Adj a b := by
  cases r with
  | refl _ => exact absurd rfl hab
  | step _ hc h _ =>
      rcases hX hc with rfl | rfl
      · exact absurd rfl (G.ne_of_adj h)
      · exact h

/-- §2 刻画的正向：连通非完全的 `A` 中，交每个非空内割集的集合
是连通支配集。原文用分离引理逐项排除空、不连通、不支配。 -/
theorem cdsWithin_of_meets_cutsets [Fintype V] {A : Set V} {U : Finset V}
    (hUA : (↑U : Set V) ⊆ A) (hconnA : Conn G A)
    (hnoncomp : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ¬ G.Adj a b)
    (hmeet : ∀ T : Finset V, IsCutsetWithin G A T → T.Nonempty →
      (T ∩ U).Nonempty) :
    IsCDSWithin G A U := by
  classical
  -- 工具：由一对在 A\D 中分离的点得到非空内割集 D'⊆D 仍分离之
  have key : ∀ (D : Finset V) (a b : V), (↑D : Set V) ⊆ A →
      a ∈ A → a ∉ D → b ∈ A → b ∉ D → ¬ Reach G (A \ ↑D) a b →
      ∃ T : Finset V, T ⊆ D ∧ IsCutsetWithin G A T ∧ T.Nonempty := by
    intro D a b hDA haA haD hbA hbD hsep
    obtain ⟨T, hTD, hTcut, hTsep⟩ := exists_cutsetWithin_separating hDA
      ⟨a, haA, haD⟩ (fun x y => x = a ∧ y = b)
      (by rintro x y ⟨rfl, rfl⟩; exact ⟨haA, haD, hbA, hbD, hsep⟩)
    refine ⟨T, hTD, hTcut, ?_⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hTsep a b ⟨rfl, rfl⟩
    rw [hne]
    simpa using hconnA a haA b hbA
  -- U 非空：删去两个不相邻点之外的一切
  have hUne : U.Nonempty := by
    obtain ⟨a, haA, b, hbA, hab', hab⟩ := hnoncomp
    set D := Finset.univ.filter (fun x => x ∈ A ∧ x ≠ a ∧ x ≠ b) with hD
    obtain ⟨T, -, hTcut, hTne⟩ := key D a b
      (by intro x hx; simp only [hD, Finset.coe_filter, Finset.mem_coe,
        Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx; exact hx.1)
      haA (by simp [hD]) hbA (by simp [hD, hab'.symm])
      (fun hr => hab (hr.adj_of_subset_pair (by
        intro x hx
        simp only [hD, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Set.mem_diff, Finset.mem_coe] at hx
        by_contra hcon
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
        push_neg at hcon
        exact hx.2 ⟨hx.1, hcon.1, hcon.2⟩) hab'))
    obtain ⟨x, hx⟩ := hmeet T hTcut hTne
    exact ⟨x, (Finset.mem_inter.mp hx).2⟩
  refine ⟨hUA, hUne, ?_, ?_⟩
  · -- U 连通
    intro a ha b hb
    by_contra hnr
    simp only [Finset.mem_coe] at ha hb
    set D := Finset.univ.filter (fun x => x ∈ A ∧ x ∉ U) with hD
    have hAD : A \ ↑D = ↑U := by
      ext x
      simp only [hD, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, Set.mem_diff, Finset.mem_coe]
      constructor
      · rintro ⟨hxA, hx⟩
        by_contra hxU
        exact hx ⟨hxA, hxU⟩
      · intro hxU
        exact ⟨hUA hxU, fun h => h.2 hxU⟩
    obtain ⟨T, hTD, hTcut, hTne⟩ := key D a b
      (by intro x hx; simp only [hD, Finset.coe_filter, Finset.mem_coe,
        Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx; exact hx.1)
      (hUA ha) (by simp [hD, ha]) (hUA hb) (by simp [hD, hb])
      (by rw [hAD]; exact hnr)
    obtain ⟨x, hx⟩ := hmeet T hTcut hTne
    obtain ⟨hxT, hxU⟩ := Finset.mem_inter.mp hx
    have := hTD hxT
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 hxU
  · -- U 支配 A
    intro v hvA hvU
    by_contra hnd
    push_neg at hnd
    obtain ⟨u, hu⟩ := hUne
    set D := Finset.univ.filter (fun x => x ∈ A ∧ x ∉ U ∧ x ≠ v) with hD
    have hAD : A \ ↑D ⊆ ↑U ∪ {v} := by
      intro x hx
      simp only [hD, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, Set.mem_diff, Finset.mem_coe] at hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · by_cases hxv : x = v
        · exact Or.inr hxv
        · exact absurd ⟨hx.1, hxU, hxv⟩ hx.2
    have hsep : ¬ Reach G (A \ ↑D) u v := by
      intro hr
      -- 从 v 出发的第一步必落入 U，给出被支配的邻居
      have hr' := hr.symm.mono hAD
      cases hr' with
      | refl _ => exact hvU hu
      | step _ hc h _ =>
          rcases hc with hc | hc
          · exact hnd _ hc h
          · simp only [Set.mem_singleton_iff] at hc
            exact G.ne_of_adj h hc.symm
    obtain ⟨T, hTD, hTcut, hTne⟩ := key D u v
      (by intro x hx; simp only [hD, Finset.coe_filter, Finset.mem_coe,
        Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx; exact hx.1)
      (hUA hu) (by simp [hD, hu]) hvA (by simp [hD])
      hsep
    obtain ⟨x, hx⟩ := hmeet T hTcut hTne
    obtain ⟨hxT, hxU⟩ := Finset.mem_inter.mp hx
    have := hTD hxT
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2.1 hxU

/-- §2 刻画的反向（原文 Lemma 1 后有用推论）：连通支配集与之不交的
删除留下非空连通余部；故连通支配集交每个非空内割集。 -/
theorem conn_diff_of_cdsWithin {A : Set V} {U T : Finset V}
    (hU : IsCDSWithin G A U) (hdisj : Disjoint T U) :
    Conn G (A \ ↑T) ∧ (A \ ↑T).Nonempty := by
  obtain ⟨hUA, ⟨u₀, hu₀⟩, hconn, hdom⟩ := hU
  have hUT : ∀ u ∈ U, u ∈ A \ ↑T := by
    intro u hu
    refine ⟨hUA hu, ?_⟩
    simp only [Finset.mem_coe]
    exact fun huT => Finset.disjoint_left.mp hdisj huT hu
  have key : ∀ a ∈ A \ ↑T, ∃ u ∈ U, Reach G (A \ ↑T) a u := by
    intro a ha
    by_cases haU : a ∈ U
    · exact ⟨a, haU, Reach.refl ha⟩
    · obtain ⟨u, hu, hadj⟩ := hdom a ha.1 haU
      exact ⟨u, hu, Reach.of_adj ha (hUT u hu) hadj⟩
  refine ⟨fun a ha b hb => ?_, ⟨u₀, hUT u₀ hu₀⟩⟩
  obtain ⟨ua, hua, hra⟩ := key a ha
  obtain ⟨ub, hub, hrb⟩ := key b hb
  exact (hra.trans ((hconn ua hua ub hub).mono (fun x hx => hUT x hx))).trans
    hrb.symm

theorem eq_empty_of_cutsetWithin_disjoint_cds {A : Set V} {U T : Finset V}
    (hU : IsCDSWithin G A U) (hT : IsCutsetWithin G A T)
    (hdisj : Disjoint T U) : T = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨y, z, hyA, hyT, hzA, hzT, -, -, hnr⟩ := hT.2.2 x hx
  exact hnr ((conn_diff_of_cdsWithin hU hdisj).1 y ⟨hyA, hyT⟩ z ⟨hzA, hzT⟩)

/-- §2 末：完全图（环境集内）无非空内割集。 -/
theorem eq_empty_of_cutsetWithin_complete {A : Set V} {T : Finset V}
    (hcomp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (hT : IsCutsetWithin G A T) : T = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨y, z, hyA, hyT, hzA, hzT, -, -, hnr⟩ := hT.2.2 x hx
  apply hnr
  by_cases hyz : y = z
  · subst hyz
    exact Reach.refl ⟨hyA, hyT⟩
  · exact Reach.of_adj ⟨hyA, hyT⟩ ⟨hzA, hzT⟩ (hcomp y hyA z hzA hyz)

end BinomialEdgeIdealVNumbers
