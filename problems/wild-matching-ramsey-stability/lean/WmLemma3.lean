import Mathlib.Tactic
import MathlibEnv.WmCore
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Wild-matching Ramsey 整题形式化（三）：Lemma 3

原文 §3 core comparison：逐色剪枝到最小度 ≥ g 的残差图、
删除边定向出度 ≤ k(g-1)、退化贪心染色取最大独立集、
在残差图内把 core 拷贝扩成 G 拷贝。
-/

namespace WmF

open Finset Function

attribute [local instance] Classical.propDecidable

variable {α V : Type*} {G : SimpleGraph α} {k : ℕ}

/-- 颜色 `i` 在集合 `S` 内的度。 -/
noncomputable def wm_deg (c : V → V → Fin k) (i : Fin k) (S : Finset V)
    (u : V) : ℕ :=
  (S.filter (fun w => c u w = i)).card

theorem wm_deg_mono {c : V → V → Fin k} {i : Fin k} {S T : Finset V}
    (h : S ⊆ T) (u : V) : wm_deg c i S u ≤ wm_deg c i T u :=
  card_le_card (filter_subset_filter _ h)

/-- 剪枝残差：属于某个颜色 `i` 最小度 ≥ g 子集的顶点全体。 -/
noncomputable def wm_residual [Fintype V] (c : V → V → Fin k) (i : Fin k)
    (g : ℕ) : Finset V :=
  univ.filter (fun v => ∃ S : Finset V, v ∈ S ∧
    ∀ u ∈ S, g ≤ wm_deg c i S u)

theorem wm_residual_minDeg [Fintype V] {c : V → V → Fin k} {i : Fin k}
    {g : ℕ} {v : V} (hv : v ∈ wm_residual c i g) :
    g ≤ wm_deg c i (wm_residual c i g) v := by
  obtain ⟨S, hvS, hS⟩ := by
    simpa [wm_residual] using hv
  apply le_trans (hS v hvS)
  apply wm_deg_mono
  intro u hu
  simp only [wm_residual, mem_filter, mem_univ, true_and]
  exact ⟨S, hu, hS⟩

theorem wm_subset_residual [Fintype V] {c : V → V → Fin k} {i : Fin k}
    {g : ℕ} {T : Finset V} (hT : ∀ u ∈ T, g ≤ wm_deg c i T u) :
    T ⊆ wm_residual c i g := by
  intro v hv
  simp only [wm_residual, mem_filter, mem_univ, true_and]
  exact ⟨T, hv, hT⟩

/-- 删除顺序的 rank：残差外顶点按删除次序编号，
每点颜色 `i` 的更高 rank 邻居至多 `g-1` 个（定向出度界）。 -/
theorem wm_exists_rank [Fintype V] [DecidableEq V] {c : V → V → Fin k}
    {i : Fin k} {g : ℕ} {S : Finset V}
    (hSdeg : ∀ u ∈ S, g ≤ wm_deg c i S u)
    (hSmax : ∀ T : Finset V, (∀ u ∈ T, g ≤ wm_deg c i T u) → T ⊆ S) :
    ∃ rank : V → ℕ,
      (∀ v ∉ S, rank v < (univ \ S).card) ∧
      (∀ v ∈ S, rank v = (univ \ S).card) ∧
      Set.InjOn rank {v | v ∉ S} ∧
      ∀ v ∉ S, (univ.filter (fun u => c v u = i ∧ rank v < rank u)).card
        ≤ g - 1 := by
  classical
  suffices h : ∀ (n : ℕ) (R : Finset V), R.card = n → Disjoint R S →
      ∃ rank : V → ℕ,
        (∀ v ∈ R, rank v < R.card) ∧ (∀ v ∉ R, rank v = R.card) ∧
        Set.InjOn rank R ∧
        ∀ v ∈ R, ((S ∪ R).filter
          (fun u => c v u = i ∧ rank v < rank u)).card ≤ g - 1 by
    obtain ⟨rank, h1, h2, h3, h4⟩ := h _ (univ \ S) rfl (by
      rw [Finset.disjoint_left]
      intro v hv
      simp only [mem_sdiff, mem_univ, true_and] at hv
      exact hv)
    refine ⟨rank, fun v hv => h1 v (mem_sdiff.mpr ⟨mem_univ v, hv⟩),
      fun v hv => h2 v (by simp [hv]), ?_, fun v hv => ?_⟩
    · intro x hx y hy hxy
      exact h3 (mem_sdiff.mpr ⟨mem_univ x, hx⟩)
        (mem_sdiff.mpr ⟨mem_univ y, hy⟩) hxy
    · have hset : S ∪ (univ \ S) = univ := by
        ext x; simp [or_comm]
      have := h4 v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
      rwa [hset] at this
  intro n
  induction n with
  | zero =>
    intro R hR _
    have hRe : R = ∅ := card_eq_zero.mp hR
    exact ⟨fun _ => 0, by simp [hRe], by simp [hRe],
      by simp [hRe], by simp [hRe]⟩
  | succ n ih =>
    intro R hR hdisj
    have hRne : R.Nonempty := by
      rw [← card_pos, hR]; omega
    -- 删除点 v：在 S ∪ R 中颜色 i 度 ≤ g-1
    obtain ⟨v, hvR, hvdeg⟩ : ∃ v ∈ R, wm_deg c i (S ∪ R) v ≤ g - 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨v, hvR⟩ := hRne
      have hsub : S ∪ R ⊆ S := by
        apply hSmax
        intro u hu
        rcases mem_union.mp hu with hu | hu
        · exact le_trans (hSdeg u hu) (wm_deg_mono (subset_union_left) u)
        · have := hcon u hu
          omega
      exact (Finset.disjoint_left.mp hdisj hvR) (hsub (mem_union_right S hvR))
    obtain ⟨rank', h1, h2, h3, h4⟩ := ih (R.erase v) (by
      rw [card_erase_of_mem hvR, hR]; omega)
      (Disjoint.mono_left (erase_subset v R) hdisj)
    set rank : V → ℕ := fun u => if u = v then 0 else rank' u + 1 with hrank
    have hcard : (R.erase v).card = n := by
      rw [card_erase_of_mem hvR, hR]; omega
    refine ⟨rank, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · simp [hrank, huv, hR]
      · have := h1 u (mem_erase.mpr ⟨huv, hu⟩)
        simp only [hrank, huv, if_false]
        omega
    · intro u hu
      have huv : u ≠ v := fun e => hu (e ▸ hvR)
      have := h2 u (fun h => hu (mem_of_mem_erase h))
      simp only [hrank, huv, if_false]
      omega
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · by_cases hyv : y = v
        · rw [hxv, hyv]
        · simp only [hrank, hxv, hyv, if_true, if_false] at hxy
          omega
      · by_cases hyv : y = v
        · simp only [hrank, hxv, hyv, if_true, if_false] at hxy
          omega
        · have hxy' : rank' x = rank' y := by
            simp only [hrank, hxv, hyv, if_false] at hxy
            omega
          exact h3 (mem_erase.mpr ⟨hxv, hx⟩) (mem_erase.mpr ⟨hyv, hy⟩) hxy'
    · intro u hu
      by_cases huv : u = v
      · subst huv
        apply le_trans _ hvdeg
        apply card_le_card
        intro x hx
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      · apply le_trans _ (h4 u (mem_erase.mpr ⟨huv, hu⟩))
        apply card_le_card
        intro x hx
        simp only [mem_filter] at hx ⊢
        obtain ⟨hxSR, hcx, hrx⟩ := hx
        have hxv : x ≠ v := by
          intro e
          subst e
          simp only [hrank, huv, if_false, if_true] at hrx
          omega
        refine ⟨?_, hcx, ?_⟩
        · rcases mem_union.mp hxSR with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_erase.mpr ⟨hxv, h⟩)
        · simp only [hrank, huv, hxv, if_false] at hrx
          omega

/-- 退化图的贪心染色：每非空子集有度 ≤ D-1 的点，
则可用 D 色正常染色。 -/
theorem wm_greedy_color [Fintype V] [DecidableEq V] {B : V → V → Prop}
    [DecidableRel B]
    {D : ℕ} (hsymm : ∀ x y, B x y → B y x) (hirr : ∀ x, ¬ B x x)
    (hdeg : ∀ T : Finset V, T.Nonempty →
      ∃ v ∈ T, (T.filter (B v)).card ≤ D - 1) (hD : 1 ≤ D) :
    ∃ χ : V → Fin D, ∀ x y, B x y → χ x ≠ χ y := by
  classical
  suffices h : ∀ (n : ℕ) (T : Finset V), T.card = n →
      ∃ χ : V → Fin D, ∀ x ∈ T, ∀ y ∈ T, B x y → χ x ≠ χ y by
    obtain ⟨χ, hχ⟩ := h _ univ rfl
    exact ⟨χ, fun x y hxy => hχ x (mem_univ x) y (mem_univ y) hxy⟩
  intro n
  induction n with
  | zero =>
    intro T hT
    have : T = ∅ := card_eq_zero.mp hT
    exact ⟨fun _ => ⟨0, hD⟩, by simp [this]⟩
  | succ n ih =>
    intro T hT
    have hTne : T.Nonempty := by
      rw [← card_pos, hT]; omega
    obtain ⟨v, hvT, hvdeg⟩ := hdeg T hTne
    obtain ⟨χ, hχ⟩ := ih (T.erase v) (by
      rw [card_erase_of_mem hvT, hT]; omega)
    -- 邻居用色至多 D-1 种，选未用色
    set used := (T.filter (B v)).image χ with hused
    have husedcard : used.card < D := by
      apply lt_of_le_of_lt (card_image_le) 
      omega
    obtain ⟨col, hcol⟩ : ∃ col : Fin D, col ∉ used := by
      by_contra hcon
      push Not at hcon
      have : (univ : Finset (Fin D)) ⊆ used :=
        fun col _ => hcon col
      have := card_le_card this
      simp at this
      omega
    refine ⟨update χ v col, fun x hx y hy hxy => ?_⟩
    by_cases hxv : x = v
    · have hyv : y ≠ v := fun e => hirr v (by rwa [hxv, e] at hxy)
      rw [hxv, update_self, update_of_ne hyv]
      intro e
      apply hcol
      rw [hused]
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxv ▸ hxy⟩, e.symm⟩
    · by_cases hyv : y = v
      · rw [hyv, update_self, update_of_ne hxv]
        intro e
        apply hcol
        rw [hused]
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hsymm x v (hyv ▸ hxy)⟩, e⟩
      · rw [update_of_ne hxv, update_of_ne hyv]
        exact hχ x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy


/-- 定向出度 ≤ d 蕴含退化：每非空子集有 B-度 ≤ 2d 的点。
有序对计数：度数和 = 2 × 定向边数 ≤ 2d|T|。 -/
theorem wm_exists_low_deg [Fintype V] [DecidableEq V] {B orient : V → V → Prop}
    [DecidableRel B] [DecidableRel orient]
    {d : ℕ} (hsymm : ∀ x y, B x y → B y x) (hirr : ∀ x, ¬ B x x)
    (horient : ∀ x y, B x y →
      (orient x y ∧ ¬ orient y x) ∨ (orient y x ∧ ¬ orient x y))
    (hout : ∀ v, (univ.filter (fun u => B v u ∧ orient v u)).card ≤ d)
    {T : Finset V} (hT : T.Nonempty) :
    ∃ v ∈ T, (T.filter (B v)).card ≤ 2 * d := by
  classical
  by_contra hcon
  push Not at hcon
  -- 度数和
  have hsum1 : ∑ v ∈ T, (T.filter (B v)).card =
      2 * ∑ v ∈ T, (T.filter (fun u => B v u ∧ orient v u)).card := by
    have hpoint : ∀ v u : V,
        (if B v u then 1 else 0) =
          (if B v u ∧ orient v u then 1 else 0) +
            (if B u v ∧ orient u v then 1 else 0) := by
      intro v u
      by_cases hB : B v u
      · rcases horient v u hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hB, h1, h2, hsymm v u hB]
        · simp [hB, h1, h2, hsymm v u hB]
      · have hB' : ¬ B u v := fun h => hB (hsymm u v h)
        simp [hB, hB']
    calc ∑ v ∈ T, (T.filter (B v)).card
        = ∑ v ∈ T, ∑ u ∈ T, (if B v u then 1 else 0) := by
          congr 1; ext v; rw [card_filter]
      _ = ∑ v ∈ T, ∑ u ∈ T,
            ((if B v u ∧ orient v u then 1 else 0) +
              (if B u v ∧ orient u v then 1 else 0)) := by
          congr 1; ext v; congr 1; ext u; exact hpoint v u
      _ = (∑ v ∈ T, ∑ u ∈ T, (if B v u ∧ orient v u then 1 else 0)) +
            ∑ v ∈ T, ∑ u ∈ T, (if B u v ∧ orient u v then 1 else 0) := by
          simp only [sum_add_distrib]
      _ = 2 * ∑ v ∈ T, (T.filter (fun u => B v u ∧ orient v u)).card := by
          rw [sum_comm (s := T) (t := T)
            (f := fun v u => if B u v ∧ orient u v then 1 else 0)]
          simp only [card_filter]
          ring
  have hsum2 : ∑ v ∈ T, (T.filter (fun u => B v u ∧ orient v u)).card ≤
      T.card * d := by
    calc ∑ v ∈ T, (T.filter (fun u => B v u ∧ orient v u)).card
        ≤ ∑ _v ∈ T, d := sum_le_sum fun v _ =>
          le_trans (card_le_card (filter_subset_filter _ (subset_univ T)))
            (hout v)
      _ = T.card * d := by rw [sum_const, smul_eq_mul]
  have hsum3 : T.card * (2 * d) < ∑ v ∈ T, (T.filter (B v)).card := by
    calc T.card * (2 * d) = ∑ _v ∈ T, (2 * d) := by
          rw [sum_const, smul_eq_mul]
      _ < ∑ v ∈ T, (T.filter (B v)).card :=
          sum_lt_sum_of_nonempty hT (fun v hv => hcon v hv)
  have hmul : T.card * (2 * d) = 2 * (T.card * d) := by ring
  omega

/-- 把 core 上的拷贝沿 attach 顺序扩到全图：
残差图最小颜色度 ≥ g，每步至多一个已嵌入邻居，
可选未用邻居（或任一未用残差点）。 -/
theorem wm_extend_copy [Fintype α] [DecidableEq α] [Fintype V]
    [DecidableEq V] {c : V → V → Fin k} {i : Fin k} {S : Finset V}
    (hc : ∀ x y, c x y = c y x)
    (hSdeg : ∀ u ∈ S, Fintype.card α ≤ wm_deg c i S u)
    (hScard : Fintype.card α ≤ S.card)
    {C : Finset α} {l : List α} (hord : wm_attachOrder G C l)
    (hlC : ∀ v ∈ l, v ∉ C) (hlnd : l.Nodup)
    {f : α → V} (hinj : Set.InjOn f C)
    (hadj : ∀ a ∈ C, ∀ b ∈ C, G.Adj a b → c (f a) (f b) = i)
    (himg : ∀ a ∈ C, f a ∈ S) :
    ∃ f' : α → V, Set.InjOn f' (C ∪ l.toFinset) ∧
      (∀ a ∈ C ∪ l.toFinset, ∀ b ∈ C ∪ l.toFinset,
        G.Adj a b → c (f' a) (f' b) = i) ∧
      ∀ a ∈ C ∪ l.toFinset, f' a ∈ S := by
  classical
  induction l generalizing C f with
  | nil =>
    refine ⟨f, by simpa using hinj, by simpa using hadj, by simpa using himg⟩
  | cons v l ih =>
    obtain ⟨hvdeg, hord'⟩ := hord
    have hvC : v ∉ C := hlC v (by simp)
    have hlC' : ∀ u ∈ l, u ∉ C ∪ {v} := by
      intro u hu
      have huC : u ∉ C := hlC u (List.mem_cons_of_mem v hu)
      have huv : u ≠ v := by
        intro e
        subst e
        exact (List.nodup_cons.mp hlnd).1 hu
      simp [huC, huv]
    -- 已用点数 < g
    have hCcard : C.card < Fintype.card α := by
      have hlt : C.card < (univ : Finset α).card := by
        apply card_lt_card
        exact ⟨subset_univ C, fun h => hvC (h (mem_univ v))⟩
      simpa using hlt
    -- 选新像 u ∈ S 未用，且与 v 的已嵌入邻居（若有）颜色 i 相连
    obtain ⟨u, huS, huunused, huadj⟩ : ∃ u ∈ S,
        (∀ a ∈ C, f a ≠ u) ∧
        ∀ a ∈ C, G.Adj v a → c u (f a) = i := by
      by_cases hnb : ∃ a ∈ C, G.Adj v a
      · obtain ⟨p, hpC, hvp⟩ := hnb
        -- v 在 C 中邻居唯一（度 ≤1）
        have huniq : ∀ a ∈ C, G.Adj v a → a = p := by
          intro a haC hva
          by_contra hne
          have hsub : {a, p} ⊆ wm_nbrs G C v := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              simp [wm_nbrs, hva, hvp, haC, hpC]
          have := card_le_card hsub
          rw [card_pair hne] at this
          omega
        -- 候选集：S 中与 f p 颜色 i 相连者，基数 ≥ g > 已用数
        set cand := S.filter (fun w => c (f p) w = i) with hcand
        have hcandcard : Fintype.card α ≤ cand.card :=
          hSdeg (f p) (himg p hpC)
        have hused : (C.image f).card ≤ C.card := card_image_le
        obtain ⟨u, hu⟩ : ∃ u ∈ cand, u ∉ C.image f := by
          by_contra hcon
          push Not at hcon
          have : cand ⊆ C.image f := fun x hx => hcon x hx
          have := card_le_card this
          omega
        have huS : u ∈ S := (mem_filter.mp hu.1).1
        have hcu : c (f p) u = i := (mem_filter.mp hu.1).2
        refine ⟨u, huS, fun a haC e => hu.2 (mem_image.mpr ⟨a, haC, e⟩),
          fun a haC hva => ?_⟩
        have hap : a = p := huniq a haC hva
        subst hap
        rw [hc]; exact hcu
      · push Not at hnb
        obtain ⟨u, huS, hu⟩ : ∃ u ∈ S, u ∉ C.image f := by
          by_contra hcon
          push Not at hcon
          have : S ⊆ C.image f := fun x hx => hcon x hx
          have := card_le_card this
          have hused : (C.image f).card ≤ C.card := card_image_le
          omega
        exact ⟨u, huS, fun a haC e => hu (mem_image.mpr ⟨a, haC, e⟩),
          fun a haC hva => absurd hva (hnb a haC)⟩
    -- 更新 f 并递归
    obtain ⟨f', hinj', hadj', himg'⟩ := ih hord' hlC'
      (List.nodup_cons.mp hlnd).2 (f := update f v u) (by
        intro x hx y hy hxy
        simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union,
          Set.mem_singleton_iff] at hx hy
        by_cases hxv : x = v
        · by_cases hyv : y = v
          · rw [hxv, hyv]
          · exfalso
            have hyC : y ∈ C := by
              rcases hy with h | h
              · exact h
              · exact absurd h hyv
            rw [hxv, update_self, update_of_ne hyv] at hxy
            exact huunused y hyC hxy.symm
        · by_cases hyv : y = v
          · exfalso
            have hxC : x ∈ C := by
              rcases hx with h | h
              · exact h
              · exact absurd h hxv
            rw [hyv, update_self, update_of_ne hxv] at hxy
            exact huunused x hxC hxy
          · have hxC : x ∈ C := by
              rcases hx with h | h
              · exact h
              · exact absurd h hxv
            have hyC : y ∈ C := by
              rcases hy with h | h
              · exact h
              · exact absurd h hyv
            rw [update_of_ne hxv, update_of_ne hyv] at hxy
            exact hinj hxC hyC hxy)
      (by
        intro x hx y hy hxy
        simp only [mem_union, mem_singleton] at hx hy
        by_cases hxv : x = v
        · have hyC : y ∈ C := by
            rcases hy with h | h
            · exact h
            · exfalso
              rw [hxv, h] at hxy
              exact G.ne_of_adj hxy rfl
          rw [hxv, update_self, update_of_ne (fun e => by
            rw [e] at hxy; exact G.ne_of_adj (hxv ▸ hxy) rfl)]
          exact huadj y hyC (hxv ▸ hxy)
        · by_cases hyv : y = v
          · have hxC : x ∈ C := by
              rcases hx with h | h
              · exact h
              · exact absurd h hxv
            rw [hyv, update_self, update_of_ne hxv, hc]
            exact huadj x hxC ((hyv ▸ hxy).symm)
          · have hxC : x ∈ C := by
              rcases hx with h | h
              · exact h
              · exact absurd h hxv
            have hyC : y ∈ C := by
              rcases hy with h | h
              · exact h
              · exact absurd h hyv
            rw [update_of_ne hxv, update_of_ne hyv]
            exact hadj x hxC y hyC hxy)
      (by
        intro x hx
        simp only [mem_union, mem_singleton] at hx
        by_cases hxv : x = v
        · rw [hxv, update_self]; exact huS
        · have hxC : x ∈ C := by
            rcases hx with h | h
            · exact h
            · exact absurd h hxv
          rw [update_of_ne hxv]
          exact himg x hxC)
    refine ⟨f', ?_, ?_, ?_⟩
    · have hset : ((C : Set α) ∪ ((v :: l).toFinset : Set α)) =
          (((C ∪ {v}) ∪ l.toFinset : Finset α) : Set α) := by
        ext x; simp [or_comm, or_left_comm, or_assoc]
      rw [hset, Finset.coe_union]
      exact hinj'
    · have hset : C ∪ (v :: l).toFinset = (C ∪ {v}) ∪ l.toFinset := by
        ext x; simp [or_comm, or_left_comm, or_assoc]
      rwa [hset]
    · have hset : C ∪ (v :: l).toFinset = (C ∪ {v}) ∪ l.toFinset := by
        ext x; simp [or_comm, or_left_comm, or_assoc]
      rwa [hset]


/-- Lemma 3（core comparison）：`H` 为 `G` 的非空 2-core，
`g = |V(G)|`，则 `r(H;k) ≤ r(G;k) ≤ (2k(g-1)+1)(r(H;k)-1)+1`。 -/
theorem wm_lemma3 [Fintype α] [DecidableEq α] (hk : 1 ≤ k)
    (hcore : (wm_coreSet G).Nonempty) :
    wm_r (G.induce (wm_coreSet G : Set α)) k ≤ wm_r G k ∧
    wm_r G k ≤ (2 * k * (Fintype.card α - 1) + 1) *
      (wm_r (G.induce (wm_coreSet G : Set α)) k - 1) + 1 := by
  set g := Fintype.card α with hg
  set D := 2 * k * (g - 1) + 1 with hD
  constructor
  · exact wm_r_le_of_embed hk Subtype.val_injective (fun a b hab => hab)
  · -- 证 Ramsey 性质在 N = D(r(H;k)-1)+1 处
    apply Nat.sInf_le
    intro V instFV instEqV hV c hc
    letI := instFV
    letI := instEqV
    by_contra hcon
    push Not at hcon
    -- 每色残差与 rank
    have hrank : ∀ i : Fin k, ∃ rank : V → ℕ,
        (∀ v ∉ wm_residual c i g, rank v < (univ \ wm_residual c i g).card) ∧
        (∀ v ∈ wm_residual c i g, rank v = (univ \ wm_residual c i g).card) ∧
        Set.InjOn rank {v | v ∉ wm_residual c i g} ∧
        ∀ v ∉ wm_residual c i g,
          (univ.filter (fun u => c v u = i ∧ rank v < rank u)).card ≤ g - 1 :=
      fun i => wm_exists_rank (fun u hu => wm_residual_minDeg hu)
        (fun T hT => wm_subset_residual hT)
    choose rank hrank1 hrank2 hrank3 hrank4 using hrank
    -- 删除边图 B 与定向
    set B : V → V → Prop := fun x y =>
      x ≠ y ∧ ¬ (x ∈ wm_residual c (c x y) g ∧ y ∈ wm_residual c (c x y) g)
      with hB
    set orient : V → V → Prop := fun x y =>
      rank (c x y) x < rank (c x y) y with horient
    haveI : DecidableRel B := fun x y => Classical.propDecidable _
    haveI : DecidableRel orient := fun x y => Classical.propDecidable _
    have hBsymm : ∀ x y, B x y → B y x := by
      intro x y ⟨hne, hnot⟩
      refine ⟨Ne.symm hne, fun ⟨h1, h2⟩ => hnot
        ⟨by rw [hc y x] at h2; exact h2, by rw [hc y x] at h1; exact h1⟩⟩
    have hBirr : ∀ x, ¬ B x x := fun x h => h.1 rfl
    have horient_excl : ∀ x y, B x y →
        (orient x y ∧ ¬ orient y x) ∨ (orient y x ∧ ¬ orient x y) := by
      intro x y hBxy
      have hne : rank (c x y) x ≠ rank (c x y) y := by
        intro e
        -- rank 相等迫使 x,y 同在残差内或同在残差外且 x=y
        by_cases hx : x ∈ wm_residual c (c x y) g
        · by_cases hy : y ∈ wm_residual c (c x y) g
          · exact hBxy.2 ⟨hx, hy⟩
          · have h1 := hrank1 (c x y) y hy
            have h2 := hrank2 (c x y) x hx
            omega
        · by_cases hy : y ∈ wm_residual c (c x y) g
          · have h1 := hrank1 (c x y) x hx
            have h2 := hrank2 (c x y) y hy
            omega
          · exact hBxy.1 (hrank3 (c x y) hx hy e)
      have hcc : c y x = c x y := hc y x
      rcases lt_trichotomy (rank (c x y) x) (rank (c x y) y) with h | h | h
      · exact Or.inl ⟨h, by simp [horient, hcc]; omega⟩
      · exact absurd h hne
      · exact Or.inr ⟨by simp [horient, hcc]; exact h,
          by simp [horient]; omega⟩
    have hout : ∀ v, (univ.filter (fun u => B v u ∧ orient v u)).card
        ≤ k * (g - 1) := by
      intro v
      -- 按颜色 c v u 分组
      have hsub : univ.filter (fun u => B v u ∧ orient v u) ⊆
          univ.biUnion (fun i => univ.filter
            (fun u => c v u = i ∧ rank i v < rank i u)) := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨c v u, rfl, hu.2⟩
      apply le_trans (card_le_card hsub)
      apply le_trans card_biUnion_le
      calc ∑ i : Fin k, (univ.filter
              (fun u => c v u = i ∧ rank i v < rank i u)).card
          ≤ ∑ _i : Fin k, (g - 1) := by
            apply sum_le_sum
            intro i _
            by_cases hv : v ∈ wm_residual c i g
            · -- v 在残差内：更高 rank 邻居必在残差内，
              -- 但此类边不在 B 中；此处直接界：邻居 rank 更大
              -- 蕴含邻居在残差外？rank 残差内 = 最大，
              -- 故无更高 rank 邻居，filter 为空
              have hempty : univ.filter
                  (fun u => c v u = i ∧ rank i v < rank i u) = ∅ := by
                apply eq_empty_of_forall_notMem
                intro u hu
                simp only [mem_filter, mem_univ, true_and] at hu
                by_cases huS : u ∈ wm_residual c i g
                · have h1 := hrank2 i v hv
                  have h2 := hrank2 i u huS
                  omega
                · have h1 := hrank1 i u huS
                  have h2 := hrank2 i v hv
                  omega
              rw [hempty]
              simp
            · exact hrank4 i v hv
        _ = k * (g - 1) := by simp [mul_comm]
    -- 退化贪心染色 B，取最大色类 X
    obtain ⟨χ, hχ⟩ := wm_greedy_color hBsymm hBirr (D := D)
      (fun T hT => by
        obtain ⟨v, hvT, hvdeg⟩ := wm_exists_low_deg hBsymm hBirr horient_excl (fun v => hout v) hT
        exact ⟨v, hvT, by
          have : 2 * (k * (g - 1)) = D - 1 := by
            rw [hD, Nat.add_sub_cancel]; ring
          omega⟩)
      (by rw [hD]; omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin D, Fintype.card V ≤ D *
        (univ.filter (fun x => χ x = j)).card := by
      by_contra hcon
      push Not at hcon
      have hsum : ∑ j : Fin D, (univ.filter (fun x => χ x = j)).card =
          Fintype.card V := by
        rw [← card_univ]
        exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (χ x))).symm
      have hDpos : 1 ≤ D := by rw [hD]; omega
      have hlt : ∑ j : Fin D, D * (univ.filter (fun x => χ x = j)).card <
          ∑ _j : Fin D, Fintype.card V :=
        sum_lt_sum_of_nonempty ⟨⟨0, hDpos⟩, mem_univ _⟩ (fun j _ => hcon j)
      rw [← Finset.mul_sum, hsum] at hlt
      simp at hlt
    set X := univ.filter (fun x => χ x = j) with hX
    -- |X| ≤ r(H;k) - 1：否则 X 内单色 H 拷贝可扩为 G 拷贝
    have hXle : X.card ≤ wm_r (G.induce (wm_coreSet G : Set α)) k - 1 := by
      by_contra hgt
      push Not at hgt
      have hrH : wm_r (G.induce (wm_coreSet G : Set α)) k ≤ X.card := by
        omega
      obtain ⟨i, f, hf, hfc⟩ := wm_ramseyProp_mono
        (wm_ramseyProp_r (G := G.induce (wm_coreSet G : Set α)) hk) hrH
        X (by rw [Fintype.card_coe]) (fun x y => c x y) (fun x y => hc x y)
      -- f 的像含于残差 S_i
      have himgS : ∀ a : (wm_coreSet G : Set α), (f a : V) ∈
          wm_residual c i g := by
        intro a
        -- a 在 core 中有邻居 b，边 f a - f b 颜色 i，两端在 X 中
        have hdeg := wm_coreSet_minDeg a.2
        obtain ⟨b, hb⟩ : ∃ b ∈ wm_nbrs G (wm_coreSet G) a, True := by
          by_contra hcon
          push Not at hcon
          have : wm_nbrs G (wm_coreSet G) a = ∅ :=
            eq_empty_of_forall_notMem (fun b hb => hcon b hb)
          rw [this] at hdeg
          simp at hdeg
        have hbcore : (b : α) ∈ wm_coreSet G := by
          have := hb.1
          simp only [wm_nbrs, mem_filter, mem_univ, true_and] at this
          exact this.2
        have hab : G.Adj a b := by
          have := hb.1
          simp only [wm_nbrs, mem_filter, mem_univ, true_and] at this
          exact this.1
        set b' : (wm_coreSet G : Set α) := ⟨b, hbcore⟩ with hb'
        have hcol : c (f a : V) (f b' : V) = i := hfc a b' hab
        have hne : (f a : V) ≠ (f b' : V) :=
          fun e => G.ne_of_adj hab (Subtype.ext_iff.mp (hf (Subtype.ext e)))
        -- 两端在 X 中独立：不在 B 中，故同在残差
        have hnotB : ¬ B (f a : V) (f b' : V) := by
          intro hB'
          exact hχ _ _ hB' (by
            have haX : (f a : V) ∈ X := (f a).2
            have hbX : (f b' : V) ∈ X := (f b').2
            simp only [hX, mem_filter, mem_univ, true_and] at haX hbX
            rw [haX, hbX])
        by_contra hnot
        apply hnotB
        refine ⟨hne, fun h => hnot ?_⟩
        have h1 := h.1
        rwa [hcol] at h1
      -- 扩拷贝
      obtain ⟨l, hlnd, hlmem, hlord⟩ := wm_exists_attachOrder (G := G)
      -- 初始嵌入：core 上 f，core 外任意
      obtain ⟨a₀, ha₀⟩ := hcore
      set f₀ : α → V := fun a => if h : a ∈ wm_coreSet G then
        (f ⟨a, h⟩ : V) else (f ⟨a₀, ha₀⟩ : V) with hf₀
      have hf₀core : ∀ a (h : a ∈ wm_coreSet G), f₀ a = (f ⟨a, h⟩ : V) :=
        fun a h => dif_pos h
      obtain ⟨f', hinj', hadj', -⟩ := wm_extend_copy (c := c) (i := i)
        (S := wm_residual c i g) hc
        (fun u hu => wm_residual_minDeg hu)
        (by
          -- |残差| ≥ g：残差含 f 的像非空，取一点度 ≥ g，
          -- 邻居集含于残差
          have hmem := himgS ⟨a₀, ha₀⟩
          have hdeg := wm_residual_minDeg hmem
          apply le_trans hdeg
          apply card_le_card
          intro x hx
          simp only [wm_deg, mem_filter] at hx
          exact hx.1)
        hlord (fun v hv => by
          rw [hlmem] at hv; exact hv) hlnd
        (f := f₀)
        (by
          intro x hx y hy hxy
          rw [hf₀core x hx, hf₀core y hy] at hxy
          have := hf (Subtype.ext hxy)
          exact Subtype.ext_iff.mp this)
        (by
          intro x hx y hy hxy
          rw [hf₀core x hx, hf₀core y hy]
          exact hfc ⟨x, hx⟩ ⟨y, hy⟩ hxy)
        (fun x hx => by rw [hf₀core x hx]; exact himgS ⟨x, hx⟩)
      -- f' 是 G 的单色拷贝，矛盾
      have hunion : wm_coreSet G ∪ l.toFinset = univ := by
        ext x
        simp only [mem_union, List.mem_toFinset, hlmem, mem_univ, iff_true]
        by_cases hx : x ∈ wm_coreSet G
        · exact Or.inl hx
        · exact Or.inr hx
      exact hcon i f' ⟨fun x y hxy => hinj'
        (by simp only [← Finset.coe_union, hunion, Finset.coe_univ,
          Set.mem_univ])
        (by simp only [← Finset.coe_union, hunion, Finset.coe_univ,
          Set.mem_univ]) hxy,
        fun x y hxy => hadj' x (by rw [hunion]; exact mem_univ x)
          y (by rw [hunion]; exact mem_univ y) hxy⟩
    -- 计数矛盾
    rw [hV] at hj
    have : D * (wm_r (G.induce (wm_coreSet G : Set α)) k - 1) + 1 ≤
        D * (wm_r (G.induce (wm_coreSet G : Set α)) k - 1) :=
      le_trans hj (Nat.mul_le_mul_left D hXle)
    omega

end WmF
