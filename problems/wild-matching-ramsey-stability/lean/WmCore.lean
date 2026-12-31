import Mathlib.Tactic
import MathlibEnv.WmRamsey

/-!
# Wild-matching Ramsey 整题形式化（二）：Lemma 2 与 2-core

原文 §2 Lemma 2（一般非二部 matching-immune 图的双层构造）、
§3 的 2-core 刻画（最大最小度 ≥2 子集、补集的 attach 顺序）。
Lemma 3 在下一模块。
-/

namespace WmF

attribute [local instance] Classical.propDecidable

open Finset Function

variable {α β V : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {k : ℕ}

/-- Lemma 2：`H` 非二部、matching-immune 且可嵌入 `G`，则
`r_M(G;k+1) ≥ 2r(H;k) - 1`。双层构造：同层旧色、跨层新色、
竖直边 wild。 -/
theorem wm_lemma2 [Fintype α] [Fintype β] (hnb : wm_nonbip H)
    (hmi : wm_matchImmune H) {φ : β → α} (hφ : Injective φ)
    (hadj : ∀ a b, H.Adj a b → G.Adj (φ a) (φ b))
    {k' : ℕ} (hk : 1 ≤ k') :
    2 * wm_r H k' - 1 ≤ wm_rM G (k' + 1) := by
  classical
  set m := wm_r H k' - 1 with hm
  have hr : 2 ^ k' < wm_r H k' := wm_pow_lt_r hk hnb
  -- 取无单色 H 的旧色染色 α : Fin m → Fin m → Fin k'
  obtain ⟨αc, hαsymm, hαno⟩ : ∃ c : Fin m → Fin m → Fin k',
      (∀ x y, c x y = c y x) ∧ ∀ i f, ¬ wm_copy H c i f := by
    by_contra hcon
    push Not at hcon
    have hprop : wm_ramseyProp H k' m :=
      wm_ramseyProp_of_fin (fun c hc => hcon c hc)
    have hmem : m ∈ {N | wm_ramseyProp H k' N} := hprop
    have hle : wm_r H k' ≤ m := by
      unfold wm_r
      exact Nat.sInf_le hmem
    have hpow : 0 < 2 ^ k' := pow_pos (by norm_num) _
    omega
  -- 双层染色与 wild 匹配
  set βc : Fin m × Bool → Fin m × Bool → Fin (k' + 1) := fun p q =>
    if p.2 = q.2 then Fin.castSucc (αc p.1 q.1) else Fin.last k' with hβ
  set w : Fin m × Bool → Fin m × Bool → Prop := fun p q =>
    p.1 = q.1 ∧ p.2 ≠ q.2 with hw
  have hβsymm : ∀ p q, βc p q = βc q p := by
    intro p q
    by_cases h : p.2 = q.2
    · rw [hβ]; simp only [h, eq_comm (a := q.2), if_true, hαsymm]
    · rw [hβ]; simp only [h, Ne.symm h, if_false]
  have hwmax : wm_maxMatching w := by
    refine ⟨⟨fun p q h => ⟨h.1.symm, fun e => h.2 e.symm⟩,
      fun p h => h.2 rfl, fun p q r hq hr =>
        Prod.ext (hq.1.symm.trans hr.1) (by
          cases hp : p.2 <;> cases hq2 : q.2 <;> cases hr2 : r.2 <;>
            simp_all)⟩, fun p q hp hq => ?_⟩
    exfalso
    exact hp (p.1, !p.2) ⟨rfl, by cases p.2 <;> simp⟩
  have hlt := wm_lt_rM_of_avoid (G := G) (by omega : 1 ≤ k' + 1)
    (V := Fin m × Bool) (c := βc) (w := w) hβsymm hwmax (by
      rintro i f ⟨hf, hfc⟩
      -- 限制到 H 的拷贝 f' = f ∘ φ
      set f' := f ∘ φ with hf'
      have hf'inj : Injective f' := hf.comp hφ
      have huse : ∀ a b, H.Adj a b →
          w (f' a) (f' b) ∨ βc (f' a) (f' b) = i :=
        fun a b hab => hfc _ _ (hadj a b hab)
      -- 旧色可用边分类
      have hclass : ∀ (a b : β) (i' : Fin k'), H.Adj a b →
          (w (f' a) (f' b) ∨ βc (f' a) (f' b) = Fin.castSucc i') →
          w (f' a) (f' b) ∨ ((f' a).2 = (f' b).2 ∧ αc (f' a).1 (f' b).1 = i') := by
        intro a b i' _ h
        rcases h with h | h
        · exact Or.inl h
        · by_cases hl : (f' a).2 = (f' b).2
          · refine Or.inr ⟨hl, ?_⟩
            rw [hβ] at h
            simp only [hl, if_true] at h
            exact Fin.castSucc_inj.mp h
          · rw [hβ] at h
            simp only [hl, if_false] at h
            exact absurd h.symm (Fin.castSucc_ne_last i')
      rcases (show i = Fin.last k' ∨ ∃ i' : Fin k', i = Fin.castSucc i' from by
        by_cases hi : (i : ℕ) = k'
        · exact Or.inl (Fin.ext hi)
        · exact Or.inr ⟨⟨i, by have := i.isLt; omega⟩, Fin.ext rfl⟩)
        with rfl | ⟨i', rfl⟩
      · -- 新色：可用边必跨层，与非二部矛盾
        obtain ⟨a, b, hab, hχ⟩ := hnb (fun a => (f' a).2)
        rcases huse a b hab with h | h
        · exact h.2 hχ
        · by_cases hl : (f' a).2 = (f' b).2
          · rw [hβ] at h
            simp only [hl, if_true] at h
            exact Fin.castSucc_ne_last _ h
          · exact hl hχ
      · -- 旧色：若拷贝 meets 两层，用 matching-immune 割性质
        by_cases hboth : (∃ a, (f' a).2 = false) ∧ (∃ a, (f' a).2 = true)
        · obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hboth
          set S : Set β := {a | (f' a).2 = false} with hS
          have hSne : S.Nonempty := ⟨a₀, ha₀⟩
          have hSnu : S ≠ Set.univ := by
            intro h
            have : b₀ ∈ S := by rw [h]; trivial
            simp [hS, hb₀] at this
          have hMmatch : wm_matching (fun a b => w (f' a) (f' b)) := by
            refine ⟨fun a b h => hwmax.1.1 _ _ h, fun a h => hwmax.1.2.1 _ h,
              fun a b c hb hc => hf'inj (hwmax.1.2.2 _ _ _ hb hc)⟩
          obtain ⟨a, haS, b, hbS, hab, hM⟩ := hmi _ hMmatch S hSne hSnu
          rcases hclass a b i' hab (huse a b hab) with h | ⟨hl, -⟩
          · exact hM h
          · apply hbS
            show (f' b).2 = false
            rw [← hl]; exact haS
        · -- 拷贝在一层内：投影得 αc 的单色 H
          push Not at hboth
          have hlayer : ∀ a b, (f' a).2 = (f' b).2 := by
            intro a b
            by_cases ha : (f' a).2 = false
            · by_cases hb : (f' b).2 = false
              · rw [ha, hb]
              · exfalso
                exact hboth ⟨a, ha⟩ b (by cases h : (f' b).2 <;> simp_all)
            · have ha' : (f' a).2 = true := by
                cases h : (f' a).2 <;> simp_all
              by_cases hb : (f' b).2 = true
              · rw [ha', hb]
              · exfalso
                have hb' : (f' b).2 = false := by
                  cases h : (f' b).2 <;> simp_all
                exact hboth ⟨b, hb'⟩ a ha'
          refine hαno i' (fun a => (f' a).1) ⟨fun a b hab => hf'inj
            (Prod.ext hab (hlayer a b)), fun a b hab => by
            rcases hclass a b i' hab (huse a b hab) with h | ⟨-, hα⟩
            · exact absurd (hlayer a b) h.2
            · exact hα⟩)
  have hcard : Fintype.card (Fin m × Bool) = 2 * m := by simp [mul_comm]
  rw [hcard] at hlt
  omega

/-- `S` 内邻居集。 -/
noncomputable def wm_nbrs (G : SimpleGraph α) [Fintype α] (S : Finset α)
    (v : α) : Finset α :=
  Finset.univ.filter (fun u => G.Adj v u ∧ u ∈ S)

/-- 2-core 顶点集：属于某个最小度 ≥2 子集的顶点全体
（即反复删去度 <2 顶点后残留的集合）。 -/
noncomputable def wm_coreSet (G : SimpleGraph α) [Fintype α] : Finset α :=
  Finset.univ.filter (fun v => ∃ S : Finset α, v ∈ S ∧
    ∀ u ∈ S, 2 ≤ (wm_nbrs G S u).card)

theorem wm_mem_coreSet [Fintype α] {v : α} :
    v ∈ wm_coreSet G ↔ ∃ S : Finset α, v ∈ S ∧
      ∀ u ∈ S, 2 ≤ (wm_nbrs G S u).card := by
  classical
  simp [wm_coreSet]

/-- core 本身最小度 ≥2。 -/
theorem wm_coreSet_minDeg [Fintype α] {v : α} (hv : v ∈ wm_coreSet G) :
    2 ≤ (wm_nbrs G (wm_coreSet G) v).card := by
  obtain ⟨S, hvS, hS⟩ := wm_mem_coreSet.mp hv
  apply le_trans (hS v hvS)
  apply Finset.card_le_card
  intro u hu
  simp only [wm_nbrs, mem_filter, mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, wm_mem_coreSet.mpr ⟨S, hu.2, hS⟩⟩

/-- 最小度 ≥2 的集合含于 core。 -/
theorem wm_subset_coreSet [Fintype α] {S : Finset α}
    (hS : ∀ u ∈ S, 2 ≤ (wm_nbrs G S u).card) : S ⊆ wm_coreSet G :=
  fun v hv => wm_mem_coreSet.mpr ⟨S, hv, hS⟩

/-- attach 顺序：依次加入时每点在已加入集合中至多一个邻居。 -/
def wm_attachOrder (G : SimpleGraph α) [Fintype α] [DecidableEq α] :
    Finset α → List α → Prop
  | _, [] => True
  | C, v :: l => (wm_nbrs G C v).card ≤ 1 ∧
      wm_attachOrder G (C ∪ {v}) l

theorem wm_attachOrder_append [Fintype α] [DecidableEq α] {C : Finset α} {l : List α}
    {v : α} (h : wm_attachOrder G C l)
    (hv : (wm_nbrs G (C ∪ l.toFinset) v).card ≤ 1) :
    wm_attachOrder G C (l ++ [v]) := by
  induction l generalizing C with
  | nil => refine ⟨?_, trivial⟩; simpa using hv
  | cons u l ih =>
    obtain ⟨hu, hl⟩ := h
    refine ⟨hu, ih hl ?_⟩
    have hset : C ∪ {u} ∪ l.toFinset = C ∪ (u :: l).toFinset := by
      ext x
      simp [or_comm, or_left_comm]
    rwa [hset]

/-- core 补集有 attach 顺序：删除顺序的逆序。
每步删去在 core ∪ 剩余集中度 ≤1 的点（否则该并集最小度 ≥2，
点应在 core 中）。 -/
theorem wm_exists_attachOrder [Fintype α] [DecidableEq α] :
    ∃ l : List α, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ wm_coreSet G) ∧
      wm_attachOrder G (wm_coreSet G) l := by
  classical
  suffices h : ∀ (n : ℕ) (R : Finset α), R.card = n →
      (∀ v ∈ R, v ∉ wm_coreSet G) →
      ∃ l : List α, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ R) ∧
        wm_attachOrder G (wm_coreSet G) l by
    obtain ⟨l, hlnd, hlmem, hlord⟩ := h _ (univ \ wm_coreSet G) rfl
      (fun v hv => (mem_sdiff.mp hv).2)
    exact ⟨l, hlnd, fun v => by rw [hlmem v]; simp, hlord⟩
  intro n
  induction n with
  | zero =>
    intro R hR _
    have : R = ∅ := Finset.card_eq_zero.mp hR
    exact ⟨[], List.nodup_nil, fun v => by simp [this], trivial⟩
  | succ n ih =>
    intro R hR hRcore
    have hRne : R.Nonempty := by
      rw [← Finset.card_pos, hR]; omega
    -- 取删除点 v：在 core ∪ R 中度 ≤1
    obtain ⟨v, hvR, hvdeg⟩ : ∃ v ∈ R,
        (wm_nbrs G (wm_coreSet G ∪ R) v).card ≤ 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨v, hvR⟩ := hRne
      apply hRcore v hvR
      apply wm_subset_coreSet (S := wm_coreSet G ∪ R) _ (mem_union_right _ hvR)
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · apply le_trans (wm_coreSet_minDeg hu)
        apply Finset.card_le_card
        intro x hx
        simp only [wm_nbrs, mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, mem_union_left _ hx.2⟩
      · have := hcon u hu
        omega
    obtain ⟨l, hlnd, hlmem, hlord⟩ := ih (R.erase v) (by
      rw [card_erase_of_mem hvR, hR]; omega)
      (fun u hu => hRcore u (mem_of_mem_erase hu))
    refine ⟨l ++ [v], ?_, fun u => ?_, wm_attachOrder_append hlord ?_⟩
    · rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton v, ?_⟩
      intro x hx y hy
      have hyv : y = v := List.mem_singleton.mp hy
      subst hyv
      exact (mem_erase.mp ((hlmem x).mp hx)).1
    · simp only [List.mem_append, List.mem_singleton, hlmem]
      constructor
      · rintro (h | rfl)
        · exact mem_of_mem_erase h
        · exact hvR
      · intro h
        by_cases huv : u = v
        · exact Or.inr huv
        · exact Or.inl (mem_erase.mpr ⟨huv, h⟩)
    · have hset : wm_coreSet G ∪ l.toFinset =
          wm_coreSet G ∪ R.erase v := by
        congr 1
        ext x
        simp [List.mem_toFinset, hlmem]
      rw [hset]
      apply le_trans _ hvdeg
      apply Finset.card_le_card
      intro x hx
      simp only [wm_nbrs, mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rcases mem_union.mp hx.2 with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_of_mem_erase h)

end WmF
