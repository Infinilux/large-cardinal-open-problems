/-
整题补齐：problems/bounded-finitely-periodic-free-extension §3 第三条
（长度 𝔟 超限迭代：最终有界有限周期群有 𝔟 个生成元的自由积扩张）。
主定理与 §3 前两条在 BfpFreeExtension.lean（bfp_main、bfp_b_le_a_fp）。
本文件：沿 𝔟.ord.ToType 良序逐阶段用 bfp_main 加一个生成元；
每阶段旧群由 <𝔟 个新生成元与原群生成，故仍最终有界（界数定义）
且有限周期（有限词只涉及有限个生成元，落入某早期阶段）；
最后既约词按最大指标音节化归约到该阶段的单生成元词性质。
-/
import BfpFreeExtension
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.List.Chain
import BfpIteration1

namespace Bfp

open Filter Cardinal

variable {G : Subgroup (Equiv.Perm ℕ)}

variable {ι : Type*} [LinearOrder ι]
/-! ## 音节化：把词按 h_i 字母分组为阶段词 -/

section Syl

variable {K : Subgroup (Equiv.Perm ℕ)} {h : ι → Equiv.Perm ℕ} {i : ι}
  (hGK : G ≤ K) (hmem : ∀ j, j ≠ i → h j ∈ K)

/-- 把新音节 a 并入阶段词头部（a 在应用顺序中先于已有音节）。 -/
def bfp_sylMerge (a : K) : List (bfp_Ltr K) → List (bfp_Ltr K)
  | [] => [Sum.inl a]
  | Sum.inl b :: w => Sum.inl (b * a) :: w
  | Sum.inr ε :: w => Sum.inl a :: Sum.inr ε :: w

/-- 非 h_i 字母在 K 中的值。 -/
def bfp_sylVal : (l : bfp_LtrI G ι) → l ≠ Sum.inr (i, true) →
    l ≠ Sum.inr (i, false) → K
  | Sum.inl g, _, _ => ⟨g, hGK g.2⟩
  | Sum.inr (j, ε), h1, h2 =>
    ⟨if ε then h j else (h j)⁻¹, by
      have hj : j ≠ i := by
        rintro rfl
        cases ε
        · exact h2 rfl
        · exact h1 rfl
      cases ε
      · exact inv_mem (hmem j hj)
      · exact hmem j hj⟩

theorem bfp_sylVal_coe {l : bfp_LtrI G ι} (h1 : l ≠ Sum.inr (i, true))
    (h2 : l ≠ Sum.inr (i, false)) :
    (bfp_sylVal hGK hmem l h1 h2 : Equiv.Perm ℕ) = bfp_applyI h l := by
  match l with
  | Sum.inl g => rfl
  | Sum.inr (j, ε) => cases ε <;> rfl

/-- 音节化：h_i 字母保留，其余字母合并为 K 音节。 -/
def bfp_syl : List (bfp_LtrI G ι) → List (bfp_Ltr K)
  | [] => []
  | Sum.inl g :: w => bfp_sylMerge ⟨g, hGK g.2⟩ (bfp_syl w)
  | Sum.inr (j, ε) :: w =>
    if hj : j = i then Sum.inr ε :: bfp_syl w
    else bfp_sylMerge
      ⟨if ε then h j else (h j)⁻¹, by
        cases ε
        · exact inv_mem (hmem j hj)
        · exact hmem j hj⟩ (bfp_syl w)

theorem bfp_eval_merge (t : Equiv.Perm ℕ) (a : K)
    (w : List (bfp_Ltr K)) :
    bfp_eval t (bfp_sylMerge a w) = bfp_eval t w * (a : Equiv.Perm ℕ) := by
  match w with
  | [] => simp [bfp_sylMerge, bfp_eval, bfp_apply]
  | Sum.inl b :: w =>
    simp [bfp_sylMerge, bfp_eval, bfp_apply, mul_assoc]
  | Sum.inr ε :: w =>
    simp [bfp_sylMerge, bfp_eval, bfp_apply, mul_assoc]

/-- 音节化保持词值。 -/
theorem bfp_eval_syl (w : List (bfp_LtrI G ι)) :
    bfp_eval (h i) (bfp_syl hGK hmem w) = bfp_evalI h w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    match l with
    | Sum.inl g =>
      simp only [bfp_syl, bfp_eval_merge, ih, bfp_evalI, bfp_applyI]
    | Sum.inr (j, ε) =>
      by_cases hj : j = i
      · subst hj
        simp only [bfp_syl, dif_pos trivial, bfp_eval, ih, bfp_evalI]
        cases ε <;> simp [bfp_eval, bfp_apply, bfp_applyI] <;> exact ih
      · simp only [bfp_syl, dif_neg hj, bfp_eval_merge, ih, bfp_evalI]
        cases ε <;> simp [bfp_applyI]

theorem bfp_merge_head_inl (a : K) (w : List (bfp_Ltr K)) :
    ∃ b, (bfp_sylMerge a w).head? = some (Sum.inl b) := by
  match w with
  | [] => exact ⟨a, rfl⟩
  | Sum.inl b :: w => exact ⟨b * a, rfl⟩
  | Sum.inr ε :: w => exact ⟨a, rfl⟩

/-- 音节化头部为 inr δ ⇒ 原词以 h_i^δ 开头。 -/
theorem bfp_syl_head_inr {w : List (bfp_LtrI G ι)} {δ : Bool}
    (hw : (bfp_syl hGK hmem w).head? = some (Sum.inr δ)) :
    ∃ rest, w = Sum.inr (i, δ) :: rest := by
  match w with
  | [] => simp [bfp_syl] at hw
  | Sum.inl g :: w =>
    obtain ⟨b, hb⟩ := bfp_merge_head_inl ⟨g, hGK g.2⟩ (bfp_syl hGK hmem w)
    simp only [bfp_syl] at hw
    rw [hb] at hw
    simp at hw
  | Sum.inr (j, ε) :: w =>
    by_cases hj : j = i
    · subst hj
      simp only [bfp_syl, dif_pos trivial, List.head?_cons, Option.some.injEq,
        Sum.inr.injEq] at hw
      exact ⟨w, by rw [hw]⟩
    · obtain ⟨b, hb⟩ := bfp_merge_head_inl _ (bfp_syl hGK hmem w)
      simp only [bfp_syl, dif_neg hj] at hw
      rw [hb] at hw
      simp at hw

theorem bfp_chain_merge {a : K} {w : List (bfp_Ltr K)}
    (hw : w.IsChain (fun x y => ¬ bfp_BadS x y)) :
    (bfp_sylMerge a w).IsChain (fun x y => ¬ bfp_BadS x y) := by
  match w with
  | [] => exact List.isChain_singleton _
  | Sum.inl b :: w =>
    show (Sum.inl (b * a) :: w).IsChain (fun x y => ¬ bfp_BadS x y)
    rw [List.isChain_cons] at hw ⊢
    refine ⟨?_, hw.2⟩
    intro y hy
    have := hw.1 y hy
    cases y with
    | inl c => exact absurd trivial this
    | inr ε => exact fun h => h
  | Sum.inr ε :: w =>
    show (Sum.inl a :: Sum.inr ε :: w).IsChain (fun x y => ¬ bfp_BadS x y)
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      exact fun h => h, hw⟩

/-- 音节化保持无相邻坏对。 -/
theorem bfp_syl_chain {w : List (bfp_LtrI G ι)} (hw : bfp_LinRedI w) :
    (bfp_syl hGK hmem w).IsChain (fun x y => ¬ bfp_BadS x y) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons l w ih =>
    have hw' : bfp_LinRedI w :=
      ⟨fun a ha => hw.1 a (List.mem_cons_of_mem l ha), hw.2.of_cons⟩
    match l with
    | Sum.inl g =>
      exact bfp_chain_merge (ih hw')
    | Sum.inr (j, ε) =>
      by_cases hj : j = i
      · subst hj
        simp only [bfp_syl, dif_pos trivial]
        rw [List.isChain_cons]
        refine ⟨?_, ih hw'⟩
        intro y hy
        cases y with
        | inl a => exact fun h => h
        | inr δ =>
          have hhead : (bfp_syl hGK hmem w).head? = some (Sum.inr δ) := by
            simpa using hy
          obtain ⟨rest, rfl⟩ := bfp_syl_head_inr hGK hmem hhead
          have hpair := (List.isChain_cons.mp hw.2).1 (Sum.inr (j, δ))
            (by simp)
          intro hbad
          exact hpair ⟨rfl, hbad⟩
      · simp only [bfp_syl, dif_neg hj]
        exact bfp_chain_merge (ih hw')

/-- 音节化含 inr 字母（原词含 h_i 字母时）。 -/
theorem bfp_syl_contains {w : List (bfp_LtrI G ι)}
    (hw : ∃ ε, Sum.inr (i, ε) ∈ w) :
    ∃ δ, Sum.inr δ ∈ bfp_syl hGK hmem w := by
  induction w with
  | nil => obtain ⟨ε, hε⟩ := hw; simp at hε
  | cons l w ih =>
    match l with
    | Sum.inl g =>
      have hw' : ∃ ε, Sum.inr (i, ε) ∈ w := by
        obtain ⟨ε, hε⟩ := hw
        simp only [List.mem_cons] at hε
        rcases hε with h | h
        · simp at h
        · exact ⟨ε, h⟩
      obtain ⟨δ, hδ⟩ := ih hw'
      refine ⟨δ, ?_⟩
      simp only [bfp_syl]
      match hw'' : bfp_syl hGK hmem w, hδ with
      | [], hδ => simp at hδ
      | Sum.inl b :: rest, hδ =>
        simp only [bfp_sylMerge, List.mem_cons, Sum.inr.injEq] at hδ ⊢
        rcases hδ with h | h
        · exact absurd h (by simp)
        · exact Or.inr h
      | Sum.inr ε :: rest, hδ =>
        simp only [bfp_sylMerge]
        exact List.mem_cons_of_mem _ hδ
    | Sum.inr (j, ε) =>
      by_cases hj : j = i
      · subst hj
        exact ⟨ε, by simp [bfp_syl]⟩
      · have hw' : ∃ ε, Sum.inr (i, ε) ∈ w := by
          obtain ⟨δ, hδ⟩ := hw
          simp only [List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at hδ
          rcases hδ with ⟨h, -⟩ | h
          · exact absurd h.symm hj
          · exact ⟨δ, h⟩
        obtain ⟨δ, hδ⟩ := ih hw'
        refine ⟨δ, ?_⟩
        simp only [bfp_syl, dif_neg hj]
        match hw'' : bfp_syl hGK hmem w, hδ with
        | [], hδ => simp at hδ
        | Sum.inl b :: rest, hδ =>
          simp only [bfp_sylMerge, List.mem_cons, Sum.inr.injEq] at hδ ⊢
          rcases hδ with h | h
          · exact absurd h (by simp)
          · exact Or.inr h
        | Sum.inr ε' :: rest, hδ =>
          simp only [bfp_sylMerge]
          exact List.mem_cons_of_mem _ hδ

/-- 音节化为空 ⇒ 原词为空。 -/
theorem bfp_syl_eq_nil {w : List (bfp_LtrI G ι)}
    (hw : bfp_syl hGK hmem w = []) : w = [] := by
  match w with
  | [] => rfl
  | Sum.inl g :: w =>
    simp only [bfp_syl] at hw
    match hw' : bfp_syl hGK hmem w with
    | [] => simp [bfp_sylMerge, hw'] at hw
    | Sum.inl b :: rest => simp [bfp_sylMerge, hw'] at hw
    | Sum.inr ε :: rest => simp [bfp_sylMerge, hw'] at hw
  | Sum.inr (j, ε) :: w =>
    by_cases hj : j = i
    · subst hj; simp [bfp_syl] at hw
    · simp only [bfp_syl, dif_neg hj] at hw
      match hw' : bfp_syl hGK hmem w with
      | [] => simp [bfp_sylMerge, hw'] at hw
      | Sum.inl b :: rest => simp [bfp_sylMerge, hw'] at hw
      | Sum.inr ε' :: rest => simp [bfp_sylMerge, hw'] at hw

/-- 头部音节对应原词的初始片段（无 h_i 字母）。 -/
theorem bfp_syl_head_inl_seg {w : List (bfp_LtrI G ι)} {a : K}
    (hw : (bfp_syl hGK hmem w).head? = some (Sum.inl a)) :
    ∃ seg rest, w = seg ++ rest ∧ seg ≠ [] ∧
      bfp_evalI h seg = (a : Equiv.Perm ℕ) ∧
      ∀ j ε, Sum.inr (j, ε) ∈ seg → j ≠ i := by
  induction w generalizing a with
  | nil => simp [bfp_syl] at hw
  | cons l w ih =>
    match l with
    | Sum.inl g =>
      match hw' : bfp_syl hGK hmem w with
      | [] =>
        have hw0 : w = [] := bfp_syl_eq_nil hGK hmem hw'
        subst hw0
        simp only [bfp_syl, hw', bfp_sylMerge, List.head?_cons,
          Option.some.injEq, Sum.inl.injEq] at hw
        exact ⟨[Sum.inl g], [], by simp, by simp,
          by rw [← hw]; simp [bfp_evalI, bfp_applyI], by simp⟩
      | Sum.inl b :: rest =>
        have hhead : (bfp_syl hGK hmem w).head? = some (Sum.inl b) := by
          rw [hw']; rfl
        obtain ⟨seg, rest', rfl, hseg, heval, hnoi⟩ := ih hhead
        simp only [bfp_syl, hw', bfp_sylMerge, List.head?_cons,
          Option.some.injEq, Sum.inl.injEq] at hw
        refine ⟨Sum.inl g :: seg, rest', by simp, by simp, ?_, ?_⟩
        · simp [bfp_evalI, bfp_applyI, heval, ← hw]
        · intro j ε hj
          simp only [List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at hj
          rcases hj with hj | hj
          · simp at hj
          · exact hnoi j ε hj
      | Sum.inr ε :: rest =>
        simp only [bfp_syl, hw', bfp_sylMerge, List.head?_cons,
          Option.some.injEq, Sum.inl.injEq] at hw
        exact ⟨[Sum.inl g], w, by simp, by simp,
          by rw [← hw]; simp [bfp_evalI, bfp_applyI], by simp⟩
    | Sum.inr (j, ε) =>
      by_cases hj : j = i
      · subst hj
        simp only [bfp_syl, dif_pos trivial, List.head?_cons,
          Option.some.injEq] at hw
        simp at hw
      · match hw' : bfp_syl hGK hmem w with
        | [] =>
          have hw0 : w = [] := bfp_syl_eq_nil hGK hmem hw'
          subst hw0
          simp only [bfp_syl, dif_neg hj, hw', bfp_sylMerge,
            List.head?_cons, Option.some.injEq, Sum.inl.injEq] at hw
          refine ⟨[Sum.inr (j, ε)], [], by simp, by simp, ?_, ?_⟩
          · cases ε <;> rw [← hw] <;> simp [bfp_evalI, bfp_applyI]
          · intro k δ hk
            simp only [List.mem_singleton, Sum.inr.injEq,
              Prod.mk.injEq] at hk
            exact hk.1 ▸ hj
        | Sum.inl b :: rest =>
          have hhead : (bfp_syl hGK hmem w).head? = some (Sum.inl b) := by
            rw [hw']; rfl
          obtain ⟨seg, rest', rfl, hseg, heval, hnoi⟩ := ih hhead
          simp only [bfp_syl, dif_neg hj, hw', bfp_sylMerge,
            List.head?_cons, Option.some.injEq, Sum.inl.injEq] at hw
          refine ⟨Sum.inr (j, ε) :: seg, rest', by simp, by simp, ?_, ?_⟩
          · cases ε <;> simp [bfp_evalI, bfp_applyI, heval, ← hw]
          · intro k δ hk
            simp only [List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at hk
            rcases hk with ⟨h, -⟩ | hk
            · exact h ▸ hj
            · exact hnoi k δ hk
        | Sum.inr ε' :: rest =>
          simp only [bfp_syl, dif_neg hj, hw', bfp_sylMerge,
            List.head?_cons, Option.some.injEq, Sum.inl.injEq] at hw
          refine ⟨[Sum.inr (j, ε)], w, by simp, by simp, ?_, ?_⟩
          · cases ε <;> rw [← hw] <;> simp [bfp_evalI, bfp_applyI]
          · intro k δ hk
            simp only [List.mem_singleton, Sum.inr.injEq,
              Prod.mk.injEq] at hk
            exact hk.1 ▸ hj

/-- 一般音节对应原词的连续片段（无 h_i 字母）。 -/
theorem bfp_syl_inl_seg {w : List (bfp_LtrI G ι)} {a : K}
    (hw : Sum.inl a ∈ bfp_syl hGK hmem w) :
    ∃ seg pre post, w = pre ++ seg ++ post ∧ seg ≠ [] ∧
      bfp_evalI h seg = (a : Equiv.Perm ℕ) ∧
      ∀ j ε, Sum.inr (j, ε) ∈ seg → j ≠ i := by
  induction w generalizing a with
  | nil => simp [bfp_syl] at hw
  | cons l w ih =>
    match l with
    | Sum.inl g =>
      match hw' : bfp_syl hGK hmem w with
      | [] =>
        have hw0 : w = [] := bfp_syl_eq_nil hGK hmem hw'
        subst hw0
        simp only [bfp_syl, hw', bfp_sylMerge, List.mem_singleton,
          Sum.inl.injEq] at hw
        exact ⟨[Sum.inl g], [], [], by simp, by simp,
          by rw [hw]; simp [bfp_evalI, bfp_applyI], by simp⟩
      | Sum.inl b :: rest =>
        simp only [bfp_syl, hw', bfp_sylMerge, List.mem_cons,
          Sum.inl.injEq] at hw
        rcases hw with rfl | hw
        · have hhead : (bfp_syl hGK hmem w).head? = some (Sum.inl b) := by
            rw [hw']; rfl
          obtain ⟨seg, rest', rfl, hseg, heval, hnoi⟩ :=
            bfp_syl_head_inl_seg hGK hmem hhead
          refine ⟨Sum.inl g :: seg, [], rest', by simp, by simp, ?_, ?_⟩
          · simp [bfp_evalI, bfp_applyI, heval]
          · intro j ε hj
            simp only [List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at hj
            rcases hj with hj | hj
            · simp at hj
            · exact hnoi j ε hj
        · obtain ⟨seg, pre, post, rfl, hseg, heval, hnoi⟩ :=
            ih (by rw [hw']; exact List.mem_cons_of_mem _ hw)
          exact ⟨seg, Sum.inl g :: pre, post, by simp, hseg, heval, hnoi⟩
      | Sum.inr ε :: rest =>
        simp only [bfp_syl, hw', bfp_sylMerge, List.mem_cons,
          Sum.inl.injEq] at hw
        rcases hw with rfl | hw | hw
        · exact ⟨[Sum.inl g], [], w, by simp, by simp,
            by simp [bfp_evalI, bfp_applyI], by simp⟩
        · simp at hw
        · obtain ⟨seg, pre, post, rfl, hseg, heval, hnoi⟩ :=
            ih (by rw [hw']; exact List.mem_cons_of_mem _ hw)
          exact ⟨seg, Sum.inl g :: pre, post, by simp, hseg, heval, hnoi⟩
    | Sum.inr (j, ε) =>
      by_cases hj : j = i
      · subst hj
        simp only [bfp_syl, dif_pos trivial, List.mem_cons, Sum.inl.injEq] at hw
        rcases hw with hw | hw
        · simp at hw
        · obtain ⟨seg, pre, post, rfl, hseg, heval, hnoi⟩ := ih hw
          exact ⟨seg, Sum.inr (j, ε) :: pre, post, by simp, hseg, heval,
            hnoi⟩
      · match hw' : bfp_syl hGK hmem w with
        | [] =>
          have hw0 : w = [] := bfp_syl_eq_nil hGK hmem hw'
          subst hw0
          simp only [bfp_syl, dif_neg hj, hw', bfp_sylMerge,
            List.mem_singleton, Sum.inl.injEq] at hw
          refine ⟨[Sum.inr (j, ε)], [], [], by simp, by simp, ?_, ?_⟩
          · cases ε <;> rw [hw] <;> simp [bfp_evalI, bfp_applyI]
          · intro k δ hk
            simp only [List.mem_singleton, Sum.inr.injEq,
              Prod.mk.injEq] at hk
            exact hk.1 ▸ hj
        | Sum.inl b :: rest =>
          simp only [bfp_syl, dif_neg hj, hw', bfp_sylMerge, List.mem_cons,
            Sum.inl.injEq] at hw
          rcases hw with rfl | hw
          · have hhead : (bfp_syl hGK hmem w).head?
                = some (Sum.inl b) := by rw [hw']; rfl
            obtain ⟨seg, rest', rfl, hseg, heval, hnoi⟩ :=
              bfp_syl_head_inl_seg hGK hmem hhead
            refine ⟨Sum.inr (j, ε) :: seg, [], rest', by simp, by simp,
              ?_, ?_⟩
            · cases ε <;> simp [bfp_evalI, bfp_applyI, heval]
            · intro k δ hk
              simp only [List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at hk
              rcases hk with ⟨h, -⟩ | hk
              · exact h ▸ hj
              · exact hnoi k δ hk
          · obtain ⟨seg, pre, post, rfl, hseg, heval, hnoi⟩ :=
              ih (by rw [hw']; exact List.mem_cons_of_mem _ hw)
            exact ⟨seg, Sum.inr (j, ε) :: pre, post, by simp, hseg, heval,
              hnoi⟩
        | Sum.inr ε' :: rest =>
          simp only [bfp_syl, dif_neg hj, hw', bfp_sylMerge, List.mem_cons,
            Sum.inl.injEq] at hw
          rcases hw with rfl | hw | hw
          · refine ⟨[Sum.inr (j, ε)], [], w, by simp, by simp, ?_, ?_⟩
            · cases ε <;> simp [bfp_evalI, bfp_applyI]
            · intro k δ hk
              simp only [List.mem_singleton, Sum.inr.injEq,
                Prod.mk.injEq] at hk
              exact hk.1 ▸ hj
          · simp at hw
          · obtain ⟨seg, pre, post, rfl, hseg, heval, hnoi⟩ :=
              ih (by rw [hw']; exact List.mem_cons_of_mem _ hw)
            exact ⟨seg, Sum.inr (j, ε) :: pre, post, by simp, hseg, heval,
              hnoi⟩

end Syl

/-- 词值只依赖词中出现的生成元。 -/
theorem bfp_evalI_congr {h h' : ι → Equiv.Perm ℕ}
    {w : List (bfp_LtrI G ι)}
    (hcon : ∀ j ε, Sum.inr (j, ε) ∈ w → h j = h' j) :
    bfp_evalI h w = bfp_evalI h' w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have ih' := ih (fun j ε hj => hcon j ε (List.mem_cons_of_mem l hj))
    match l with
    | Sum.inl g => simp [bfp_evalI, bfp_applyI, ih']
    | Sum.inr (j, ε) =>
      have hj := hcon j ε (by simp)
      cases ε <;> simp [bfp_evalI, bfp_applyI, ih', hj]

/-- 多生成元既约词性质：给定每阶段旧群 K i 有限周期、
h i 对 K i 自由（bfp_main 词性质），则线性既约含 h 字母的词
像 Per 有限且非平凡。按最大指标归纳，音节化归约到阶段词。 -/
theorem bfp_wordI_of_stage [WellFoundedLT ι]
    {h : ι → Equiv.Perm ℕ} {K : ι → Subgroup (Equiv.Perm ℕ)}
    (hGK : ∀ i, G ≤ K i) (hmem : ∀ i j, j < i → h j ∈ K i)
    (hKfp : ∀ i, bfp_Fp (K i))
    (hword : ∀ i, ∀ w : List (bfp_Ltr (K i)), bfp_Reduced w →
      (∃ ε, Sum.inr ε ∈ w) →
      (bfp_Per (bfp_eval (h i) w)).Finite ∧ bfp_eval (h i) w ≠ 1) :
    ∀ i, ∀ w : List (bfp_LtrI G ι), bfp_LinRedI w →
      (∀ j ε, Sum.inr (j, ε) ∈ w → j ≤ i) →
      (∃ j ε, Sum.inr (j, ε) ∈ w) →
      (bfp_Per (bfp_evalI h w)).Finite ∧ bfp_evalI h w ≠ 1 := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro w hw hle hcontains
    obtain ⟨m, hmcontains, hmmax⟩ := bfp_exists_max_index hcontains
    obtain ⟨ε₀, hε₀⟩ := hmcontains
    have hmi : m ≤ i := hle m ε₀ hε₀
    rcases lt_or_eq_of_le hmi with hlt | hmi_eq
    · exact ih m hlt w hw (fun j ε hj => hmmax j ε hj) hcontains
    subst hmi_eq
    -- 最大指标为 m：音节化到 K m 阶段词
    -- 把 h 在 >m 处截断为 1，使音节化成员条件成立
    set h' : ι → Equiv.Perm ℕ := fun j => if j ≤ m then h j else 1 with hh'
    have hmem' : ∀ j, j ≠ m → h' j ∈ K m := by
      intro j hj
      by_cases hji : j ≤ m
      · have : j < m := lt_of_le_of_ne hji hj
        simp only [hh', if_pos hji]
        exact hmem m j this
      · simp only [hh', if_neg hji]
        exact one_mem _
    have heval_eq : bfp_evalI h' w = bfp_evalI h w :=
      bfp_evalI_congr (fun j ε hj => by
        simp only [hh', if_pos (hle j ε hj)])
    -- 片段非平凡
    have hseg_ne : ∀ seg pre post, w = pre ++ seg ++ post → seg ≠ [] →
        (∀ j ε, Sum.inr (j, ε) ∈ seg → j ≠ m) →
        bfp_evalI h' seg ≠ 1 := by
      intro seg pre post hdecomp hseg hnoi
      have hseg_red : bfp_LinRedI seg := by
        refine ⟨fun a ha => hw.1 a ?_, ?_⟩
        · rw [hdecomp]; simp [ha]
        · have hchain := hw.2
          rw [hdecomp, List.isChain_append] at hchain
          exact (List.isChain_append.mp hchain.1).2.1
      have hseg_le : ∀ j ε, Sum.inr (j, ε) ∈ seg → j ≤ m := by
        intro j ε hj
        exact hle j ε (by rw [hdecomp]; simp [hj])
      have heval_seg : bfp_evalI h' seg = bfp_evalI h seg :=
        bfp_evalI_congr (fun j ε hj => by
          simp only [hh', if_pos (hseg_le j ε hj)])
      rw [heval_seg]
      by_cases hseg_h : ∃ j ε, Sum.inr (j, ε) ∈ seg
      · obtain ⟨m', hm'contains, hm'max⟩ := bfp_exists_max_index hseg_h
        obtain ⟨ε', hε'⟩ := hm'contains
        have hm'lt : m' < m :=
          lt_of_le_of_ne (hseg_le m' ε' hε') (hnoi m' ε' hε')
        exact (ih m' hm'lt seg hseg_red
          (fun j ε hj => hm'max j ε hj) hseg_h).2
      · push_neg at hseg_h
        match seg, hseg with
        | [Sum.inl g], _ =>
          have hg : g ≠ 1 := hseg_red.1 g (by simp)
          simp only [bfp_evalI, bfp_applyI, mul_one]
          intro h1
          apply hg
          ext1
          simpa using h1
        | [Sum.inr (j, ε)], _ =>
          exact absurd (by simp) (hseg_h j ε)
        | l₁ :: l₂ :: rest, _ =>
          exfalso
          have hl₁ : ∃ g, l₁ = Sum.inl g := by
            cases l₁ with
            | inl g => exact ⟨g, rfl⟩
            | inr p => exact absurd (by simp) (hseg_h p.1 p.2)
          have hl₂ : ∃ g, l₂ = Sum.inl g := by
            cases l₂ with
            | inl g => exact ⟨g, rfl⟩
            | inr p =>
              exact absurd (by simp) (hseg_h p.1 p.2)
          obtain ⟨g₁, rfl⟩ := hl₁
          obtain ⟨g₂, rfl⟩ := hl₂
          have hpair := (List.isChain_cons.mp hseg_red.2).1
            (Sum.inl g₂) (by simp)
          exact hpair trivial
    -- 音节化词线性既约
    have hsyl_red : bfp_LinRedS (bfp_syl (hGK m) hmem' w) := by
      refine ⟨?_, bfp_syl_chain (hGK m) hmem' hw⟩
      intro a ha
      obtain ⟨seg, pre, post, hdecomp, hseg, heval, hnoi⟩ :=
        bfp_syl_inl_seg (hGK m) hmem' ha
      intro ha1
      apply hseg_ne seg pre post hdecomp hseg hnoi
      rw [heval, ha1]
      simp
    have hsyl_contains : ∃ δ, Sum.inr δ ∈ bfp_syl (hGK m) hmem' w :=
      bfp_syl_contains (hGK m) hmem' ⟨ε₀, hε₀⟩
    have hstage := bfp_stage_word (hKfp m) (hword m)
      (bfp_syl (hGK m) hmem' w) hsyl_red hsyl_contains
    have heval_syl : bfp_eval (h m) (bfp_syl (hGK m) hmem' w)
        = bfp_evalI h w := by
      have h1 := bfp_eval_syl (hGK m) hmem' (h := h') (i := m) w
      have h2 : h' m = h m := by simp [hh']
      rw [h2, heval_eq] at h1
      exact h1
    rwa [heval_syl] at hstage


end Bfp
