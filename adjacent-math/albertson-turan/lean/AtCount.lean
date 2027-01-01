import AtTemplate
import Mathlib.Tactic

/-!
# 重复度边计数：完全三部图与删边模板

原文 `adjacent-math/albertson-turan/paper/ThreeColourCase.md` 的
Proof of Theorem 2。通用引理 `repOrdered_eq_sum`：邻接与度相等均由
分组决定时，有序重复度对按组对求和。完全三部图按颜色分组；删边
模板按（颜色，是否端点）分组，再对色类大小排列与端点颜色做有限
情形分析。
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace AlbertsonTuran

variable {n : ℕ}

/-- 通用分组计数：邻接与度相等均由组决定时，有序重复度对按组对求和。 -/
theorem repOrdered_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph (Fin n)}
    (grp : Fin n → ι) (P Q : ι → ι → Prop)
    (hadj : ∀ u v, G.Adj u v ↔ P (grp u) (grp v))
    (hdeg : ∀ u v, G.degree u = G.degree v ↔ Q (grp u) (grp v)) :
    repOrdered G = ∑ i, ∑ j,
      if P i j ∧ Q i j then
        (Finset.univ.filter (fun v => grp v = i)).card *
        (Finset.univ.filter (fun v => grp v = j)).card
      else 0 := by
  -- 固定左组，右端点按组求和
  have hinner : ∀ i : ι,
      (∑ v, if P i (grp v) ∧ Q i (grp v) then 1 else 0)
        = ∑ j, if P i j ∧ Q i j
            then (Finset.univ.filter (fun v => grp v = j)).card else 0 := by
    intro i
    rw [← Finset.sum_fiberwise_of_maps_to (g := grp)
      (t := (Finset.univ : Finset ι)) (by simp)
      (fun v => if P i (grp v) ∧ Q i (grp v) then 1 else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : (∑ v ∈ Finset.univ.filter (fun v => grp v = j),
          if P i (grp v) ∧ Q i (grp v) then 1 else 0)
        = ∑ _v ∈ Finset.univ.filter (fun v => grp v = j),
          if P i j ∧ Q i j then 1 else 0 :=
      Finset.sum_congr rfl fun v hv => by
        have h : grp v = j := by simpa using hv
        rw [h]
    rw [hconst]
    simp [Finset.sum_const, nsmul_eq_mul, mul_ite]
  have hsum : repOrdered G
      = ∑ u, ∑ v, if P (grp u) (grp v) ∧ Q (grp u) (grp v) then 1 else 0 := by
    unfold repOrdered
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp only []
    simp only [hadj u v, hdeg u v]
  rw [hsum, Finset.sum_congr rfl (fun u _ => hinner (grp u)),
    ← Finset.sum_fiberwise_of_maps_to (g := grp)
      (t := (Finset.univ : Finset ι)) (by simp)
      (fun u => ∑ j, if P (grp u) j ∧ Q (grp u) j
        then (Finset.univ.filter (fun v => grp v = j)).card else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : (∑ u ∈ Finset.univ.filter (fun v => grp v = i),
        if P (grp u) j ∧ Q (grp u) j
          then (Finset.univ.filter (fun v => grp v = j)).card else 0)
      = ∑ _u ∈ Finset.univ.filter (fun v => grp v = i),
        if P i j ∧ Q i j
          then (Finset.univ.filter (fun v => grp v = j)).card else 0 :=
    Finset.sum_congr rfl fun u hu => by
      have h : grp u = i := by simpa using hu
      rw [h]
  rw [hconst]
  simp [Finset.sum_const, nsmul_eq_mul, mul_ite]

/-- 完全三部图中重复度边恰在等大色类之间。 -/
theorem repCount_triGraph {c : Fin n → Fin 3} :
    repCount (triGraph c) =
      (if psize c 0 = psize c 1 then psize c 0 * psize c 1 else 0) +
      (if psize c 1 = psize c 2 then psize c 1 * psize c 2 else 0) +
      (if psize c 2 = psize c 0 then psize c 2 * psize c 0 else 0) := by
  have hkey : repOrdered (triGraph c) = 2 *
      ((if psize c 0 = psize c 1 then psize c 0 * psize c 1 else 0) +
       (if psize c 1 = psize c 2 then psize c 1 * psize c 2 else 0) +
       (if psize c 2 = psize c 0 then psize c 2 * psize c 0 else 0)) := by
    rw [repOrdered_eq_sum c (fun i j => i ≠ j)
      (fun i j => psize c i = psize c j)
      (fun u v => Iff.rfl)
      (fun u v => by
        have hu := degree_triGraph_add c u
        have hv := degree_triGraph_add c v
        omega)]
    simp only [Fin.sum_univ_three]
    have hfiber : ∀ i : Fin 3,
        (Finset.univ.filter (fun v => c v = i)).card = psize c i :=
      fun i => rfl
    simp only [hfiber]
    set a := psize c 0 with ha
    set b := psize c 1 with hb
    set d := psize c 2 with hd
    clear ha hb hd
    by_cases h01 : a = b <;> by_cases h12 : b = d <;>
      by_cases h20 : d = a <;> subst_vars <;>
      simp_all (decide := true) only [eq_comm, and_true, true_and, and_false,
        false_and, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        eq_self_iff_true] <;> ring
  unfold repCount
  rw [hkey]
  omega

/-- 删边模板按（颜色，是否端点）分组的有序计数公式。
组 `(i, b)` 的大小：端点组在 `i` 为端点颜色时为 1，否则 0；
非端点组为色类大小减之。度相等当且仅当 `psize + 是否端点` 相等。 -/
theorem repOrdered_triGraphDel {c : Fin n → Fin 3} {x y : Fin n}
    (hxy : c x ≠ c y) :
    repOrdered (triGraphDel c x y)
      = ∑ p : Fin 3 × Bool, ∑ q : Fin 3 × Bool,
        if (p.1 ≠ q.1 ∧ ¬(p.2 = true ∧ q.2 = true)) ∧
            psize c p.1 + (if p.2 then 1 else 0)
              = psize c q.1 + (if q.2 then 1 else 0)
        then (if p.2 then (if p.1 = c x ∨ p.1 = c y then 1 else 0)
              else psize c p.1 - (if p.1 = c x ∨ p.1 = c y then 1 else 0)) *
             (if q.2 then (if q.1 = c x ∨ q.1 = c y then 1 else 0)
              else psize c q.1 - (if q.1 = c x ∨ q.1 = c y then 1 else 0))
        else 0 := by
  -- 端点组大小
  have htrue : ∀ i : Fin 3,
      (Finset.univ.filter
        (fun v => (c v, decide (v = x ∨ v = y)) = (i, true))).card
        = if i = c x ∨ i = c y then 1 else 0 := by
    intro i
    by_cases hi : i = c x ∨ i = c y
    · rw [if_pos hi]
      rcases hi with rfl | rfl
      · have hset : Finset.univ.filter
            (fun v => (c v, decide (v = x ∨ v = y)) = (c x, true)) = {x} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro h
            have h1 : c v = c x := congrArg Prod.fst h
            have h2 : v = x ∨ v = y := by
              have := congrArg Prod.snd h
              simpa using this
            rcases h2 with rfl | rfl
            · rfl
            · exact absurd h1.symm hxy
          · rintro rfl
            simp
        rw [hset]
        simp
      · have hset : Finset.univ.filter
            (fun v => (c v, decide (v = x ∨ v = y)) = (c y, true)) = {y} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro h
            have h1 : c v = c y := congrArg Prod.fst h
            have h2 : v = x ∨ v = y := by
              have := congrArg Prod.snd h
              simpa using this
            rcases h2 with rfl | rfl
            · exact absurd h1 hxy
            · rfl
          · rintro rfl
            simp
        rw [hset]
        simp
    · rw [if_neg hi]
      have hset : Finset.univ.filter
          (fun v => (c v, decide (v = x ∨ v = y)) = (i, true)) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro h
        have h1 : c v = i := congrArg Prod.fst h
        have h2 : v = x ∨ v = y := by
          have := congrArg Prod.snd h
          simpa using this
        apply hi
        rcases h2 with rfl | rfl
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
      rw [hset]
      simp
  -- 非端点组大小：与端点组拼成整个色类
  have hfalse : ∀ i : Fin 3,
      (Finset.univ.filter
        (fun v => (c v, decide (v = x ∨ v = y)) = (i, false))).card
        = psize c i - (if i = c x ∨ i = c y then 1 else 0) := by
    intro i
    have hpart : (Finset.univ.filter
          (fun v => (c v, decide (v = x ∨ v = y)) = (i, false))).card
        + (Finset.univ.filter
          (fun v => (c v, decide (v = x ∨ v = y)) = (i, true))).card
        = psize c i := by
      have e1 : Finset.univ.filter
            (fun v => (c v, decide (v = x ∨ v = y)) = (i, false))
          = (part c i).filter (fun v => ¬(v = x ∨ v = y)) := by
        ext v
        simp [part, Prod.ext_iff]
      have e2 : Finset.univ.filter
            (fun v => (c v, decide (v = x ∨ v = y)) = (i, true))
          = (part c i).filter (fun v => v = x ∨ v = y) := by
        ext v
        simp [part, Prod.ext_iff]
      rw [e1, e2]
      have h := Finset.card_filter_add_card_filter_not (s := part c i)
        (fun v => v = x ∨ v = y)
      unfold psize
      omega
    rw [htrue i] at hpart
    omega
  rw [repOrdered_eq_sum (fun v => (c v, decide (v = x ∨ v = y)))
    (fun p q => p.1 ≠ q.1 ∧ ¬(p.2 = true ∧ q.2 = true))
    (fun p q => psize c p.1 + (if p.2 then 1 else 0)
      = psize c q.1 + (if q.2 then 1 else 0))
    (fun u v => by
      dsimp only []
      rw [triGraphDel_adj]
      constructor
      · rintro ⟨hcu, hpair⟩
        refine ⟨hcu, ?_⟩
        rintro ⟨hu, hv⟩
        simp only [decide_eq_true_eq] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hcu rfl
        · exact hpair (Or.inl ⟨rfl, rfl⟩)
        · exact hpair (Or.inr ⟨rfl, rfl⟩)
        · exact hcu rfl
      · rintro ⟨hcu, hne⟩
        refine ⟨hcu, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hne ⟨by simp, by simp⟩)
    (fun u v => by
      have hu := degree_triGraphDel_add hxy u
      have hv := degree_triGraphDel_add hxy v
      dsimp only []
      simp only [decide_eq_true_eq]
      omega)]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨i, bi⟩ := p
  obtain ⟨j, bj⟩ := q
  cases bi <;> cases bj
  · rw [hfalse i, hfalse j]; simp
  · rw [hfalse i, htrue j]; simp
  · rw [htrue i, hfalse j]; simp
  · rw [htrue i, htrue j]; simp

/-- 尺寸 `(t,t,t+1)` 的排列删一条边：重复度边数为 `t^2` 或 `t^2+3`。 -/
theorem repCount_triGraphDel_balanced_one {t : ℕ} (ht : 2 ≤ t)
    {c : Fin n → Fin 3} {x y : Fin n} (hxy : c x ≠ c y)
    (hsizes : (psize c 0, psize c 1, psize c 2) = (t, t, t + 1) ∨
              (psize c 0, psize c 1, psize c 2) = (t, t + 1, t) ∨
              (psize c 0, psize c 1, psize c 2) = (t + 1, t, t)) :
    repCount (triGraphDel c x y) = t ^ 2 ∨
    repCount (triGraphDel c x y) = t ^ 2 + 3 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  simp only [Prod.mk.injEq] at hsizes
  have hkey : repOrdered (triGraphDel c x y) = 2 * (s + 2) ^ 2 ∨
      repOrdered (triGraphDel c x y) = 2 * ((s + 2) ^ 2 + 3) := by
    rcases hsizes with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      rcases hcases (c x) with hcx | hcx | hcx <;>
      rcases hcases (c y) with hcy | hcy | hcy <;>
      first
        | (exfalso; rw [hcx, hcy] at hxy; exact hxy rfl)
        | (rw [repOrdered_triGraphDel hxy]
           simp only [Fintype.sum_prod_type, Fin.sum_univ_three,
             Fintype.sum_bool]
           simp (decide := true) [h0, h1, h2, hcx, hcy]
           first | (left; ring_nf; done) | (right; ring_nf; done))
  rcases hkey with h | h
  · left
    unfold repCount
    rw [h]
    omega
  · right
    unfold repCount
    rw [h]
    omega

/-- 尺寸 `(t,t,t+1)`、删小色类与大色类之间的边：重复度边数为 `t^2`。 -/
theorem repCount_triGraphDel_one_small_large {t : ℕ} (ht : 2 ≤ t)
    {c : Fin n → Fin 3} {x y : Fin n}
    (h0 : psize c 0 = t) (h1 : psize c 1 = t) (h2 : psize c 2 = t + 1)
    (hx : c x = 0) (hy : c y = 2) :
    repCount (triGraphDel c x y) = t ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  have hxy : c x ≠ c y := by rw [hx, hy]; decide
  have hkey : repOrdered (triGraphDel c x y) = 2 * (s + 2) ^ 2 := by
    rw [repOrdered_triGraphDel hxy]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    simp (decide := true) [h0, h1, h2, hx, hy]
    ring
  unfold repCount
  rw [hkey]
  omega

/-- 尺寸 `(t,t+1,t+1)` 的排列删一条边：重复度边数为 `t^2` 或 `t^2+3t+1`。 -/
theorem repCount_triGraphDel_balanced_two {t : ℕ} (ht : 2 ≤ t)
    {c : Fin n → Fin 3} {x y : Fin n} (hxy : c x ≠ c y)
    (hsizes : (psize c 0, psize c 1, psize c 2) = (t, t + 1, t + 1) ∨
              (psize c 0, psize c 1, psize c 2) = (t + 1, t, t + 1) ∨
              (psize c 0, psize c 1, psize c 2) = (t + 1, t + 1, t)) :
    repCount (triGraphDel c x y) = t ^ 2 ∨
    repCount (triGraphDel c x y) = t ^ 2 + 3 * t + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  simp only [Prod.mk.injEq] at hsizes
  have hkey : repOrdered (triGraphDel c x y) = 2 * (s + 2) ^ 2 ∨
      repOrdered (triGraphDel c x y)
        = 2 * ((s + 2) ^ 2 + 3 * (s + 2) + 1) := by
    rcases hsizes with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      rcases hcases (c x) with hcx | hcx | hcx <;>
      rcases hcases (c y) with hcy | hcy | hcy <;>
      first
        | (exfalso; rw [hcx, hcy] at hxy; exact hxy rfl)
        | (rw [repOrdered_triGraphDel hxy]
           simp only [Fintype.sum_prod_type, Fin.sum_univ_three,
             Fintype.sum_bool]
           simp (decide := true) [h0, h1, h2, hcx, hcy]
           first | (left; ring_nf; done) | (right; ring_nf; done))
  rcases hkey with h | h
  · left
    unfold repCount
    rw [h]
    omega
  · right
    unfold repCount
    rw [h]
    omega

/-- 尺寸 `(t,t+1,t+1)`、删两个大色类之间的边：重复度边数为 `t^2`。 -/
theorem repCount_triGraphDel_two_large_large {t : ℕ} (ht : 2 ≤ t)
    {c : Fin n → Fin 3} {x y : Fin n}
    (h0 : psize c 0 = t) (h1 : psize c 1 = t + 1) (h2 : psize c 2 = t + 1)
    (hx : c x = 1) (hy : c y = 2) :
    repCount (triGraphDel c x y) = t ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  have hxy : c x ≠ c y := by rw [hx, hy]; decide
  have hkey : repOrdered (triGraphDel c x y) = 2 * (s + 2) ^ 2 := by
    rw [repOrdered_triGraphDel hxy]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    simp (decide := true) [h0, h1, h2, hx, hy]
    ring
  unfold repCount
  rw [hkey]
  omega

end AlbertsonTuran

end
