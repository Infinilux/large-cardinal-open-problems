/-
  网格概率度量维数 Proof II：矩阵计数。
  E = 无空行列矩阵生成多项式（容斥）；
  I = 直和不可分解矩阵生成多项式（首块分解 + 递推唯一性）；
  H = 无同序/逆序切矩阵生成多项式（列反转 + 两切不共存）。
-/
import GpdDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Abel

open Finset Polynomial
open scoped Classical

namespace Gpd

/-- 幂集生成多项式。 -/
private lemma gen_powerset {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ M ∈ S.powerset, (X : Polynomial ℤ) ^ M.card = (1 + X) ^ S.card := by
  have h := Finset.prod_add (fun _ => (X : Polynomial ℤ)) (fun _ => 1) S
  simp only [Finset.prod_const, one_pow, mul_one] at h
  rw [← h]; congr 1; ring

/-- 交错和：非空集上为 0。 -/
private lemma alt_powerset {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ A ∈ S.powerset, (-1 : Polynomial ℤ) ^ A.card = if S = ∅ then 1 else 0 := by
  have h := Finset.prod_add (fun _ => (-1 : Polynomial ℤ)) (fun _ => 1) S
  simp only [Finset.prod_const, one_pow, mul_one] at h
  rw [← h]
  by_cases hS : S = ∅
  · simp [hS]
  · rw [if_neg hS]
    have hpos : 0 < S.card :=
      Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hS)
    rw [show (-1 : Polynomial ℤ) + 1 = 0 by norm_num,
      zero_pow (by omega : S.card ≠ 0)]

/-- 按基数分组幂集求和。 -/
private lemma sum_powerset_card {α : Type*} [Fintype α] [DecidableEq α]
    (F : ℕ → Polynomial ℤ) :
    ∑ A ∈ (univ : Finset α).powerset, F A.card
      = ∑ k ∈ range (Fintype.card α + 1),
          C (Nat.choose (Fintype.card α) k : ℤ) * F k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := range (Fintype.card α + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    have hfil : ((univ : Finset α).powerset).filter (fun A => A.card = k)
        = powersetCard k (univ : Finset α) := by
      ext A; simp [mem_powersetCard, and_comm]
    have hconst : ∀ A ∈ powersetCard k (univ : Finset α), F A.card = F k :=
      fun A hA => by rw [(mem_powersetCard.mp hA).2]
    rw [hfil, Finset.sum_congr rfl hconst, Finset.sum_const, card_powersetCard,
      card_univ, nsmul_eq_mul, Polynomial.C_eq_natCast]
  · intro A hA
    simp only [mem_powerset, subset_univ, true_and] at hA
    simp only [mem_range]
    have := Finset.card_le_card (Finset.subset_univ A)
    simp at this ⊢; omega

/-- genPoly 的指示函数形式。 -/
private lemma gen_filter_ite {α : Type*} [DecidableEq α] [Fintype α]
    (P : Finset α → Prop) :
    genPoly (univ.filter P) = ∑ M : Finset α, if P M then X ^ M.card else 0 := by
  rw [genPoly, Finset.sum_filter]

/-- E 数无空行列矩阵（容斥）。 -/
theorem Epoly_eq_gen (r s : ℕ) :
    Epoly r s
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => noEmpty M)) := by
  classical
  set ER : Finset (Fin r × Fin s) → Finset (Fin r) :=
    fun M => univ.filter (fun i => ∀ j, (i, j) ∉ M) with hER
  set EC : Finset (Fin r × Fin s) → Finset (Fin s) :=
    fun M => univ.filter (fun j => ∀ i, (i, j) ∉ M) with hEC
  have key : (∑ A ∈ (univ : Finset (Fin r)).powerset,
        ∑ B ∈ (univ : Finset (Fin s)).powerset,
          (-1 : Polynomial ℤ) ^ (A.card + B.card)
            * (1 + X) ^ ((r - A.card) * (s - B.card)))
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => noEmpty M)) := by
    have hcard : ∀ A : Finset (Fin r), ∀ B : Finset (Fin s),
        (univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)).card
          = (r - A.card) * (s - B.card) := by
      intro A B
      have hfil : univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)
          = (univ \ A) ×ˢ (univ \ B) := by
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_product, mem_sdiff]
      rw [hfil, card_product, card_sdiff_of_subset (subset_univ A),
        card_sdiff_of_subset (subset_univ B), card_univ, card_univ,
        Fintype.card_fin, Fintype.card_fin]
    calc (∑ A ∈ (univ : Finset (Fin r)).powerset,
          ∑ B ∈ (univ : Finset (Fin s)).powerset,
            (-1 : Polynomial ℤ) ^ (A.card + B.card)
              * (1 + X) ^ ((r - A.card) * (s - B.card)))
        = ∑ A ∈ (univ : Finset (Fin r)).powerset,
            ∑ B ∈ (univ : Finset (Fin s)).powerset,
              ∑ M ∈ (univ.filter
                  (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)).powerset,
                (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card := by
          apply Finset.sum_congr rfl; intro A _
          apply Finset.sum_congr rfl; intro B _
          rw [← hcard A B, ← gen_powerset, Finset.mul_sum]
      _ = ∑ A ∈ (univ : Finset (Fin r)).powerset,
            ∑ B ∈ (univ : Finset (Fin s)).powerset,
              ∑ M : Finset (Fin r × Fin s),
                if M ⊆ univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)
                  then (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card
                  else 0 := by
          apply Finset.sum_congr rfl; intro A _
          apply Finset.sum_congr rfl; intro B _
          rw [← Finset.sum_filter]
          congr 1
          ext M; simp [mem_powerset]
      _ = ∑ M : Finset (Fin r × Fin s),
            ∑ A ∈ (univ : Finset (Fin r)).powerset,
              ∑ B ∈ (univ : Finset (Fin s)).powerset,
                if M ⊆ univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)
                  then (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card
                  else 0 := by
          conv_lhs =>
            arg 2
            ext A
            rw [Finset.sum_comm]
          exact Finset.sum_comm
      _ = ∑ M : Finset (Fin r × Fin s),
            (∑ A ∈ (ER M).powerset, (-1 : Polynomial ℤ) ^ A.card)
              * (∑ B ∈ (EC M).powerset, (-1 : Polynomial ℤ) ^ B.card)
              * X ^ M.card := by
          apply Finset.sum_congr rfl; intro M _
          have hcond : ∀ A : Finset (Fin r), ∀ B : Finset (Fin s),
              (M ⊆ univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B))
                ↔ A ⊆ ER M ∧ B ⊆ EC M := by
            intro A B
            constructor
            · intro hM
              constructor
              · intro i hi
                simp only [hER, mem_filter, mem_univ, true_and]
                intro j hij
                have h := hM hij
                simp only [mem_filter, mem_univ, true_and] at h
                exact h.1 hi
              · intro j hj
                simp only [hEC, mem_filter, mem_univ, true_and]
                intro i hij
                have h := hM hij
                simp only [mem_filter, mem_univ, true_and] at h
                exact h.2 hj
            · rintro ⟨hA, hB⟩ p hp
              simp only [mem_filter, mem_univ, true_and]
              constructor
              · intro hpA
                have h := hA hpA
                simp only [hER, mem_filter, mem_univ, true_and] at h
                exact h p.2 (by simpa using hp)
              · intro hpB
                have h := hB hpB
                simp only [hEC, mem_filter, mem_univ, true_and] at h
                exact h p.1 (by simpa using hp)
          have step1 : (∑ A ∈ (univ : Finset (Fin r)).powerset,
                ∑ B ∈ (univ : Finset (Fin s)).powerset,
                  if M ⊆ univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)
                    then (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card
                    else 0)
              = ∑ A ∈ (ER M).powerset, ∑ B ∈ (EC M).powerset,
                  (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card := by
            have e1 : ∀ A : Finset (Fin r),
                (∑ B ∈ (univ : Finset (Fin s)).powerset,
                  if M ⊆ univ.filter (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B)
                    then (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card
                    else 0)
                = if A ⊆ ER M then
                    ∑ B ∈ (EC M).powerset,
                      (-1 : Polynomial ℤ) ^ (A.card + B.card) * X ^ M.card
                    else 0 := by
              intro A
              by_cases hA : A ⊆ ER M
              · rw [if_pos hA, ← Finset.sum_filter]
                have hfil : (univ.powerset).filter
                      (fun B => M ⊆ univ.filter
                        (fun p : Fin r × Fin s => p.1 ∉ A ∧ p.2 ∉ B))
                    = (EC M).powerset := by
                  ext B
                  simp only [mem_filter, mem_powerset, subset_univ, true_and]
                  rw [hcond A B]
                  simp [hA]
                rw [hfil]
              · rw [if_neg hA]
                apply Finset.sum_eq_zero; intro B _
                rw [if_neg]
                intro hM
                exact hA ((hcond A B).1 hM).1
            rw [Finset.sum_congr rfl (fun A _ => e1 A), ← Finset.sum_filter]
            have hfil : (univ.powerset).filter (fun A => A ⊆ ER M)
                = (ER M).powerset := by
              ext A; simp [mem_powerset]
            rw [hfil]
          rw [step1, Finset.sum_mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro B _
          rw [pow_add]
      _ = ∑ M : Finset (Fin r × Fin s),
            if noEmpty M then X ^ M.card else 0 := by
          apply Finset.sum_congr rfl; intro M _
          rw [alt_powerset, alt_powerset]
          have hERiff : ER M = ∅ ↔ ∀ i, ∃ j, (i, j) ∈ M := by
            constructor
            · intro h i
              by_contra hc
              push_neg at hc
              have hmem : i ∈ ER M := by
                simp only [hER, mem_filter, mem_univ, true_and]; exact hc
              rw [h] at hmem; simp at hmem
            · intro h
              ext i
              simp only [hER, mem_filter, mem_univ, true_and, notMem_empty,
                iff_false]
              simp only [not_forall, not_not]; exact h i
          have hECiff : EC M = ∅ ↔ ∀ j, ∃ i, (i, j) ∈ M := by
            constructor
            · intro h j
              by_contra hc
              push_neg at hc
              have hmem : j ∈ EC M := by
                simp only [hEC, mem_filter, mem_univ, true_and]; exact hc
              rw [h] at hmem; simp at hmem
            · intro h
              ext j
              simp only [hEC, mem_filter, mem_univ, true_and, notMem_empty,
                iff_false]
              simp only [not_forall, not_not]; exact h j
          by_cases hM : noEmpty M
          · rw [if_pos hM, if_pos (hERiff.2 hM.1), if_pos (hECiff.2 hM.2)]
            simp
          · rw [if_neg hM]
            have hne : ER M ≠ ∅ ∨ EC M ≠ ∅ := by
              by_contra hc
              push_neg at hc
              exact hM ⟨hERiff.1 hc.1, hECiff.1 hc.2⟩
            rcases hne with h | h <;> simp [h]
      _ = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => noEmpty M)) :=
          (gen_filter_ite _).symm
  rw [← key]
  have grp : (∑ A ∈ (univ : Finset (Fin r)).powerset,
        ∑ B ∈ (univ : Finset (Fin s)).powerset,
          (-1 : Polynomial ℤ) ^ (A.card + B.card)
            * (1 + X) ^ ((r - A.card) * (s - B.card)))
      = ∑ a ∈ range (r + 1), C (Nat.choose r a : ℤ)
          * ∑ b ∈ range (s + 1), C (Nat.choose s b : ℤ)
            * ((-1 : Polynomial ℤ) ^ (a + b) * (1 + X) ^ ((r - a) * (s - b))) := by
    set F : ℕ → Polynomial ℤ := fun a =>
      ∑ B ∈ (univ : Finset (Fin s)).powerset,
        (-1 : Polynomial ℤ) ^ (a + B.card) * (1 + X) ^ ((r - a) * (s - B.card))
      with hF
    have h1 : (∑ A ∈ (univ : Finset (Fin r)).powerset,
          ∑ B ∈ (univ : Finset (Fin s)).powerset,
            (-1 : Polynomial ℤ) ^ (A.card + B.card)
              * (1 + X) ^ ((r - A.card) * (s - B.card)))
        = ∑ A ∈ (univ : Finset (Fin r)).powerset, F A.card := rfl
    rw [h1, sum_powerset_card F]
    simp only [Fintype.card_fin, hF]
    apply Finset.sum_congr rfl; intro a _
    congr 1
    set G : ℕ → Polynomial ℤ := fun b =>
      (-1 : Polynomial ℤ) ^ (a + b) * (1 + X) ^ ((r - a) * (s - b)) with hG
    have h2 : (∑ B ∈ (univ : Finset (Fin s)).powerset,
          (-1 : Polynomial ℤ) ^ (a + B.card) * (1 + X) ^ ((r - a) * (s - B.card)))
        = ∑ B ∈ (univ : Finset (Fin s)).powerset, G B.card := rfl
    rw [h2, sum_powerset_card G]
    simp only [Fintype.card_fin, hG]
  rw [grp]
  unfold Epoly
  rw [← Finset.sum_range_reflect (fun a => C (Nat.choose r a : ℤ)
    * ∑ b ∈ range (s + 1), C (Nat.choose s b : ℤ)
      * ((-1 : Polynomial ℤ) ^ (a + b) * (1 + X) ^ ((r - a) * (s - b)))) (r + 1)]
  apply Finset.sum_congr rfl; intro u hu
  rw [mem_range] at hu
  have hur : u ≤ r := by omega
  rw [← Finset.sum_range_reflect (fun b => C (Nat.choose s b : ℤ)
      * ((-1 : Polynomial ℤ) ^ (r + 1 - 1 - u + b)
        * (1 + X) ^ ((r - (r + 1 - 1 - u)) * (s - b)))) (s + 1),
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v hv
  rw [mem_range] at hv
  have hvs : v ≤ s := by omega
  have e1 : r + 1 - 1 - u = r - u := by omega
  have e2 : s + 1 - 1 - v = s - v := by omega
  rw [e1, e2, Nat.choose_symm hur, Nat.choose_symm hvs,
    Nat.sub_sub_self hur, Nat.sub_sub_self hvs, map_mul, map_mul, map_pow]
  simp only [map_neg, map_one]
  ring


/-! ## 首块分解 -/

/-- 同序切的打包形式。 -/
private def cutProp {r s : ℕ} (M : Finset (Fin r × Fin s)) (a b : ℕ) : Prop :=
  0 < a ∧ a < r ∧ 0 < b ∧ b < s ∧
    ∀ p ∈ M, (p.1.val < a ∧ p.2.val < b) ∨ (a ≤ p.1.val ∧ b ≤ p.2.val)

/-- 取第一坐标最小的同序切。 -/
private lemma exists_first_cut {r s : ℕ} {M : Finset (Fin r × Fin s)}
    (h : sameCut M) :
    ∃ a b, cutProp M a b ∧ ∀ a' b', cutProp M a' b' → a ≤ a' := by
  obtain ⟨a, b, ha0, har, hb0, hbs, hcut⟩ := h
  have hex : ∃ a, ∃ b, cutProp M a b := ⟨a, b, ha0, har, hb0, hbs, hcut⟩
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  exact ⟨b, hb, fun a' b' h' => Nat.find_min' hex ⟨b', h'⟩⟩

private noncomputable def fcA {r s : ℕ} (M : Finset (Fin r × Fin s))
    (h : sameCut M) : ℕ := Classical.choose (exists_first_cut h)

private noncomputable def fcB {r s : ℕ} (M : Finset (Fin r × Fin s))
    (h : sameCut M) : ℕ :=
  Classical.choose (Classical.choose_spec (exists_first_cut h))

private lemma fc_spec {r s : ℕ} {M : Finset (Fin r × Fin s)} (h : sameCut M) :
    cutProp M (fcA M h) (fcB M h)
      ∧ ∀ a' b', cutProp M a' b' → fcA M h ≤ a' :=
  Classical.choose_spec (Classical.choose_spec (exists_first_cut h))

/-- 左上块嵌入。 -/
private def embL {r s a b : ℕ} (ha : a ≤ r) (hb : b ≤ s) :
    Fin a × Fin b → Fin r × Fin s :=
  fun p => (⟨p.1.val, lt_of_lt_of_le p.1.isLt ha⟩,
    ⟨p.2.val, lt_of_lt_of_le p.2.isLt hb⟩)

/-- 右下块嵌入。 -/
private def embR {r s a b : ℕ} (ha : a ≤ r) (hb : b ≤ s) :
    Fin (r - a) × Fin (s - b) → Fin r × Fin s :=
  fun p => (⟨a + p.1.val, by have h := p.1.isLt; omega⟩,
    ⟨b + p.2.val, by have h := p.2.isLt; omega⟩)

private lemma embL_inj {r s a b : ℕ} {ha : a ≤ r} {hb : b ≤ s} :
    Function.Injective (embL ha hb) := by
  intro p q h
  have h1 : p.1.val = q.1.val := congrArg (fun x => x.1.val) h
  have h2 : p.2.val = q.2.val := congrArg (fun x => x.2.val) h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma embR_inj {r s a b : ℕ} {ha : a ≤ r} {hb : b ≤ s} :
    Function.Injective (embR ha hb) := by
  intro p q h
  have h1 : a + p.1.val = a + q.1.val := congrArg (fun x => x.1.val) h
  have h2 : b + p.2.val = b + q.2.val := congrArg (fun x => x.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- 分块类型：切位置与两块。 -/
private abbrev Block (r s : ℕ) :=
  Σ p : ℕ × ℕ, Finset (Fin p.1 × Fin p.2)
    × Finset (Fin (r - p.1) × Fin (s - p.2))

/-- 首块分解的分块集合。 -/
private noncomputable def blockFinset (r s : ℕ) : Finset (Block r s) :=
  ((range r ×ˢ range s).filter (fun p => 0 < p.1 ∧ 0 < p.2)).sigma
    (fun p => (univ.filter (fun N : Finset (Fin p.1 × Fin p.2) => indecomp N))
      ×ˢ (univ.filter
        (fun N : Finset (Fin (r - p.1) × Fin (s - p.2)) => noEmpty N)))

/-- 按首切拆分。 -/
private noncomputable def splitMat {r s : ℕ} (M : Finset (Fin r × Fin s))
    (h : sameCut M) : Block r s :=
  ⟨(fcA M h, fcB M h),
    (@Finset.filter _ (fun p => p.1.val < fcA M h ∧ p.2.val < fcB M h)
      (Classical.decPred _) M).preimage
      (embL (le_of_lt (fc_spec h).1.2.1) (le_of_lt (fc_spec h).1.2.2.2.1))
      embL_inj.injOn,
    (@Finset.filter _ (fun p => fcA M h ≤ p.1.val ∧ fcB M h ≤ p.2.val)
      (Classical.decPred _) M).preimage
      (embR (le_of_lt (fc_spec h).1.2.1) (le_of_lt (fc_spec h).1.2.2.2.1))
      embR_inj.injOn⟩

/-- 两块直和拼回。 -/
private def joinMat {r s : ℕ} (x : Block r s) (hx : x.1.1 ≤ r ∧ x.1.2 ≤ s) :
    Finset (Fin r × Fin s) :=
  x.2.1.image (embL hx.1 hx.2) ∪ x.2.2.image (embR hx.1 hx.2)

/-- 拆分所得首块不可分解、余块无空行列。 -/
private lemma split_props {r s a b : ℕ} {M : Finset (Fin r × Fin s)}
    (hM : noEmpty M) (hcut : cutProp M a b)
    (hmin : ∀ a' b', cutProp M a' b' → a ≤ a') (ha : a ≤ r) (hb : b ≤ s) :
    indecomp ((@Finset.filter _ (fun p => p.1.val < a ∧ p.2.val < b) (Classical.decPred _) M).preimage
        (embL ha hb) embL_inj.injOn)
      ∧ noEmpty ((@Finset.filter _ (fun p => a ≤ p.1.val ∧ b ≤ p.2.val) (Classical.decPred _) M).preimage
        (embR ha hb) embR_inj.injOn) := by
  obtain ⟨ha0, har, hb0, hbs, hcut'⟩ := hcut
  set N1 := (@Finset.filter _ (fun p => p.1.val < a ∧ p.2.val < b) (Classical.decPred _) M).preimage
    (embL ha hb) embL_inj.injOn with hN1
  set N2 := (@Finset.filter _ (fun p => a ≤ p.1.val ∧ b ≤ p.2.val) (Classical.decPred _) M).preimage
    (embR ha hb) embR_inj.injOn with hN2
  have hN1mem : ∀ q : Fin a × Fin b, q ∈ N1 ↔ embL ha hb q ∈ M := by
    intro q
    simp only [hN1, mem_preimage, mem_filter, embL]
    constructor
    · rintro ⟨h, -, -⟩; exact h
    · intro h; exact ⟨h, q.1.isLt, q.2.isLt⟩
  have hN2mem : ∀ q : Fin (r - a) × Fin (s - b), q ∈ N2 ↔ embR ha hb q ∈ M := by
    intro q
    simp only [hN2, mem_preimage, mem_filter, embR]
    constructor
    · rintro ⟨h, -, -⟩; exact h
    · intro h; exact ⟨h, Nat.le_add_right a q.1.val, Nat.le_add_right b q.2.val⟩
  constructor
  · constructor
    · constructor
      · intro i
        obtain ⟨j, hj⟩ := hM.1 ⟨i.val, lt_of_lt_of_le i.isLt ha⟩
        have hjb : j.val < b := by
          have hi := i.isLt
          rcases hcut' _ hj with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · dsimp only at h; omega
        refine ⟨⟨j.val, hjb⟩, ?_⟩
        rw [hN1mem]
        exact hj
      · intro j
        obtain ⟨i, hi⟩ := hM.2 ⟨j.val, lt_of_lt_of_le j.isLt hb⟩
        have hia : i.val < a := by
          have hj := j.isLt
          rcases hcut' _ hi with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · dsimp only at h; omega
        refine ⟨⟨i.val, hia⟩, ?_⟩
        rw [hN1mem]
        exact hi
    · rintro ⟨a', b', ha'0, ha'a, hb'0, hb'b, hcut''⟩
      have hle := hmin a' b' ⟨ha'0, lt_trans ha'a har, hb'0, lt_trans hb'b hbs, ?_⟩
      · omega
      · intro p hp
        rcases hcut' p hp with ⟨hpa, hpb⟩ | ⟨hpa, hpb⟩
        · have hq : (⟨p.1.val, hpa⟩, ⟨p.2.val, hpb⟩) ∈ N1 := by
            rw [hN1mem]; exact hp
          exact hcut'' _ hq
        · right; constructor <;> omega
  · constructor
    · intro i
      obtain ⟨j, hj⟩ := hM.1 ⟨a + i.val, by have h := i.isLt; omega⟩
      have hjb : b ≤ j.val := by
        rcases hcut' _ hj with ⟨h, -⟩ | ⟨-, h⟩
        · dsimp only at h; omega
        · exact h
      refine ⟨⟨j.val - b, by have h := j.isLt; omega⟩, ?_⟩
      rw [hN2mem]
      have : embR ha hb (i, ⟨j.val - b, by have h := j.isLt; omega⟩)
          = (⟨a + i.val, by have h := i.isLt; omega⟩, j) := by
        dsimp only [embR]
        refine Prod.ext rfl ?_
        apply Fin.ext
        dsimp only
        omega
      rw [this]; exact hj
    · intro j
      obtain ⟨i, hi⟩ := hM.2 ⟨b + j.val, by have h := j.isLt; omega⟩
      have hia : a ≤ i.val := by
        rcases hcut' _ hi with ⟨-, h⟩ | ⟨h, -⟩
        · dsimp only at h; omega
        · exact h
      refine ⟨⟨i.val - a, by have h := i.isLt; omega⟩, ?_⟩
      rw [hN2mem]
      have : embR ha hb (⟨i.val - a, by have h := i.isLt; omega⟩, j)
          = (i, ⟨b + j.val, by have h := j.isLt; omega⟩) := by
        dsimp only [embR]
        refine Prod.ext ?_ rfl
        apply Fin.ext
        dsimp only
        omega
      rw [this]; exact hi

/-- 直和的无空性、接合切、首切最小性与第二坐标唯一性。 -/
private lemma join_props {r s a b : ℕ} (ha0 : 0 < a) (har : a < r)
    (hb0 : 0 < b) (hbs : b < s)
    {N1 : Finset (Fin a × Fin b)} {N2 : Finset (Fin (r - a) × Fin (s - b))}
    (hN1 : indecomp N1) (hN2 : noEmpty N2) (ha : a ≤ r) (hb : b ≤ s) :
    noEmpty (N1.image (embL ha hb) ∪ N2.image (embR ha hb))
      ∧ cutProp (N1.image (embL ha hb) ∪ N2.image (embR ha hb)) a b
      ∧ (∀ a' b', cutProp (N1.image (embL ha hb) ∪ N2.image (embR ha hb)) a' b'
          → a ≤ a')
      ∧ (∀ b', cutProp (N1.image (embL ha hb) ∪ N2.image (embR ha hb)) a b'
          → b' = b) := by
  set M := N1.image (embL ha hb) ∪ N2.image (embR ha hb) with hMdef
  have hmemL : ∀ q ∈ N1, embL ha hb q ∈ M := fun q hq =>
    mem_union_left _ (mem_image_of_mem _ hq)
  have hmemR : ∀ q ∈ N2, embR ha hb q ∈ M := fun q hq =>
    mem_union_right _ (mem_image_of_mem _ hq)
  have hno : noEmpty M := by
    constructor
    · intro i
      by_cases hi : i.val < a
      · obtain ⟨j, hj⟩ := hN1.1.1 ⟨i.val, hi⟩
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hb⟩, hmemL _ hj⟩
      · obtain ⟨j, hj⟩ := hN2.1 ⟨i.val - a, by have h := i.isLt; omega⟩
        refine ⟨⟨b + j.val, by have h := j.isLt; omega⟩, ?_⟩
        have h := hmemR _ hj
        have heq : embR ha hb (⟨i.val - a, by have h := i.isLt; omega⟩, j)
            = (i, ⟨b + j.val, by have h := j.isLt; omega⟩) := by
          dsimp only [embR]
          refine Prod.ext ?_ rfl
          apply Fin.ext
          dsimp only
          omega
        rwa [heq] at h
    · intro j
      by_cases hj : j.val < b
      · obtain ⟨i, hi⟩ := hN1.1.2 ⟨j.val, hj⟩
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt ha⟩, hmemL _ hi⟩
      · obtain ⟨i, hi⟩ := hN2.2 ⟨j.val - b, by have h := j.isLt; omega⟩
        refine ⟨⟨a + i.val, by have h := i.isLt; omega⟩, ?_⟩
        have h := hmemR _ hi
        have heq : embR ha hb (i, ⟨j.val - b, by have h := j.isLt; omega⟩)
            = (⟨a + i.val, by have h := i.isLt; omega⟩, j) := by
          dsimp only [embR]
          refine Prod.ext rfl ?_
          apply Fin.ext
          dsimp only
          omega
        rwa [heq] at h
  refine ⟨hno, ⟨ha0, har, hb0, hbs, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [hMdef, mem_union, mem_image, mem_image] at hp
    rcases hp with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
    · left; exact ⟨q.1.isLt, q.2.isLt⟩
    · right; exact ⟨Nat.le_add_right a q.1.val, Nat.le_add_right b q.2.val⟩
  · intro a' b' hcut
    obtain ⟨ha'0, ha'r, hb'0, hb's, hcut'⟩ := hcut
    by_contra hlt
    push_neg at hlt
    -- 行 a' 的占据元必在首块，从而 b' < b
    obtain ⟨j, hj⟩ := hno.1 ⟨a', ha'r⟩
    have hjb : j.val < b := by
      have hj' := hj
      rw [hMdef, mem_union, mem_image, mem_image] at hj'
      rcases hj' with ⟨q, -, hq⟩ | ⟨q, -, hq⟩
      · have : j.val = q.2.val := congrArg (fun x => x.2.val) hq.symm
        have := q.2.isLt; omega
      · have : a' = a + q.1.val := congrArg (fun x => x.1.val) hq.symm
        omega
    have hb'b : b' < b := by
      rcases hcut' _ hj with ⟨h, -⟩ | ⟨-, h⟩
      · dsimp only at h; omega
      · dsimp only at h; omega
    -- 限制到首块得其同序切，矛盾
    apply hN1.2
    refine ⟨a', b', ha'0, hlt, hb'0, hb'b, ?_⟩
    intro q hq
    have h := hcut' _ (hmemL q hq)
    exact h
  · intro b' hcut
    obtain ⟨-, -, hb'0, hb's, hcut'⟩ := hcut
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- 列 b' 的占据元在首块，与切 (a,b') 矛盾
      obtain ⟨i, hi⟩ := hno.2 ⟨b', hb's⟩
      have hia : i.val < a := by
        have hi' := hi
        rw [hMdef, mem_union, mem_image, mem_image] at hi'
        rcases hi' with ⟨q, -, hq⟩ | ⟨q, -, hq⟩
        · have : i.val = q.1.val := congrArg (fun x => x.1.val) hq.symm
          have := q.1.isLt; omega
        · have : b' = b + q.2.val := congrArg (fun x => x.2.val) hq.symm
          omega
      rcases hcut' _ hi with ⟨-, h⟩ | ⟨h, -⟩ <;> dsimp only at h <;> omega
    · -- 列 b 的占据元在余块，与切 (a,b') 矛盾
      obtain ⟨i, hi⟩ := hno.2 ⟨b, hbs⟩
      have hia : a ≤ i.val := by
        have hi' := hi
        rw [hMdef, mem_union, mem_image, mem_image] at hi'
        rcases hi' with ⟨q, -, hq⟩ | ⟨q, -, hq⟩
        · have : b = q.2.val := congrArg (fun x => x.2.val) hq.symm
          have := q.2.isLt; omega
        · have : i.val = a + q.1.val := congrArg (fun x => x.1.val) hq.symm
          omega
      rcases hcut' _ hi with ⟨h, -⟩ | ⟨-, h⟩ <;> dsimp only at h <;> omega


/-- 不可分解生成多项式在零维截断。 -/
private noncomputable def fpos (r s : ℕ) : Polynomial ℤ :=
  if r = 0 ∨ s = 0 then 0
  else genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => indecomp M))

private lemma fpos_of_pos {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    fpos r s
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => indecomp M)) :=
  if_neg (by omega)

private lemma Epos_of_pos {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Epos r s = Epoly r s :=
  if_neg (by omega)

private lemma convFull_prod (f g : ℕ → ℕ → Polynomial ℤ) (r s : ℕ) :
    convFull f g r s
      = ∑ p ∈ range (r + 1) ×ˢ range (s + 1), f p.1 p.2 * g (r - p.1) (s - p.2) := by
  unfold convFull
  rw [← Finset.sum_product']

/-- 无空矩阵按有无同序切二分。 -/
private lemma gen_noEmpty_split (r s : ℕ) :
    genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => noEmpty M))
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => indecomp M))
        + genPoly (univ.filter
            (fun M : Finset (Fin r × Fin s) => noEmpty M ∧ sameCut M)) := by
  classical
  unfold genPoly
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro M _
  by_cases hM : noEmpty M <;> by_cases hs : sameCut M <;>
    simp [hM, hs, indecomp]

/-- 分块集合的成员刻画。 -/
private lemma block_bounds {r s : ℕ} {x : Block r s} (hx : x ∈ blockFinset r s) :
    0 < x.1.1 ∧ x.1.1 < r ∧ 0 < x.1.2 ∧ x.1.2 < s
      ∧ indecomp x.2.1 ∧ noEmpty x.2.2 := by
  classical
  unfold blockFinset at hx
  rw [mem_sigma] at hx
  obtain ⟨hp, hx2⟩ := hx
  simp only [mem_filter, mem_product, mem_range] at hp
  rw [mem_product] at hx2
  simp only [mem_filter, mem_univ, true_and] at hx2
  exact ⟨hp.2.1, hp.1.1, hp.2.2, hp.1.2, hx2.1, hx2.2⟩

/-- 卷积展开为分块求和。 -/
private lemma conv_fpos_Epos (r s : ℕ) :
    convFull fpos Epos r s
      = ∑ x ∈ blockFinset r s, X ^ (x.2.1.card + x.2.2.card) := by
  classical
  have hR : (∑ x ∈ blockFinset r s, X ^ (x.2.1.card + x.2.2.card))
      = ∑ p ∈ (range r ×ˢ range s).filter (fun p => 0 < p.1 ∧ 0 < p.2),
          genPoly (univ.filter (fun N : Finset (Fin p.1 × Fin p.2) => indecomp N))
            * genPoly (univ.filter
                (fun N : Finset (Fin (r - p.1) × Fin (s - p.2)) => noEmpty N)) := by
    unfold blockFinset
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_product]
    unfold genPoly
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro N1 _
    apply Finset.sum_congr rfl; intro N2 _
    rw [pow_add]
  rw [hR, convFull_prod]
  trans ∑ p ∈ (range r ×ˢ range s).filter (fun p => 0 < p.1 ∧ 0 < p.2),
      fpos p.1 p.2 * Epos (r - p.1) (s - p.2)
  · refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp ⊢
      constructor <;> omega
    · intro p hp hpnot
      simp only [mem_product, mem_range] at hp
      simp only [mem_filter, mem_product, mem_range] at hpnot
      by_cases h1 : p.1 = 0 ∨ p.2 = 0
      · unfold fpos; rw [if_pos h1, zero_mul]
      · have h2 : p.1 = r ∨ p.2 = s := by omega
        unfold Epos
        have h0 : r - p.1 = 0 ∨ s - p.2 = 0 := by
          rcases h2 with h | h
          · left; omega
          · right; omega
        rw [if_pos h0, mul_zero]
  · apply Finset.sum_congr rfl; intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    rw [fpos_of_pos (by omega) (by omega),
      Epos_of_pos (by omega) (by omega), Epoly_eq_gen]

/-- 直和的基数。 -/
private lemma card_join {r s a b : ℕ}
    {N1 : Finset (Fin a × Fin b)} {N2 : Finset (Fin (r - a) × Fin (s - b))}
    (ha : a ≤ r) (hb : b ≤ s) :
    (N1.image (embL ha hb) ∪ N2.image (embR ha hb)).card
      = N1.card + N2.card := by
  rw [Finset.card_union_eq_card_add_card.mpr ?_,
    card_image_of_injective _ embL_inj, card_image_of_injective _ embR_inj]
  rw [Finset.disjoint_left]
  rintro p hp1 hp2
  rw [mem_image] at hp1 hp2
  obtain ⟨q, -, rfl⟩ := hp1
  obtain ⟨q', -, hq'⟩ := hp2
  have h := congrArg (fun x => x.1.val) hq'
  dsimp only [embL, embR] at h
  have := q.1.isLt
  omega

/-- 拆分后拼回原矩阵。 -/
private lemma join_split {r s : ℕ} {M : Finset (Fin r × Fin s)}
    (h : sameCut M) (hx : (splitMat M h).1.1 ≤ r ∧ (splitMat M h).1.2 ≤ s) :
    joinMat (splitMat M h) hx = M := by
  classical
  obtain ⟨⟨ha0, har, hb0, hbs, hcut⟩, -⟩ := fc_spec h
  have hL : ∀ (ha : fcA M h ≤ r) (hb : fcB M h ≤ s),
      ((@Finset.filter _ (fun p => p.1.val < fcA M h ∧ p.2.val < fcB M h) (Classical.decPred _) M).preimage
          (embL ha hb) embL_inj.injOn).image (embL ha hb)
        = @Finset.filter _ (fun p => p.1.val < fcA M h ∧ p.2.val < fcB M h) (Classical.decPred _) M := by
    intro ha hb
    ext p
    simp only [mem_image, mem_preimage, mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, -, -⟩, rfl⟩
      exact ⟨hq, q.1.isLt, q.2.isLt⟩
    · rintro ⟨hp, hpa, hpb⟩
      exact ⟨(⟨p.1.val, hpa⟩, ⟨p.2.val, hpb⟩), ⟨hp, hpa, hpb⟩, rfl⟩
  have hR : ∀ (ha : fcA M h ≤ r) (hb : fcB M h ≤ s),
      ((@Finset.filter _ (fun p => fcA M h ≤ p.1.val ∧ fcB M h ≤ p.2.val) (Classical.decPred _) M).preimage
          (embR ha hb) embR_inj.injOn).image (embR ha hb)
        = @Finset.filter _ (fun p => fcA M h ≤ p.1.val ∧ fcB M h ≤ p.2.val) (Classical.decPred _) M := by
    intro ha hb
    ext p
    simp only [mem_image, mem_preimage, mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, -, -⟩, rfl⟩
      exact ⟨hq, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · rintro ⟨hp, hpa, hpb⟩
      set q : Fin (r - fcA M h) × Fin (s - fcB M h) :=
        (⟨p.1.val - fcA M h, by have h := p.1.isLt; omega⟩,
          ⟨p.2.val - fcB M h, by have h := p.2.isLt; omega⟩) with hq
      have hq1 : q.1.val = p.1.val - fcA M h := rfl
      have hq2 : q.2.val = p.2.val - fcB M h := rfl
      have heq : embR ha hb q = p := by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only [embR] <;> omega
      exact ⟨q, by rw [heq]; exact ⟨hp, hpa, hpb⟩, heq⟩
  have hunion : joinMat (splitMat M h) hx
      = @Finset.filter _ (fun p => p.1.val < fcA M h ∧ p.2.val < fcB M h) (Classical.decPred _) M
        ∪ @Finset.filter _ (fun p => fcA M h ≤ p.1.val ∧ fcB M h ≤ p.2.val) (Classical.decPred _) M := by
    dsimp only [joinMat, splitMat]
    rw [hL, hR]
  rw [hunion]
  ext p
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨hp, -⟩ | ⟨hp, -⟩) <;> exact hp
  · intro hp
    rcases hcut p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨hp, h1, h2⟩
    · right; exact ⟨hp, h1, h2⟩

/-- 拼合后按首切拆分恢复两块。 -/
private lemma split_join {r s : ℕ} {x : Block r s} (hx : x ∈ blockFinset r s)
    (hxle : x.1.1 ≤ r ∧ x.1.2 ≤ s) (hcut : sameCut (joinMat x hxle)) :
    splitMat (joinMat x hxle) hcut = x := by
  classical
  obtain ⟨ha0, har, hb0, hbs, hN1, hN2⟩ := block_bounds hx
  obtain ⟨⟨a, b⟩, N1, N2⟩ := x
  have hprops := join_props ha0 har hb0 hbs hN1 hN2 hxle.1 hxle.2
  have hfcA : fcA (joinMat ⟨(a, b), N1, N2⟩ hxle) hcut = a := by
    apply le_antisymm
    · exact (fc_spec hcut).2 a b hprops.2.1
    · exact hprops.2.2.1 _ _ (fc_spec hcut).1
  have hfcB : fcB (joinMat ⟨(a, b), N1, N2⟩ hxle) hcut = b := by
    apply hprops.2.2.2
    have h := (fc_spec hcut).1
    rw [hfcA] at h
    exact h
  have hN1' : ∀ (ha : a ≤ r) (hb : b ≤ s),
      (@Finset.filter _ (fun p => p.1.val < a ∧ p.2.val < b)
          (Classical.decPred _) (joinMat ⟨(a, b), N1, N2⟩ hxle)).preimage
        (embL ha hb) embL_inj.injOn = N1 := by
    intro ha hb
    have hfil : @Finset.filter _ (fun p => p.1.val < a ∧ p.2.val < b)
          (Classical.decPred _) (joinMat ⟨(a, b), N1, N2⟩ hxle)
        = N1.image (embL ha hb) := by
      ext p
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hp, hpa, hpb⟩
        have hp' : p ∈ N1.image (embL hxle.1 hxle.2)
            ∪ N2.image (embR hxle.1 hxle.2) := hp
        rw [mem_union, mem_image, mem_image] at hp'
        rcases hp' with ⟨q, hq, hq'⟩ | ⟨q, -, hq'⟩
        · exact ⟨q, hq, hq'⟩
        · have h := congrArg (fun x => x.1.val) hq'
          dsimp only [embR] at h
          omega
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_union_left _ (mem_image_of_mem _ hq), q.1.isLt, q.2.isLt⟩
    rw [hfil]
    ext q
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨q', hq', h⟩
      have hqq : q' = q := embL_inj h
      subst hqq; exact hq'
    · intro hq
      exact ⟨q, hq, rfl⟩
  have hN2' : ∀ (ha : a ≤ r) (hb : b ≤ s),
      (@Finset.filter _ (fun p => a ≤ p.1.val ∧ b ≤ p.2.val)
          (Classical.decPred _) (joinMat ⟨(a, b), N1, N2⟩ hxle)).preimage
        (embR ha hb) embR_inj.injOn = N2 := by
    intro ha hb
    have hfil : @Finset.filter _ (fun p => a ≤ p.1.val ∧ b ≤ p.2.val)
          (Classical.decPred _) (joinMat ⟨(a, b), N1, N2⟩ hxle)
        = N2.image (embR ha hb) := by
      ext p
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hp, hpa, hpb⟩
        have hp' : p ∈ N1.image (embL hxle.1 hxle.2)
            ∪ N2.image (embR hxle.1 hxle.2) := hp
        rw [mem_union, mem_image, mem_image] at hp'
        rcases hp' with ⟨q, -, hq'⟩ | ⟨q, hq, hq'⟩
        · have h := congrArg (fun x => x.1.val) hq'
          dsimp only [embL] at h
          have := q.1.isLt
          omega
        · exact ⟨q, hq, hq'⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_union_right _ (mem_image_of_mem _ hq),
          Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    rw [hfil]
    ext q
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨q', hq', h⟩
      have hqq : q' = q := embR_inj h
      subst hqq; exact hq'
    · intro hq
      exact ⟨q, hq, rfl⟩
  refine Sigma.ext (Prod.ext hfcA hfcB) ?_
  dsimp only [splitMat]
  convert heq_of_eq (congrArg₂ Prod.mk (hN1' (le_of_lt har) (le_of_lt hbs))
    (hN2' (le_of_lt har) (le_of_lt hbs))) using 1
  all_goals congr <;> simp only [hfcA, hfcB]
  all_goals apply proof_irrel_heq

/-- 有同序切的无空矩阵生成多项式 = 分块求和（首块分解双射）。 -/
private lemma gen_sameCut_eq (r s : ℕ) :
    genPoly (univ.filter
        (fun M : Finset (Fin r × Fin s) => noEmpty M ∧ sameCut M))
      = ∑ x ∈ blockFinset r s, X ^ (x.2.1.card + x.2.2.card) := by
  classical
  unfold genPoly
  refine Finset.sum_bij'
    (fun M hM => splitMat M (mem_filter.mp hM).2.2)
    (fun x hx => joinMat x ⟨le_of_lt (block_bounds hx).2.1,
      le_of_lt (block_bounds hx).2.2.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hno, hcut⟩ := (mem_filter.mp hM).2
    obtain ⟨⟨ha0, har, hb0, hbs, -⟩, hmin⟩ := fc_spec hcut
    have hprops := split_props hno (fc_spec hcut).1 hmin
      (le_of_lt har) (le_of_lt hbs)
    unfold blockFinset
    rw [mem_sigma]
    constructor
    · show ((fcA M hcut, fcB M hcut) : ℕ × ℕ) ∈ _
      simp only [mem_filter, mem_product, mem_range]
      exact ⟨⟨har, hbs⟩, ha0, hb0⟩
    · rw [mem_product]
      simp only [mem_filter, mem_univ, true_and]
      exact hprops
  · intro x hx
    obtain ⟨ha0, har, hb0, hbs, hN1, hN2⟩ := block_bounds hx
    have hprops := join_props ha0 har hb0 hbs hN1 hN2
      (le_of_lt har) (le_of_lt hbs)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hprops.1, x.1.1, x.1.2, hprops.2.1⟩
  · intro M hM
    obtain ⟨hno, hcut⟩ := (mem_filter.mp hM).2
    obtain ⟨⟨ha0, har, hb0, hbs, -⟩, -⟩ := fc_spec hcut
    exact join_split hcut ⟨le_of_lt har, le_of_lt hbs⟩
  · intro x hx
    obtain ⟨ha0, har, hb0, hbs, hN1, hN2⟩ := block_bounds hx
    have hprops := join_props ha0 har hb0 hbs hN1 hN2
      (le_of_lt har) (le_of_lt hbs)
    exact split_join hx _ ⟨x.1.1, x.1.2, hprops.2.1⟩
  · intro M hM
    obtain ⟨hno, hcut⟩ := (mem_filter.mp hM).2
    obtain ⟨⟨ha0, har, hb0, hbs, -⟩, -⟩ := fc_spec hcut
    congr 1
    have h := join_split hcut ⟨le_of_lt har, le_of_lt hbs⟩
    have hcard : M.card
        = (splitMat M hcut).2.1.card + (splitMat M hcut).2.2.card := by
      conv_lhs => rw [← h]
      exact card_join _ _
    exact hcard

/-- E 的首块递推。 -/
private lemma E_rec {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Epoly r s = fpos r s + convFull fpos Epos r s := by
  rw [Epoly_eq_gen, gen_noEmpty_split, ← fpos_of_pos hr hs,
    conv_fpos_Epos, gen_sameCut_eq]


/-! ## I 的递推与唯一性 -/

private lemma powConv_succ (k r s : ℕ) :
    powConv (k + 1) r s = convFull (powConv k) Epos r s := rfl

private lemma powConv_eq_zero_of_lt {k r s : ℕ} (h : min r s < k) :
    powConv k r s = 0 := by
  induction k generalizing r s with
  | zero => omega
  | succ k ih =>
    rw [powConv_succ]
    unfold convFull
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b hb
    rw [mem_range] at ha hb
    by_cases hk : min a b < k
    · rw [ih hk, zero_mul]
    · have hE : Epos (r - a) (s - b) = 0 := by
        unfold Epos
        rw [if_pos (by omega)]
      rw [hE, mul_zero]

private lemma powConv_one (r s : ℕ) : powConv 1 r s = Epos r s := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, powConv_succ]
  unfold convFull
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [powConv]
    · intro b _ hb; simp [powConv, hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _
    simp [powConv, ha]
  · simp

private lemma Ipoly_range (a b : ℕ) :
    Ipoly a b
      = ∑ j ∈ range (min a b), (-1 : Polynomial ℤ) ^ j * powConv (j + 1) a b := by
  unfold Ipoly
  have hIcc : Icc 1 (min a b) = Ico 1 (min a b + 1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr
  · simp
  · intro j _
    rw [show 1 + j - 1 = j by omega, show 1 + j = j + 1 by omega]

private lemma Ipoly_range_ext {r s a b : ℕ} (ha : a ≤ r) (hb : b ≤ s) :
    Ipoly a b
      = ∑ j ∈ range (min r s), (-1 : Polynomial ℤ) ^ j * powConv (j + 1) a b := by
  rw [Ipoly_range]
  apply Finset.sum_subset
  · intro j hj
    rw [mem_range] at hj ⊢
    have hmin : min a b ≤ min r s := by omega
    omega
  · intro j _ hjnot
    simp only [mem_range, not_lt] at hjnot
    rw [powConv_eq_zero_of_lt (by omega : min a b < j + 1), mul_zero]

/-- I 满足与 f 相同的递推（望远镜求和）。 -/
private lemma I_rec {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Ipoly r s + convFull Ipoly Epos r s = Epos r s := by
  have hconv : convFull Ipoly Epos r s
      = ∑ j ∈ range (min r s), (-1 : Polynomial ℤ) ^ j * powConv (j + 2) r s := by
    unfold convFull
    have step1 : (∑ a ∈ range (r + 1), ∑ b ∈ range (s + 1),
          Ipoly a b * Epos (r - a) (s - b))
        = ∑ a ∈ range (r + 1), ∑ b ∈ range (s + 1),
            ∑ j ∈ range (min r s),
              ((-1 : Polynomial ℤ) ^ j * powConv (j + 1) a b)
                * Epos (r - a) (s - b) := by
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro b hb
      rw [mem_range] at ha hb
      rw [Ipoly_range_ext (r := r) (s := s) (by omega) (by omega), Finset.sum_mul]
    rw [step1]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [show j + 2 = (j + 1) + 1 from rfl, powConv_succ]
    unfold convFull
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hconv, Ipoly_range, ← Finset.sum_add_distrib]
  have htele : (∑ j ∈ range (min r s),
        ((-1 : Polynomial ℤ) ^ j * powConv (j + 1) r s
          + (-1 : Polynomial ℤ) ^ j * powConv (j + 2) r s))
      = ∑ j ∈ range (min r s),
          ((fun j => (-1 : Polynomial ℤ) ^ j * powConv (j + 1) r s) j
            - (fun j => (-1 : Polynomial ℤ) ^ j * powConv (j + 1) r s) (j + 1)) := by
    apply Finset.sum_congr rfl; intro j _
    dsimp only
    rw [pow_succ]
    ring
  rw [htele, Finset.sum_range_sub']
  show (-1 : Polynomial ℤ) ^ 0 * powConv (0 + 1) r s
      - (-1 : Polynomial ℤ) ^ (min r s) * powConv (min r s + 1) r s
    = Epos r s
  rw [powConv_eq_zero_of_lt (by omega : min r s < min r s + 1), mul_zero,
    sub_zero]
  simp [powConv_one]

/-- I 数直和不可分解矩阵（递推唯一性，对 r+s 强归纳）。 -/
theorem Ipoly_eq_gen {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Ipoly r s
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => indecomp M)) := by
  classical
  have key : ∀ n r s, r + s = n → 1 ≤ r → 1 ≤ s → Ipoly r s = fpos r s := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih r s hsum hr hs
    have hconv : convFull Ipoly Epos r s = convFull fpos Epos r s := by
      unfold convFull
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro b hb
      rw [mem_range] at ha hb
      by_cases hE : a = r ∨ b = s
      · have h0 : Epos (r - a) (s - b) = 0 := by
          unfold Epos
          have h0 : r - a = 0 ∨ s - b = 0 := by
            rcases hE with h | h
            · left; omega
            · right; omega
          rw [if_pos h0]
        rw [h0, mul_zero, mul_zero]
      · by_cases h0 : a = 0 ∨ b = 0
        · have hI : Ipoly a b = 0 := by
            rw [Ipoly_range]
            rcases h0 with h | h <;> simp [h]
          have hf : fpos a b = 0 := if_pos h0
          rw [hI, hf]
        · have hlt : a + b < n := by omega
          rw [ih (a + b) hlt a b rfl (by omega) (by omega)]
    have hE := E_rec hr hs
    have hI := I_rec hr hs
    rw [Epos_of_pos hr hs, hconv] at hI
    have heq : Ipoly r s + convFull fpos Epos r s
        = fpos r s + convFull fpos Epos r s := by rw [hI, hE]
    exact add_right_cancel heq
  rw [key (r + s) r s rfl hr hs, fpos_of_pos hr hs]

/-! ## H：逆序切与列反转 -/

/-- 无空矩阵不能同时有同序切与逆序切（首末列比较）。 -/
private lemma not_both {r s : ℕ} {M : Finset (Fin r × Fin s)}
    (hM : noEmpty M) : ¬ (sameCut M ∧ revCut M) := by
  rintro ⟨⟨a, b, ha0, har, hb0, hbs, hcut⟩, ⟨c, d, hc0, hcr, hd0, hds, hrev⟩⟩
  obtain ⟨i, hi⟩ := hM.2 ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := hM.2 ⟨s - 1, by omega⟩
  have h1 : i.val < a := by
    rcases hcut _ hi with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · dsimp only at h; omega
  have h2 : a ≤ k.val := by
    rcases hcut _ hk with ⟨-, h⟩ | ⟨h, -⟩
    · dsimp only at h; omega
    · exact h
  have h3 : c ≤ i.val := by
    rcases hrev _ hi with ⟨-, h⟩ | ⟨h, -⟩
    · dsimp only at h; omega
    · exact h
  have h4 : k.val < c := by
    rcases hrev _ hk with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · dsimp only at h; omega
  omega

/-- 列反转 j ↦ s-1-j。 -/
private def flipCol {r s : ℕ} : Fin r × Fin s → Fin r × Fin s :=
  fun p => (p.1, ⟨s - 1 - p.2.val, by have h := p.2.isLt; omega⟩)

private lemma flipCol_involutive {r s : ℕ} :
    Function.Involutive (flipCol (r := r) (s := s)) := by
  intro p
  dsimp only [flipCol]
  refine Prod.ext rfl ?_
  apply Fin.ext
  dsimp only
  have h := p.2.isLt
  omega

private lemma image_flipCol_image {r s : ℕ} (M : Finset (Fin r × Fin s)) :
    (M.image flipCol).image flipCol = M := by
  rw [Finset.image_image]
  have hcomp : (flipCol (r := r) (s := s)) ∘ (flipCol (r := r) (s := s)) = id :=
    funext flipCol_involutive
  rw [hcomp, Finset.image_id]

private lemma noEmpty_flipCol {r s : ℕ} {M : Finset (Fin r × Fin s)}
    (h : noEmpty M) : noEmpty (M.image flipCol) := by
  constructor
  · intro i
    obtain ⟨j, hj⟩ := h.1 i
    exact ⟨⟨s - 1 - j.val, by have h := j.isLt; omega⟩,
      mem_image_of_mem _ hj⟩
  · intro j
    obtain ⟨i, hi⟩ := h.2 ⟨s - 1 - j.val, by have h := j.isLt; omega⟩
    refine ⟨i, ?_⟩
    have hmem := mem_image_of_mem flipCol hi
    have heq : flipCol (i, ⟨s - 1 - j.val, by have h := j.isLt; omega⟩)
        = (i, j) := by
      dsimp only [flipCol]
      refine Prod.ext rfl ?_
      apply Fin.ext
      dsimp only
      have h := j.isLt
      omega
    rwa [heq] at hmem

private lemma sameCut_flipCol_iff {r s : ℕ} {M : Finset (Fin r × Fin s)} :
    sameCut (M.image flipCol) ↔ revCut M := by
  constructor
  · rintro ⟨a, b, ha0, har, hb0, hbs, hcut⟩
    refine ⟨a, s - b, ha0, har, by omega, by omega, ?_⟩
    intro p hp
    have h := hcut _ (mem_image_of_mem flipCol hp)
    dsimp only [flipCol] at h
    have hp2 := p.2.isLt
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> omega
    · right; constructor <;> omega
  · rintro ⟨a, b, ha0, har, hb0, hbs, hrev⟩
    refine ⟨a, s - b, ha0, har, by omega, by omega, ?_⟩
    intro q hq
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have h := hrev p hp
    dsimp only [flipCol]
    have hp2 := p.2.isLt
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> omega
    · right; constructor <;> omega

/-- 无逆序切计数 = 无同序切计数（列反转双射）。 -/
private lemma gen_rev_eq (r s : ℕ) :
    genPoly (univ.filter
        (fun M : Finset (Fin r × Fin s) => noEmpty M ∧ ¬ revCut M))
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => indecomp M)) := by
  classical
  unfold genPoly
  refine Finset.sum_bij' (fun M _ => M.image flipCol)
    (fun M _ => M.image flipCol) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨hno, hrev⟩ := (mem_filter.mp hM).2
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨noEmpty_flipCol hno, fun h => hrev (sameCut_flipCol_iff.mp h)⟩
  · intro M hM
    obtain ⟨hno, hsame⟩ := (mem_filter.mp hM).2
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨noEmpty_flipCol hno, ?_⟩
    intro hrev
    apply hsame
    have hiff := sameCut_flipCol_iff (M := M.image flipCol)
    rw [image_flipCol_image] at hiff
    exact hiff.mpr hrev
  · intro M _
    exact image_flipCol_image M
  · intro M _
    exact image_flipCol_image M
  · intro M _
    rw [card_image_of_injective _ flipCol_involutive.injective]

/-- H 数无同序/逆序切的无空矩阵。 -/
theorem Hpoly_eq_gen {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Hpoly r s
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) =>
          noEmpty M ∧ ¬ sameCut M ∧ ¬ revCut M)) := by
  classical
  have hsum : genPoly (univ.filter (fun M : Finset (Fin r × Fin s) =>
          noEmpty M ∧ ¬ sameCut M ∧ ¬ revCut M))
        + genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => noEmpty M))
      = genPoly (univ.filter (fun M : Finset (Fin r × Fin s) => indecomp M))
        + genPoly (univ.filter
            (fun M : Finset (Fin r × Fin s) => noEmpty M ∧ ¬ revCut M)) := by
    unfold genPoly
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro M _
    by_cases hM : noEmpty M
    · by_cases hsame : sameCut M <;> by_cases hrev : revCut M
      · exact absurd ⟨hsame, hrev⟩ (not_both hM)
      all_goals simp [hM, hsame, hrev, indecomp]
    · simp [hM, indecomp]
  rw [gen_rev_eq] at hsum
  unfold Hpoly
  rw [Ipoly_eq_gen hr hs, Epoly_eq_gen]
  linear_combination -hsum

end Gpd
