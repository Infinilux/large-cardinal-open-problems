import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Push

/-!
# 典范可数横截集（原文 §1 组合骨架）

原文：`problems/choice-free-pspace-models/paper/CanonicalCountableTransversals.md` §1
「Canonical transversal lemma in ZF」。本文件形式化其组合论证：

* 删除构造：可数横截集含包含极小横截集（枚举逐个试删，边有限保证极限仍横截）；
* `cf_U A` 为一切包含极小可数横截集之并（只依赖 `A`，典范定义）；
* 对边大小上界 `k` 归纳证 `cf_U A` 可数，再按边大小分层得一般情形；
* 只要存在可数横截集，`cf_U A` 本身就是可数横截集。

范围说明：原文在 ZF 中陈述，关键在无选择地典范定义 `U(A)`，且可数集
σ-理想是假设。Lean 含选择公理，可数并可数自动成立，故此处只验证组合
骨架，ZF 无选择性不在本文件验证范围（该单元 `lean-yesmetazfc/` 已有
YesMetaZFC 版全证）。原文 §2 的 P-空间判据、§3 各问题回答未做。
-/

variable {α : Type*}

/-- 横截集：与每条边相交。 -/
def cf_Tr (A : Set (Set α)) (D : Set α) : Prop :=
  ∀ e ∈ A, (e ∩ D).Nonempty

/-- 包含极小横截集：删去任一元素便不再横截。 -/
def cf_MinTr (A : Set (Set α)) (D : Set α) : Prop :=
  cf_Tr A D ∧ ∀ d ∈ D, ¬ cf_Tr A (D \ {d})

/-- `cf_U A`：一切包含极小可数横截集之并，只依赖 `A`。 -/
def cf_U (A : Set (Set α)) : Set α :=
  ⋃₀ {D | D.Countable ∧ cf_MinTr A D}

/-- 收缩边族 `A_x = {e \ {x} : e ∈ A, x ∈ e}`。 -/
def cf_shrink (A : Set (Set α)) (x : α) : Set (Set α) :=
  {f | ∃ e ∈ A, x ∈ e ∧ f = e \ {x}}

/-- 横截性对集合单调。 -/
theorem cf_Tr_mono {A : Set (Set α)} {D E : Set α} (h : D ⊆ E) (hT : cf_Tr A D) :
    cf_Tr A E :=
  fun e he => (hT e he).mono (Set.inter_subset_inter_right e h)

/-- 私有边：极小横截集的每点有一条只交于该点的边。 -/
theorem cf_private {A : Set (Set α)} {D : Set α} (h : cf_MinTr A D) {d : α} (hd : d ∈ D) :
    ∃ e ∈ A, e ∩ D = {d} := by
  obtain ⟨f, hf, hmiss⟩ : ∃ f ∈ A, ¬ (f ∩ (D \ {d})).Nonempty := by
    by_contra hc
    push Not at hc
    exact h.2 d hd hc
  refine ⟨f, hf, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · by_contra hx'
    exact hmiss ⟨x, hx.1, hx.2, by simpa using hx'⟩
  · obtain ⟨y, hyf, hyD⟩ := h.1 f hf
    have hy : y = d := by
      by_contra hy'
      exact hmiss ⟨y, hyf, hyD, by simpa using hy'⟩
    rw [Set.mem_singleton_iff] at hx
    exact ⟨hx ▸ hy ▸ hyf, hx ▸ hd⟩

/-- 删除构造：边皆有限时，可数横截集含包含极小横截集。
枚举 `D` 后逐个试删，极限 `⋂ n, S n` 仍横截（边有限，命中点不能全被删）
且极小（存活点在试删失败处有私有边）。 -/
theorem cf_exists_min_subset {A : Set (Set α)} (hfin : ∀ e ∈ A, e.Finite)
    {D : Set α} (hD : D.Countable) (hT : cf_Tr A D) :
    ∃ D' ⊆ D, cf_MinTr A D' := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Set.Subset.rfl, hT, fun d hd => absurd hd (Set.notMem_empty d)⟩
  obtain ⟨f, hf⟩ := hD.exists_surjective hne
  -- 枚举取值为 `α` 的版本
  obtain ⟨e, he⟩ : ∃ e : ℕ → α, D ⊆ Set.range e :=
    ⟨fun n => (f n : α), fun d hd => by
      obtain ⟨n, hn⟩ := hf ⟨d, hd⟩
      exact ⟨n, by simp [hn]⟩⟩
  classical
  -- 试删阶段：能删则删，不能删则保留
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℕ → Set α, S 0 = D ∧ ∀ n, S (n + 1) =
      if cf_Tr A (S n \ {e n}) then S n \ {e n} else S n :=
    ⟨fun n => Nat.rec D (fun n s => if cf_Tr A (s \ {e n}) then s \ {e n} else s) n,
     rfl, fun n => rfl⟩
  have hsub : ∀ n, S (n + 1) ⊆ S n := by
    intro n
    rw [hS n]
    split
    · exact Set.sdiff_subset
    · exact Set.Subset.rfl
  have hanti : Antitone S := antitone_nat_of_succ_le hsub
  have hTr : ∀ n, cf_Tr A (S n) := by
    intro n
    induction n with
    | zero => rwa [hS0]
    | succ n ih =>
      rw [hS n]
      by_cases h : cf_Tr A (S n \ {e n})
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; exact ih
  refine ⟨⋂ n, S n, hS0 ▸ Set.iInter_subset S 0, ?_, ?_⟩
  · -- 极限仍横截：边有限，其命中点不能在有限阶段内全被删光
    intro f hf
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have hdel : ∀ x ∈ f ∩ D, ∃ n, x ∉ S n := by
      intro x hx
      by_contra h
      push Not at h
      have hxR : x ∈ f ∩ ⋂ n, S n := ⟨hx.1, Set.mem_iInter.mpr h⟩
      rw [hcon] at hxR
      exact hxR
    obtain ⟨s, hs⟩ := ((hfin f hf).subset Set.inter_subset_left).exists_finset_coe
    have hdel' : ∀ x, ∃ n, x ∈ f ∩ D → x ∉ S n := fun x => by
      by_cases hx : x ∈ f ∩ D
      · obtain ⟨n, hn⟩ := hdel x hx
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose g hg using hdel'
    obtain ⟨x, hxf, hxS⟩ := hTr (s.sup g) f hf
    have hxD : x ∈ D := hS0 ▸ hanti (Nat.zero_le _) hxS
    have hle : g x ≤ s.sup g :=
      Finset.le_sup (by simpa only [← Finset.mem_coe, hs, Set.mem_inter_iff] using (⟨hxf, hxD⟩ : x ∈ f ∩ D))
    exact hg x ⟨hxf, hxD⟩ (hanti hle hxS)
  · -- 极限极小：存活点试删失败处给出私有边
    intro d hd hTd
    have hdD : d ∈ D := hS0 ▸ Set.mem_iInter.mp hd 0
    obtain ⟨n, rfl⟩ := he hdD
    have hfail : ¬ cf_Tr A (S n \ {e n}) := by
      intro h
      have hnot : e n ∉ S (n + 1) := by
        rw [hS n, ite_eq_left h]
        simp
      exact hnot (Set.mem_iInter.mp hd (n + 1))
    obtain ⟨f, hf, hmiss⟩ : ∃ f ∈ A, ¬ (f ∩ (S n \ {e n})).Nonempty := by
      by_contra hc
      push Not at hc
      exact hfail hc
    obtain ⟨y, hyf, hyR⟩ := hTd f hf
    have hyS : y ∈ S n := Set.mem_iInter.mp hyR.1 n
    by_cases hy : y = e n
    · exact hyR.2 (by simp [hy])
    · exact hmiss ⟨y, hyf, hyS, by simpa using hy⟩

/-- 边大小有界时 `cf_U A` 可数：对上界归纳。
固定一个可数横截集 `C`，极小横截集的点或在 `C` 中，
或经私有边落入某个收缩族 `cf_shrink A x`（`x ∈ C`）的 `cf_U`。 -/
theorem cf_U_countable_of_bounded : ∀ (k : ℕ) {A : Set (Set α)},
    (∀ e ∈ A, e.Finite ∧ e.ncard ≤ k) → (cf_U A).Countable := by
  intro k
  induction k with
  | zero =>
    intro A hA
    refine Set.Countable.mono (fun d hd => ?_) Set.countable_empty
    obtain ⟨D, ⟨-, hT, hmin⟩, hdD⟩ := Set.mem_sUnion.mp hd
    rcases A.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact absurd (hmin d hdD (fun e he => absurd he (Set.notMem_empty e))) (by simp)
    · obtain ⟨hfin, hcard⟩ := hA e he
      have he0 : e = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
      obtain ⟨x, hxe, -⟩ := hT e he
      rw [he0] at hxe
      exact absurd hxe (Set.notMem_empty x)
  | succ k ih =>
    intro A hA
    by_cases hex : ∃ C, C.Countable ∧ cf_Tr A C
    · obtain ⟨C, hCc, hCT⟩ := hex
      have hsub : cf_U A ⊆ C ∪ ⋃ x ∈ C, cf_U (cf_shrink A x) := by
        intro d hd
        obtain ⟨D, ⟨hDc, hDmin⟩, hdD⟩ := Set.mem_sUnion.mp hd
        by_cases hdC : d ∈ C
        · exact Or.inl hdC
        · refine Or.inr ?_
          obtain ⟨e, he, hpriv⟩ := cf_private hDmin hdD
          obtain ⟨x, hxe, hxC⟩ := hCT e he
          have hxD : x ∉ D := by
            intro hx
            have : x ∈ e ∩ D := ⟨hxe, hx⟩
            rw [hpriv] at this
            exact hdC (Set.mem_singleton_iff.mp this ▸ hxC)
          -- `D` 横截收缩族 `cf_shrink A x`，删除构造给出极小子横截集
          have hDT : cf_Tr (cf_shrink A x) D := by
            rintro f ⟨e', he', -, rfl⟩
            obtain ⟨y, hy, hyD⟩ := hDmin.1 e' he'
            exact ⟨y, ⟨hy, by simpa using fun h : y = x => hxD (h ▸ hyD)⟩, hyD⟩
          obtain ⟨D', hD'D, hD'min⟩ := cf_exists_min_subset
            (by rintro f ⟨e', he', -, rfl⟩; exact ((hA e' he').1).subset Set.sdiff_subset)
            hDc hDT
          have hdD' : d ∈ D' := by
            obtain ⟨y, hy, hyD'⟩ := hD'min.1 (e \ {x}) ⟨e, he, hxe, rfl⟩
            have : y ∈ e ∩ D := ⟨hy.1, hD'D hyD'⟩
            rw [hpriv] at this
            exact Set.mem_singleton_iff.mp this ▸ hyD'
          exact Set.mem_biUnion hxC
            (Set.mem_sUnion.mpr ⟨D', ⟨hDc.mono hD'D, hD'min⟩, hdD'⟩)
      refine (hCc.union (hCc.biUnion (fun x _ => ih (A := cf_shrink A x) ?_))).mono hsub
      rintro f ⟨e, he, hxe, rfl⟩
      obtain ⟨hfin, hcard⟩ := hA e he
      refine ⟨hfin.subset Set.sdiff_subset, ?_⟩
      have hlt := Set.ncard_sdiff_singleton_lt_of_mem hxe hfin
      omega
    · refine Set.Countable.mono (fun d hd => ?_) Set.countable_empty
      obtain ⟨D, ⟨hDc, hDmin⟩, -⟩ := Set.mem_sUnion.mp hd
      exact absurd ⟨D, hDc, hDmin.1⟩ hex

/-- 一般有限边族：按边大小分层，`cf_U A ⊆ ⋃ k, cf_U {e ∈ A | e.ncard ≤ k}`。 -/
theorem cf_U_countable {A : Set (Set α)} (hfin : ∀ e ∈ A, e.Finite) :
    (cf_U A).Countable := by
  refine (Set.countable_iUnion (fun k =>
    cf_U_countable_of_bounded k (A := {e ∈ A | e.ncard ≤ k})
      (fun e he => ⟨hfin e he.1, he.2⟩))).mono (fun d hd => ?_)
  obtain ⟨D, ⟨hDc, hDmin⟩, hdD⟩ := Set.mem_sUnion.mp hd
  obtain ⟨e, he, hpriv⟩ := cf_private hDmin hdD
  -- 在 `D` 内对大小 ≤ |e| 的边族作删除构造，极小子横截集必含 `d`
  obtain ⟨D', hD'D, hD'min⟩ := cf_exists_min_subset
    (A := {f ∈ A | f.ncard ≤ e.ncard})
    (fun f hf => hfin f (Set.mem_sep_iff.mp hf).1) hDc
    (fun f hf => hDmin.1 f (Set.mem_sep_iff.mp hf).1)
  have hdD' : d ∈ D' := by
    obtain ⟨y, hy, hyD'⟩ := hD'min.1 e (show e ∈ {f ∈ A | f.ncard ≤ e.ncard} from ⟨he, le_rfl⟩)
    have : y ∈ e ∩ D := ⟨hy, hD'D hyD'⟩
    rw [hpriv] at this
    exact Set.mem_singleton_iff.mp this ▸ hyD'
  exact Set.mem_iUnion.mpr ⟨e.ncard,
    Set.mem_sUnion.mpr ⟨D', ⟨hDc.mono hD'D, hD'min⟩, hdD'⟩⟩

/-- 主定理（§1 典范横截集引理的组合骨架）：
有限边族只要有可数横截集，典范定义的 `cf_U A` 本身就是可数横截集。 -/
theorem cf_U_countable_transversal {A : Set (Set α)} (hfin : ∀ e ∈ A, e.Finite)
    (hex : ∃ C, C.Countable ∧ cf_Tr A C) :
    (cf_U A).Countable ∧ cf_Tr A (cf_U A) := by
  obtain ⟨C, hCc, hCT⟩ := hex
  obtain ⟨D', hD'C, hD'min⟩ := cf_exists_min_subset hfin hCc hCT
  refine ⟨cf_U_countable hfin, cf_Tr_mono ?_ hD'min.1⟩
  intro d hd
  exact Set.mem_sUnion.mpr ⟨D', ⟨hCc.mono hD'C, hD'min⟩, hd⟩
