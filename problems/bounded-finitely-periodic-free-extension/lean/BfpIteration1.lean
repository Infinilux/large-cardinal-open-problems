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

namespace Bfp

open Filter Cardinal

variable {G : Subgroup (Equiv.Perm ℕ)}

/-! ## 界数 𝔟 的基本性质 -/

/-- 可数函数族有共同最终界（对角线）。 -/
theorem bfp_bounded_of_countable_family {F : Set (ℕ → ℕ)} (hF : F.Countable) :
    ∃ d : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ j in cofinite, f j < d j := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun f hf => absurd hf (Set.notMem_empty f)⟩
  · obtain ⟨f, hf⟩ := hF.exists_surjective hne
    refine ⟨fun j => (Finset.range (j + 1)).sup (fun i => (f i).1 j) + 1,
      fun g hg => ?_⟩
    obtain ⟨n, hn⟩ := hf ⟨g, hg⟩
    filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_ge_atTop n] with j hj
    have hle : (f n).1 j ≤ (Finset.range (j + 1)).sup (fun i => (f i).1 j) :=
      Finset.le_sup (f := fun i => (f i).1 j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hgn : (f n).1 = g := congrArg Subtype.val hn
    rw [← hgn]
    exact Nat.lt_succ_of_le hle

/-- ℵ₀ < 𝔟：无界族必不可数。 -/
theorem bfp_aleph0_lt_b : ℵ₀ < bfp_bounding_card := by
  have hsucc : Order.succ ℵ₀ ≤ bfp_bounding_card := by
    unfold bfp_bounding_card
    apply le_csInf
    · refine ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, ?_, rfl⟩
      rintro ⟨d, hd⟩
      have h := hd (fun j => d j + 1) (Set.mem_univ _)
      rw [eventually_cofinite] at h
      have huniv : {x | ¬d x + 1 < d x} = Set.univ :=
        Set.eq_univ_of_forall (fun x => by simp)
      exact Set.infinite_univ (Set.finite_coe_iff.mp (huniv ▸ h))
    · rintro κ ⟨F, hF, rfl⟩
      rw [Order.succ_le_iff]
      by_contra hle
      push_neg at hle
      have hcount : F.Countable := by
        rw [← Set.countable_coe_iff]
        exact Cardinal.mk_le_aleph0_iff.mp hle
      exact hF (bfp_bounded_of_countable_family hcount)
  exact lt_of_lt_of_le (Order.lt_succ ℵ₀) hsucc

/-- 基数小于 𝔟 的函数族有共同最终界（𝔟 的定义）。 -/
theorem bfp_bounded_of_card_lt {F : Set (ℕ → ℕ)}
    (hF : #F < bfp_bounding_card) :
    ∃ d : ℕ → ℕ, ∀ f ∈ F, ∀ᶠ j in cofinite, f j < d j := by
  by_contra hcon
  have hle : bfp_bounding_card ≤ #F := by
    unfold bfp_bounding_card
    exact csInf_le ⟨0, by rintro _ ⟨F, -, rfl⟩; exact zero_le⟩ ⟨F, hcon, rfl⟩
  exact absurd hle (not_le.mpr hF)

/-! ## 多生成元字母与既约词 -/

/-- 字母：G 元或 h_i^±1。 -/
@[reducible]
def bfp_LtrI (G : Subgroup (Equiv.Perm ℕ)) (ι : Type*) := G ⊕ (ι × Bool)

variable {ι : Type*} [LinearOrder ι]

/-- 字母的置换值。 -/
def bfp_applyI (h : ι → Equiv.Perm ℕ) : bfp_LtrI G ι → Equiv.Perm ℕ
  | Sum.inl g => (g : Equiv.Perm ℕ)
  | Sum.inr (i, true) => h i
  | Sum.inr (i, false) => (h i)⁻¹

/-- 词值：按应用顺序依次作用。 -/
def bfp_evalI (h : ι → Equiv.Perm ℕ) : List (bfp_LtrI G ι) → Equiv.Perm ℕ
  | [] => 1
  | l :: w => bfp_evalI h w * bfp_applyI h l

theorem bfp_evalI_append (h : ι → Equiv.Perm ℕ)
    (w₁ w₂ : List (bfp_LtrI G ι)) :
    bfp_evalI h (w₁ ++ w₂) = bfp_evalI h w₂ * bfp_evalI h w₁ := by
  induction w₁ with
  | nil => simp [bfp_evalI]
  | cons l w₁ ih => simp only [List.cons_append, bfp_evalI, ih, mul_assoc]

/-- 相邻坏对：G-G 相邻，或同指标互逆 h 字母相邻。 -/
def bfp_BadI : bfp_LtrI G ι → bfp_LtrI G ι → Prop
  | Sum.inl _, Sum.inl _ => True
  | Sum.inr (i, ε), Sum.inr (j, δ) => i = j ∧ δ = !ε
  | _, _ => False

/-- 线性既约：G 字母非平凡、无相邻坏对。 -/
def bfp_LinRedI (w : List (bfp_LtrI G ι)) : Prop :=
  (∀ a : G, Sum.inl a ∈ w → a ≠ 1) ∧
  w.IsChain (fun x y => ¬ bfp_BadI x y)

/-- 循环既约：线性既约且首尾亦非坏对。 -/
def bfp_ReducedI (w : List (bfp_LtrI G ι)) : Prop :=
  bfp_LinRedI w ∧ ∀ x y, w.head? = some x → w.getLast? = some y →
    ¬ bfp_BadI y x

/-- 词中 h 字母指标的最大值存在。 -/
theorem bfp_exists_max_index {w : List (bfp_LtrI G ι)}
    (hw : ∃ i ε, Sum.inr (i, ε) ∈ w) :
    ∃ j, (∃ ε, Sum.inr (j, ε) ∈ w) ∧
      ∀ k ε, Sum.inr (k, ε) ∈ w → k ≤ j := by
  classical
  set s : Finset ι := (w.filterMap (fun l => match l with
    | Sum.inl _ => none
    | Sum.inr (i, _) => some i)).toFinset with hs
  have hmem : ∀ k, k ∈ s ↔ ∃ ε, Sum.inr (k, ε) ∈ w := by
    intro k
    simp only [hs, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨l, hl, hlk⟩
      match l, hlk with
      | Sum.inr (i, ε), hlk =>
        simp only [Option.some.injEq] at hlk
        exact ⟨ε, hlk ▸ hl⟩
    · rintro ⟨ε, hε⟩
      exact ⟨Sum.inr (k, ε), hε, rfl⟩
  obtain ⟨i, ε, hi⟩ := hw
  have hne : s.Nonempty := ⟨i, (hmem i).mpr ⟨ε, hi⟩⟩
  refine ⟨s.max' hne, (hmem _).mp (s.max'_mem hne), fun k ε hk =>
    s.le_max' k ((hmem k).mpr ⟨ε, hk⟩)⟩

/-! ## 单生成元阶段词：线性既约 ⇒ 周期点有限 -/

/-- 阶段字母相邻坏对。 -/
def bfp_BadS {K : Subgroup (Equiv.Perm ℕ)} :
    bfp_Ltr K → bfp_Ltr K → Prop
  | Sum.inl _, Sum.inl _ => True
  | Sum.inr ε, Sum.inr δ => δ = !ε
  | _, _ => False

/-- 阶段词线性既约。 -/
def bfp_LinRedS {K : Subgroup (Equiv.Perm ℕ)} (u : List (bfp_Ltr K)) :
    Prop :=
  (∀ a : K, Sum.inl a ∈ u → a ≠ 1) ∧
  u.IsChain (fun x y => ¬ bfp_BadS x y)

/-- 线性既约 + 首尾非坏对 ⇒ 原文循环既约。 -/
theorem bfp_reduced_of_linRedS {K : Subgroup (Equiv.Perm ℕ)}
    {u : List (bfp_Ltr K)} (hu : bfp_LinRedS u)
    (hcyc : ∀ x y, u.head? = some x → u.getLast? = some y →
      ¬ bfp_BadS y x) :
    bfp_Reduced u := by
  obtain ⟨hne, hchain⟩ := hu
  have hadj : ∀ pre x y post, u = pre ++ [x, y] ++ post →
      ¬ bfp_BadS x y := by
    intro pre x y post h
    exact List.isChain_iff_forall_rel_of_append_cons_cons.mp hchain
      (l₁ := pre) (l₂ := post) (by rw [h]; simp [List.append_assoc])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pre a post h
    exact hne a (by rw [h]; simp)
  · intro pre a b post h
    exact hadj pre _ _ post h trivial
  · intro pre ε post h
    exact hadj pre _ _ post h rfl
  · intro mid a b h
    exact hcyc (Sum.inl a) (Sum.inl b) (by rw [h]; simp)
      (by rw [h]; exact List.getLast?_append_of_ne_nil _ (by simp)) trivial
  · intro mid ε h
    exact hcyc (Sum.inr ε) (Sum.inr (!ε)) (by rw [h]; simp)
      (by rw [h]; exact List.getLast?_append_of_ne_nil _ (by simp))
      (by cases ε <;> rfl)

/-- 共轭转移：Per 有限与非平凡。 -/
theorem bfp_conj_transfer {x v : Equiv.Perm ℕ}
    (h : (bfp_Per (v * x * v⁻¹)).Finite ∧ v * x * v⁻¹ ≠ 1) :
    (bfp_Per x).Finite ∧ x ≠ 1 := by
  refine ⟨bfp_Per_conj_finite h.1, fun hx => h.2 ?_⟩
  rw [hx]; group

/-- 阶段词引理：K 有限周期、t 对 K 自由（bfp_main 的词性质），
则线性既约含 t 字母的词像 Per 有限且非平凡。
首尾坏对时旋转合并/消去，词长严格减小。 -/
theorem bfp_stage_word {K : Subgroup (Equiv.Perm ℕ)} (hKfp : bfp_Fp K)
    {t : Equiv.Perm ℕ}
    (hword : ∀ w : List (bfp_Ltr K), bfp_Reduced w →
      (∃ ε, Sum.inr ε ∈ w) →
      (bfp_Per (bfp_eval t w)).Finite ∧ bfp_eval t w ≠ 1) :
    ∀ u : List (bfp_Ltr K), bfp_LinRedS u → (∃ ε, Sum.inr ε ∈ u) →
      (bfp_Per (bfp_eval t u)).Finite ∧ bfp_eval t u ≠ 1 := by
  intro u
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro hu hcontains
    by_cases hcyc : ∀ x y, u.head? = some x → u.getLast? = some y →
        ¬ bfp_BadS y x
    · exact hword u (bfp_reduced_of_linRedS hu hcyc) hcontains
    · push_neg at hcyc
      obtain ⟨x, y, hx, hy, hbad⟩ := hcyc
      -- u = x :: mid ++ [y]
      have hune : u ≠ [] := by
        rintro rfl; simp at hcontains
      obtain ⟨mid, rfl⟩ : ∃ mid, u = x :: mid ++ [y] := by
        obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hune
        have hx' : a = x := by simpa using hx
        subst hx'
        rcases u' with _ | ⟨b, u''⟩
        · exfalso
          simp only [List.getLast?_singleton, Option.some.injEq] at hy
          subst hy
          obtain ⟨ε, hε⟩ := hcontains
          simp only [List.mem_singleton] at hε
          cases a with
          | inl a => simp at hε
          | inr δ => cases δ <;> simp [bfp_BadS] at hbad
        · obtain ⟨mid, c, hc⟩ : ∃ mid c, b :: u'' = mid ++ [c] := by
            rcases (b :: u'').eq_nil_or_concat' with h | h
            · simp at h
            · exact h
          have hy' : c = y := by
            have h1 : (a :: (mid ++ [c])).getLast? = some c := by
              rw [← List.cons_append]
              exact List.getLast?_append_of_ne_nil _ (by simp)
            rw [hc] at hy
            rw [h1] at hy
            exact Option.some.inj hy
          subst hy'
          exact ⟨mid, by rw [hc, List.cons_append]⟩
      have hmid_chain : mid.IsChain (fun x y => ¬ bfp_BadS x y) :=
        (hu.2.of_cons).left_of_append
      have hmid_ne : ∀ a : K, Sum.inl a ∈ mid → a ≠ 1 :=
        fun a ha => hu.1 a (by simp [ha])
      have heval : bfp_eval t (x :: mid ++ [y])
          = bfp_apply t y * bfp_eval t mid * bfp_apply t x := by
        simp [bfp_eval, bfp_eval_append, mul_assoc]
      match x, y, hbad with
      | Sum.inl a, Sum.inl b, _ =>
        -- 旋转合并首尾 G 音节：u' = mid ++ [inl (a*b)] 或 mid
        have hmid_contains : ∃ ε, Sum.inr ε ∈ mid := by
          obtain ⟨ε, hε⟩ := hcontains
          simp only [List.mem_cons, List.mem_append, List.mem_singleton,
            Sum.inr.injEq] at hε
          rcases hε with (h | h) | h
          · simp at h
          · exact ⟨ε, h⟩
          · simp at h
        by_cases hab : a * b = 1
        · have hconj : bfp_eval t mid
              = (a : Equiv.Perm ℕ) * bfp_eval t (Sum.inl a :: mid
                ++ [Sum.inl b]) * (a : Equiv.Perm ℕ)⁻¹ := by
            rw [heval]
            simp only [bfp_apply]
            have h1 : (a : Equiv.Perm ℕ) * (b : Equiv.Perm ℕ) = 1 := by
              have := congrArg (fun z : K => (z : Equiv.Perm ℕ)) hab
              simpa using this
            have h2 : (b : Equiv.Perm ℕ) = (a : Equiv.Perm ℕ)⁻¹ :=
              by have h2 := inv_eq_of_mul_eq_one_left h1; rw [← h2, inv_inv]
            rw [h2]; group
          have hlen : mid.length < (Sum.inl a :: mid
              ++ [Sum.inl b]).length := by simp
          have := ih mid.length (by omega) mid rfl ⟨hmid_ne, hmid_chain⟩ hmid_contains
          rw [hconj] at this
          exact bfp_conj_transfer this
        · set u' := mid ++ [Sum.inl (a * b)] with hu'
          have hconj : bfp_eval t u'
              = (a : Equiv.Perm ℕ) * bfp_eval t (Sum.inl a :: mid
                ++ [Sum.inl b]) * (a : Equiv.Perm ℕ)⁻¹ := by
            rw [hu', heval]
            simp [bfp_eval, bfp_eval_append, bfp_apply, mul_assoc]
          have hu'_red : bfp_LinRedS u' := by
            refine ⟨?_, ?_⟩
            · intro c hc
              simp only [hu', List.mem_append, List.mem_singleton,
                Sum.inl.injEq] at hc
              rcases hc with hc | rfl
              · exact hmid_ne c hc
              · exact hab
            · rw [hu', List.isChain_append]
              refine ⟨hmid_chain, List.isChain_singleton _, ?_⟩
              intro p hpmem q hq
              simp only [List.head?_cons, Option.mem_some_iff] at hq
              subst hq
              -- mid 末字母非 inl（与 inl b 相邻非坏）
              intro hbadp
              have hlast : (Sum.inl a :: mid ++ [Sum.inl b]).IsChain
                  (fun x y => ¬ bfp_BadS x y) := hu.2
              rw [List.cons_append, List.isChain_cons] at hlast
              obtain ⟨-, hchain2⟩ := hlast
              rw [List.isChain_append] at hchain2
              obtain ⟨-, -, hpair⟩ := hchain2
              have hp' : p ∈ (mid).getLast? := hpmem
              have := hpair p hp' (Sum.inl b) (by simp)
              cases p with
              | inl c => exact this trivial
              | inr ε => exact hbadp
          have hlen : u'.length < (Sum.inl a :: mid
              ++ [Sum.inl b]).length := by simp [hu']
          have hcontains' : ∃ ε, Sum.inr ε ∈ u' := by
            obtain ⟨ε, hε⟩ := hmid_contains
            exact ⟨ε, by simp [hu', hε]⟩
          have := ih u'.length (by omega) u' rfl hu'_red hcontains'
          rw [hconj] at this
          exact bfp_conj_transfer this
      | Sum.inr ε, Sum.inr δ, hbad =>
        -- 首尾互逆 t 字母：共轭到 mid
        have hδ : δ = !ε := by cases ε <;> cases δ <;> simp_all [bfp_BadS]
        subst hδ
        have hconj : bfp_eval t mid
            = bfp_apply t (Sum.inr ε : bfp_Ltr K)
              * bfp_eval t (Sum.inr ε :: mid ++ [Sum.inr (!ε)])
              * (bfp_apply t (Sum.inr ε : bfp_Ltr K))⁻¹ := by
          rw [heval]
          cases ε <;> simp [bfp_apply] <;> group
        by_cases hmid_contains : ∃ ε, Sum.inr ε ∈ mid
        · have hlen : mid.length < (Sum.inr ε :: mid
              ++ [Sum.inr (!ε)]).length := by simp
          have := ih mid.length (by omega) mid rfl ⟨hmid_ne, hmid_chain⟩ hmid_contains
          rw [hconj] at this
          exact bfp_conj_transfer this
        · -- mid 全为 G 字母且无相邻 G-G ⇒ 长度 ≤ 1
          push_neg at hmid_contains
          have hmid_len : mid.length ≤ 1 := by
            by_contra hlen
            push_neg at hlen
            obtain ⟨p, q, rest, rfl⟩ : ∃ p q rest, mid = p :: q :: rest := by
              match mid, hlen with
              | p :: q :: rest, _ => exact ⟨p, q, rest, rfl⟩
            have hp : ∃ a, p = Sum.inl a := by
              cases p with
              | inl a => exact ⟨a, rfl⟩
              | inr δ => exact absurd (by simp) (hmid_contains δ)
            have hq : ∃ b, q = Sum.inl b := by
              cases q with
              | inl b => exact ⟨b, rfl⟩
              | inr δ => exact absurd (by simp) (hmid_contains δ)
            obtain ⟨a, rfl⟩ := hp
            obtain ⟨b, rfl⟩ := hq
            have := (List.isChain_cons.mp hmid_chain).1 (Sum.inl b) (by simp)
            exact this trivial
          match mid, hmid_len with
          | [], _ =>
            exfalso
            have := (List.isChain_cons.mp hu.2).1 (Sum.inr (!ε)) (by simp)
            exact this rfl
          | [Sum.inl a], _ =>
            have ha : a ≠ 1 := hmid_ne a (by simp)
            have hfin : (bfp_Per (bfp_eval t [Sum.inl a])).Finite ∧
                bfp_eval t [Sum.inl a] ≠ 1 := by
              simp only [bfp_eval, bfp_apply, mul_one]
              refine ⟨hKfp _ a.2 ?_, ?_⟩
              · intro h1
                apply ha
                ext1
                simpa using h1
              · intro h1
                apply ha
                ext1
                simpa using h1
            rw [hconj] at hfin
            exact bfp_conj_transfer hfin
          | [Sum.inr δ], _ =>
            exact absurd (by simp) (hmid_contains δ)


end Bfp
