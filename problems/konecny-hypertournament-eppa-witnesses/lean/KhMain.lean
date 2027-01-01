import KhDefs
import KhTwin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-!
# Konečný 超锦标赛 EPPA 分类（n ≥ 5）：主定理组装

原文 PaperProof.md 定理：n ≥ 5 时有限 n-超锦标赛有有限 EPPA 见证
当且仅当嵌入 T*_n。双生障碍在 KhTwin，本模块做 T*_n 超齐性、
小结构嵌入、n+1 点分类与必要性组合论证。
覆盖范围：PaperProof.md 主定理全部结论（n≥5 分类、至多 n 点全合格、
n+1 点恰一型、≥n+2 点无一合格）。伴随篇 ArityFour.md 与
TernaryFamilies.md 未形式化：其证明依赖 Bender 强嵌入子群定理、
Brauer–Suzuki、Gorenstein–Walter、Babai–Cameron 切换类 Sylow 分类、
Feit–Thompson 等 Mathlib 中不存在的有限群分类结果。
-/

namespace Kh

open Equiv Function Finset

variable {n : ℕ} {α β : Type*}

/-- 同像单射元组相差一个指标置换。 -/
theorem exists_perm_comp_eq {t u : Fin n → α} (ht : Injective t) (hu : Injective u)
    (h : Set.range t = Set.range u) : ∃ σ : Perm (Fin n), t = u ∘ σ := by
  classical
  have key : ∀ i, ∃ j, u j = t i := fun i => by
    have : t i ∈ Set.range u := h ▸ ⟨i, rfl⟩
    exact this
  choose σ hσ using key
  have hσinj : Injective σ := by
    intro i j hij
    apply ht
    rw [← hσ i, ← hσ j, hij]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσinj),
    funext fun i => (hσ i).symm⟩

/-- T*_n 在置换下的 ω 公式。 -/
theorem Tstar_ω_perm (π : Perm (Fin (n + 1))) {t : Fin n → Fin (n + 1)}
    (ht : Injective t) : (Tstar n).ω (π ∘ t) = (Tstar n).ω t + par π := by
  rw [Tstar_ω_apply, Tstar_ω_apply]
  have hext : extPerm (π ∘ t) = π * extPerm t :=
    (extPerm_unique ((EquivLike.injective π).comp ht)
      (π := π * extPerm t)
      (fun j => by simp [Equiv.Perm.mul_apply, extPerm_spec ht])).symm
  rw [hext, par_mul]
  linear_combination (0 : ZMod 2) = 0

/-- extPerm 在 last 处取漏掉的点。 -/
theorem extPerm_last_not_mem {t : Fin n → Fin (n + 1)} (ht : Injective t) :
    extPerm t (Fin.last n) ∉ Set.range t := by
  intro hmem
  obtain ⟨j, hj⟩ := hmem
  have h1 : extPerm t (Fin.last n) = extPerm t (Fin.castSucc j) := by
    rw [extPerm_spec ht j, hj]
  have h2 := (extPerm t).injective h1
  exact Fin.castSucc_ne_last j h2.symm

/-- F_i := extPerm (succAbove i) 在 last 处取 i。 -/
theorem extPerm_succAbove_last (i : Fin (n + 1)) :
    extPerm (Fin.succAbove i) (Fin.last n) = i := by
  have hnot := extPerm_last_not_mem (Fin.succAbove_right_injective (p := i))
  by_contra hne
  apply hnot
  -- extPerm ... (last) ≠ i 时它在 succAbove i 的像中
  have : ∃ j, Fin.succAbove i j = extPerm (Fin.succAbove i) (Fin.last n) := by
    by_cases hlt : extPerm (Fin.succAbove i) (Fin.last n) < i
    · refine ⟨⟨(extPerm (Fin.succAbove i) (Fin.last n)).val, by
        have := (extPerm (Fin.succAbove i) (Fin.last n)).isLt
        omega⟩, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt]
      · ext; rfl
      · exact hlt
    · refine ⟨⟨(extPerm (Fin.succAbove i) (Fin.last n)).val - 1, by
        have h1 := (extPerm (Fin.succAbove i) (Fin.last n)).isLt
        have h2 : i.val ≤ (extPerm (Fin.succAbove i) (Fin.last n)).val := by
          exact Fin.le_def.mp (le_of_not_gt hlt)
        omega⟩, ?_⟩
      rw [Fin.succAbove_of_le_castSucc]
      · ext
        simp only [Fin.val_succ]
        have h2 : i.val ≤ (extPerm (Fin.succAbove i) (Fin.last n)).val :=
          Fin.le_def.mp (le_of_not_gt hlt)
        have h3 : (extPerm (Fin.succAbove i) (Fin.last n)).val ≠ i.val := by
          intro hv; exact hne (Fin.ext hv)
        omega
      · rw [Fin.le_def]
        simp only [Fin.val_castSucc]
        have h2 : i.val ≤ (extPerm (Fin.succAbove i) (Fin.last n)).val :=
          Fin.le_def.mp (le_of_not_gt hlt)
        have h3 : (extPerm (Fin.succAbove i) (Fin.last n)).val ≠ i.val := by
          intro hv; exact hne (Fin.ext hv)
        omega
  exact ⟨this.choose, this.choose_spec⟩

/-- par F_i = n - i (mod 2)：由 F_i = swap i (i+1) * F_{i+1} 向下归纳。 -/
theorem par_extPerm_succAbove (i : Fin (n + 1)) :
    par (extPerm (Fin.succAbove i)) = (n : ZMod 2) + i.val := by
  -- 对 k = n - i.val 归纳
  obtain ⟨k, hk⟩ : ∃ k, i.val + k = n := ⟨n - i.val, by have := i.isLt; omega⟩
  induction k generalizing i with
  | zero =>
    have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    subst hi
    have hF : extPerm (Fin.succAbove (Fin.last n)) = 1 := by
      apply Equiv.ext
      intro a
      induction a using Fin.lastCases with
      | last => rw [extPerm_succAbove_last]; rfl
      | cast j =>
        rw [extPerm_spec Fin.succAbove_right_injective j]
        simp [Fin.succAbove_last]
    rw [hF, par_one]
    have h2 : ((n : ZMod 2)) + n = 0 := by
      rw [← two_mul, show ((2 : ZMod 2)) = 0 by decide, zero_mul]
    have hv : ((Fin.last n).val : ZMod 2) = n := by simp
    rw [hv]
    exact h2.symm
  | succ k ih =>
    have hi : i.val < n := by omega
    set i' : Fin (n + 1) := ⟨i.val + 1, by omega⟩ with hi'
    have hF : extPerm (Fin.succAbove i) =
        Equiv.swap i i' * extPerm (Fin.succAbove i') := by
      apply Equiv.ext
      intro a
      induction a using Fin.lastCases with
      | last =>
        rw [extPerm_succAbove_last]
        show i = (Equiv.swap i i' * extPerm (Fin.succAbove i')) (Fin.last n)
        rw [Equiv.Perm.mul_apply, extPerm_succAbove_last, Equiv.swap_apply_right]
      | cast j =>
        rw [extPerm_spec Fin.succAbove_right_injective j]
        show Fin.succAbove i j =
          (Equiv.swap i i' * extPerm (Fin.succAbove i')) (Fin.castSucc j)
        rw [Equiv.Perm.mul_apply, extPerm_spec Fin.succAbove_right_injective j]
        by_cases hj : j.val < i.val
        · rw [Fin.succAbove_of_castSucc_lt i' j (by
              rw [Fin.lt_def]
              simp only [Fin.val_castSucc]
              have h4 : i'.val = i.val + 1 := rfl
              omega),
            Fin.succAbove_of_castSucc_lt i j (by
              rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega),
            Equiv.swap_apply_of_ne_of_ne]
          · exact fun h => by
              have h3 := congrArg Fin.val h
              simp only [Fin.val_castSucc] at h3; omega
          · exact fun h => by
              have h3 := congrArg Fin.val h
              simp only [Fin.val_castSucc] at h3
              have h4 : i'.val = i.val + 1 := rfl
              omega
        · by_cases hj2 : j.val = i.val
          · have e1 : Fin.succAbove i' j = i := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by
                rw [Fin.lt_def]; simp [hi']; omega)]
              ext; simp [hj2]
            have e2 : Fin.succAbove i j = i' := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by
                rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega)]
              ext; simp [hi', hj2]
            rw [e1, e2, Equiv.swap_apply_left]
          · rw [Fin.succAbove_of_le_castSucc i' j (by
                rw [Fin.le_def]
                simp only [Fin.val_castSucc]
                have h4 : i'.val = i.val + 1 := rfl
                omega),
              Fin.succAbove_of_le_castSucc i j (by
                rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega),
              Equiv.swap_apply_of_ne_of_ne]
            · exact fun h => by
                have h3 := congrArg Fin.val h
                simp only [Fin.val_succ] at h3; omega
            · exact fun h => by
                have h3 := congrArg Fin.val h
                simp only [Fin.val_succ] at h3
                have h4 : i'.val = i.val + 1 := rfl
                omega
    have hpar := ih i' (by simp [hi']; omega)
    rw [hF, par_mul, par_swap (by
      intro h; have := congrArg Fin.val h; simp [hi'] at this), hpar]
    simp only [hi', Nat.cast_add, Nat.cast_one]
    have h11 : ((1 : ZMod 2)) + 1 = 0 := by decide
    linear_combination h11

theorem par_eq_zero_or_one {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) :
    par σ = 0 ∨ par σ = 1 := by
  unfold par
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- T*_n 超齐性：部分同构可延拓为偶置换。 -/
theorem Tstar_ultra {s : Finset (Fin (n + 1))} {f : Fin (n + 1) → Fin (n + 1)}
    (hf : PartialIso (Tstar n) s f) :
    ∃ π : Perm (Fin (n + 1)), par π = 0 ∧ ∀ a ∈ s, π a = f a := by
  classical
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : s => (a : Fin (n + 1))) (fun a : s => f a)
    Subtype.val_injective
    (fun a b hab => Subtype.ext (hf.1 a.2 b.2 hab))
  have hext : ∀ a ∈ s, π a = f a := fun a ha => hπ ⟨a, ha⟩
  by_cases hcard : n ≤ s.card
  · refine ⟨π, ?_, hext⟩
    obtain ⟨T, hTs, hT⟩ := Finset.exists_subset_card_eq hcard
    set t : Fin n → Fin (n + 1) := ⇑(T.orderEmbOfFin hT) with ht
    have ht_inj : Injective t := (T.orderEmbOfFin hT).injective
    have ht_mem : ∀ i, t i ∈ s := fun i => hTs (Finset.orderEmbOfFin_mem T hT i)
    have h1 := hf.2 t ht_inj ht_mem
    have h2 : π ∘ t = f ∘ t := funext fun i => hext (t i) (ht_mem i)
    rw [← h2, Tstar_ω_perm π ht_inj] at h1
    linear_combination h1
  · push_neg at hcard
    rcases par_eq_zero_or_one π with hpar | hpar
    · exact ⟨π, hpar, hext⟩
    · -- 补集至少两点，复合对换改奇偶
      have himg : (s.image f).card = s.card :=
        Finset.card_image_of_injOn hf.1
      have hcompl : 2 ≤ (s.image f)ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin, himg]
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s.image f)ᶜ.card)
      refine ⟨Equiv.swap u v * π, ?_, ?_⟩
      · rw [par_mul, par_swap huv, hpar]
        decide
      · intro a ha
        rw [Equiv.Perm.mul_apply, hext a ha]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          apply Finset.mem_compl.mp hu
          rw [← h]
          exact Finset.mem_image_of_mem f ha
        · intro h
          apply Finset.mem_compl.mp hv
          rw [← h]
          exact Finset.mem_image_of_mem f ha


/-- T*_n 增序漏 i 面值为 i mod 2。 -/
theorem Tstar_ω_succAbove (i : Fin (n + 1)) :
    (Tstar n).ω (Fin.succAbove i) = i.val := by
  rw [Tstar_ω_apply, par_extPerm_succAbove]
  have h2 : ((n : ZMod 2)) + n = 0 := by
    rw [← two_mul, show ((2 : ZMod 2)) = 0 by decide, zero_mul]
  linear_combination h2

/-- 至多 n 点的结构嵌入 T*_n。 -/
theorem embeds_of_card_le [DecidableEq α] [Fintype α] (hn : 2 ≤ n)
    (A : Ht n α) (hcard : Fintype.card α ≤ n) : Embeds A (Tstar n) := by
  classical
  -- 先取任意单射 e0 : α → Fin (n+1)
  obtain ⟨e0, he0⟩ : ∃ e : α → Fin (n + 1), Injective e := by
    refine ⟨fun a => Fin.castLE (by omega) ((Fintype.equivFin α) a), ?_⟩
    exact (Fin.castLE_injective _).comp (Fintype.equivFin α).injective
  by_cases hlt : Fintype.card α < n
  · refine ⟨e0, he0, fun t ht => ?_⟩
    exfalso
    have := Fintype.card_le_of_injective t ht
    simp at this
    omega
  · have hcardn : Fintype.card α = n := by omega
    obtain ⟨t0⟩ : Nonempty (Fin n ≃ α) := ⟨(Fintype.equivFinOfCardEq hcardn).symm⟩
    -- 必要时复合对换调整符号
    by_cases hsign : (Tstar n).ω (e0 ∘ t0) = A.ω t0
    · refine ⟨e0, he0, fun t ht => ?_⟩
      have hrange : Set.range t = Set.univ := by
        apply Set.eq_univ_of_forall
        intro a
        have hsurj := Finite.injective_iff_surjective.mp
          ((EquivLike.injective t0.symm).comp ht)
        obtain ⟨i, hi⟩ := hsurj (t0.symm a)
        exact ⟨i, by
          have := congrArg t0 hi
          simpa using this⟩
      obtain ⟨σ, hσ⟩ := exists_perm_comp_eq ht t0.injective (by
        rw [hrange, Set.range_eq_univ.mpr t0.surjective])
      rw [hσ]
      show (Tstar n).ω (e0 ∘ (t0 ∘ σ)) = A.ω (t0 ∘ σ)
      have e1 : e0 ∘ (t0 ∘ σ) = (e0 ∘ t0) ∘ σ := rfl
      rw [e1, (Tstar n).alt _ (he0.comp t0.injective) σ,
        A.alt _ t0.injective σ, hsign]
    · -- 取 a≠b，复合 swap (e0 a) (e0 b) 翻转符号
      obtain ⟨a, b, hab⟩ : ∃ a b : α, a ≠ b := by
        have : 1 < Fintype.card α := by omega
        exact Fintype.one_lt_card_iff.mp this
      refine ⟨Equiv.swap (e0 a) (e0 b) ∘ e0,
        (EquivLike.injective _).comp he0, fun t ht => ?_⟩
      have hflip : (Tstar n).ω ((Equiv.swap (e0 a) (e0 b) ∘ e0) ∘ t0) = A.ω t0 := by
        have hcomp : (Equiv.swap (e0 a) (e0 b) ∘ e0) ∘ t0 =
            (e0 ∘ t0) ∘ Equiv.swap (t0.symm a) (t0.symm b) := by
          funext i
          by_cases hi : i = t0.symm a
          · subst hi
            simp [Equiv.swap_apply_left]
          · by_cases hi2 : i = t0.symm b
            · subst hi2
              simp [Equiv.swap_apply_right]
            · have h1 : t0 i ≠ a := fun h => hi (by
                rw [← h]; simp)
              have h2 : t0 i ≠ b := fun h => hi2 (by
                rw [← h]; simp)
              simp [Equiv.swap_apply_of_ne_of_ne
                (fun h => h1 (he0 h)) (fun h => h2 (he0 h)),
                Equiv.swap_apply_of_ne_of_ne hi hi2]
        rw [hcomp, (Tstar n).alt _ (he0.comp t0.injective) _,
          par_swap (fun h => hab (by
            have := congrArg t0 h
            simpa using this))]
        -- ZMod 2 中两值不等则差 1
        have hval : ∀ u v : ZMod 2, u ≠ v → u + 1 = v := by decide
        exact hval _ _ hsign
      have hrange : Set.range t = Set.univ := by
        apply Set.eq_univ_of_forall
        intro a
        have hsurj := Finite.injective_iff_surjective.mp
          ((EquivLike.injective t0.symm).comp ht)
        obtain ⟨i, hi⟩ := hsurj (t0.symm a)
        exact ⟨i, by
          have := congrArg t0 hi
          simpa using this⟩
      obtain ⟨σ, hσ⟩ := exists_perm_comp_eq ht t0.injective (by
        rw [hrange, Set.range_eq_univ.mpr t0.surjective])
      rw [hσ]
      show (Tstar n).ω ((Equiv.swap (e0 a) (e0 b) ∘ e0) ∘ (t0 ∘ σ)) = A.ω (t0 ∘ σ)
      have e1 : (Equiv.swap (e0 a) (e0 b) ∘ e0) ∘ (t0 ∘ σ) =
          ((Equiv.swap (e0 a) (e0 b) ∘ e0) ∘ t0) ∘ σ := rfl
      rw [e1, (Tstar n).alt _ (((EquivLike.injective _).comp he0).comp t0.injective) σ,
        A.alt _ t0.injective σ, hflip]


/-- 双生配置在 A 中则 A 无见证（传输到 B 后用 twin_obstruction）。 -/
theorem twin_config_no_witness [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
    (hn : 5 ≤ n) (A : Ht n α) (B : Ht n β) (e : α → β) (hw : Witness A B e)
    (S : Finset α) (hS : S.card = n - 1) {x y : α} (hx : x ∉ S) (hy : y ∉ S)
    (hxy : x ≠ y)
    (htwin : ∀ t : Fin n → α, Injective t → (∀ i, t i ∈ insert x S) →
      A.ω (Equiv.swap x y ∘ t) = A.ω t) : False := by
  classical
  obtain ⟨he_inj, he_ω, he_ext⟩ := hw
  have hmem : ∀ a ∈ insert x S, e a ∈ insert (e x) (S.image e) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem e haS)
  apply twin_obstruction hn B (S.image e)
    (by rw [Finset.card_image_of_injective _ he_inj]; exact hS)
    (by
      intro hmem
      obtain ⟨a, haS, ha⟩ := Finset.mem_image.mp hmem
      exact hx (he_inj ha ▸ haS))
    (by
      intro hmem
      obtain ⟨a, haS, ha⟩ := Finset.mem_image.mp hmem
      exact hy (he_inj ha ▸ haS))
    (fun h => hxy (he_inj h))
  · -- htwin 传输
    intro t' ht' hmem'
    have key : ∀ i, ∃ a ∈ insert x S, e a = t' i := by
      intro i
      rcases Finset.mem_insert.mp (hmem' i) with h | h
      · exact ⟨x, Finset.mem_insert_self x S, h.symm⟩
      · obtain ⟨a, haS, ha⟩ := Finset.mem_image.mp h
        exact ⟨a, Finset.mem_insert_of_mem haS, ha⟩
    choose t ht_mem ht_eq using key
    have het : e ∘ t = t' := funext ht_eq
    have ht_inj : Injective t := by
      intro i j hij
      apply ht'
      rw [← ht_eq i, ← ht_eq j, hij]
    have hswap : Equiv.swap (e x) (e y) ∘ t' = e ∘ (Equiv.swap x y ∘ t) := by
      funext i
      show Equiv.swap (e x) (e y) (t' i) = e (Equiv.swap x y (t i))
      rw [← ht_eq i]
      by_cases h1 : t i = x
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases h2 : t i = y
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (he_inj h))
            (fun h => h2 (he_inj h)),
            Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hswap, he_ω _ ((EquivLike.injective _).comp ht_inj), htwin t ht_inj ht_mem,
      ← he_ω t ht_inj, het]
  · -- hext 传输
    intro f hf hmaps
    have key : ∀ a ∈ insert x S, ∃ a' ∈ insert y S, e a' = f (e a) := by
      intro a ha
      have h := hmaps (e a) (hmem a ha)
      rcases Finset.mem_insert.mp h with h1 | h1
      · exact ⟨y, Finset.mem_insert_self y S, h1.symm⟩
      · obtain ⟨a', ha'S, ha'⟩ := Finset.mem_image.mp h1
        exact ⟨a', Finset.mem_insert_of_mem ha'S, ha'⟩
    choose! fA hfA using key
    have hfA_eq : ∀ a ∈ insert x S, e (fA a) = f (e a) :=
      fun a ha => (hfA a ha).2
    have hpartial : PartialIso A (insert x S) fA := by
      constructor
      · intro a ha b hb hab
        apply he_inj
        apply hf.1 (hmem a ha) (hmem b hb)
        rw [← hfA_eq a ha, ← hfA_eq b hb, hab]
      · intro t ht ht_mem
        have hcomp : e ∘ (fA ∘ t) = f ∘ (e ∘ t) :=
          funext fun i => hfA_eq (t i) (ht_mem i)
        have hft_inj : Injective (fA ∘ t) := by
          intro i j hij
          apply ht
          apply he_inj
          apply hf.1 (hmem (t i) (ht_mem i)) (hmem (t j) (ht_mem j))
          simp only [Function.comp_apply] at hij
          rw [← hfA_eq (t i) (ht_mem i), ← hfA_eq (t j) (ht_mem j), hij]
        have h1 := hf.2 (e ∘ t) (he_inj.comp ht) (fun i => hmem (t i) (ht_mem i))
        rw [← he_ω _ hft_inj, hcomp, h1, he_ω t ht]
    obtain ⟨g, hg_aut, hg⟩ := he_ext (insert x S) fA hpartial
    refine ⟨g, hg_aut, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · rw [hg x (Finset.mem_insert_self x S), hfA_eq x (Finset.mem_insert_self x S)]
    · obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hbS
      rw [hg a (Finset.mem_insert_of_mem haS),
        hfA_eq a (Finset.mem_insert_of_mem haS)]

/-- 嵌入 T*_n 则 T*_n 是见证。 -/
theorem witness_of_embeds [DecidableEq α] (A : Ht n α) (h : Embeds A (Tstar n)) :
    ∃ e : α → Fin (n + 1), Witness A (Tstar n) e := by
  classical
  obtain ⟨e, he_inj, he_ω⟩ := h
  refine ⟨e, he_inj, he_ω, ?_⟩
  intro s f hf
  -- f' 在 e(s) 上为 e∘f∘e⁻¹，其余恒等
  set f' : Fin (n + 1) → Fin (n + 1) := fun b =>
    if h : ∃ a ∈ s, e a = b then e (f h.choose) else b with hf'
  have hf'_apply : ∀ a ∈ s, f' (e a) = e (f a) := by
    intro a ha
    have hex : ∃ a' ∈ s, e a' = e a := ⟨a, ha, rfl⟩
    rw [hf']
    simp only [dif_pos hex]
    congr 1
    congr 1
    exact he_inj hex.choose_spec.2
  have hpartial : PartialIso (Tstar n) (s.image e) f' := by
    constructor
    · intro b1 hb1 b2 hb2 hab
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hb1
      obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hb2
      rw [hf'_apply a1 ha1, hf'_apply a2 ha2] at hab
      have : f a1 = f a2 := he_inj hab
      rw [hf.1 ha1 ha2 this]
    · intro t' ht' hmem'
      have key : ∀ i, ∃ a ∈ s, e a = t' i := by
        intro i
        obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp (hmem' i)
        exact ⟨a, ha, hae⟩
      choose t ht_mem ht_eq using key
      have het : e ∘ t = t' := funext ht_eq
      have ht_inj : Injective t := by
        intro i j hij
        apply ht'
        rw [← ht_eq i, ← ht_eq j, hij]
      have hcomp : f' ∘ t' = e ∘ (f ∘ t) := by
        funext i
        show f' (t' i) = e (f (t i))
        rw [← ht_eq i, hf'_apply (t i) (ht_mem i)]
      rw [hcomp, he_ω _ (by
        intro i j hij
        apply ht_inj
        apply hf.1 (ht_mem i) (ht_mem j)
        exact hij), hf.2 t ht_inj ht_mem, ← he_ω t ht_inj, het]
  obtain ⟨π, hpar, hπ⟩ := Tstar_ultra hpartial
  exact ⟨π, Tstar_aut_of_par hpar, fun a ha =>
    by rw [hπ (e a) (Finset.mem_image_of_mem e ha), hf'_apply a ha]⟩


/-- succAbove i 的像为 univ.erase i。 -/
theorem image_succAbove (i : Fin (n + 1)) :
    Finset.univ.image (Fin.succAbove i) = Finset.univ.erase i := by
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ Fin.succAbove_right_injective,
      Finset.card_univ, Fintype.card_fin]
    omega

/-- n+1 点且所有 t_i 相等时嵌入 T*_n。 -/
theorem embeds_of_t_eq [DecidableEq α] [Fintype α] (hn : 1 ≤ n) (A : Ht n α)
    (a : Fin (n + 1) ≃ α) (c : ZMod 2)
    (hc : ∀ i, A.ω (a ∘ Fin.succAbove i) + i.val = c) : Embeds A (Tstar n) := by
  classical
  have hc01 : c = 0 ∨ c = 1 := by
    have h : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    exact h c
  obtain ⟨τ, hτpar⟩ : ∃ τ : Perm (Fin (n + 1)), par τ = c := by
    rcases hc01 with rfl | rfl
    · exact ⟨1, par_one⟩
    · refine ⟨Equiv.swap 0 1, par_swap ?_⟩
      intro h
      have h2 := congrArg Fin.val h
      rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] at h2
      exact Nat.zero_ne_one h2
  refine ⟨τ ∘ a.symm, (EquivLike.injective τ).comp a.symm.injective, fun t ht => ?_⟩
  -- t 漏掉某个 a i
  obtain ⟨z, hz⟩ : ∃ z : α, z ∉ Set.range t := by
    by_contra h
    push_neg at h
    have hsurj : Surjective t := fun z => h z
    have hcard := Fintype.card_le_of_surjective t hsurj
    simp at hcard
    have := Fintype.card_congr a
    simp at this
    omega
  obtain ⟨i, hi⟩ : ∃ i, a i = z := ⟨a.symm z, a.apply_symm_apply z⟩
  have hrange_t : Finset.univ.image t = Finset.univ.erase (a i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      exact hz ⟨j, by rw [← hi]; exact h⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
      have hcard : Fintype.card α = n + 1 := by
        have := Fintype.card_congr a
        simpa using this.symm
      omega
  have hrange_face : Finset.univ.image (a ∘ Fin.succAbove i) =
      Finset.univ.erase (a i) := by
    have h1 : Finset.univ.image (a ∘ Fin.succAbove i) =
        (Finset.univ.image (Fin.succAbove i)).image a := by
      rw [Finset.image_image]
    rw [h1, image_succAbove]
    ext b
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact fun h => hk (a.injective h)
    · intro hb
      exact ⟨a.symm b, fun h => hb (by rw [← h]; simp), a.apply_symm_apply b⟩
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq ht
    ((EquivLike.injective a).comp Fin.succAbove_right_injective) (by
      have e1 : Set.range t = ↑(Finset.univ.image t) := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      have e2 : Set.range (a ∘ Fin.succAbove i) =
          ↑(Finset.univ.image (a ∘ Fin.succAbove i)) := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rw [e1, e2, hrange_t, hrange_face])
  have hωA : A.ω t = (c + i.val) + par σ := by
    rw [hσ]
    show A.ω ((a ∘ Fin.succAbove i) ∘ σ) = (c + i.val) + par σ
    rw [A.alt _ ((EquivLike.injective a).comp Fin.succAbove_right_injective) σ]
    have hci := hc i
    have hω : A.ω (a ∘ Fin.succAbove i) = c + i.val := by
      have h2 := congrArg (· + (i.val : ZMod 2)) hci
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h2
    rw [hω]
  have hωT : (Tstar n).ω ((τ ∘ a.symm) ∘ t) = (c + i.val) + par σ := by
    have e1 : (τ ∘ a.symm) ∘ t = (τ ∘ Fin.succAbove i) ∘ σ := by
      funext j
      show τ (a.symm (t j)) = τ (Fin.succAbove i (σ j))
      congr 1
      have hj : t j = a (Fin.succAbove i (σ j)) := by
        have := congrFun hσ j
        simpa using this
      rw [hj]
      simp
    rw [e1, (Tstar n).alt _ ((EquivLike.injective τ).comp
      Fin.succAbove_right_injective) σ, Tstar_ω_perm τ Fin.succAbove_right_injective,
      Tstar_ω_succAbove, hτpar]
    ring
  rw [hωT, hωA]

universe u v

/-- 主定理（PaperProof.md）：n ≥ 5 时有有限 EPPA 见证 ⟺ 嵌入 T*_n。 -/
theorem kh_main (hn : 5 ≤ n) {α : Type u} [DecidableEq α] [Fintype α] (A : Ht n α) :
    (∃ (β : Type v) (_ : DecidableEq β) (_ : Fintype β) (B : Ht n β) (e : α → β),
      Witness A B e) ↔ Embeds A (Tstar n) := by
  classical
  constructor
  · rintro ⟨β, _, _, B, e, hw⟩
    by_cases hle : Fintype.card α ≤ n
    · exact embeds_of_card_le (by omega) A hle
    · by_cases heq : Fintype.card α = n + 1
      · -- n+1 点：t_i 全等则嵌入，否则双生障碍
        obtain ⟨a⟩ : Nonempty (Fin (n + 1) ≃ α) :=
          ⟨(Fintype.equivFinOfCardEq heq).symm⟩
        by_cases hall : ∀ i j, A.ω (a ∘ Fin.succAbove i) + i.val =
            A.ω (a ∘ Fin.succAbove j) + j.val
        · exact embeds_of_t_eq (by omega) A a
            (A.ω (a ∘ Fin.succAbove 0) + (0 : Fin (n + 1)).val)
            (fun i => hall i 0)
        · push_neg at hall
          obtain ⟨i, j, hij⟩ := hall
          have hij_ne : i ≠ j := fun h => hij (by rw [h])
          -- 双生配置 S = univ \ {a i, a j}，x = a j，y = a i
          refine (twin_config_no_witness hn A B e hw
            ((Finset.univ.erase (a i)).erase (a j)) ?_
            (by simp [hij_ne, a.injective.ne hij_ne.symm])
            (by simp [a.injective.ne hij_ne]) (a.injective.ne hij_ne.symm) ?_).elim
          · rw [Finset.card_erase_of_mem (by
                exact Finset.mem_erase.mpr ⟨a.injective.ne hij_ne.symm,
                  Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, heq]
            omega
          · -- htwin
            intro t ht hmem
            have hinsert : insert (a j) ((Finset.univ.erase (a i)).erase (a j)) =
                Finset.univ.erase (a i) :=
              Finset.insert_erase (Finset.mem_erase.mpr
                ⟨a.injective.ne hij_ne.symm, Finset.mem_univ _⟩)
            have hrange_t : Finset.univ.image t = Finset.univ.erase (a i) := by
              apply Finset.eq_of_subset_of_card_le
              · intro b hb
                obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
                have := hmem k
                rw [hinsert] at this
                exact this
              · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Finset.card_image_of_injective _ ht, Finset.card_univ,
                  Fintype.card_fin, heq]
                omega
            have hrange_face : ∀ k : Fin (n + 1),
                Finset.univ.image (a ∘ Fin.succAbove k) = Finset.univ.erase (a k) := by
              intro k
              have h1 : Finset.univ.image (a ∘ Fin.succAbove k) =
                  (Finset.univ.image (Fin.succAbove k)).image a := by
                rw [Finset.image_image]
              rw [h1, image_succAbove]
              ext b
              simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
              constructor
              · rintro ⟨m, hm, rfl⟩
                exact fun h => hm (a.injective h)
              · intro hb
                exact ⟨a.symm b, fun h => hb (by rw [← h]; simp), a.apply_symm_apply b⟩
            obtain ⟨σ, hσ⟩ := exists_perm_comp_eq ht
              ((EquivLike.injective a).comp Fin.succAbove_right_injective) (by
                have e1 : Set.range t = ↑(Finset.univ.image t) := by
                  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
                have e2 : Set.range (a ∘ Fin.succAbove i) =
                    ↑(Finset.univ.image (a ∘ Fin.succAbove i)) := by
                  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
                rw [e1, e2, hrange_t, hrange_face i])
            -- ρ：swap j i ∘ succAbove i = succAbove j ∘ ρ
            obtain ⟨ρ, hρ⟩ := exists_perm_comp_eq
              ((EquivLike.injective (Equiv.swap j i)).comp
                Fin.succAbove_right_injective)
              Fin.succAbove_right_injective (by
                have e1 : Set.range (Equiv.swap j i ∘ Fin.succAbove i) =
                    ↑(Finset.univ.image (Equiv.swap j i ∘ Fin.succAbove i)) := by
                  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
                have e2 : Set.range (Fin.succAbove j) =
                    ↑(Finset.univ.image (Fin.succAbove j)) := by
                  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
                rw [e1, e2, image_succAbove]
                congr 1
                apply Finset.eq_of_subset_of_card_le
                · intro b hb
                  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
                  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                  intro h
                  have h2 : Fin.succAbove i k = i := by
                    have := congrArg (Equiv.swap j i) h
                    simpa using this
                  exact Fin.succAbove_ne i k h2
                · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                    Finset.card_image_of_injective _
                      ((EquivLike.injective (Equiv.swap j i)).comp
                        Fin.succAbove_right_injective),
                    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
                  omega)
            -- par ρ = i.val + j.val + 1
            have hparρ : par ρ = i.val + j.val + 1 := by
              have hρhat : (extPerm (Fin.succAbove j))⁻¹ * Equiv.swap j i *
                    extPerm (Fin.succAbove i) =
                  Equiv.Perm.extendDomain ρ
                    (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective _)) := by
                apply Equiv.ext
                intro b
                induction b using Fin.lastCases with
                | last =>
                  have h1 : ((extPerm (Fin.succAbove j))⁻¹ * Equiv.swap j i *
                      extPerm (Fin.succAbove i)) (Fin.last n) = Fin.last n := by
                    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                      extPerm_succAbove_last, Equiv.swap_apply_right]
                    exact ((Equiv.apply_eq_iff_eq_symm_apply _).mp (extPerm_succAbove_last j)).symm
                  rw [h1]
                  simp [Equiv.Perm.extendDomain]
                | cast k =>
                  have h1 : ((extPerm (Fin.succAbove j))⁻¹ * Equiv.swap j i *
                      extPerm (Fin.succAbove i)) (Fin.castSucc k) =
                      Fin.castSucc (ρ k) := by
                    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                      extPerm_spec Fin.succAbove_right_injective k]
                    apply ((Equiv.apply_eq_iff_eq_symm_apply _).mp _).symm
                    rw [extPerm_spec Fin.succAbove_right_injective (ρ k)]
                    have hk := congrFun hρ k
                    simpa using hk.symm
                  rw [h1]
                  simp [Equiv.Perm.extendDomain]
              have h2 : par ρ = par ((extPerm (Fin.succAbove j))⁻¹ * Equiv.swap j i *
                  extPerm (Fin.succAbove i)) := by
                rw [hρhat]
                unfold par
                rw [Equiv.Perm.sign_extendDomain]
              rw [h2, par_mul, par_mul, par_inv, par_swap hij_ne.symm,
                par_extPerm_succAbove, par_extPerm_succAbove]
              have hnn : ((n : ZMod 2)) + n = 0 := by
                rw [← two_mul, show ((2 : ZMod 2)) = 0 by decide, zero_mul]
              linear_combination hnn
            -- ω 计算
            have hswap : Equiv.swap (a j) (a i) ∘ t =
                (a ∘ Fin.succAbove j) ∘ (ρ * σ) := by
              funext k
              show Equiv.swap (a j) (a i) (t k) = a (Fin.succAbove j (ρ (σ k)))
              have hk : t k = a (Fin.succAbove i (σ k)) := by
                have := congrFun hσ k
                simpa using this
              rw [hk]
              have hρk : Equiv.swap j i (Fin.succAbove i (σ k)) =
                  Fin.succAbove j (ρ (σ k)) := by
                have := congrFun hρ (σ k)
                simpa using this
              have hcomm : Equiv.swap (a j) (a i) (a (Fin.succAbove i (σ k))) =
                  a (Equiv.swap j i (Fin.succAbove i (σ k))) := by
                by_cases h1 : Fin.succAbove i (σ k) = j
                · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
                · by_cases h2 : Fin.succAbove i (σ k) = i
                  · exact absurd h2 (Fin.succAbove_ne i (σ k))
                  · rw [Equiv.swap_apply_of_ne_of_ne
                      (fun h => h1 (a.injective h)) (fun h => h2 (a.injective h)),
                      Equiv.swap_apply_of_ne_of_ne h1 h2]
              rw [hcomm, hρk]
            have hω1 : A.ω (Equiv.swap (a j) (a i) ∘ t) =
                A.ω (a ∘ Fin.succAbove j) + par ρ + par σ := by
              rw [hswap, show (a ∘ Fin.succAbove j) ∘ (ρ * σ) =
                  ((a ∘ Fin.succAbove j) ∘ ρ) ∘ σ from rfl,
                A.alt _ (((EquivLike.injective a).comp
                  Fin.succAbove_right_injective).comp (EquivLike.injective ρ)) σ,
                A.alt _ ((EquivLike.injective a).comp
                  Fin.succAbove_right_injective) ρ]
            have hω2 : A.ω t = A.ω (a ∘ Fin.succAbove i) + par σ := by
              rw [hσ]
              show A.ω ((a ∘ Fin.succAbove i) ∘ σ) = _
              rw [A.alt _ ((EquivLike.injective a).comp
                Fin.succAbove_right_injective) σ]
            rw [hω1, hω2, hparρ]
            have hsum : (A.ω (a ∘ Fin.succAbove i) + i.val) +
                (A.ω (a ∘ Fin.succAbove j) + j.val) = 1 := by
              have hval : ∀ u v : ZMod 2, u ≠ v → u + v = 1 := by decide
              exact hval _ _ hij
            linear_combination -hsum +
              CharTwo.add_self_eq_zero (A.ω (a ∘ Fin.succAbove j)) +
              CharTwo.add_self_eq_zero ((i.val : ZMod 2)) +
              CharTwo.add_self_eq_zero ((j.val : ZMod 2))
      · -- ≥ n+2 点：三点中两点同号得双生
        have hge : n + 2 ≤ Fintype.card α := by omega
        obtain ⟨S, hS⟩ : ∃ S : Finset α, S.card = n - 1 :=
          Finset.exists_subset_card_eq (by rw [Finset.card_univ]; omega : n - 1 ≤ Finset.univ.card) |>.imp
            fun S h => h.2
        have hcompl : 3 ≤ Sᶜ.card := by
          rw [Finset.card_compl, hS]
          have hn1 : n - 1 + 1 = n := by omega
          omega
        obtain ⟨z1, hz1, z2, hz2, z3, hz3, h12, h13, h23⟩ :
            ∃ z1 ∈ Sᶜ, ∃ z2 ∈ Sᶜ, ∃ z3 ∈ Sᶜ, z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 := by
          have h := Finset.one_lt_card.mp (by omega : 1 < Sᶜ.card)
          obtain ⟨z1, hz1, z2, hz2, h12⟩ := h
          have h' : 1 < (Sᶜ.erase z1).card := by
            rw [Finset.card_erase_of_mem hz1]
            omega
          obtain ⟨z3, hz3, z2', hz2', h32⟩ := Finset.one_lt_card.mp h'
          -- z3, z2' ∈ Sᶜ.erase z1 中两不同元；取其中异于 z2 者
          by_cases hz3z2 : z3 = z2
          · refine ⟨z1, hz1, z2, hz2, z2', Finset.mem_of_mem_erase hz2', h12, ?_, ?_⟩
            · exact fun h => (Finset.mem_erase.mp hz2').1 h.symm
            · exact fun h => h32 (by rw [hz3z2, h])
          · refine ⟨z1, hz1, z2, hz2, z3, Finset.mem_of_mem_erase hz3, h12, ?_, ?_⟩
            · exact fun h => (Finset.mem_erase.mp hz3).1 h.symm
            · exact fun h => hz3z2 h.symm
        -- 元组 t_z = S 枚举后接 z
        obtain ⟨eS⟩ : Nonempty (Fin (n - 1) ≃ S) :=
          ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).symm⟩
        set s0 : Fin (n - 1) → α := fun i => (eS i : α) with hs0
        have hs0_inj : Injective s0 :=
          Subtype.val_injective.comp eS.injective
        have hs0_mem : ∀ i, s0 i ∈ S := fun i => (eS i).2
        have hs0_range : Set.range s0 = S := by
          apply Set.Subset.antisymm
          · rintro b ⟨i, rfl⟩
            exact hs0_mem i
          · intro b hb
            have hcard : (Finset.univ.image s0).card = S.card := by
              rw [Finset.card_image_of_injective _ hs0_inj, Finset.card_univ,
                Fintype.card_fin, hS]
            have hsub : Finset.univ.image s0 ⊆ S := by
              intro b hb
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
              exact hs0_mem i
            have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
            have : b ∈ Finset.univ.image s0 := heq ▸ hb
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
            exact ⟨i, hi⟩
        set tz : α → (Fin n → α) := fun z =>
          (Fin.append s0 (fun _ : Fin 1 => z)) ∘
            (finCongr (by omega : n = (n - 1) + 1)) with htz
        have htz_inj : ∀ z ∉ S, Injective (tz z) := by
          intro z hz
          apply Injective.comp _ (EquivLike.injective _)
          intro i j hij
          induction i using Fin.addCases with
          | left i =>
            induction j using Fin.addCases with
            | left j =>
              simp only [Fin.append_left] at hij
              exact congrArg (Fin.castAdd 1) (hs0_inj hij)
            | right j =>
              simp only [Fin.append_left, Fin.append_right] at hij
              exact absurd (hij ▸ hs0_mem i) hz
          | right i =>
            induction j using Fin.addCases with
            | left j =>
              simp only [Fin.append_left, Fin.append_right] at hij
              exact absurd (hij.symm ▸ hs0_mem j) hz
            | right j =>
              have : i = j := by
                have := Fin.eq_zero i
                have := Fin.eq_zero j
                omega
              rw [this]
        have htz_range : ∀ z ∉ S, Set.range (tz z) = insert z S := by
          intro z hz
          ext b
          constructor
          · rintro ⟨i, rfl⟩
            show (Fin.append s0 (fun _ : Fin 1 => z))
              (finCongr (by omega : n = (n - 1) + 1) i) ∈ insert z S
            refine Fin.addCases (motive := fun k =>
              (Fin.append s0 (fun _ : Fin 1 => z)) k ∈ insert z S) ?_ ?_
              (finCongr (by omega : n = (n - 1) + 1) i)
            · intro j
              rw [Fin.append_left]
              exact Finset.mem_insert_of_mem (hs0_mem j)
            · intro j
              rw [Fin.append_right]
              exact Finset.mem_insert_self z S
          · intro hb
            rcases Finset.mem_insert.mp hb with rfl | hbS
            · refine ⟨(finCongr (by omega : n = (n - 1) + 1)).symm
                (Fin.natAdd (n - 1) 0), ?_⟩
              show tz b _ = b
              simp [htz, Fin.append_right]
            · have : b ∈ Set.range s0 := hs0_range ▸ hbS
              obtain ⟨j, hj⟩ := this
              refine ⟨(finCongr (by omega : n = (n - 1) + 1)).symm
                (Fin.castAdd 1 j), ?_⟩
              show tz z _ = b
              simp [htz, Fin.append_left, hj]
        -- 三个符号中两个相等
        obtain ⟨x, y, hxy, hsign, hxS, hyS⟩ :
            ∃ x y : α, x ≠ y ∧ A.ω (tz x) = A.ω (tz y) ∧ x ∉ S ∧ y ∉ S := by
          by_cases h1 : A.ω (tz z1) = A.ω (tz z2)
          · exact ⟨z1, z2, h12, h1, Finset.mem_compl.mp hz1, Finset.mem_compl.mp hz2⟩
          · by_cases h2 : A.ω (tz z1) = A.ω (tz z3)
            · exact ⟨z1, z3, h13, h2, Finset.mem_compl.mp hz1, Finset.mem_compl.mp hz3⟩
            · refine ⟨z2, z3, h23, ?_, Finset.mem_compl.mp hz2, Finset.mem_compl.mp hz3⟩
              have hval : ∀ u v w : ZMod 2, u ≠ v → u ≠ w → v = w := by decide
              exact hval _ _ _ h1 h2
        refine (twin_config_no_witness hn A B e hw S hS hxS hyS hxy ?_).elim
        intro t ht hmem
        obtain ⟨σ, hσ⟩ := exists_perm_comp_eq ht (htz_inj x hxS) (by
          rw [htz_range x hxS]
          apply Set.Subset.antisymm
          · rintro b ⟨i, rfl⟩
            exact hmem i
          · intro b hb
            -- insert x S 中每点在 t 像中：基数论证
            have hsub : Finset.univ.image t ⊆ insert x S := by
              intro b hb
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
              exact hmem i
            have hcard : (insert x S).card = n := by
              rw [Finset.card_insert_of_notMem hxS, hS]
              omega
            have heq := Finset.eq_of_subset_of_card_le hsub (by
              rw [hcard, Finset.card_image_of_injective _ ht, Finset.card_univ,
                Fintype.card_fin])
            have : b ∈ Finset.univ.image t := heq ▸ hb
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
            exact ⟨i, hi⟩)
        have hswap : Equiv.swap x y ∘ t = tz y ∘ σ := by
          funext k
          have hk : t k = tz x (σ k) := by
            have := congrFun hσ k
            simpa using this
          show Equiv.swap x y (t k) = tz y (σ k)
          rw [hk]
          show Equiv.swap x y ((Fin.append s0 (fun _ : Fin 1 => x))
              (finCongr (by omega : n = (n - 1) + 1) (σ k))) =
            (Fin.append s0 (fun _ : Fin 1 => y))
              (finCongr (by omega : n = (n - 1) + 1) (σ k))
          refine Fin.addCases (motive := fun m =>
            Equiv.swap x y ((Fin.append s0 (fun _ : Fin 1 => x)) m) =
              (Fin.append s0 (fun _ : Fin 1 => y)) m) ?_ ?_
            (finCongr (by omega : n = (n - 1) + 1) (σ k))
          · intro j
            rw [Fin.append_left, Fin.append_left,
              Equiv.swap_apply_of_ne_of_ne
                (fun h : s0 j = x => hxS (h ▸ hs0_mem j))
                (fun h : s0 j = y => hyS (h ▸ hs0_mem j))]
          · intro j
            rw [Fin.append_right, Fin.append_right, Equiv.swap_apply_left]
        rw [hswap, A.alt _ (htz_inj y hyS) σ, ← hsign,
          ← A.alt _ (htz_inj x hxS) σ, ← hσ]
  · intro h
    obtain ⟨e, hw⟩ := witness_of_embeds A h
    -- 传输到 ULift 以匹配任意 universe
    let φ : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
    let B' : Ht n (ULift.{v} (Fin (n + 1))) :=
      { ω := fun t => (Tstar n).ω (φ.symm ∘ t)
        alt := by
          intro t ht σ
          show (Tstar n).ω (φ.symm ∘ (t ∘ σ)) = (Tstar n).ω (φ.symm ∘ t) + par σ
          have e1 : φ.symm ∘ (t ∘ σ) = (φ.symm ∘ t) ∘ σ := rfl
          rw [e1, (Tstar n).alt _ ((EquivLike.injective φ.symm).comp ht) σ] }
    refine ⟨ULift.{v} (Fin (n + 1)), inferInstance, inferInstance, B', φ ∘ e,
      (EquivLike.injective φ).comp hw.1, ?_, ?_⟩
    · intro t ht
      show (Tstar n).ω (φ.symm ∘ ((φ ∘ e) ∘ t)) = A.ω t
      have e1 : φ.symm ∘ ((φ ∘ e) ∘ t) = e ∘ t := by
        funext j
        simp [φ]
      rw [e1, hw.2.1 t ht]
    · intro s f hf
      obtain ⟨g, hg_aut, hg⟩ := hw.2.2 s f hf
      refine ⟨(φ.symm.trans g).trans φ, ?_, ?_⟩
      · intro t ht
        show (Tstar n).ω (φ.symm ∘ (((φ.symm.trans g).trans φ) ∘ t)) =
          (Tstar n).ω (φ.symm ∘ t)
        have e1 : φ.symm ∘ (((φ.symm.trans g).trans φ) ∘ t) =
            g ∘ (φ.symm ∘ t) := by
          funext j
          simp [φ]
        rw [e1, hg_aut _ ((EquivLike.injective φ.symm).comp ht)]
      · intro a ha
        show ((φ.symm.trans g).trans φ) (φ (e a)) = φ (e (f a))
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rw [hg a ha]


end Kh
