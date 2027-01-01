import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic

/-!
# Konečný 超锦标赛 EPPA 分类（n ≥ 5）：基础定义

原文 `PaperProof.md`：n ≥ 5 时有限 n-超锦标赛有有限 EPPA 见证
当且仅当它嵌入 T*_n。本模块给出编码与奇偶性引理、T*_n 的构造。
-/

namespace Kh

open Equiv Function

/-- 置换奇偶性取值于 ZMod 2：偶为 0，奇为 1。 -/
def par {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) : ZMod 2 :=
  if Perm.sign σ = 1 then 0 else 1

theorem sign_cases (u : ℤˣ) : u = 1 ∨ u = -1 := by
  obtain ⟨k, l, hk, -⟩ := u
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

theorem par_mul {α : Type*} [DecidableEq α] [Fintype α] (σ τ : Perm α) :
    par (σ * τ) = par σ + par τ := by
  unfold par
  rw [Perm.sign_mul]
  have hσ := sign_cases (Perm.sign σ)
  have hτ := sign_cases (Perm.sign τ)
  rcases hσ with h | h <;> rcases hτ with h' | h' <;> rw [h, h'] <;> decide

theorem par_one {α : Type*} [DecidableEq α] [Fintype α] : par (1 : Perm α) = 0 := by
  simp [par]

theorem par_inv {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) :
    par σ⁻¹ = par σ := by
  unfold par
  rw [Perm.sign_inv]

theorem par_swap {α : Type*} [DecidableEq α] [Fintype α] {a b : α} (h : a ≠ b) :
    par (Equiv.swap a b) = 1 := by
  unfold par
  rw [Perm.sign_swap h]
  simp

/-- n-超锦标赛：单射 n 元组上的 F₂ 值，偶置换不变、奇置换翻转。
非单射元组上的值无意义（junk）。 -/
structure Ht (n : ℕ) (α : Type*) where
  ω : (Fin n → α) → ZMod 2
  alt : ∀ (t : Fin n → α), Injective t → ∀ σ : Perm (Fin n),
    ω (t ∘ σ) = ω t + par σ

variable {n : ℕ} {α β : Type*}

/-- 自同构：保持 ω 的置换。 -/
def Aut (B : Ht n α) (g : Perm α) : Prop :=
  ∀ t : Fin n → α, Injective t → B.ω (g ∘ t) = B.ω t

theorem aut_one (B : Ht n α) : Aut B 1 := fun t _ => rfl

theorem aut_mul {B : Ht n α} {g h : Perm α} (hg : Aut B g) (hh : Aut B h) :
    Aut B (g * h) := by
  intro t ht
  have : (g * h) ∘ t = g ∘ (h ∘ t) := rfl
  rw [this, hg _ (EquivLike.injective h |>.comp ht), hh t ht]

theorem aut_inv {B : Ht n α} {g : Perm α} (hg : Aut B g) : Aut B g⁻¹ := by
  intro t ht
  have h := hg (⇑g⁻¹ ∘ t) ((EquivLike.injective g⁻¹).comp ht)
  have : ⇑g ∘ (⇑g⁻¹ ∘ t) = t := by
    funext i; simp
  rw [this] at h
  exact h.symm

/-- 关键奇偶性引理：自同构在单射元组上诱导的指标置换必为偶置换。 -/
theorem aut_par_eq_zero {B : Ht n α} {g : Perm α} (hg : Aut B g)
    {t : Fin n → α} (ht : Injective t) {σ : Perm (Fin n)}
    (h : g ∘ t = t ∘ σ) : par σ = 0 := by
  have h1 := hg t ht
  rw [h, B.alt t ht σ] at h1
  linear_combination h1

/-- 集合 s 上的部分同构（f 为全函数，只看 s 上的行为）。 -/
def PartialIso (B : Ht n α) (s : Finset α) (f : α → α) : Prop :=
  Set.InjOn f s ∧ ∀ t : Fin n → α, Injective t → (∀ i, t i ∈ s) →
    B.ω (f ∘ t) = B.ω t

/-- EPPA 见证：e : α → β 为嵌入，A 的每个部分同构在 B 中可延拓。 -/
def Witness (A : Ht n α) (B : Ht n β) (e : α → β) : Prop :=
  Injective e ∧ (∀ t : Fin n → α, Injective t → B.ω (e ∘ t) = A.ω t) ∧
  ∀ (s : Finset α) (f : α → α), PartialIso A s f →
    ∃ g : Perm β, Aut B g ∧ ∀ a ∈ s, g (e a) = e (f a)

/-- 嵌入（不要求见证性质）。 -/
def Embeds (A : Ht n α) (B : Ht n β) : Prop :=
  ∃ e : α → β, Injective e ∧ ∀ t : Fin n → α, Injective t → B.ω (e ∘ t) = A.ω t

/-! ## T*_n 的构造

对单射 t : Fin n → Fin (n+1)，取唯一置换 π 使 π ∘ castSucc = t
（π (last) 必为 t 漏掉的点），令 ω(t) = par π + n。
则增序面（漏 i）的 ω 值为 i mod 2，即原文的 T*_n。 -/

/-- 单射元组延拓为置换的存在唯一性。 -/
theorem existsUnique_ext_perm {t : Fin n → Fin (n + 1)} (ht : Injective t) :
    ∃! π : Perm (Fin (n + 1)), ∀ j : Fin n, π (Fin.castSucc j) = t j := by
  classical
  -- t 的像集补集只有一个点
  have hcard : (Finset.univ.image t).card = n := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, hi⟩ : ∃ i, Finset.univ \ Finset.univ.image t = {i} := by
    have : (Finset.univ \ Finset.univ.image t).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]
      omega
    exact Finset.card_eq_one.mp this
  have hi_not : i ∉ Finset.univ.image t := by
    intro hmem
    have : i ∈ Finset.univ \ Finset.univ.image t := by rw [hi]; exact Finset.mem_singleton_self i
    exact (Finset.mem_sdiff.mp this).2 hmem
  -- 定义 π：castSucc j ↦ t j，last ↦ i
  let π : Fin (n + 1) → Fin (n + 1) := Fin.lastCases i t
  have hπ_inj : Injective π := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j =>
        exfalso; apply hi_not
        have h2 : i = t j := by simpa [π] using hab
        rw [h2]; exact Finset.mem_image_of_mem t (Finset.mem_univ j)
    | cast j =>
      induction b using Fin.lastCases with
      | last =>
        exfalso; apply hi_not
        have h2 : t j = i := by simpa [π] using hab
        rw [← h2]; exact Finset.mem_image_of_mem t (Finset.mem_univ j)
      | cast k =>
        have h2 : t j = t k := by simpa [π] using hab
        exact congrArg Fin.castSucc (ht h2)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj), ?_, ?_⟩
  · intro j
    simp [π]
  · intro π' hπ'
    apply Equiv.ext
    intro a
    induction a using Fin.lastCases with
    | last =>
      -- π' (last) 不在 t 的像中，故等于 i
      have hnot : π' (Fin.last n) ∉ Finset.univ.image t := by
        intro hmem
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
        have : π' (Fin.last n) = π' (Fin.castSucc j) := by rw [hπ' j]; exact hj.symm
        have := π'.injective this
        exact Fin.castSucc_ne_last j this.symm
      have : π' (Fin.last n) ∈ Finset.univ \ Finset.univ.image t :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hi] at this
      have h1 : π' (Fin.last n) = i := Finset.mem_singleton.mp this
      simp [π, h1]
    | cast j =>
      rw [hπ' j]
      simp [π]

/-- t 的延拓置换（非单射时取 1，junk）。 -/
noncomputable def extPerm (t : Fin n → Fin (n + 1)) : Perm (Fin (n + 1)) :=
  if h : Injective t then Classical.choose (existsUnique_ext_perm h) else 1

theorem extPerm_spec {t : Fin n → Fin (n + 1)} (ht : Injective t) (j : Fin n) :
    extPerm t (Fin.castSucc j) = t j := by
  unfold extPerm
  rw [dif_pos ht]
  exact (Classical.choose_spec (existsUnique_ext_perm ht)).1 j

theorem extPerm_unique {t : Fin n → Fin (n + 1)} (ht : Injective t)
    {π : Perm (Fin (n + 1))} (hπ : ∀ j : Fin n, π (Fin.castSucc j) = t j) :
    π = extPerm t := by
  unfold extPerm
  rw [dif_pos ht]
  exact (Classical.choose_spec (existsUnique_ext_perm ht)).2 π hπ

/-- T*_n：Fin (n+1) 上的超锦标赛，增序漏 i 面值为 i mod 2。 -/
noncomputable def Tstar (n : ℕ) : Ht n (Fin (n + 1)) where
  ω t := par (extPerm t) + n
  alt := by
    intro t ht σ
    -- extPerm (t ∘ σ) = extPerm t ∘ σ̂，其中 σ̂ 延拓 σ 且固定 last
    let σhat : Perm (Fin (n + 1)) :=
      Equiv.Perm.extendDomain σ (Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective _))
    have hσhat : ∀ j : Fin n, σhat (Fin.castSucc j) = Fin.castSucc (σ j) := by
      intro j
      simp [σhat, Equiv.Perm.extendDomain]
    have hpar : par σhat = par σ := by
      unfold par
      rw [Equiv.Perm.sign_extendDomain]
    have hext : extPerm (t ∘ σ) = extPerm t * σhat := by
      apply Eq.symm
      apply extPerm_unique (ht.comp (EquivLike.injective σ))
      intro j
      show (extPerm t * σhat) (Fin.castSucc j) = (t ∘ σ) j
      simp [Equiv.Perm.mul_apply, hσhat, extPerm_spec ht]
    show par (extPerm (t ∘ σ)) + n = (par (extPerm t) + n) + par σ
    rw [hext, par_mul, hpar, add_assoc, add_comm (par σ) ((n : ZMod 2)), ← add_assoc]

theorem Tstar_ω_apply {t : Fin n → Fin (n + 1)} :
    (Tstar n).ω t = par (extPerm t) + n := rfl

/-- T*_n 的自同构恰为偶置换（一个方向：自同构必偶）。 -/
theorem Tstar_aut_par {π : Perm (Fin (n + 1))} (hπ : Aut (Tstar n) π) : par π = 0 := by
  have ht : Injective (Fin.castSucc : Fin n → Fin (n + 1)) := Fin.castSucc_injective _
  have h := hπ Fin.castSucc ht
  rw [Tstar_ω_apply, Tstar_ω_apply] at h
  have hext1 : extPerm (π ∘ Fin.castSucc) = π * extPerm Fin.castSucc := by
    exact (extPerm_unique ((EquivLike.injective π).comp ht)
      (π := π * extPerm Fin.castSucc)
      (fun j => by simp [Equiv.Perm.mul_apply, extPerm_spec ht])).symm
  rw [hext1, par_mul] at h
  have : par π + par (extPerm Fin.castSucc) + n = par (extPerm Fin.castSucc) + n := h
  linear_combination this

/-- 偶置换是 T*_n 的自同构。 -/
theorem Tstar_aut_of_par {π : Perm (Fin (n + 1))} (hπ : par π = 0) :
    Aut (Tstar n) π := by
  intro t ht
  rw [Tstar_ω_apply, Tstar_ω_apply]
  have hext : extPerm (π ∘ t) = π * extPerm t := by
    exact (extPerm_unique ((EquivLike.injective π).comp ht)
      (π := π * extPerm t)
      (fun j => by simp [Equiv.Perm.mul_apply, extPerm_spec ht])).symm
  rw [hext, par_mul, hπ, zero_add]

end Kh
