/-
整题完整形式化：problems/countable-support-tukey-supremum-counterexample
（PaperProof.md 全部结论）。

覆盖范围：X 不可数，I=[X]^{≤ℵ₀}，P 为可数支撑的 X→ω，
D=I×ω^ω。主定理 `TukeySupremum.main`（单调共尾编码）与
`TukeySupremum.cst_main_paper`（原文共尾集映射定义）均断言：
D 是 I 与 {ω^A : A∈I} 的 Tukey 上确界（上界 + 对一切有向 Q
的最小性），但 P ≰_T D。原文 Step 1 单调化、Step 2 消去
支撑参数、Step 3 局部有界、Step 4 对角障碍全部形式化；
上确界部分含 ω^A ≤_T ω^ω、有限积 join 与原文尾段论证。
「Relation to the source」中 X=ω₁ 的等价改述为背景说明，
不在主定理结论之列。无 sorry、无自定义公理。
仓库原有文件已含单调编码版主定理；本次补齐原文定义版
（cst_tukeyLE、Step 1 转换、尾段最小上界）。

-/

import Mathlib.Data.Set.Countable
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Support

namespace TukeySupremum

attribute [local instance] Classical.propDecidable

/-- `P ≤_T Q`: a monotone map `Q → P` with cofinal image. -/
def TukeyLE (P Q : Type*) [Preorder P] [Preorder Q] : Prop :=
  ∃ φ : Q → P, Monotone φ ∧ ∀ p : P, ∃ q : Q, p ≤ φ q

theorem TukeyLE.trans {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (h₁ : TukeyLE P Q) (h₂ : TukeyLE Q R) : TukeyLE P R := by
  obtain ⟨φ, hφm, hφc⟩ := h₁
  obtain ⟨ψ, hψm, hψc⟩ := h₂
  refine ⟨φ ∘ ψ, hφm.comp hψm, fun p => ?_⟩
  obtain ⟨q, hq⟩ := hφc p
  obtain ⟨r, hr⟩ := hψc q
  exact ⟨r, le_trans hq (hφm hr)⟩

variable {X : Type*} [Uncountable X]

/-- The ideal `I = [X]^{≤ℵ₀}` of countable subsets, ordered by inclusion. -/
abbrev IdealX (X : Type*) : Type _ := {A : Set X // A.Countable}

/-- `P = {u : X → ω : supp u countable}`, pointwise order. -/
abbrev SupportProd (X : Type*) : Type _ :=
  {u : X → ℕ // (Function.support u).Countable}

/-- `D = I × ω^ω`. -/
abbrev DProd (X : Type*) : Type _ := IdealX X × (ℕ → ℕ)

/-! ## `D` is an upper bound -/

theorem ideal_le_D : TukeyLE (IdealX X) (DProd X) :=
  ⟨Prod.fst, monotone_fst, fun A => ⟨(A, 0), le_refl A⟩⟩

theorem omega_le_D : TukeyLE (ℕ → ℕ) (DProd X) :=
  ⟨Prod.snd, monotone_snd, fun v => ⟨(⟨∅, Set.countable_empty⟩, v), le_refl v⟩⟩

/-- Every full product `ω^A`, `A ∈ I`, is Tukey below `ω^ω`
(monotone surjection `g ↦ g ∘ j` for an injection `j : A → ω`). -/
theorem fullProd_le_omega (A : IdealX X) : TukeyLE (A.1 → ℕ) (ℕ → ℕ) := by
  haveI : Countable A.1 := A.2.to_subtype
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat A.1
  refine ⟨fun g a => g (j a), fun _ _ h a => h (j a), fun w => ?_⟩
  refine ⟨fun n => if h : ∃ a, j a = n then w h.choose else 0, fun a => ?_⟩
  have hex : ∃ a', j a' = j a := ⟨a, rfl⟩
  show w a ≤ (if h : ∃ a', j a' = j a then w h.choose else 0)
  rw [dif_pos hex, show hex.choose = a from hj hex.choose_spec]

theorem fullProd_le_D (A : IdealX X) : TukeyLE (A.1 → ℕ) (DProd X) :=
  (fullProd_le_omega A).trans omega_le_D

/-! ## `D` is the least upper bound -/

/-- A countably infinite `A₀ ⊆ X` with `ω^ω ≤_T ω^{A₀}`. -/
theorem exists_omega_le_fullProd :
    ∃ A₀ : IdealX X, TukeyLE (ℕ → ℕ) (A₀.1 → ℕ) := by
  haveI : Infinite X := inferInstance
  obtain ⟨f, hf⟩ : ∃ f : ℕ → X, Function.Injective f :=
    ⟨Infinite.natEmbedding X, (Infinite.natEmbedding X).injective⟩
  refine ⟨⟨Set.range f, Set.countable_range f⟩, ?_⟩
  let e : ℕ ≃ Set.range f := Equiv.ofInjective f hf
  refine ⟨fun w n => w (e n), fun _ _ h n => h (e n), fun v => ?_⟩
  exact ⟨fun a => v (e.symm a), fun n => by simp [e]⟩

/-- Join: a directed `Q` dominating `I` and `ω^ω` dominates `D`. -/
theorem D_le_of_dominates {Q : Type*} [Preorder Q] [IsDirected Q (· ≤ ·)]
    (hI : TukeyLE (IdealX X) Q) (hω : TukeyLE (ℕ → ℕ) Q) :
    TukeyLE (DProd X) Q := by
  obtain ⟨φ, hφm, hφc⟩ := hI
  obtain ⟨ψ, hψm, hψc⟩ := hω
  refine ⟨fun q => (φ q, ψ q), fun a b hab => ⟨hφm hab, hψm hab⟩, fun d => ?_⟩
  obtain ⟨q₁, hq₁⟩ := hφc d.1
  obtain ⟨q₂, hq₂⟩ := hψc d.2
  obtain ⟨q, hq₁', hq₂'⟩ := IsDirected.directed (r := (· ≤ ·)) q₁ q₂
  exact ⟨q, le_trans hq₁ (hφm hq₁'), le_trans hq₂ (hψm hq₂')⟩

/-- `D` is a Tukey supremum of `I` and `{ω^A : A ∈ I}`. -/
theorem D_is_supremum :
    TukeyLE (IdealX X) (DProd X) ∧
    (∀ A : IdealX X, TukeyLE (A.1 → ℕ) (DProd X)) ∧
    ∀ (Q : Type) [Preorder Q] [IsDirected Q (· ≤ ·)],
      TukeyLE (IdealX X) Q → (∀ A : IdealX X, TukeyLE (A.1 → ℕ) Q) →
      TukeyLE (DProd X) Q := by
  refine ⟨ideal_le_D, fullProd_le_D, fun Q _ _ hI hA => ?_⟩
  obtain ⟨A₀, hA₀⟩ := exists_omega_le_fullProd (X := X)
  exact D_le_of_dominates hI (hA₀.trans (hA A₀))

/-! ## `P ≰_T D` -/

section Diagonal

variable {h : DProd X → SupportProd X}

/-- Step 2: `H g x = sup_{A ∈ I} h (A, g) x`, a finite natural. -/
noncomputable def Hfun (g : ℕ → ℕ) (x : X) : ℕ :=
  sSup {n | ∃ A : IdealX X, (h (A, g)).1 x = n}

theorem Hfun_bddAbove (hmono : Monotone h) (g : ℕ → ℕ) (x : X) :
    BddAbove {n | ∃ A : IdealX X, (h (A, g)).1 x = n} := by
  by_contra hb
  rw [not_bddAbove_iff] at hb
  choose m hm using fun n => hb n
  choose A hA using fun n => (hm n).1
  -- `h (A n, g) x = m n > n`; the countable union `A*` dominates all.
  set AStar : IdealX X :=
    ⟨⋃ n, (A n).1, Set.countable_iUnion fun n => (A n).2⟩ with hAStar
  have hle : ∀ n, (A n, g) ≤ (AStar, g) :=
    fun n => ⟨Set.subset_iUnion (fun n => (A n).1) n, le_refl g⟩
  have : ∀ n, n < (h (AStar, g)).1 x := by
    intro n
    exact lt_of_lt_of_le (hm n).2 (hA n ▸ hmono (hle n) x)
  exact Nat.lt_irrefl _ (this ((h (AStar, g)).1 x))

theorem le_Hfun (hmono : Monotone h) (A : IdealX X) (g : ℕ → ℕ) (x : X) :
    (h (A, g)).1 x ≤ Hfun (h := h) g x :=
  le_csSup (Hfun_bddAbove hmono g x) ⟨A, rfl⟩

theorem Hfun_le (hmono : Monotone h) {g : ℕ → ℕ} {x : X} {k : ℕ}
    (hk : ∀ A : IdealX X, (h (A, g)).1 x ≤ k) : Hfun (h := h) g x ≤ k :=
  csSup_le ⟨(h (⟨∅, Set.countable_empty⟩, g)).1 x, ⟨⟨∅, Set.countable_empty⟩, rfl⟩⟩
    (by rintro n ⟨A, rfl⟩; exact hk A)

theorem Hfun_mono (hmono : Monotone h) : Monotone (Hfun (h := h)) := by
  intro g g' hgg' x
  apply Hfun_le hmono
  intro A
  exact le_trans (hmono (show (A, g) ≤ (A, g') from ⟨le_refl A, hgg'⟩) x)
    (le_Hfun hmono A g' x)

/-- Cofinality of `h` gives: every `u ∈ P` is dominated by some `H g`. -/
theorem exists_Hfun_ge (hmono : Monotone h)
    (hcof : ∀ u : SupportProd X, ∃ d : DProd X, u ≤ h d)
    (u : SupportProd X) :
    ∃ g : ℕ → ℕ, ∀ x, u.1 x ≤ Hfun (h := h) g x := by
  obtain ⟨⟨A, g⟩, hd⟩ := hcof u
  exact ⟨g, fun x => le_trans (hd x) (le_Hfun hmono A g x)⟩

/-- Step 3: a monotone `q : ω^ω → ω` is bounded on some cylinder
around every `g`. -/
theorem monotone_locally_bounded {q : (ℕ → ℕ) → ℕ} (hq : Monotone q)
    (g : ℕ → ℕ) :
    ∃ n k, ∀ g' : ℕ → ℕ, (∀ i < n, g' i = g i) → q g' ≤ k := by
  by_contra hcon
  push_neg at hcon
  choose g' hg' hq' using fun n => hcon n n
  -- `v` dominates every `g' n`.
  set v : ℕ → ℕ := fun k =>
    (Finset.range (k + 1)).sup (fun n => g' n k) ⊔ g k with hv
  have hdom : ∀ n, g' n ≤ v := by
    intro n k
    by_cases hnk : n ≤ k
    · exact le_trans (Finset.le_sup (f := fun n => g' n k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))) le_sup_left
    · have : g' n k = g k := hg' n k (Nat.lt_of_not_ge hnk)
      rw [this]; exact le_sup_right
  have : ∀ n, n < q v := fun n => lt_of_lt_of_le (hq' n) (hq (hdom n))
  exact Nat.lt_irrefl _ (this (q v))

/-- The set `X_{n,s,k}` of the paper (cylinder `[s]`, bound `k`). -/
def Xset (p : Σ n : ℕ, (Fin n → ℕ) × ℕ) : Set X :=
  {x | ∀ g : ℕ → ℕ, (∀ i : Fin p.1, g i = p.2.1 i) → Hfun (h := h) g x ≤ p.2.2}

/-- A pair is good when `X_{n,s,k}` is uncountable. -/
def Good (p : Σ n : ℕ, (Fin n → ℕ) × ℕ) : Prop := ¬ (Xset (h := h) p).Countable

/-- Step 4, covering: every `g` lies in the cylinder of a good pair. -/
theorem exists_good_of_mem (hmono : Monotone h) (g : ℕ → ℕ) :
    ∃ p : Σ n : ℕ, (Fin n → ℕ) × ℕ, Good (h := h) p ∧
      ∀ i : Fin p.1, g i = p.2.1 i := by
  by_contra hcon
  push_neg at hcon
  -- Every `X_{n, g↾n, k}` is countable, yet they cover `X`.
  have hcount : ∀ n k, (Xset (h := h) ⟨n, (fun i : Fin n => g i), k⟩).Countable := by
    intro n k
    by_contra hgood
    obtain ⟨i, hi⟩ := hcon ⟨n, (fun i : Fin n => g i), k⟩ hgood
    exact hi rfl
  have hcover : (Set.univ : Set X) ⊆
      ⋃ n, ⋃ k, Xset (h := h) ⟨n, (fun i : Fin n => g i), k⟩ := by
    intro x _
    obtain ⟨n, k, hk⟩ := monotone_locally_bounded
      (q := fun g' => Hfun (h := h) g' x)
      (fun a b hab => Hfun_mono hmono hab x) g
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, fun g' hg' => ?_⟩⟩
    exact hk g' (fun i hi => hg' ⟨i, hi⟩)
  have hcu := (Set.countable_iUnion fun n =>
    Set.countable_iUnion fun k => hcount n k).mono hcover
  haveI := hcu.to_subtype
  exact not_countable (Countable.of_equiv _ (Equiv.Set.univ X))

end Diagonal

/-- Used-set recursion for choosing distinct points. -/
noncomputable def usedSets {α : Type*} (pt : ℕ → Finset α → α) : ℕ → Finset α
  | 0 => ∅
  | n + 1 => insert (pt n (usedSets pt n)) (usedSets pt n)

/-- Main theorem: `D` is the Tukey supremum, but `P ≰_T D`. -/
theorem main :
    (TukeyLE (IdealX X) (DProd X) ∧
     (∀ A : IdealX X, TukeyLE (A.1 → ℕ) (DProd X)) ∧
     ∀ (Q : Type) [Preorder Q] [IsDirected Q (· ≤ ·)],
       TukeyLE (IdealX X) Q → (∀ A : IdealX X, TukeyLE (A.1 → ℕ) Q) →
       TukeyLE (DProd X) Q) ∧
    ¬ TukeyLE (SupportProd X) (DProd X) := by
  refine ⟨D_is_supremum, ?_⟩
  rintro ⟨h, hmono, hcof⟩
  -- Enumerate the good pairs.
  haveI : Countable (Σ n : ℕ, (Fin n → ℕ) × ℕ) := inferInstance
  obtain ⟨p₀, hp₀, -⟩ := exists_good_of_mem (h := h) hmono 0
  haveI : Nonempty {p // Good (h := h) p} := ⟨⟨p₀, hp₀⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {p // Good (h := h) p}
  -- Choose distinct points `x n ∈ Xset (e n)`, avoiding finitely many used.
  have hex : ∀ (p : {p // Good (h := h) p}) (F : Finset X),
      ∃ x ∈ Xset (h := h) p.1, x ∉ F := by
    intro p F
    by_contra hcon
    push_neg at hcon
    exact p.2 ((F.countable_toSet).mono hcon)
  choose pt hpt_mem hpt_not using hex
  -- Used-set recursion.
  set used : ℕ → Finset X := usedSets (fun n F => pt (e n) F) with hused_def
  set x : ℕ → X := fun n => pt (e n) (used n) with hx
  have hused_succ : ∀ n, used (n + 1) = insert (x n) (used n) := fun n => rfl
  have hused_mono : ∀ {m n}, m ≤ n → used m ⊆ used n := by
    intro m n hmn
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
      exact Finset.Subset.refl _
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Finset.Subset.refl _
      · refine Finset.Subset.trans (ih (Nat.lt_succ_iff.mp hlt)) ?_
        rw [hused_succ n]; exact Finset.subset_insert (x n) (used n)
  have hx_mem : ∀ n, x n ∈ Xset (h := h) (e n).1 := fun n => hpt_mem _ _
  have hx_inj : Function.Injective x := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exfalso
      have hmem : x m ∈ used n :=
        hused_mono (Nat.succ_le_of_lt hlt)
          (hused_succ m ▸ Finset.mem_insert_self _ _)
      exact hpt_not (e n) (used n) (show x n ∈ used n by rw [← hmn]; exact hmem)
    · exact heq
    · exfalso
      have hmem : x n ∈ used m :=
        hused_mono (Nat.succ_le_of_lt hgt)
          (hused_succ n ▸ Finset.mem_insert_self _ _)
      exact hpt_not (e m) (used m) (show x m ∈ used m by rw [hmn]; exact hmem)
  -- The diagonal `u ∈ P`: `u (x n) = (e n).1.2.2 + 1`, else `0`.
  set u : X → ℕ := fun y =>
    if hy : ∃ n, x n = y then (e hy.choose).1.2.2 + 1 else 0 with hu
  have hu_x : ∀ n, u (x n) = (e n).1.2.2 + 1 := by
    intro n
    have hex : ∃ m, x m = x n := ⟨n, rfl⟩
    rw [hu]
    simp only [dif_pos hex]
    rw [show hex.choose = n from hx_inj hex.choose_spec]
  have hu_supp : (Function.support u).Countable := by
    refine Set.Countable.mono ?_ (Set.countable_range x)
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyr
    apply hy
    have hnex : ¬ ∃ n, x n = y := fun ⟨n, hn⟩ => hyr ⟨n, hn⟩
    show u y = 0
    rw [hu]
    simp only [dif_neg hnex]
  -- No `H g` dominates `u`, contradicting cofinality.
  obtain ⟨g, hg⟩ := exists_Hfun_ge hmono hcof ⟨u, hu_supp⟩
  obtain ⟨p, hpgood, hpg⟩ := exists_good_of_mem (h := h) hmono g
  obtain ⟨n, hn⟩ := he ⟨p, hpgood⟩
  have hle : Hfun (h := h) g (x n) ≤ (e n).1.2.2 := by
    have := hx_mem n g (by rw [hn]; exact hpg)
    exact this
  have hle2 := hg (x n)
  change u (x n) ≤ Hfun (h := h) g (x n) at hle2
  rw [hu_x n] at hle2
  omega

/-! ## 原文定义版：共尾集映射

原文定义 `P ≤_T Q` 为存在映射 `Q → P` 把共尾集映为共尾集。
下面补齐与单调共尾编码的衔接：单调共尾映射把共尾集映为共尾集；
反之 `D → P` 的共尾集映射经原文 Step 1 坐标wise 取尾最小值
可换成单调共尾映射。于是主定理在原文定义下亦成立，
上界与最小上界部分按原文尾段论证直接给出。 -/

/-- 共尾集。 -/
def cst_cofinal {α : Type*} [Preorder α] (s : Set α) : Prop :=
  ∀ a : α, ∃ b ∈ s, a ≤ b

/-- 原文 Tukey 序：存在把共尾集映为共尾集的映射。 -/
def cst_tukeyLE {P Q : Type*} [Preorder P] [Preorder Q] : Prop :=
  ∃ φ : Q → P, ∀ s : Set Q, cst_cofinal s → cst_cofinal (φ '' s)

theorem cst_tukeyLE_trans {P Q R : Type*} [Preorder P] [Preorder Q]
    [Preorder R] (h₁ : cst_tukeyLE (P := P) (Q := Q))
    (h₂ : cst_tukeyLE (P := Q) (Q := R)) : cst_tukeyLE (P := P) (Q := R) := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  exact ⟨φ ∘ ψ, fun s hs => by
    have := hφ (ψ '' s) (hψ s hs)
    rwa [Set.image_image] at this⟩

/-- 单调共尾映射把共尾集映为共尾集。 -/
theorem cst_tukeyLE_of_tukeyLE {P Q : Type*} [Preorder P] [Preorder Q]
    (h : TukeyLE P Q) : cst_tukeyLE (P := P) (Q := Q) := by
  obtain ⟨φ, hφm, hφc⟩ := h
  refine ⟨φ, fun s hs p => ?_⟩
  obtain ⟨q, hq⟩ := hφc p
  obtain ⟨q', hq's, hqq'⟩ := hs q
  exact ⟨φ q', ⟨q', hq's, rfl⟩, le_trans hq (hφm hqq')⟩

/-- 原文 Step 1：`D → P` 的共尾集映射可换成单调共尾映射，
坐标wise 对尾 `{e | d ≤ e}` 取最小值。 -/
theorem cst_tukeyLE_supportProd_of_paper
    (h : cst_tukeyLE (P := SupportProd X) (Q := DProd X)) :
    TukeyLE (SupportProd X) (DProd X) := by
  obtain ⟨h₀, hh₀⟩ := h
  -- 尾最小值函数
  set m : DProd X → X → ℕ := fun d x =>
    sInf {n | ∃ e, d ≤ e ∧ (h₀ e).1 x = n} with hm
  have hmem : ∀ d x, ∃ e, d ≤ e ∧ (h₀ e).1 x = m d x := by
    intro d x
    have hne : {n | ∃ e, d ≤ e ∧ (h₀ e).1 x = n}.Nonempty :=
      ⟨(h₀ d).1 x, d, le_refl d, rfl⟩
    exact Nat.sInf_mem hne
  have hle_self : ∀ d x, m d x ≤ (h₀ d).1 x := by
    intro d x
    exact Nat.sInf_le (show (h₀ d).1 x ∈ {n | ∃ e, d ≤ e ∧ (h₀ e).1 x = n} from ⟨d, le_refl d, rfl⟩)
  have hmono : ∀ {d d'}, d ≤ d' → ∀ x, m d x ≤ m d' x := by
    intro d d' hdd' x
    obtain ⟨e, hd'e, he⟩ := hmem d' x
    rw [← he]
    exact Nat.sInf_le (show (h₀ e).1 x ∈ {n | ∃ e', d ≤ e' ∧ (h₀ e').1 x = n} from ⟨e, le_trans hdd' hd'e, rfl⟩)
  have hsupp : ∀ d, (Function.support (m d)).Countable := by
    intro d
    refine Set.Countable.mono ?_ (h₀ d).2
    intro x hx
    rw [Function.mem_support] at hx ⊢
    exact fun hzero => hx (Nat.eq_zero_of_le_zero (hzero ▸ hle_self d x))
  refine ⟨fun d => ⟨m d, hsupp d⟩, fun d d' hdd' x => hmono hdd' x, fun u => ?_⟩
  -- 共尾性：某尾上 `h₀ e ≥ u` 恒成立，否则失败集共尾而像不共尾
  have htail : ∃ d, ∀ e, d ≤ e → u ≤ h₀ e := by
    by_contra hcon
    push_neg at hcon
    have hcof : cst_cofinal {e | ¬ u ≤ h₀ e} := by
      intro d
      obtain ⟨e, hde, he⟩ := hcon d
      exact ⟨e, he, hde⟩
    obtain ⟨y, ⟨e, he, rfl⟩, hle⟩ := hh₀ _ hcof u
    exact he hle
  obtain ⟨d, hd⟩ := htail
  refine ⟨d, fun x => ?_⟩
  obtain ⟨e, hde, he⟩ := hmem d x
  show u.1 x ≤ m d x
  rw [← he]
  exact hd e hde x

/-- 尾段引理：共尾集映射在某尾上恒支配给定目标（原文上确界论证）。 -/
theorem cst_exists_tail {Q α : Type*} [Preorder Q] [Preorder α] {φ : Q → α}
    (hφ : ∀ s : Set Q, cst_cofinal s → cst_cofinal (φ '' s)) (a : α) :
    ∃ q₀, ∀ q, q₀ ≤ q → a ≤ φ q := by
  by_contra hcon
  push_neg at hcon
  have hcof : cst_cofinal {q | ¬ a ≤ φ q} := by
    intro q
    obtain ⟨q', hqq', hq'⟩ := hcon q
    exact ⟨q', hq', hqq'⟩
  obtain ⟨y, ⟨q, hq, rfl⟩, hle⟩ := hφ _ hcof a
  exact hq hle

/-- 原文定义下 `D` 仍是最小上界：尾段论证。 -/
theorem cst_D_le_of_dominates_paper {Q : Type*} [Preorder Q]
    [IsDirected Q (· ≤ ·)]
    (hI : cst_tukeyLE (P := IdealX X) (Q := Q))
    (hω : cst_tukeyLE (P := ℕ → ℕ) (Q := Q)) :
    cst_tukeyLE (P := DProd X) (Q := Q) := by
  obtain ⟨f, hf⟩ := hI
  obtain ⟨g, hg⟩ := hω
  refine ⟨fun q => (f q, g q), fun s hs d => ?_⟩
  obtain ⟨q₁, hq₁⟩ := cst_exists_tail hf d.1
  obtain ⟨q₂, hq₂⟩ := cst_exists_tail hg d.2
  obtain ⟨q₀, hq₀₁, hq₀₂⟩ := IsDirected.directed (r := (· ≤ ·)) q₁ q₂
  obtain ⟨q, hqs, hq₀q⟩ := hs q₀
  exact ⟨(f q, g q), ⟨q, hqs, rfl⟩,
    hq₁ q (le_trans hq₀₁ hq₀q), hq₂ q (le_trans hq₀₂ hq₀q)⟩

/-- 主定理（原文定义版）：`D` 是 `I` 与 `{ω^A : A ∈ I}` 的
Tukey 上确界，但 `P ≰_T D`。 -/
theorem cst_main_paper :
    (cst_tukeyLE (P := IdealX X) (Q := DProd X) ∧
     (∀ A : IdealX X, cst_tukeyLE (P := A.1 → ℕ) (Q := DProd X)) ∧
     ∀ (Q : Type) [Preorder Q] [IsDirected Q (· ≤ ·)],
       cst_tukeyLE (P := IdealX X) (Q := Q) →
       (∀ A : IdealX X, cst_tukeyLE (P := A.1 → ℕ) (Q := Q)) →
       cst_tukeyLE (P := DProd X) (Q := Q)) ∧
    ¬ cst_tukeyLE (P := SupportProd X) (Q := DProd X) := by
  refine ⟨⟨cst_tukeyLE_of_tukeyLE ideal_le_D,
    fun A => cst_tukeyLE_of_tukeyLE (fullProd_le_D A), fun Q _ _ hI hA => ?_⟩,
    fun hp => main.2 (cst_tukeyLE_supportProd_of_paper hp)⟩
  obtain ⟨A₀, hA₀⟩ := exists_omega_le_fullProd (X := X)
  exact cst_D_le_of_dominates_paper hI
    (cst_tukeyLE_trans (cst_tukeyLE_of_tukeyLE hA₀) (hA A₀))

end TukeySupremum
