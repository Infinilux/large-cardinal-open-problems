/-
形式化范围：`problems/determinacy-reaping/paper/MaximalIndependenceWithoutDC.md`
的 §1（两个初等观察）、§2（签名纤维划分）与 §3 的有限计数部分。

原文在 ZF + AD 下证明：真理想 `I` 上含可数无限子族的 `I`-独立族不可能是
极大的。本文件形式化其组合骨架：

* §1：布尔组合 `B_p` 的交公式、密度理想 `id_I(F)` 是理想且不含任何
  `B_p`、极大性观察（每个 `U` 被某个 `B_p` 模 `I` 几乎包含或其补被
  几乎包含），由此 `G ∪ {tᶜ : t ∈ G} = 2^ω`；
* §2：签名映射 `σ` 的纤维划分、已实现签名集无限、有限纤维避开扩张
  （有限个纤维之并属于密度理想）；
* §3 计数：`G` 中两两交有限的族必可数——`n(t)` 为最小见证赋值大小时
  `|P_n| ≤ 2^n`，因为大小为 `n` 的两两不相容赋值至多 `2^n` 个
  （扩张到公共定义域 `S` 的 `2^{|S|-n}` 个全赋值两两不交）。

假设的进入方式（文件头明示）：原文 §3 用 Baire 性质推出 `G` 非贫，
再用完美几乎不交族引理（Miller）得到 `P ⊆ G` 为不可数几乎不交族。
本文件把这一步拓扑输入以假设形式进入主定理：`P ⊆ G`、不可数、
两两交有限（完美性在计数中只用到不可数性，成员无限性计数中未用，
故按最弱强度略去）。原文 §2 用「无单射 `ω₁ → 2^ω`」得纤维可数编号；
该假设在 Lean 中可证伪，且计数不需要它——纤维以全部签名
`e : ℕ → Bool` 编号，未实现签名纤维为空。故本文件不假设它。
原文「进一步观察」指出计数不用极大性，主定理据此陈述（更强）；
极大性观察单独证明。AD、DC、ZF 无选择性均不验证（Lean 含选择公理），
只形式化组合论证。§4 推论与同目录另两篇未做。
-/
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Set Finset Function

variable {κ : Type*} {I F : Set (Set κ)}

/-- 有限部分赋值 `p : F ⇀ 2`，以 `Option` 值编码，`none` 表示未赋值。 -/
abbrev DR_P (κ : Type*) := Set κ → Option Bool

/-- `p` 的定义域。 -/
def dr_dom (p : DR_P κ) : Set (Set κ) := {a | p a ≠ none}

/-- 布尔组合 `B_p`。 -/
def dr_comb (p : DR_P κ) : Set κ :=
  {ξ | ∀ a b, p a = some b → (ξ ∈ a ↔ b = true)}

/-- `q` 扩张 `p`。 -/
def dr_ext (q p : DR_P κ) : Prop := ∀ a b, p a = some b → q a = some b

/-- `p`、`q` 相容：在公共定义域上取值一致。 -/
def dr_compat (p q : DR_P κ) : Prop :=
  ∀ a b c, p a = some b → q a = some c → b = c

/-- 相容时的并 `p ∪ q`。 -/
def dr_union (p q : DR_P κ) : DR_P κ := fun a => (p a).or (q a)

/-- 理想的三条公理（真性 `univ ∉ I` 本论证未用，按最弱强度略去）。 -/
structure DR_Ideal (I : Set (Set κ)) : Prop where
  empty_mem : (∅ : Set κ) ∈ I
  subset_mem : ∀ {A B : Set κ}, A ∈ I → B ⊆ A → B ∈ I
  union_mem : ∀ {A B : Set κ}, A ∈ I → B ∈ I → A ∪ B ∈ I

/-- `p` 是 `F` 上的有限部分赋值。 -/
def dr_valid (F : Set (Set κ)) (p : DR_P κ) : Prop :=
  (dr_dom p).Finite ∧ dr_dom p ⊆ F

/-- `F` 是 `I`-独立的：每个有限布尔组合都是 `I`-正的。 -/
def dr_indep (I F : Set (Set κ)) : Prop :=
  ∀ p, dr_valid F p → dr_comb p ∉ I

/-- `F` 是极大 `I`-独立的。 -/
def dr_maximal (I F : Set (Set κ)) : Prop :=
  dr_indep I F ∧ ∀ U ∉ F, ¬ dr_indep I (insert U F)

/-- 模 `I` 几乎包含：`A ⊆_I B` 指 `A \ B ∈ I`。 -/
def dr_subI (I : Set (Set κ)) (A B : Set κ) : Prop := A \ B ∈ I

/-- 密度理想 `id_I(F)`。 -/
def dr_dens (I F : Set (Set κ)) (Z : Set κ) : Prop :=
  ∀ p, dr_valid F p → ∃ q, dr_ext q p ∧ dr_valid F q ∧ dr_comb q ∩ Z ∈ I

lemma dr_comb_mono {p q : DR_P κ} (h : dr_ext q p) : dr_comb q ⊆ dr_comb p :=
  fun _ hξ a b hab => hξ a b (h a b hab)

/-- §1：相容时 `B_p ∩ B_q = B_{p∪q}`。 -/
lemma dr_comb_inter_union {p q : DR_P κ} (h : dr_compat p q) :
    dr_comb p ∩ dr_comb q = dr_comb (dr_union p q) := by
  ext ξ
  constructor
  · rintro ⟨hp, hq⟩ a b hab
    cases hpa : p a with
    | none =>
      have : q a = some b := by simpa [dr_union, hpa] using hab
      exact hq a b this
    | some c =>
      have hcb : c = b := by simpa [dr_union, hpa] using hab
      subst hcb; exact hp a c hpa
  · intro hξ
    constructor
    · intro a b hab; exact hξ a b (by simp [dr_union, hab])
    · intro a b hab
      cases hpa : p a with
      | none => exact hξ a b (by simp [dr_union, hpa, hab])
      | some c =>
        have : c = b := h a c b hpa hab
        subst this; exact hξ a c (by simp [dr_union, hpa])

lemma dr_valid_union {p q : DR_P κ} (hp : dr_valid F p) (hq : dr_valid F q) :
    dr_valid F (dr_union p q) := by
  have hsub : dr_dom (dr_union p q) ⊆ dr_dom p ∪ dr_dom q := by
    intro a ha
    by_cases hpa : p a = none
    · right; simp [dr_dom, dr_union, hpa] at ha ⊢; exact ha
    · left; exact hpa
  exact ⟨(hp.1.union hq.1).subset hsub,
    fun a ha => (hsub ha).elim (fun h => hp.2 h) (fun h => hq.2 h)⟩

/- §1 密度理想的初等性质。 -/

lemma dr_dens_of_mem (hI : DR_Ideal I) {Z : Set κ} (hZ : Z ∈ I) :
    dr_dens I F Z :=
  fun p hp => ⟨p, fun _ _ hab => hab, hp, hI.subset_mem hZ inter_subset_right⟩

lemma dr_dens_subset (hI : DR_Ideal I) {W Z : Set κ} (hWZ : W ⊆ Z)
    (hZ : dr_dens I F Z) : dr_dens I F W := by
  intro p hp
  obtain ⟨q, hq, hqv, hqZ⟩ := hZ p hp
  exact ⟨q, hq, hqv, hI.subset_mem hqZ (inter_subset_inter_right _ hWZ)⟩

lemma dr_dens_union (hI : DR_Ideal I) {Z W : Set κ} (hZ : dr_dens I F Z)
    (hW : dr_dens I F W) : dr_dens I F (Z ∪ W) := by
  intro p hp
  obtain ⟨q₁, hq₁, hq₁v, hq₁Z⟩ := hZ p hp
  obtain ⟨q₂, hq₂, hq₂v, hq₂W⟩ := hW q₁ hq₁v
  refine ⟨q₂, fun a b hab => hq₂ a b (hq₁ a b hab), hq₂v, ?_⟩
  have hsub : dr_comb q₂ ⊆ dr_comb q₁ := dr_comb_mono hq₂
  have : dr_comb q₂ ∩ (Z ∪ W) = (dr_comb q₂ ∩ Z) ∪ (dr_comb q₂ ∩ W) :=
    inter_union_distrib_left _ _ _
  rw [this]
  exact hI.union_mem
    (hI.subset_mem hq₁Z (inter_subset_inter_left _ hsub)) hq₂W

/-- §1：没有 `B_p` 属于密度理想。 -/
lemma dr_comb_not_dens (hF : dr_indep I F) {p : DR_P κ} (hp : dr_valid F p) :
    ¬ dr_dens I F (dr_comb p) := by
  intro hd
  obtain ⟨q, hq, hqv, hqI⟩ := hd p hp
  have : dr_comb q ∩ dr_comb p = dr_comb q :=
    inter_eq_left.mpr (dr_comb_mono hq)
  rw [this] at hqI
  exact hF q hqv hqI

/-- `A ⊆_I Z` 且 `Z ∈ id_I(F)` 时 `A ∈ id_I(F)`。 -/
lemma dr_dens_of_subI (hI : DR_Ideal I) {A Z : Set κ} (hsub : dr_subI I A Z)
    (hZ : dr_dens I F Z) : dr_dens I F A := by
  have h1 : dr_dens I F (A ∩ Z) := dr_dens_subset hI inter_subset_right hZ
  have h2 : dr_dens I F (A \ Z) := dr_dens_of_mem hI hsub
  have h3 := dr_dens_union hI h1 h2
  rwa [inter_union_sdiff] at h3

lemma dr_comb_update_none (p : DR_P κ) (U : Set κ) (b : Bool)
    (h : p U = some b) :
    dr_comb p = dr_comb (Function.update p U none) ∩
      {ξ | ξ ∈ U ↔ b = true} := by
  ext ξ
  simp only [dr_comb, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro hξ
    refine ⟨fun a c hac => ?_, hξ U b h⟩
    by_cases ha : a = U
    · subst ha; simp at hac
    · exact hξ a c (by rwa [Function.update_of_ne ha] at hac)
  · rintro ⟨hξ, hU⟩ a c hac
    by_cases ha : a = U
    · subst ha
      rw [h] at hac
      injection hac with hac
      subst hac; exact hU
    · exact hξ a c (by rw [Function.update_of_ne ha]; exact hac)

/-- §1 极大性观察：每个 `U` 被某个 `B_p` 模 `I` 几乎包含，
或其补被几乎包含。 -/
theorem dr_maximal_obs (hI : DR_Ideal I) (hF : dr_maximal I F) (U : Set κ) :
    ∃ p, dr_valid F p ∧
      (dr_subI I (dr_comb p) U ∨ dr_subI I (dr_comb p) Uᶜ) := by
  by_cases hU : U ∈ F
  · refine ⟨Function.update (fun _ => none) U (some true), ⟨?_, ?_⟩, Or.inl ?_⟩
    · apply Set.Finite.subset (Set.finite_singleton U)
      intro a ha
      by_cases haU : a = U
      · simp [haU]
      · simp [dr_dom, Function.update_of_ne haU] at ha
    · intro a ha
      by_cases haU : a = U
      · simp [haU, hU]
      · simp [dr_dom, Function.update_of_ne haU] at ha
    · have hcomb : dr_comb (Function.update (fun _ => none) U (some true)) = U := by
        ext ξ
        constructor
        · intro hξ
          have := hξ U true (by rw [Function.update_self])
          simpa using this
        · intro hξ a b hab
          by_cases haU : a = U
          · subst haU
            rw [Function.update_self] at hab
            injection hab with hab
            subst hab; simp [hξ]
          · rw [Function.update_of_ne haU] at hab
            simp at hab
      rw [hcomb]
      show U \ U ∈ I
      rw [Set.sdiff_self]; exact hI.empty_mem
  · have hnot := hF.2 U hU
    rw [dr_indep] at hnot
    push Not at hnot
    obtain ⟨p, hpv, hpI⟩ := hnot
    set p' := Function.update p U none with hp'
    have hdom' : dr_dom p' ⊆ dr_dom p ∧ ∀ a ∈ dr_dom p', a ≠ U := by
      constructor
      · intro a ha
        by_cases haU : a = U
        · subst haU; simp [dr_dom, hp'] at ha
        · have : p' a = p a := Function.update_of_ne haU _ _
          simpa [dr_dom, this] using ha
      · intro a ha haU
        subst haU; simp [dr_dom, hp'] at ha
    have hp'v : dr_valid F p' := by
      refine ⟨hpv.1.subset hdom'.1, fun a ha => ?_⟩
      have := hpv.2 (hdom'.1 ha)
      rcases this with rfl | h
      · exact absurd rfl (hdom'.2 a ha)
      · exact h
    refine ⟨p', hp'v, ?_⟩
    cases hpU : p U with
    | none =>
      exfalso
      apply hF.1 p ⟨hpv.1, fun a ha => ?_⟩ hpI
      have := hpv.2 ha
      rcases this with rfl | h
      · exact (ha hpU).elim
      · exact h
    | some b =>
      have hcomb := dr_comb_update_none p U b hpU
      rw [← hp'] at hcomb
      cases b with
      | true =>
        right
        have : dr_comb p' \ Uᶜ = dr_comb p := by
          rw [hcomb]
          ext ξ
          simp
        show dr_comb p' \ Uᶜ ∈ I
        rw [this]; exact hpI
      | false =>
        left
        have : dr_comb p' \ U = dr_comb p := by
          rw [hcomb]
          ext ξ
          simp
        show dr_comb p' \ U ∈ I
        rw [this]; exact hpI

/- §2 签名纤维划分。签名以 `ℕ` 的子集编码（原文 `2^ω` 即 `P(ω)`），
避免特征函数的不可计算定义。 -/

/-- 签名 `σ(ξ) = {m | ξ ∈ a_m}`。 -/
def dr_sig (a : ℕ → Set κ) (ξ : κ) : Set ℕ := {m | ξ ∈ a m}

/-- 签名 `e` 的纤维 `A_e`（未实现签名纤维为空）。 -/
def dr_fiber (a : ℕ → Set κ) (e : Set ℕ) : Set κ := {ξ | dr_sig a ξ = e}

/-- `U(t) = ⋃_{e ∈ t} A_e`。 -/
def dr_U (a : ℕ → Set κ) (t : Set (Set ℕ)) : Set κ :=
  ⋃ e ∈ t, dr_fiber a e

/-- `G = {t : ∃p, B_p ⊆_I U(t)}`。 -/
def dr_G (I F : Set (Set κ)) (a : ℕ → Set κ) : Set (Set (Set ℕ)) :=
  {t | ∃ p, dr_valid F p ∧ dr_subI I (dr_comb p) (dr_U a t)}

lemma dr_mem_U_iff {a : ℕ → Set κ} {t : Set (Set ℕ)} {ξ : κ} :
    ξ ∈ dr_U a t ↔ dr_sig a ξ ∈ t := by
  simp only [dr_U, mem_iUnion, dr_fiber, mem_ofPred_eq]
  constructor
  · rintro ⟨e, het, rfl⟩; exact het
  · intro h; exact ⟨dr_sig a ξ, h, rfl⟩

lemma dr_U_inter (a : ℕ → Set κ) (t u : Set (Set ℕ)) :
    dr_U a (t ∩ u) = dr_U a t ∩ dr_U a u := by
  ext ξ
  simp [dr_mem_U_iff]

lemma dr_U_compl (a : ℕ → Set κ) (t : Set (Set ℕ)) :
    dr_U a tᶜ = (dr_U a t)ᶜ := by
  ext ξ
  simp [dr_mem_U_iff]

/-- §3 第一步：极大性给出 `G ∪ {tᶜ : t ∈ G} = P(P(ω))`。 -/
theorem dr_G_cover (hI : DR_Ideal I) (hF : dr_maximal I F)
    (a : ℕ → Set κ) (t : Set (Set ℕ)) :
    t ∈ dr_G I F a ∨ tᶜ ∈ dr_G I F a := by
  obtain ⟨p, hpv, h | h⟩ := dr_maximal_obs hI hF (dr_U a t)
  · exact Or.inl ⟨p, hpv, h⟩
  · exact Or.inr ⟨p, hpv, by rwa [dr_U_compl]⟩

/-- §2 有限纤维避开扩张：任一有限赋值可扩张为与给定有限个纤维
都不交的布尔组合。逐个纤维用新坐标取反值。 -/
theorem dr_avoid {a : ℕ → Set κ} (ha_inj : Injective a)
    (haF : ∀ m, a m ∈ F) (p : DR_P κ) (hp : dr_valid F p)
    (J : Finset (Set ℕ)) :
    ∃ q, dr_ext q p ∧ dr_valid F q ∧
      dr_comb q ∩ (⋃ e ∈ J, dr_fiber a e) = ∅ := by
  classical
  induction J using Finset.induction with
  | empty => exact ⟨p, fun a b hab => hab, hp, by simp⟩
  | insert e₀ J he₀J ih =>
    obtain ⟨q₁, hq₁, hq₁v, hq₁J⟩ := ih
    -- 取新坐标 `m`：`a_m ∉ dom q₁`，否则 `range a ⊆ dom q₁` 有限矛盾
    obtain ⟨m, hm⟩ : ∃ m, a m ∉ dr_dom q₁ := by
      by_contra hcon
      push Not at hcon
      have hrange : range a ⊆ dr_dom q₁ := by
        rintro x ⟨m, rfl⟩; exact hcon m
      exact (Set.infinite_range_of_injective ha_inj)
        (hq₁v.1.subset hrange)
    -- 在坐标 `m` 取与 `e₀` 相反的值
    obtain ⟨b, hb⟩ : ∃ b : Bool, (m ∈ e₀ ↔ b = false) := by
      by_cases hm' : m ∈ e₀
      · exact ⟨false, by simp [hm']⟩
      · exact ⟨true, by simp [hm']⟩
    refine ⟨Function.update q₁ (a m) (some b), ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x c hxc
      by_cases hx : x = a m
      · subst hx
        have := hq₁ (a m) c hxc
        simp [dr_dom, this] at hm
      · rw [Function.update_of_ne hx]
        exact hq₁ x c hxc
    · apply Set.Finite.subset (hq₁v.1.insert (a m))
      intro x hx
      by_cases hx' : x = a m
      · simp [hx']
      · right
        have : Function.update q₁ (a m) (some b) x = q₁ x :=
          Function.update_of_ne hx' _ _
        simpa [dr_dom, this] using hx
    · intro x hx
      by_cases hx' : x = a m
      · simp [hx', haF m]
      · have : Function.update q₁ (a m) (some b) x = q₁ x :=
          Function.update_of_ne hx' _ _
        exact hq₁v.2 (by simpa [dr_dom, this] using hx)
    · ext ξ
      simp only [mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false]
      rintro ⟨hξ, e', he', hξe'⟩
      have hξ₁ : ξ ∈ dr_comb q₁ :=
        dr_comb_mono (fun x c hxc => by
          by_cases hx : x = a m
          · subst hx; simp [dr_dom, hxc] at hm
          · rw [Function.update_of_ne hx]; exact hxc) hξ
      rcases Finset.mem_insert.mp he' with rfl | he'J
      · -- `ξ ∈ B_q` 给出 `ξ ∈ a_m ↔ b`，`ξ ∈ A_{e'}` 给出 `ξ ∈ a_m ↔ m ∈ e'`
        have h1 := hξ (a m) b (by rw [Function.update_self])
        have h2 : ξ ∈ a m ↔ m ∈ e' := by
          have hsig : dr_sig a ξ = e' := hξe'
          constructor
          · intro h
            have : m ∈ dr_sig a ξ := h
            rwa [hsig] at this
          · intro h
            have : m ∈ dr_sig a ξ := by rwa [hsig]
            exact this
        cases b <;> simp_all
      · have hmem : ξ ∈ dr_comb q₁ ∩ (⋃ e ∈ J, dr_fiber a e) :=
          ⟨hξ₁, by simp only [mem_iUnion]; exact ⟨e', he'J, hξe'⟩⟩
        rw [hq₁J] at hmem
        exact hmem

/-- §2：有限个纤维之并属于密度理想。 -/
lemma dr_finite_union_fiber_dens (hI : DR_Ideal I) (hF : dr_indep I F)
    {a : ℕ → Set κ} (ha_inj : Injective a) (haF : ∀ m, a m ∈ F)
    (J : Finset (Set ℕ)) : dr_dens I F (dr_U a J) := by
  intro p hp
  obtain ⟨q, hq, hqv, hqJ⟩ := dr_avoid ha_inj haF p hp J
  refine ⟨q, hq, hqv, ?_⟩
  have hU : dr_U a (J : Set (Set ℕ)) = ⋃ e ∈ J, dr_fiber a e := by
    ext ξ
    simp [dr_mem_U_iff, dr_fiber]
  rw [hU, hqJ]
  exact hI.empty_mem

/-- §2：已实现签名集无限（前 `r` 个坐标的 `2^r` 种模式全部实现）。 -/
theorem dr_range_sig_infinite (hI : DR_Ideal I) (hF : dr_indep I F)
    {a : ℕ → Set κ} (ha_inj : Injective a) (haF : ∀ m, a m ∈ F) :
    (range (dr_sig a)).Infinite := by
  classical
  intro hfin
  -- 模式 `w : Fin r → Bool` 的赋值
  set pw : (r : ℕ) → (Fin r → Bool) → DR_P κ := fun r w x =>
    if h : ∃ m : Fin r, x = a m then some (w (Classical.choose h)) else none
    with hpw
  have hpw_a : ∀ (r : ℕ) (w : Fin r → Bool) (m : Fin r),
      pw r w (a m) = some (w m) := by
    intro r w m
    have h : ∃ m' : Fin r, a (m : ℕ) = a (m' : ℕ) := ⟨m, rfl⟩
    change (if h : ∃ m' : Fin r, a (m : ℕ) = a (m' : ℕ)
      then some (w (Classical.choose h)) else none) = some (w m)
    rw [dif_pos h]
    congr 2
    exact (Fin.ext (ha_inj (Classical.choose_spec h))).symm
  have hpw_valid : ∀ (r : ℕ) (w : Fin r → Bool), dr_valid F (pw r w) := by
    intro r w
    have hsub : dr_dom (pw r w) ⊆
        (↑(Finset.univ.image fun m : Fin r => a (m : ℕ))) := by
      intro x hx
      by_cases h : ∃ m : Fin r, x = a (m : ℕ)
      · obtain ⟨m, rfl⟩ := h
        simp
      · exfalso
        apply hx
        change (if h : ∃ m : Fin r, x = a (m : ℕ)
          then some (w (Classical.choose h)) else none) = none
        rw [dif_neg h]
    refine ⟨(Finset.finite_toSet _).subset hsub, fun x hx => ?_⟩
    have hmem := hsub hx
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, Set.mem_range] at hmem
    obtain ⟨m, rfl⟩ := hmem
    exact haF m
  -- 每种模式的布尔组合非空，取见证点
  have hex : ∀ (r : ℕ) (w : Fin r → Bool), ∃ ξ, ξ ∈ dr_comb (pw r w) := by
    intro r w
    by_contra hcon
    push Not at hcon
    have hempty : dr_comb (pw r w) = ∅ := eq_empty_of_forall_notMem hcon
    exact hF _ (hpw_valid r w) (hempty ▸ hI.empty_mem)
  choose ξ hξ using hex
  -- `w ↦ σ(ξ_w)` 单射
  have hinj : ∀ r : ℕ, Injective (fun w : Fin r → Bool => dr_sig a (ξ r w)) := by
    intro r w w' hww
    funext m
    have h1 : ξ r w ∈ a (m : ℕ) ↔ w m = true :=
      hξ r w (a (m : ℕ)) (w m) (hpw_a r w m)
    have h2 : ξ r w' ∈ a (m : ℕ) ↔ w' m = true :=
      hξ r w' (a (m : ℕ)) (w' m) (hpw_a r w' m)
    have h3 : ξ r w ∈ a (m : ℕ) ↔ ξ r w' ∈ a (m : ℕ) := by
      have hww' : dr_sig a (ξ r w) = dr_sig a (ξ r w') := hww
      have : (m : ℕ) ∈ dr_sig a (ξ r w) ↔ (m : ℕ) ∈ dr_sig a (ξ r w') := by
        rw [hww']
      exact this
    cases hwm : w m <;> cases hwm' : w' m <;> simp_all
  -- 计数矛盾：`2^r ≤ |range σ|` 对一切 `r`
  obtain ⟨r, hr⟩ : ∃ r, (range (dr_sig a)).ncard < r :=
    ⟨_, Nat.lt_succ_self _⟩
  have hle : 2 ^ r ≤ (range (dr_sig a)).ncard := by
    have h1 : (univ : Set (Fin r → Bool)).ncard = 2 ^ r := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      simp
    have h2 : ((fun w : Fin r → Bool => dr_sig a (ξ r w)) '' univ).ncard
        = 2 ^ r := by
      rw [Set.ncard_image_of_injective _ (hinj r), h1]
    rw [← h2]
    apply Set.ncard_le_ncard _ hfin
    rintro y ⟨w, -, rfl⟩
    exact ⟨ξ r w, rfl⟩
  have hlt : (range (dr_sig a)).ncard < 2 ^ r :=
    lt_of_lt_of_le hr r.lt_two_pow_self.le
  omega

/- §3 有限计数。 -/

/-- 扩张计数：`S` 上在 `D ⊆ S` 处取定值的全赋值恰有 `2^{|S|-|D|}` 个。 -/
lemma dr_card_ext {α : Type*} [DecidableEq α] (S D : Finset α) (hDS : D ⊆ S)
    (g : α → Bool) :
    (univ.filter (fun f : ↥S → Bool => ∀ x : ↥S, x.1 ∈ D → f x = g x.1)).card
      = 2 ^ (S.card - D.card) := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr
    (α := {f : ↥S → Bool // ∀ x : ↥S, x.1 ∈ D → f x = g x.1})
    (β := ↥(S \ D) → Bool)
    { toFun := fun f x => f.1 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
      invFun := fun h => ⟨fun x => if hx : x.1 ∈ D then g x.1
        else h ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩,
        fun x hx => dif_pos hx⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext x
        by_cases hx : x.1 ∈ D
        · simp only [dif_pos hx]
          exact (hf x hx).symm
        · simp only [dif_neg hx]
      right_inv := by
        intro h
        funext x
        simp only [dif_neg (Finset.mem_sdiff.mp x.2).2] }]
  simp [Finset.card_sdiff_of_subset hDS]

/-- 大小为 `n` 的两两不相容赋值至多 `2^n` 个：扩张到公共定义域
`S` 后每族 `2^{|S|-n}` 个全赋值两两不交。 -/
lemma dr_card_le_of_incompat {ι : Type*} (s : Finset ι) (p : ι → DR_P κ)
    (n : ℕ) (hfin : ∀ i ∈ s, (dr_dom (p i)).Finite)
    (hcard : ∀ i ∈ s, (dr_dom (p i)).ncard = n)
    (hinc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ dr_compat (p i) (p j)) :
    s.card ≤ 2 ^ n := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  -- 每 `i ∈ s` 的定义域取为 Finset `D i`
  have hDexists : ∀ i, ∃ D : Finset (Set κ), i ∈ s → (↑D : Set (Set κ)) = dr_dom (p i) := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨(hfin i hi).toFinset, fun _ => Set.Finite.coe_toFinset _⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose D hD using hDexists
  set S := s.biUnion D with hS
  have hDS : ∀ i ∈ s, D i ⊆ S := fun i hi => Finset.subset_biUnion_of_mem D hi
  have hDcard : ∀ i ∈ s, (D i).card = n := by
    intro i hi
    have h1 : (↑(D i) : Set (Set κ)).ncard = n := by
      rw [hD i hi]; exact hcard i hi
    simpa using h1
  -- `E i`：`S` 上扩张 `p i` 的全赋值
  set E : ι → Finset (↥S → Bool) := fun i =>
    univ.filter (fun f => ∀ x : ↥S, x.1 ∈ D i → f x = (p i x.1).getD false)
    with hE
  have hEcard : ∀ i ∈ s, (E i).card = 2 ^ (S.card - n) := by
    intro i hi
    rw [hE]
    simp only []
    rw [dr_card_ext S (D i) (hDS i hi) (fun x => (p i x).getD false),
      hDcard i hi]
  have hdisj : (s : Set ι).PairwiseDisjoint E := by
    intro i hi j hj hij
    show Disjoint (E i) (E j)
    rw [Finset.disjoint_left]
    intro f hfi hfj
    apply hinc i hi j hj hij
    intro x b c hxb hxc
    have hxDi : x ∈ D i := by
      have : x ∈ dr_dom (p i) := by simp [dr_dom, hxb]
      rwa [← hD i hi] at this
    have hxDj : x ∈ D j := by
      have : x ∈ dr_dom (p j) := by simp [dr_dom, hxc]
      rwa [← hD j hj] at this
    have h1 : f ⟨x, hDS i hi hxDi⟩ = b := by
      have := (Finset.mem_filter.mp hfi).2 ⟨x, hDS i hi hxDi⟩ hxDi
      simpa [hxb] using this
    have h2 : f ⟨x, hDS i hi hxDi⟩ = c := by
      have := (Finset.mem_filter.mp hfj).2 ⟨x, hDS i hi hxDi⟩ hxDj
      simpa [hxc] using this
    rw [h1] at h2; exact h2
  have hnS : n ≤ S.card := by
    have := Finset.card_le_card (hDS i₀ hi₀)
    rwa [hDcard i₀ hi₀] at this
  have hle : s.card * 2 ^ (S.card - n) ≤ 2 ^ n * 2 ^ (S.card - n) := by
    calc s.card * 2 ^ (S.card - n)
        = ∑ _i ∈ s, 2 ^ (S.card - n) := by simp [Finset.sum_const]
      _ = ∑ i ∈ s, (E i).card :=
          Finset.sum_congr rfl fun i hi => (hEcard i hi).symm
      _ = (s.biUnion E).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (univ : Finset (↥S → Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ n * 2 ^ (S.card - n) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_bool, ← pow_add, Nat.add_sub_cancel' hnS]
  exact Nat.le_of_mul_le_mul_right hle (pow_pos (by decide) _)

/-- §3 不相容性：`t ∩ u` 有限时，`t`、`u` 的任何见证赋值不相容。
否则 `B_{p∪q} ⊆_I U(t∩u) ∈ id_I(F)`，与 `B_{p∪q} ∉ id_I(F)` 矛盾。 -/
lemma dr_incompat_of_ad (hI : DR_Ideal I) (hF : dr_indep I F)
    {a : ℕ → Set κ} (ha_inj : Injective a) (haF : ∀ m, a m ∈ F)
    {t u : Set (Set ℕ)} (hfin : (t ∩ u).Finite)
    {p q : DR_P κ} (hp : dr_valid F p) (hq : dr_valid F q)
    (hpt : dr_subI I (dr_comb p) (dr_U a t))
    (hqu : dr_subI I (dr_comb q) (dr_U a u)) :
    ¬ dr_compat p q := by
  intro hcompat
  have hsub : dr_subI I (dr_comb (dr_union p q)) (dr_U a (t ∩ u)) := by
    rw [← dr_comb_inter_union hcompat, dr_U_inter]
    apply hI.subset_mem (hI.union_mem hpt hqu)
    intro ξ hξ
    simp only [mem_diff, mem_inter_iff, mem_union] at hξ ⊢
    tauto
  have hdens : dr_dens I F (dr_U a (t ∩ u)) := by
    have h := dr_finite_union_fiber_dens hI hF ha_inj haF hfin.toFinset
    rwa [Set.Finite.coe_toFinset] at h
  exact dr_comb_not_dens hF (dr_valid_union hp hq)
    (dr_dens_of_subI hI hsub hdens)

/-- §3 主定理（计数部分）：`G` 不含不可数两两交有限的子族。
原文中 `P ⊆ G` 的存在由 Baire 性质与完美几乎不交族引理给出，
此处以假设进入（见文件头）。极大性在本计数中未用（原文进一步观察）。 -/
theorem dr_G_no_ad_family (hI : DR_Ideal I) (hF : dr_indep I F)
    {a : ℕ → Set κ} (ha_inj : Injective a) (haF : ∀ m, a m ∈ F)
    {P : Set (Set (Set ℕ))} (hP : P ⊆ dr_G I F a)
    (hPunc : ¬ P.Countable)
    (hPad : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).Finite) : False := by
  classical
  -- 每 `t ∈ P` 取最小大小的见证赋值 `p t`
  have hex : ∀ t : P, ∃ p : DR_P κ, dr_valid F p ∧
      dr_subI I (dr_comb p) (dr_U a t.1) ∧
      ∀ q : DR_P κ, dr_valid F q → dr_subI I (dr_comb q) (dr_U a t.1) →
        (dr_dom p).ncard ≤ (dr_dom q).ncard := by
    intro t
    obtain ⟨p₀, hp₀, hsub₀⟩ := hP t.2
    set Sz := {n : ℕ | ∃ p : DR_P κ, dr_valid F p ∧
      dr_subI I (dr_comb p) (dr_U a t.1) ∧ (dr_dom p).ncard = n} with hSz
    have hexn : ∃ n, n ∈ Sz := ⟨_, p₀, hp₀, hsub₀, rfl⟩
    obtain ⟨p, hp, hsub, hcard⟩ := Nat.find_spec hexn
    refine ⟨p, hp, hsub, fun q hq hqsub => ?_⟩
    rw [hcard]
    exact Nat.find_min' hexn ⟨q, hq, hqsub, rfl⟩
  choose p hp using hex
  -- `P_n = {t : P | |dom (p t)| = n}` 有限且 `|P_n| ≤ 2^n`
  have hPn : ∀ n : ℕ, {t : P | (dr_dom (p t)).ncard = n}.Finite := by
    intro n
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨s, hsP, hscard⟩ := hinf.exists_subset_card_eq (2 ^ n + 1)
    have hle := dr_card_le_of_incompat s p n
      (fun t _ => (hp t).1.1)
      (fun t ht => hsP ht)
      (fun t ht u hu htu => by
        apply dr_incompat_of_ad hI hF ha_inj haF _ (hp t).1 (hp u).1
          (hp t).2.1 (hp u).2.1
        exact hPad t.1 t.2 u.1 u.2 (fun h => htu (Subtype.ext h)))
    omega
  -- `P` 是可数个有限集之并，故可数，矛盾
  apply hPunc
  have hcover : (univ : Set P) = ⋃ n : ℕ, {t : P | (dr_dom (p t)).ncard = n} := by
    ext t
    simp
  have hcount : (univ : Set P).Countable := by
    rw [hcover]
    exact Set.countable_iUnion fun n => (hPn n).countable
  exact Set.countable_univ_iff.mp hcount
