import AlmostTranslationInvariant

/-!
# Q5.2(2) 正测度情形与 Q5.2(3) 左零幂等对的结论

正有限可加测度的积分用下简单和的上确界定义，卷积
`(μ*μ)(A) = ∫ μ(A−x) dμ(x)`。正 ATI 测度必幂等；
平移不变概率测度必幂等。左零幂等对的算术平均幂等、
取值为 1/2 且不是 ATI。
-/

namespace AlmostTranslationInvariant
open Filter Set
open scoped Classical BigOperators
noncomputable section

local instance : AddSemigroup (Ultrafilter ℤ) := Ultrafilter.addSemigroup

/-- 正有限可加测度（定义在 ℤ 的全部子集上）。 -/
def PosFA (μ : Set ℤ → ℝ) : Prop :=
    (∀ A, 0 ≤ μ A) ∧ ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B

theorem fa_empty {μ : Set ℤ → ℝ} (hμ : PosFA μ) : μ ∅ = 0 := by
  have h := hμ.2 ∅ ∅ (by simp)
  simp at h
  linarith

theorem fa_mono {μ : Set ℤ → ℝ} (hμ : PosFA μ) {A B : Set ℤ} (h : A ⊆ B) :
    μ A ≤ μ B := by
  have he : B = A ∪ (B \ A) := (Set.union_diff_cancel h).symm
  have hd : Disjoint A (B \ A) := disjoint_sdiff_self_right
  rw [he, hμ.2 A _ hd]
  linarith [hμ.1 (B \ A)]

theorem fa_compl {μ : Set ℤ → ℝ} (hμ : PosFA μ) (A : Set ℤ) :
    μ A + μ Aᶜ = μ univ := by
  have h := hμ.2 A Aᶜ disjoint_compl_right
  rw [Set.union_compl_self] at h
  exact h.symm

theorem fa_null_of_subset {μ : Set ℤ → ℝ} (hμ : PosFA μ) {A B : Set ℤ}
    (hB : μ B = 0) (h : A ⊆ B) : μ A = 0 :=
  le_antisymm (hB ▸ fa_mono hμ h) (hμ.1 A)

/-- 有限两两不交族上的有限可加性。 -/
theorem fa_biUnion {μ : Set ℤ → ℝ} (hμ : PosFA μ) (t : Finset ι)
    (C : ι → Set ℤ)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (C i) (C j)) :
    μ (⋃ i ∈ t, C i) = ∑ i ∈ t, μ (C i) := by
  induction t using Finset.induction_on with
  | empty => simp [fa_empty hμ]
  | @insert a t ha ih =>
    have hs : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (C i) (C j) :=
      fun i hi j hj hne => hd i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hne
    have hdis : Disjoint (C a) (⋃ i ∈ t, C i) := by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
      have hne : a ≠ i := fun he => ha (he.symm ▸ hi)
      exact Set.disjoint_left.mp
        (hd a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) hne) hx hxi
    have heq : (⋃ i ∈ insert a t, C i) = C a ∪ (⋃ i ∈ t, C i) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨i, (hia | hit), hx⟩
        · exact Or.inl (hia ▸ hx)
        · exact Or.inr ⟨i, hit, hx⟩
      · rintro (hx | ⟨i, hit, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hit, hx⟩
    rw [heq, hμ.2 _ _ hdis, ih hs, Finset.sum_insert ha]

/-- 简单函数的积分：按值域纤维求和。 -/
def simpleInt (μ : Set ℤ → ℝ) (g : ℤ → ℝ) (hg : (Set.range g).Finite) : ℝ :=
    ∑ y ∈ hg.toFinset, y * μ (g ⁻¹' {y})

theorem simpleInt_eq_sum {μ : Set ℤ → ℝ} (hμ : PosFA μ) {g : ℤ → ℝ}
    (hg : (Set.range g).Finite) {s : Finset ℝ} (hs : Set.range g ⊆ s) :
    simpleInt μ g hg = ∑ y ∈ s, y * μ (g ⁻¹' {y}) := by
  unfold simpleInt
  apply Finset.sum_subset
  · intro y hy
    exact hs (hg.mem_toFinset.mp hy)
  · intro y _ hy
    have hgy : y ∉ Set.range g := fun h => hy (hg.mem_toFinset.mpr h)
    have : g ⁻¹' {y} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun h => hgy ⟨x, h⟩
    rw [this, fa_empty hμ, mul_zero]

/-- 按另一简单函数的纤维剖分测度。 -/
theorem fa_partition {μ : Set ℤ → ℝ} (hμ : PosFA μ) (A : Set ℤ)
    {h : ℤ → ℝ} {t : Finset ℝ} (ht : Set.range h ⊆ t) :
    μ A = ∑ z ∈ t, μ (A ∩ h ⁻¹' {z}) := by
  have heq : A = ⋃ z ∈ t, (A ∩ h ⁻¹' {z}) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨h x, ht ⟨x, rfl⟩, hx, rfl⟩
    · rintro ⟨z, _, hx, _⟩
      exact hx
  nth_rewrite 1 [heq]
  apply fa_biUnion hμ t (fun z => A ∩ h ⁻¹' {z})
  intro i _ j _ hne
  apply Set.disjoint_left.mpr
  rintro x ⟨_, hxi⟩ ⟨_, hxj⟩
  exact hne (hxi.symm.trans hxj)

/-- 简单积分的单调性：共同剖分后逐项比较。 -/
theorem simpleInt_mono {μ : Set ℤ → ℝ} (hμ : PosFA μ) {g h : ℤ → ℝ}
    (hg : (Set.range g).Finite) (hh : (Set.range h).Finite) (hle : g ≤ h) :
    simpleInt μ g hg ≤ simpleInt μ h hh := by
  set s := hg.toFinset with hs
  set t := hh.toFinset with ht
  have hgs : Set.range g ⊆ s := fun y hy => hg.mem_toFinset.mpr hy
  have hht : Set.range h ⊆ t := fun y hy => hh.mem_toFinset.mpr hy
  have step1 : simpleInt μ g hg
      = ∑ y ∈ s, ∑ z ∈ t, y * μ (g ⁻¹' {y} ∩ h ⁻¹' {z}) := by
    rw [simpleInt_eq_sum hμ hg hgs]
    apply Finset.sum_congr rfl
    intro y _
    rw [fa_partition hμ (g ⁻¹' {y}) hht, Finset.mul_sum]
  have step2 : simpleInt μ h hh
      = ∑ y ∈ s, ∑ z ∈ t, z * μ (g ⁻¹' {y} ∩ h ⁻¹' {z}) := by
    rw [simpleInt_eq_sum hμ hh hht, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [fa_partition hμ (h ⁻¹' {y}) hgs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Set.inter_comm]
  rw [step1, step2]
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  by_cases hcell : (g ⁻¹' {y} ∩ h ⁻¹' {z}).Nonempty
  · obtain ⟨x, hx⟩ := hcell
    have hyz : y ≤ z := by
      have h1 : g x = y := hx.1
      have h2 : h x = z := hx.2
      have := hle x
      rw [h1, h2] at this
      exact this
    exact mul_le_mul_of_nonneg_right hyz (hμ.1 _)
  · have hempty : g ⁻¹' {y} ∩ h ⁻¹' {z} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hcell
    rw [hempty, fa_empty hμ, mul_zero, mul_zero]

/-- 两值简单函数的积分。 -/
theorem simpleInt_two {μ : Set ℤ → ℝ} (hμ : PosFA μ) (E : Set ℤ) (c d : ℝ)
    (hg : (Set.range (fun x => if x ∈ E then c else d)).Finite) :
    simpleInt μ (fun x => if x ∈ E then c else d) hg = c * μ E + d * μ Eᶜ := by
  have hsub : Set.range (fun x => if x ∈ E then c else d) ⊆ ↑({c, d} : Finset ℝ) := by
    rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ E <;> simp [hx]
  rw [simpleInt_eq_sum hμ hg hsub]
  by_cases hcd : c = d
  · have hset : ({c, d} : Finset ℝ) = {c} := by simp [hcd]
    rw [hset, Finset.sum_singleton]
    have hfiber : (fun x => if x ∈ E then c else d) ⁻¹' {c} = univ := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx, hcd]
    rw [hfiber, ← fa_compl hμ E, hcd]
    ring
  · rw [Finset.sum_pair hcd]
    have hf1 : (fun x => if x ∈ E then c else d) ⁻¹' {c} = E := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx, hcd, Ne.symm hcd]
    have hf2 : (fun x => if x ∈ E then c else d) ⁻¹' {d} = Eᶜ := by
      ext x
      by_cases hx : x ∈ E <;> simp [hx, hcd, Ne.symm hcd]
    rw [hf1, hf2]

theorem finite_range_two (E : Set ℤ) (c d : ℝ) :
    (Set.range (fun x => if x ∈ E then c else d)).Finite := by
  apply Set.Finite.subset ((Set.finite_singleton d).insert c)
  rintro y ⟨x, rfl⟩
  by_cases hx : x ∈ E <;> simp [hx]

/-- 有界函数的积分：下简单和的上确界。 -/
def faInt (μ : Set ℤ → ℝ) (f : ℤ → ℝ) : ℝ :=
    sSup {t | ∃ g, ∃ hg : (Set.range g).Finite, g ≤ f ∧ t = simpleInt μ g hg}

/-- 关键引理：f 在全测度集上恒为 c 时积分等于 c·μ(univ)。 -/
theorem faInt_eq_of_ae_const {μ : Set ℤ → ℝ} (hμ : PosFA μ) {f : ℤ → ℝ}
    {M c : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hE : μ {x | f x = c} = μ univ) :
    faInt μ f = c * μ univ := by
  set E := {x | f x = c} with hEdef
  have hEc : μ Eᶜ = 0 := by
    have h := fa_compl hμ E
    rw [hE] at h
    linarith
  have hupper : ∀ t ∈ {t | ∃ g, ∃ hg : (Set.range g).Finite, g ≤ f ∧
      t = simpleInt μ g hg}, t ≤ c * μ univ := by
    rintro t ⟨g, hg, hgf, rfl⟩
    have hgh : g ≤ (fun x => if x ∈ E then c else M) := by
      intro x
      by_cases hx : x ∈ E
      · simp only [hx, if_true]
        have hfx : f x = c := hx
        exact hfx ▸ hgf x
      · simp only [hx, if_false]
        exact le_trans (hgf x) (le_trans (le_abs_self _) (hM x))
    calc simpleInt μ g hg
        ≤ simpleInt μ (fun x => if x ∈ E then c else M) (finite_range_two E c M) :=
          simpleInt_mono hμ hg _ hgh
      _ = c * μ E + M * μ Eᶜ := simpleInt_two hμ E c M _
      _ = c * μ univ := by rw [hE, hEc]; ring
  have hnonempty : {t | ∃ g, ∃ hg : (Set.range g).Finite, g ≤ f ∧
      t = simpleInt μ g hg}.Nonempty := by
    refine ⟨simpleInt μ (fun x => if x ∈ E then c else -M) (finite_range_two E c (-M)),
      _, _, ?_, rfl⟩
    intro x
    by_cases hx : x ∈ E
    · simp only [hx, if_true]
      exact le_of_eq hx.symm
    · simp only [hx, if_false]
      have h := hM x
      rw [abs_le] at h
      linarith [h.1]
  apply le_antisymm
  · exact csSup_le hnonempty hupper
  · have hmem : c * μ univ ∈ {t | ∃ g, ∃ hg : (Set.range g).Finite, g ≤ f ∧
        t = simpleInt μ g hg} := by
      refine ⟨fun x => if x ∈ E then c else -M, finite_range_two E c (-M), ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ E
        · simp only [hx, if_true]
          exact le_of_eq hx.symm
        · simp only [hx, if_false]
          have h := hM x
          rw [abs_le] at h
          linarith [h.1]
      · rw [simpleInt_two hμ E c (-M) _, hE, hEc]
        ring
    exact le_csSup (⟨c * μ univ, hupper⟩ : BddAbove _) hmem

/-- 简单函数的积分等于其简单积分。 -/
theorem faInt_simple {μ : Set ℤ → ℝ} (hμ : PosFA μ) {f : ℤ → ℝ}
    (hf : (Set.range f).Finite) :
    faInt μ f = simpleInt μ f hf := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨simpleInt μ f hf, f, hf, le_refl f, rfl⟩
    · rintro t ⟨g, hg, hgf, rfl⟩
      exact simpleInt_mono hμ hg hf hgf
  · apply le_csSup
    · refine ⟨simpleInt μ f hf, ?_⟩
      rintro t ⟨g, hg, hgf, rfl⟩
      exact simpleInt_mono hμ hg hf hgf
    · exact ⟨f, hf, le_refl f, rfl⟩

/-- 卷积 `(μ*μ)(A) = ∫ μ(A−x) dμ(x)`。 -/
def conv (μ : Set ℤ → ℝ) (A : Set ℤ) : ℝ :=
    faInt μ (fun x => μ (shift A x))

def Idempotent (μ : Set ℤ → ℝ) : Prop := ∀ A, conv μ A = μ A

theorem conv_bounded {μ : Set ℤ → ℝ} (hμ : PosFA μ) (A : Set ℤ) :
    ∀ x, |μ (shift A x)| ≤ μ univ := by
  intro x
  rw [abs_of_nonneg (hμ.1 _)]
  exact fa_mono hμ (Set.subset_univ _)

/-- Q5.2(2) 正测度情形：正 ATI 测度必有 μ(ℤ)=1 且幂等。 -/
theorem question5_2_2_positive {μ : Set ℤ → ℝ} (hμ : PosFA μ) (hati : ATI μ) :
    μ univ = 1 ∧ Idempotent μ := by
  have huniv : μ univ = 1 := by
    have h := hati ∅
    have hset : {x | μ (shift ∅ x) = μ ∅} = univ := by
      ext x
      simp [shift]
    rwa [hset] at h
  refine ⟨huniv, fun A => ?_⟩
  unfold conv
  rw [faInt_eq_of_ae_const (c := μ A) hμ (conv_bounded hμ A)
    ((hati A).trans huniv.symm), huniv, mul_one]

/-- 平移不变概率测度必幂等。 -/
theorem idempotent_of_translationInvariant {μ : Set ℤ → ℝ} (hμ : PosFA μ)
    (hti : TranslationInvariant μ) (huniv : μ univ = 1) :
    Idempotent μ := by
  intro A
  unfold conv
  rw [faInt_eq_of_ae_const (c := μ A) hμ (conv_bounded hμ A) (by
    have hset : {x | μ (shift A x) = μ A} = univ := by
      ext x
      simp [hti A x]
    rw [hset]), huniv, mul_one]

theorem ufValue_eq_one_iff (u : BetaZ) (A : Set ℤ) :
    ufValue u A = 1 ↔ A ∈ u := by
  unfold ufValue
  by_cases h : A ∈ u <;> simp [h]

theorem ufValue_eq_zero_iff (u : BetaZ) (A : Set ℤ) :
    ufValue u A = 0 ↔ A ∉ u := by
  unfold ufValue
  by_cases h : A ∈ u <;> simp [h]

theorem meanCharge_posFA (p q : BetaZ) : PosFA (meanCharge p q) := by
  have h := meanCharge_probability p q
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- 左零幂等对：p+q=p、q+p=q。此时平均测度在每个 A 上
几乎处处取 1 或 0，取 1/2 的集合测度为零，且平均测度幂等。 -/
theorem leftZero_meanCharge (p q : BetaZ)
    (hpp : p + p = p) (hqq : q + q = q) (hpq : p + q = p) (hqp : q + p = q)
    (A : Set ℤ) :
    meanCharge p q {x | meanCharge p q (shift A x) = 1 / 2} = 0 ∧
    conv (meanCharge p q) A = meanCharge p q A := by
  set μ := meanCharge p q with hμdef
  have hμ : PosFA μ := meanCharge_posFA p q
  have huniv : μ univ = 1 := (meanCharge_probability p q).2.1
  set f : ℤ → ℝ := fun x => μ (shift A x) with hfdef
  set E1 : Set ℤ := {x | f x = 1} with hE1def
  set E0 : Set ℤ := {x | f x = 0} with hE0def
  have hE1 : E1 = {x | shift A x ∈ p} ∩ {x | shift A x ∈ q} := by
    ext x
    simp only [hE1def, hfdef, hμdef, meanCharge, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h
      have h1 := ufValue_le_one p (shift A x)
      have h2 := ufValue_le_one q (shift A x)
      have e1 : ufValue p (shift A x) = 1 := by linarith
      have e2 : ufValue q (shift A x) = 1 := by linarith
      exact ⟨(ufValue_eq_one_iff p _).mp e1, (ufValue_eq_one_iff q _).mp e2⟩
    · rintro ⟨h1, h2⟩
      rw [(ufValue_eq_one_iff p _).mpr h1, (ufValue_eq_one_iff q _).mpr h2]
      norm_num
  have hE0 : E0 = {x | shift A x ∈ p}ᶜ ∩ {x | shift A x ∈ q}ᶜ := by
    ext x
    simp only [hE0def, hfdef, hμdef, meanCharge, Set.mem_setOf_eq, Set.mem_inter_iff,
      Set.mem_compl_iff]
    constructor
    · intro h
      have h1 := ufValue_nonneg p (shift A x)
      have h2 := ufValue_nonneg q (shift A x)
      have e1 : ufValue p (shift A x) = 0 := by linarith
      have e2 : ufValue q (shift A x) = 0 := by linarith
      exact ⟨(ufValue_eq_zero_iff p _).mp e1, (ufValue_eq_zero_iff q _).mp e2⟩
    · rintro ⟨h1, h2⟩
      rw [(ufValue_eq_zero_iff p _).mpr h1, (ufValue_eq_zero_iff q _).mpr h2]
      norm_num
  -- E1 在 p 中当且仅当 A 在 p 中，在 q 中当且仅当 A 在 q 中
  have hE1p : E1 ∈ p ↔ A ∈ p := by
    rw [hE1]
    constructor
    · intro h
      have h1 := (mem_add_shift p p A).mpr (Filter.mem_of_superset h Set.inter_subset_left)
      rwa [hpp] at h1
    · intro hA
      apply Filter.inter_mem
      · exact (mem_add_shift p p A).mp (by rw [hpp]; exact hA)
      · exact (mem_add_shift p q A).mp (by rw [hpq]; exact hA)
  have hE1q : E1 ∈ q ↔ A ∈ q := by
    rw [hE1]
    constructor
    · intro h
      have h1 := (mem_add_shift q q A).mpr (Filter.mem_of_superset h Set.inter_subset_right)
      rwa [hqq] at h1
    · intro hA
      apply Filter.inter_mem
      · exact (mem_add_shift q p A).mp (by rw [hqp]; exact hA)
      · exact (mem_add_shift q q A).mp (by rw [hqq]; exact hA)
  have hE0p : E0 ∈ p ↔ A ∉ p := by
    rw [hE0]
    constructor
    · intro h hA
      have h1 : {x | shift A x ∈ p} ∈ p := (mem_add_shift p p A).mp (by rw [hpp]; exact hA)
      have h2 := Filter.mem_of_superset h Set.inter_subset_left
      exact (Ultrafilter.compl_mem_iff_notMem.mp h2) h1
    · intro hA
      apply Filter.inter_mem
      · apply Ultrafilter.compl_mem_iff_notMem.mpr
        intro h1
        have h2 := (mem_add_shift p p A).mpr h1
        rw [hpp] at h2
        exact hA h2
      · apply Ultrafilter.compl_mem_iff_notMem.mpr
        intro h1
        have h2 := (mem_add_shift p q A).mpr h1
        rw [hpq] at h2
        exact hA h2
  have hE0q : E0 ∈ q ↔ A ∉ q := by
    rw [hE0]
    constructor
    · intro h hA
      have h1 : {x | shift A x ∈ q} ∈ q := (mem_add_shift q q A).mp (by rw [hqq]; exact hA)
      have h2 := Filter.mem_of_superset h Set.inter_subset_right
      exact (Ultrafilter.compl_mem_iff_notMem.mp h2) h1
    · intro hA
      apply Filter.inter_mem
      · apply Ultrafilter.compl_mem_iff_notMem.mpr
        intro h1
        have h2 := (mem_add_shift q p A).mpr h1
        rw [hqp] at h2
        exact hA h2
      · apply Ultrafilter.compl_mem_iff_notMem.mpr
        intro h1
        have h2 := (mem_add_shift q q A).mpr h1
        rw [hqq] at h2
        exact hA h2
  have hμE1 : μ E1 = μ A := by
    unfold μ meanCharge
    by_cases hpA : A ∈ p <;> by_cases hqA : A ∈ q <;>
      simp [ufValue, hpA, hqA, hE1p, hE1q]
  have hμE0 : μ E0 = 1 - μ A := by
    unfold μ meanCharge
    by_cases hpA : A ∈ p <;> by_cases hqA : A ∈ q <;>
      simp [ufValue, hpA, hqA, hE0p, hE0q] <;> ring
  have hdis : Disjoint E1 E0 := by
    apply Set.disjoint_left.mpr
    intro x hx1 hx0
    have : (1 : ℝ) = 0 := hx1.symm.trans hx0
    norm_num at this
  have hμunion : μ (E1 ∪ E0) = 1 := by
    rw [hμ.2 E1 E0 hdis, hμE1, hμE0]
    ring
  have hhalf : μ {x | f x = 1 / 2} = 0 := by
    apply fa_null_of_subset hμ (B := (E1 ∪ E0)ᶜ)
    · have h := fa_compl hμ (E1 ∪ E0)
      rw [hμunion, huniv] at h
      linarith
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_compl_iff, Set.mem_union, hE1def, hE0def, Set.mem_setOf_eq,
        not_or]
      constructor <;> intro hfx <;> rw [hfx] at hx <;> norm_num at hx
  refine ⟨hhalf, ?_⟩
  -- f 只取 0、1/2、1 三个值，积分按纤维求和
  have hrange : Set.range f ⊆ ↑({0, 1 / 2, 1} : Finset ℝ) := by
    rintro y ⟨x, rfl⟩
    have h1 : ufValue p (shift A x) = 0 ∨ ufValue p (shift A x) = 1 := by
      by_cases h : shift A x ∈ p
      · exact Or.inr ((ufValue_eq_one_iff p _).mpr h)
      · exact Or.inl ((ufValue_eq_zero_iff p _).mpr h)
    have h2 : ufValue q (shift A x) = 0 ∨ ufValue q (shift A x) = 1 := by
      by_cases h : shift A x ∈ q
      · exact Or.inr ((ufValue_eq_one_iff q _).mpr h)
      · exact Or.inl ((ufValue_eq_zero_iff q _).mpr h)
    simp only [hfdef, hμdef, meanCharge, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hfin : (Set.range f).Finite :=
    Set.Finite.subset (by simp) hrange
  unfold conv
  rw [faInt_simple hμ hfin, simpleInt_eq_sum hμ hfin hrange]
  have hfiber1 : f ⁻¹' {1} = E1 := rfl
  have hfiber0 : f ⁻¹' {0} = E0 := rfl
  have hfiberh : f ⁻¹' {1 / 2} = {x | f x = 1 / 2} := rfl
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_singleton, hfiber1, hfiber0, hfiberh, hμE1, hμE0, hhalf]
  ring

/-- Q5.2(3)：左零幂等对的平均测度幂等、取 1/2、不是 ATI。
存在性（同一极小左理想中两个不同幂等元）见下。 -/
theorem question5_2_3_of_pair (p q : BetaZ) (hpq_ne : p ≠ q)
    (hpp : p + p = p) (hqq : q + q = q) (hpq : p + q = p) (hqp : q + p = q) :
    FinitelyAdditiveProbability (meanCharge p q) ∧
    Idempotent (meanCharge p q) ∧
    (∃ A, meanCharge p q A = 1 / 2) ∧ ¬ ATI (meanCharge p q) := by
  have hex : ∃ A, (A ∈ p ∧ A ∉ q) ∨ (A ∈ q ∧ A ∉ p) := by
    by_contra h
    push_neg at h
    apply hpq_ne
    ext A
    constructor
    · intro hA
      by_contra hqA
      exact hqA ((h A).1 hA)
    · intro hA
      by_contra hpA
      exact hpA ((h A).2 hA)
  obtain ⟨A, hA⟩ := hex
  have hhalfA : meanCharge p q A = 1 / 2 := by
    unfold meanCharge
    rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ufValue, h1, h2] <;> norm_num
  refine ⟨meanCharge_probability p q,
    fun B => (leftZero_meanCharge p q hpp hqq hpq hqp B).2,
    ⟨A, hhalfA⟩, ?_⟩
  intro hati
  have h1 := hati A
  rw [hhalfA] at h1
  have h0 := (leftZero_meanCharge p q hpp hqq hpq hqp A).1
  rw [h0] at h1
  norm_num at h1

end
end AlmostTranslationInvariant
