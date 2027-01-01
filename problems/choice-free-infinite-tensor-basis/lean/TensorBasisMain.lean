/-
形式化范围：主文 §2–§4（F = F₃）。
§2 典范伴随线：重复序列 δ、d : Q → Q 单射、典范张量 e_{d(q)}；
§3 配对分块基 B（公式 (6)）为 V 的 Hamel 基；
§4 简单张量基的 Baire 类障碍：P = {x : t_x ∈ 简单张量基} 无 Baire 性质。
§1 直线分解见 TensorLineDecomp；分块组装与 Baire 引理见 TensorFiniteField。
基集合 B 的定义不选代表元；坐标同构仅用于验证（Lean 含选择公理，
与原文 ZF 无选择性声明的区别同 §1 文件头）。
-/
import TensorLineDecomp
import TensorFiniteField

namespace Cft

/-- 代表元 Q.out -/
noncomputable abbrev cft_rep (q : cft_Q) : cft_X := Quotient.out q

theorem cft_mk_rep (q : cft_Q) : cft_mk (cft_rep q) = q := Quotient.out_eq' q

/-- 坐标同构 V ≃ (Q →₀ F₃)，仅用于验证分块基 -/
noncomputable def cft_coord : cft_V ≃ₗ[ZMod 3] (cft_Q →₀ ZMod 3) :=
  (LinearEquiv.ofBijective
    (Finsupp.linearCombination (ZMod 3) (fun q => cft_t (cft_rep q).1)) (by
    constructor
    · intro l₁ l₂ hl
      ext q
      have hphi : ∀ l : cft_Q →₀ ZMod 3, cft_phi (cft_rep q)
          (Finsupp.linearCombination (ZMod 3) (fun r => cft_t (cft_rep r).1) l) = l q := by
        intro l
        rw [Finsupp.linearCombination_apply]
        show cft_phi (cft_rep q) (∑ r ∈ l.support, l r • cft_t (cft_rep r).1) = l q
        rw [map_sum, Finset.sum_eq_single q]
        · rw [map_smul, cft_phi_t_self, smul_eq_mul, mul_one]
        · intro r _ hrq
          rw [map_smul, cft_phi_t_eq_zero, smul_zero]
          intro hE0
          apply hrq
          have : cft_mk (cft_rep r) = cft_mk (cft_rep q) :=
            (Quotient.eq (r := cft_setoid)).mpr (cft_E0_symm hE0)
          rwa [cft_mk_rep, cft_mk_rep] at this
        · intro hq
          simp [Finsupp.notMem_support_iff.mp hq]
      rw [hl] at hphi
      exact (hphi l₁).symm.trans (hphi l₂)
    · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination,
        ← cft_line_iSup_eq_top]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨q, rfl⟩
        apply le_iSup cft_line q
        rw [← cft_mk_rep q, cft_line_mk]
        exact Submodule.mem_span_singleton_self _
      · apply iSup_le
        intro q
        rw [← cft_mk_rep q, cft_line_mk, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨q, rfl⟩)).symm

theorem cft_coord_symm_single (q : cft_Q) (a : ZMod 3) :
    cft_coord.symm (Finsupp.single q a) = a • cft_t (cft_rep q).1 := by
  show Finsupp.linearCombination (ZMod 3) (fun r => cft_t (cft_rep r).1)
      (Finsupp.single q a) = _
  rw [Finsupp.linearCombination_single]

theorem cft_mem_line_mk {x : cft_X} {u : cft_V} :
    u ∈ cft_line (cft_mk x) ↔ ∃ c : ZMod 3, u = c • cft_t x.1 := by
  rw [cft_line_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩

theorem cft_coord_of_mem_line {q : cft_Q} {u : cft_V} (hu : u ∈ cft_line q) :
    cft_coord u = Finsupp.single q (cft_coord u q) := by
  have hq' : cft_mk (cft_rep q) = q := cft_mk_rep q
  rw [← hq', cft_mem_line_mk] at hu
  obtain ⟨c, rfl⟩ := hu
  have h1 : cft_coord (c • cft_t (cft_rep q).1) = Finsupp.single q c := by
    apply cft_coord.eq_symm_apply.mp
    rw [cft_coord_symm_single]
  rw [h1]
  simp

theorem cft_coord_apply_eq_zero_of_mem_line {q r : cft_Q} {u : cft_V}
    (hu : u ∈ cft_line q) (hr : r ≠ q) : cft_coord u r = 0 := by
  rw [cft_coord_of_mem_line hu]
  simp [hr]

theorem cft_coord_apply_ne_zero_of_mem_line {q : cft_Q} {u : cft_V}
    (hu : u ∈ cft_line q) (hu0 : u ≠ 0) : cft_coord u q ≠ 0 := by
  intro h
  apply hu0
  apply cft_coord.injective (a₁ := u) (a₂ := 0)
  rw [map_zero, cft_coord_of_mem_line hu, h]
  simp

/- §2 典范伴随线 -/

/-- 重复序列 δ(x)_{2i} = δ(x)_{2i+1} = x_i -/
noncomputable def cft_dup (x : cft_X) : cft_X :=
  ⟨fun i => x.1 (i / 2), fun i => x.2 _⟩

theorem cft_dup_E0_iff {x y : cft_X} :
    cft_E0 (cft_dup x).1 (cft_dup y).1 ↔ cft_E0 x.1 y.1 := by
  constructor
  · intro h
    apply Set.Finite.subset
      (Set.Finite.preimage (f := fun i => 2 * i)
        (fun a₁ a₂ hab => by omega) h)
    intro i hi
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hi ⊢
    show x.1 ((2 * i) / 2) ≠ y.1 ((2 * i) / 2)
    rw [Nat.mul_div_cancel_left i (by norm_num)]
    exact hi
  · intro h
    obtain ⟨B, hB⟩ := h.bddAbove
    apply Set.Finite.subset (Set.finite_Iio (2 * B + 2))
    intro j hj
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hj ⊢
    by_contra hge
    push_neg at hge
    apply hj
    show x.1 (j / 2) = y.1 (j / 2)
    by_contra hne
    have := hB hne
    omega

/-- d : Q → Q，d([x]) = [δ(x)] -/
noncomputable def cft_d (q : cft_Q) : cft_Q :=
  Quotient.lift (fun x : cft_X => cft_mk (cft_dup x))
    (fun x y hxy => Quotient.sound (cft_dup_E0_iff.mpr hxy)) q

theorem cft_d_mk (x : cft_X) : cft_d (cft_mk x) = cft_mk (cft_dup x) := rfl

theorem cft_d_injective : Function.Injective cft_d := by
  intro q₁ q₂ h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  rw [cft_d_mk, cft_d_mk] at h
  have hE0 : cft_E0 (cft_dup x).1 (cft_dup y).1 :=
    (Quotient.eq (r := cft_setoid)).mp h
  exact Quotient.sound (cft_dup_E0_iff.mp hE0)

/-- 典范张量 ē(q) = t_{δ(x)}（x ∈ q 任意；偶数处不同故与 x 无关） -/
noncomputable def cft_ebar (q : cft_Q) : cft_V :=
  cft_t (cft_dup (cft_rep q)).1

theorem cft_ebar_eq_of_rep {q : cft_Q} {x : cft_X} (hx : cft_mk x = q) :
    cft_ebar q = cft_t (cft_dup x).1 := by
  have hE0 : cft_E0 (cft_rep q).1 x.1 := by
    have : cft_mk (cft_rep q) = cft_mk x := by rw [cft_mk_rep, hx]
    exact (Quotient.eq (r := cft_setoid)).mp this
  -- δx 由 δ(rep) 翻转偶数个坐标得到
  set S := hE0.toFinset.biUnion (fun i => {2 * i, 2 * i + 1}) with hS
  have hflip : (cft_dup x).1
      = fun j => if j ∈ S then -(cft_dup (cft_rep q)).1 j
        else (cft_dup (cft_rep q)).1 j := by
    funext j
    show x.1 (j / 2) = if j ∈ S then -(cft_rep q).1 (j / 2) else (cft_rep q).1 (j / 2)
    by_cases hj : j / 2 ∈ hE0.toFinset
    · have hjS : j ∈ S := by
        rw [hS]
        apply Finset.mem_biUnion.mpr
        refine ⟨j / 2, hj, ?_⟩
        have hjeq : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
        cases hjeq with
        | inl h => rw [h]; simp
        | inr h => rw [h]; simp
      rw [if_pos hjS]
      have hne : (cft_rep q).1 (j / 2) ≠ x.1 (j / 2) := by
        simpa using hj
      have h3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → b = -a := by decide
      exact h3 _ _ ((cft_rep q).2 _) (x.2 _) hne
    · have hjS : j ∉ S := by
        rw [hS]
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          not_exists, not_and]
        intro i hi hji
        apply hj
        have : j / 2 = i := by
          cases hji with
          | inl h => omega
          | inr h => omega
        rw [this]
        exact hi
      rw [if_neg hjS]
      by_contra hne
      exact hj (by simp [hE0, Ne.symm hne])
  have hcard : S.card = 2 * hE0.toFinset.card := by
    rw [hS, Finset.card_biUnion]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_pair (by omega : 2 * i ≠ 2 * i + 1)]
    · intro i _ i' _ hii'
      rw [Finset.disjoint_left]
      intro k hk hk'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
      omega
  show cft_t (cft_dup (cft_rep q)).1 = cft_t (cft_dup x).1
  rw [hflip, cft_t_flip, hcard, pow_mul]
  norm_num

theorem cft_ebar_ne_zero (q : cft_Q) : cft_ebar q ≠ 0 :=
  cft_t_ne_zero _

theorem cft_ebar_mem_line (q : cft_Q) : cft_ebar q ∈ cft_line (cft_d q) := by
  have h1 : cft_ebar q = cft_t (cft_dup (cft_rep q)).1 := rfl
  rw [h1, ← cft_mk_rep q, cft_d_mk, cft_line_mk]
  exact Submodule.mem_span_singleton_self _

/-- D = d[Q]，A = Q∖D，R = D∖d[A] -/
abbrev cft_D : Set cft_Q := Set.range cft_d
abbrev cft_A : Set cft_Q := cft_Dᶜ
abbrev cft_R : Set cft_Q := cft_D \ cft_d '' cft_A

/-- e_r（r ∈ D）：典范张量 -/
noncomputable def cft_eOf (r : cft_Q) : cft_V :=
  if h : r ∈ cft_D then cft_ebar (Classical.choose h) else 0

theorem cft_eOf_eq {q r : cft_Q} (h : cft_d q = r) : cft_eOf r = cft_ebar q := by
  have hr : r ∈ cft_D := ⟨q, h⟩
  unfold cft_eOf
  rw [dif_pos hr]
  obtain ⟨q0, hq0⟩ := Classical.choose_spec hr
  have : Classical.choose hr = q := cft_d_injective (by rw [hq0, h])
  rw [this]

theorem cft_eOf_mem_line {r : cft_Q} (hr : r ∈ cft_D) :
    cft_eOf r ∈ cft_line r ∧ cft_eOf r ≠ 0 := by
  obtain ⟨q, hq⟩ := hr
  rw [cft_eOf_eq hq, ← hq]
  exact ⟨cft_ebar_mem_line q, cft_ebar_ne_zero q⟩

/- §3 配对分块基 -/

/-- 原文 (6) 的基集合 B -/
noncomputable def cft_Bset : Set cft_V :=
  (⋃ q ∈ cft_A, {v | ∃ u, u ∈ cft_line q ∧ u ≠ 0 ∧ v = cft_ebar q + u})
    ∪ {v | ∃ r ∈ cft_R, v = cft_eOf r}

/-- 块指标：A 中 q 的配对块与 R 中 r 的单点块 -/
abbrev cft_blockIdx : Type := {q : cft_Q // q ∈ cft_A} ⊕ {r : cft_Q // r ∈ cft_R}

noncomputable def cft_blockOf (i : cft_Q) : cft_blockIdx :=
  if h : i ∈ cft_A then Sum.inl ⟨i, h⟩
  else if h2 : i ∈ cft_d '' cft_A then
    Sum.inl ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩
  else Sum.inr ⟨i, ⟨by
    show i ∈ cft_D
    by_contra hD
    exact h hD, h2⟩⟩

theorem cft_blockOf_of_mem_A {i : cft_Q} (h : i ∈ cft_A) :
    cft_blockOf i = Sum.inl ⟨i, h⟩ := dif_pos h

theorem cft_blockOf_d_of_mem_A {q : cft_Q} (hq : q ∈ cft_A) :
    cft_blockOf (cft_d q) = Sum.inl ⟨q, hq⟩ := by
  have h1 : cft_d q ∉ cft_A := fun h => h ⟨q, rfl⟩
  have h2 : cft_d q ∈ cft_d '' cft_A := ⟨q, hq, rfl⟩
  unfold cft_blockOf
  rw [dif_neg h1, dif_pos h2]
  obtain ⟨hq0, hq0'⟩ := Classical.choose_spec h2
  have : Classical.choose h2 = q := cft_d_injective hq0'
  rw [this]

theorem cft_blockOf_of_mem_R {r : cft_Q} (hr : r ∈ cft_R) :
    cft_blockOf r = Sum.inr ⟨r, hr⟩ := by
  have h1 : r ∉ cft_A := fun h => h hr.1
  unfold cft_blockOf
  rw [dif_neg h1, dif_neg hr.2]

theorem cft_blockOf_inl_iff {i : cft_Q} {q : {q : cft_Q // q ∈ cft_A}} :
    cft_blockOf i = Sum.inl q ↔ i = q.1 ∨ i = cft_d q.1 := by
  constructor
  · intro h
    by_cases hA : i ∈ cft_A
    · rw [cft_blockOf_of_mem_A hA] at h
      left
      exact congrArg (fun b => (Sum.inl.inj h).1) rfl
    · by_cases h2 : i ∈ cft_d '' cft_A
      · right
        have hchoose : Classical.choose h2 = q.1 := by
          have h' : cft_blockOf i
              = Sum.inl ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩ := by
            unfold cft_blockOf
            rw [dif_neg hA, dif_pos h2]
          rw [h'] at h
          exact congrArg Subtype.val (Sum.inl.inj h)
        obtain ⟨-, hi⟩ := Classical.choose_spec h2
        rw [← hi, hchoose]
      · exfalso
        have h' : cft_blockOf i = Sum.inr ⟨i, ⟨by
            show i ∈ cft_D
            by_contra hD
            exact hA hD, h2⟩⟩ := by
          unfold cft_blockOf
          rw [dif_neg hA, dif_neg h2]
        rw [h'] at h
        exact Sum.inr_ne_inl h
  · rintro (rfl | rfl)
    · exact cft_blockOf_of_mem_A q.2
    · exact cft_blockOf_d_of_mem_A q.2

theorem cft_blockOf_inr_iff {i : cft_Q} {r : {r : cft_Q // r ∈ cft_R}} :
    cft_blockOf i = Sum.inr r ↔ i = r.1 := by
  constructor
  · intro h
    by_cases hA : i ∈ cft_A
    · rw [cft_blockOf_of_mem_A hA] at h
      exact absurd h (Sum.inl_ne_inr)
    · by_cases h2 : i ∈ cft_d '' cft_A
      · exfalso
        have h' : cft_blockOf i
            = Sum.inl ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩ := by
          unfold cft_blockOf
          rw [dif_neg hA, dif_pos h2]
        rw [h'] at h
        exact Sum.inl_ne_inr h
      · have h' : cft_blockOf i = Sum.inr ⟨i, ⟨by
            show i ∈ cft_D
            by_contra hD
            exact hA hD, h2⟩⟩ := by
          unfold cft_blockOf
          rw [dif_neg hA, dif_neg h2]
        rw [h'] at h
        exact congrArg Subtype.val (Sum.inr.inj h)
  · rintro rfl
    exact cft_blockOf_of_mem_R r.2

/-- 块族：配对块 λ ↦ ē(q) + λ•t_{rep q}，单点块 e_r -/
noncomputable def cft_family :
    (Σ b : cft_blockIdx, Sum.elim (fun _ => (ZMod 3)ˣ) (fun _ => Unit) b) → cft_V :=
  fun a => match a with
    | ⟨Sum.inl q, lam⟩ => cft_ebar q.1 + (lam : ZMod 3) • cft_t (cft_rep q.1).1
    | ⟨Sum.inr r, _⟩ => cft_eOf r.1

theorem cft_family_inl (q : {q : cft_Q // q ∈ cft_A}) (lam : (ZMod 3)ˣ) :
    cft_family ⟨Sum.inl q, lam⟩
      = cft_ebar q.1 + (lam : ZMod 3) • cft_t (cft_rep q.1).1 := rfl

theorem cft_family_inr (r : {r : cft_Q // r ∈ cft_R}) (u : Unit) :
    cft_family ⟨Sum.inr r, u⟩ = cft_eOf r.1 := rfl

theorem cft_range_family : Set.range cft_family = cft_Bset := by
  apply le_antisymm
  · rintro _ ⟨⟨b, k⟩, rfl⟩
    cases b with
    | inl q =>
      left
      refine Set.mem_biUnion q.2 ⟨(k : ZMod 3) • cft_t (cft_rep q.1).1, ?_, ?_, rfl⟩
      · rw [← cft_mk_rep q.1, cft_line_mk]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · exact smul_ne_zero (Units.ne_zero _) (cft_t_ne_zero _)
    | inr r =>
      right
      exact ⟨r.1, r.2, rfl⟩
  · intro v hv
    cases hv with
    | inl hv =>
      obtain ⟨q, hq, u, hu, hu0, rfl⟩ := Set.mem_biUnion.mp hv
      have hq' : cft_mk (cft_rep q) = q := cft_mk_rep q
      rw [← hq', cft_mem_line_mk] at hu
      obtain ⟨c, rfl⟩ := hu
      have hc : c ≠ 0 := by
        rintro rfl
        simp at hu0
      exact ⟨⟨Sum.inl ⟨q, hq⟩, Units.mk0 c hc⟩, rfl⟩
    | inr hv =>
      obtain ⟨r, hr, rfl⟩ := hv
      exact ⟨⟨Sum.inr ⟨r, hr⟩, ()⟩, rfl⟩

theorem cft_d_ne_of_mem_A {q : cft_Q} (hq : q ∈ cft_A) : cft_d q ≠ q :=
  fun h => hq ⟨q, h⟩

/-- 配对块坐标：coord(ē(q)+λ•u₀) 在 q 处为 λβ、d(q) 处为 α -/
theorem cft_coord_family_inl_apply (q : {q : cft_Q // q ∈ cft_A})
    (lam : (ZMod 3)ˣ) (i : cft_Q) :
    cft_coord (cft_family ⟨Sum.inl q, lam⟩) i
      = cft_coord (cft_ebar q.1) i
        + (lam : ZMod 3) * cft_coord (cft_t (cft_rep q.1).1) i := by
  rw [cft_family_inl, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]

theorem cft_coord_family_support (b : cft_blockIdx)
    (k : Sum.elim (fun _ => (ZMod 3)ˣ) (fun _ => Unit) b) :
    ((cft_coord (cft_family ⟨b, k⟩)).support : Set cft_Q)
      ⊆ cft_blockOf ⁻¹' {b} := by
  intro i hi
  have hne : cft_coord (cft_family ⟨b, k⟩) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  cases b with
  | inl q =>
    rw [cft_blockOf_inl_iff]
    by_contra hcon
    push_neg at hcon
    apply hne
    rw [cft_coord_family_inl_apply,
      cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
        (fun h => hcon.2 h.symm),
      cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
        rw [← cft_mk_rep q.1, cft_line_mk]
        exact Submodule.mem_span_singleton_self _)
        (fun h => hcon.1 h.symm)]
    simp
  | inr r =>
    rw [cft_blockOf_inr_iff]
    by_contra hcon
    apply hne
    rw [cft_family_inr]
    exact cft_coord_apply_eq_zero_of_mem_line
      (cft_eOf_mem_line r.2.1).1 (fun h => hcon h.symm)

theorem cft_block_linearIndependent (b : cft_blockIdx) :
    LinearIndependent (ZMod 3)
      (fun k => cft_coord (cft_family ⟨b, k⟩)) := by
  cases b with
  | inl q =>
    rw [linearIndependent_iff]
    intro l hl
    set α := cft_coord (cft_ebar q.1) (cft_d q.1) with hα
    set β := cft_coord (cft_t (cft_rep q.1).1) q.1 with hβ
    have hα0 : α ≠ 0 :=
      cft_coord_apply_ne_zero_of_mem_line (cft_ebar_mem_line q.1)
        (cft_ebar_ne_zero q.1)
    have hβ0 : β ≠ 0 := by
      apply cft_coord_apply_ne_zero_of_mem_line (q := q.1) _ (cft_t_ne_zero _)
      rw [← cft_mk_rep q.1, cft_line_mk]
      exact Submodule.mem_span_singleton_self _
    have heval : ∀ i, ∑ lam : (ZMod 3)ˣ, l lam
        * cft_coord (cft_family ⟨Sum.inl q, lam⟩) i = 0 := by
      intro i
      have h0 : (Finsupp.linearCombination (ZMod 3)
          (fun lam : (ZMod 3)ˣ => cft_coord (cft_family ⟨Sum.inl q, lam⟩)) l) i = 0 := by
        rw [hl]; simp
      rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum] at h0
      rw [← Finset.sum_subset (Finset.subset_univ l.support)] at h0
      · rw [← h0]
        apply Finset.sum_congr rfl
        intro lam _
        rw [Finsupp.smul_apply, smul_eq_mul]
      · intro lam _ hlam
        rw [Finsupp.notMem_support_iff.mp hlam]
        simp
    have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
    have hsum1 : l 1 + l (-1) = 0 := by
      have h := heval (cft_d q.1)
      rw [huniv, Finset.sum_pair (by decide : (1 : (ZMod 3)ˣ) ≠ -1)] at h
      rw [cft_coord_family_inl_apply, cft_coord_family_inl_apply,
        cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
          rw [← cft_mk_rep q.1, cft_line_mk]
          exact Submodule.mem_span_singleton_self _)
          (cft_d_ne_of_mem_A q.2),
        cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
          rw [← cft_mk_rep q.1, cft_line_mk]
          exact Submodule.mem_span_singleton_self _)
          (cft_d_ne_of_mem_A q.2)] at h
      simp only [mul_zero, add_zero] at h
      have : (l 1 + l (-1)) * α = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_right hα0
    have hsum2 : l 1 - l (-1) = 0 := by
      have h := heval q.1
      rw [huniv, Finset.sum_pair (by decide : (1 : (ZMod 3)ˣ) ≠ -1)] at h
      rw [cft_coord_family_inl_apply, cft_coord_family_inl_apply,
        cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
          (Ne.symm (cft_d_ne_of_mem_A q.2)),
        cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
          (Ne.symm (cft_d_ne_of_mem_A q.2))] at h
      simp only [zero_add] at h
      have hval : ((1 : (ZMod 3)ˣ) : ZMod 3) = 1 := rfl
      have hval' : ((-1 : (ZMod 3)ˣ) : ZMod 3) = -1 := rfl
      rw [hval, hval'] at h
      have : (l 1 - l (-1)) * β = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_right hβ0
    ext lam
    have hlam : lam = 1 ∨ lam = -1 := by
      have : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
      exact this lam
    cases hlam with
    | inl h =>
      subst h
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      have : (2 : ZMod 3) * l 1 = 0 := by linear_combination hsum1 + hsum2
      have h2 : (2 : ZMod 3) ≠ 0 := by decide
      exact (mul_eq_zero.mp this).resolve_left h2
    | inr h =>
      subst h
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      have : (2 : ZMod 3) * l (-1) = 0 := by linear_combination hsum1 - hsum2
      have h2 : (2 : ZMod 3) ≠ 0 := by decide
      exact (mul_eq_zero.mp this).resolve_left h2
  | inr r =>
    rw [linearIndependent_iff]
    intro l hl
    ext u
    have h0 : l u • cft_coord (cft_family ⟨Sum.inr r, u⟩) = 0 := by
      have h := hl
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      rw [Finset.sum_eq_single u] at h
      · exact h
      · intro u' _ hu'
        exact absurd (Subsingleton.elim u' u) hu'
      · intro hu
        rw [Finsupp.notMem_support_iff.mp hu]
        simp
    have hne : cft_coord (cft_family ⟨Sum.inr r, u⟩) ≠ 0 := by
      rw [cft_family_inr]
      intro hzero
      have := cft_coord_apply_ne_zero_of_mem_line (cft_eOf_mem_line r.2.1).1
        (cft_eOf_mem_line r.2.1).2
      rw [hzero] at this
      simp at this
    exact (smul_eq_zero.mp h0).resolve_right hne

theorem cft_block_span (b : cft_blockIdx) (f : cft_Q →₀ ZMod 3)
    (hf : (f.support : Set cft_Q) ⊆ cft_blockOf ⁻¹' {b}) :
    f ∈ Submodule.span (ZMod 3)
      (Set.range fun k => cft_coord (cft_family ⟨b, k⟩)) := by
  classical
  cases b with
  | inl q =>
    set α := cft_coord (cft_ebar q.1) (cft_d q.1) with hα
    set β := cft_coord (cft_t (cft_rep q.1).1) q.1 with hβ
    have hα0 : α ≠ 0 :=
      cft_coord_apply_ne_zero_of_mem_line (cft_ebar_mem_line q.1)
        (cft_ebar_ne_zero q.1)
    have hβ0 : β ≠ 0 := by
      apply cft_coord_apply_ne_zero_of_mem_line (q := q.1) _ (cft_t_ne_zero _)
      rw [← cft_mk_rep q.1, cft_line_mk]
      exact Submodule.mem_span_singleton_self _
    -- 系数：l₁+l₋₁ = f(dq)/α，l₁-l₋₁ = f(q)/β
    set l : (ZMod 3)ˣ →₀ ZMod 3 := Finsupp.ofSupportFinite
      (fun lam => if lam = 1 then (f (cft_d q.1) / α + f q.1 / β) / 2
        else (f (cft_d q.1) / α - f q.1 / β) / 2) (Set.toFinite _) with hl
    refine ⟨l, ?_⟩
    rw [Finsupp.linearCombination_apply]
    ext i
    rw [Finsupp.sum_apply, Finsupp.sum]
    rw [← Finset.sum_subset (Finset.subset_univ l.support)]
    · have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (1 : (ZMod 3)ˣ) ≠ -1)]
      by_cases hiq : i = q.1
      · subst hiq
        rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          cft_coord_family_inl_apply, cft_coord_family_inl_apply,
          cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
            (Ne.symm (cft_d_ne_of_mem_A q.2)),
          cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
            (Ne.symm (cft_d_ne_of_mem_A q.2))]
        show l 1 * (0 + ((1 : (ZMod 3)ˣ) : ZMod 3) * β)
            + l (-1) * (0 + ((-1 : (ZMod 3)ˣ) : ZMod 3) * β) = f q.1
        have hl1 : l 1 = (f (cft_d q.1) / α + f q.1 / β) / 2 := if_pos rfl
        have hl2 : l (-1) = (f (cft_d q.1) / α - f q.1 / β) / 2 :=
          if_neg (by decide)
        rw [hl1, hl2]
        field_simp
        ring
      · by_cases hid : i = cft_d q.1
        · subst hid
          rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
            cft_coord_family_inl_apply, cft_coord_family_inl_apply,
            cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
              rw [← cft_mk_rep q.1, cft_line_mk]
              exact Submodule.mem_span_singleton_self _)
              (cft_d_ne_of_mem_A q.2),
            cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
              rw [← cft_mk_rep q.1, cft_line_mk]
              exact Submodule.mem_span_singleton_self _)
              (cft_d_ne_of_mem_A q.2)]
          have hl1 : l 1 = (f (cft_d q.1) / α + f q.1 / β) / 2 := if_pos rfl
          have hl2 : l (-1) = (f (cft_d q.1) / α - f q.1 / β) / 2 :=
            if_neg (by decide)
          rw [hl1, hl2]
          field_simp
          ring
        · have hfi : f i = 0 := by
            by_contra hne
            have hmem : i ∈ (f.support : Set cft_Q) :=
              Finsupp.mem_support_iff.mpr hne
            have := hf hmem
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
            rw [cft_blockOf_inl_iff] at this
            cases this with
            | inl h => exact hiq h
            | inr h => exact hid h
          rw [hfi, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
            cft_coord_family_inl_apply, cft_coord_family_inl_apply,
            cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
              (fun h => hid h.symm),
            cft_coord_apply_eq_zero_of_mem_line (cft_ebar_mem_line q.1)
              (fun h => hid h.symm),
            cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
              rw [← cft_mk_rep q.1, cft_line_mk]
              exact Submodule.mem_span_singleton_self _)
              (fun h => hiq h.symm),
            cft_coord_apply_eq_zero_of_mem_line (q := q.1) (by
              rw [← cft_mk_rep q.1, cft_line_mk]
              exact Submodule.mem_span_singleton_self _)
              (fun h => hiq h.symm)]
          simp
    · intro lam _ hlam
      rw [Finsupp.notMem_support_iff.mp hlam]
      simp
  | inr r =>
    set α := cft_coord (cft_eOf r.1) r.1 with hα
    have hα0 : α ≠ 0 :=
      cft_coord_apply_ne_zero_of_mem_line (cft_eOf_mem_line r.2.1).1
        (cft_eOf_mem_line r.2.1).2
    refine ⟨Finsupp.single () (f r.1 / α), ?_⟩
    rw [Finsupp.linearCombination_single]
    ext i
    rw [Finsupp.smul_apply, smul_eq_mul, cft_family_inr]
    by_cases hi : i = r.1
    · subst hi
      field_simp
    · have hfi : f i = 0 := by
        by_contra hne
        have hmem : i ∈ (f.support : Set cft_Q) := Finsupp.mem_support_iff.mpr hne
        have := hf hmem
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
        rw [cft_blockOf_inr_iff] at this
        exact hi this
      rw [hfi, cft_coord_apply_eq_zero_of_mem_line (cft_eOf_mem_line r.2.1).1
        (fun h => hi h.symm), mul_zero]

/-- §3 主结论：B 是 V 的 Hamel 基 -/
theorem cft_Bset_basis :
    ∃ b : Module.Basis
        (Σ b : cft_blockIdx, Sum.elim (fun _ => (ZMod 3)ˣ) (fun _ => Unit) b)
        (ZMod 3) cft_V,
      Set.range b = cft_Bset := by
  have hblock := Gf.gf_block_basis (F := ZMod 3) cft_blockOf
    (fun a : Σ b : cft_blockIdx, Sum.elim (fun _ => (ZMod 3)ˣ) (fun _ => Unit) b =>
      cft_coord (cft_family a))
    (fun b k => cft_coord_family_support b k)
    (fun b => cft_block_linearIndependent b)
    (fun b f hf => cft_block_span b f hf)
  have hli : LinearIndependent (ZMod 3) cft_family := by
    rw [linearIndependent_iff] at hblock ⊢
    intro l hl
    apply hblock.1
    have hcomb : Finsupp.linearCombination (ZMod 3)
        (fun a : Σ b : cft_blockIdx,
          Sum.elim (fun _ => (ZMod 3)ˣ) (fun _ => Unit) b =>
          cft_coord (cft_family a)) l
        = cft_coord (Finsupp.linearCombination (ZMod 3) cft_family l) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul]
    rw [hcomb, hl, map_zero]
  have hspan : Submodule.span (ZMod 3) (Set.range cft_family) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : cft_coord v ∈ Submodule.span (ZMod 3)
        (Set.range fun a : Σ b : cft_blockIdx,
          Sum.elim (fun _ => (ZMod 3)ˣ) (fun _ => Unit) b =>
          cft_coord (cft_family a)) := by
      rw [hblock.2]; exact Submodule.mem_top
    obtain ⟨l, hl⟩ := hv
    refine ⟨l, ?_⟩
    apply cft_coord.injective
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, map_sum] at hl ⊢
    rw [← hl]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul]
  exact ⟨Module.Basis.mk hli (by rw [hspan]), cft_range_family⟩

/- §4 简单张量基的 Baire 障碍 -/

theorem cft_exists_basis_mem_line {ι : Type*} (B : Module.Basis ι (ZMod 3) cft_V)
    (hsimple : ∀ i, ∃ x : cft_X, B i = cft_t x.1) (y : cft_X) :
    ∃ i, B i ∈ cft_line (cft_mk y) := by
  by_contra hcon
  push_neg at hcon
  have hphi : ∀ i, cft_phi y (B i) = 0 := by
    intro i
    obtain ⟨x, hx⟩ := hsimple i
    rw [hx, cft_phi_t]
    apply cft_f_eq_zero_of_not
    rintro ⟨-, hE0⟩
    apply hcon i
    rw [hx]
    have : cft_mk x = cft_mk y :=
      (Quotient.eq (r := cft_setoid)).mpr (cft_E0_symm hE0)
    rw [← this, cft_line_mk]
    exact Submodule.mem_span_singleton_self _
  have h1 : cft_phi y (cft_t y.1) = 1 := cft_phi_t_self y
  rw [← B.sum_repr (cft_t y.1)] at h1
  rw [Finsupp.sum, map_sum] at h1
  simp [hphi] at h1

/-- §4 结论：简单张量基的 P 无 Baire 性质 -/
theorem cft_simple_basis_not_baireMeasurable {ι : Type*}
    (B : Module.Basis ι (ZMod 3) cft_V)
    (hsimple : ∀ i, ∃ x : cft_X, B i = cft_t x.1) :
    ¬BaireMeasurableSet {x : cft_X | cft_t x.1 ∈ Set.range B} := by
  set P : Set cft_X := {x : cft_X | cft_t x.1 ∈ Set.range B} with hP
  intro hBaire
  -- P 在偶翻转下不变（比值乘积 1 ⇒ 符号为正）
  have hinv : ∀ x y : Gf.gf_X (ZMod 3), Gf.gf_E0 x.1 y.1 →
      ∀ h : Gf.gf_E0 x.1 y.1,
        (∏ i ∈ h.toFinset, y.1 i / x.1 i) = 1 → (x ∈ P ↔ y ∈ P) := by
    intro x y hE0 h hratio
    have ht : cft_t y.1 = cft_t x.1 := by
      have hsign := cft_t_eq_pow_neg x.2 y.2 h
      have hprod : (∏ i ∈ h.toFinset, y.1 i / x.1 i)
          = (-1 : ZMod 3) ^ h.toFinset.card := by
        rw [Finset.prod_congr rfl (g := fun _ => (-1 : ZMod 3)) ?_]
        · rw [Finset.prod_const]
        · intro i hi
          have hne : x.1 i ≠ y.1 i := by simpa using hi
          have h3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → b / a = -1 := by decide
          exact h3 _ _ (x.2 i) (y.2 i) hne
      rw [hprod] at hratio
      have heven : Even h.toFinset.card := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [hodd.neg_one_pow] at hratio
        exact absurd hratio (by decide)
      rw [hsign, Set.ncard_eq_toFinset_card _ h, heven.neg_one_pow, one_smul]
    simp only [hP, Set.mem_setOf_eq, ht]
  -- 奇翻转：第 0 坐标变号
  set flip := Gf.gf_scaleHomeo (Function.update 1 0 (-1 : (ZMod 3)ˣ)) with hflip
  have hflip_t : ∀ x : cft_X, cft_t (flip x).1 = -cft_t x.1 := by
    intro x
    have hseq : (flip x).1 = Function.update x.1 0 (-x.1 0) := by
      funext i
      by_cases hi : i = 0
      · subst hi
        show ((Function.update 1 0 (-1 : (ZMod 3)ˣ)) 0 : ZMod 3) * x.1 0
            = Function.update x.1 0 (-x.1 0) 0
        rw [Function.update_self, Function.update_self]
        simp
      · show ((Function.update 1 0 (-1 : (ZMod 3)ˣ)) i : ZMod 3) * x.1 i
            = Function.update x.1 0 (-x.1 0) i
        rw [Function.update_of_ne hi, Function.update_of_ne hi]
        simp
    rw [hseq, cft_t_update_neg]
  -- 每条线上恰有一个简单基向量：t_x 与 -t_x 恰一在基中
  have hexactly : ∀ x : cft_X,
      (cft_t x.1 ∈ Set.range B ∧ -cft_t x.1 ∉ Set.range B)
        ∨ (-cft_t x.1 ∈ Set.range B ∧ cft_t x.1 ∉ Set.range B) := by
    intro x
    have hatmost : ¬(cft_t x.1 ∈ Set.range B ∧ -cft_t x.1 ∈ Set.range B) := by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hne_ij : i ≠ j := by
        intro hij
        subst hij
        rw [← hi] at hj
        have ht0 : cft_t x.1 ≠ 0 := cft_t_ne_zero x
        have : (2 : ZMod 3) • cft_t x.1 = 0 := by
          have h2 : cft_t x.1 + cft_t x.1 = 0 := by
            rw [← hj]
            simp
          linear_combination h2
        exact ht0 ((smul_eq_zero.mp this).resolve_left (by decide))
      have hli := B.linearIndependent
      rw [linearIndependent_iff'] at hli
      have hsum : ∑ k ∈ ({i, j} : Finset ι),
          (Function.update 0 i 1 |>.update j 1) k • B k = 0 := by
        rw [Finset.sum_pair hne_ij]
        simp only [Function.update_self, Function.update_of_ne hne_ij,
          Function.update_of_ne (Ne.symm hne_ij), Pi.zero_apply, one_smul]
        rw [← hi, ← hj]
        simp
      have := hli {i, j} _ hsum j (by simp)
      simp only [Function.update_self] at this
      exact one_ne_zero this
    obtain ⟨i, hi⟩ := cft_exists_basis_mem_line B hsimple x
    rw [cft_line_mk_eq] at hi
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h0 | h1 | h1
    · exact absurd h0 (B.ne_zero i)
    · left
      exact ⟨⟨i, h1.symm⟩, fun hneg => hatmost ⟨⟨i, h1.symm⟩, hneg⟩⟩
    · right
      exact ⟨⟨i, h1.symm⟩, fun hpos => hatmost ⟨hpos, ⟨i, h1.symm⟩⟩⟩
  have hflip_P : ∀ x : cft_X, flip x ∈ P ↔ x ∉ P := by
    intro x
    show cft_t (flip x).1 ∈ Set.range B ↔ ¬(cft_t x.1 ∈ Set.range B)
    rw [hflip_t]
    cases hexactly x with
    | inl h => simp [h.1, h.2]
    | inr h => simp [h.1, h.2]
  have hmeagre_preimage : ∀ s : Set cft_X, IsMeagre s → IsMeagre (flip ⁻¹' s) :=
    fun s hs => IsMeagre.preimage_of_isOpenMap flip.continuous flip.isOpenMap hs
  have huniv : ¬IsMeagre (Set.univ : Set cft_X) := by
    haveI := Gf.gf_X_baireSpace (F := ZMod 3)
    haveI := Gf.gf_X_nonempty (F := ZMod 3)
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
  cases Gf.gf_meagre_or_comeagre hinv hBaire with
  | inl hP_meagre =>
    apply huniv
    have hPc : IsMeagre Pᶜ := by
      have heq : Pᶜ = flip ⁻¹' P := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_preimage]
        exact (hflip_P x).symm
      rw [heq]
      exact hmeagre_preimage P hP_meagre
    have hunion : (Set.univ : Set cft_X) = P ∪ Pᶜ := (Set.union_compl_self P).symm
    rw [hunion]
    exact hP_meagre.union hPc
  | inr hPc_meagre =>
    apply huniv
    have hP' : IsMeagre P := by
      have heq : P = flip ⁻¹' Pᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        rw [hflip_P]
        simp
      rw [heq]
      exact hmeagre_preimage Pᶜ hPc_meagre
    have hunion : (Set.univ : Set cft_X) = P ∪ Pᶜ := (Set.union_compl_self P).symm
    rw [hunion]
    exact hP'.union hPc_meagre

end Cft
