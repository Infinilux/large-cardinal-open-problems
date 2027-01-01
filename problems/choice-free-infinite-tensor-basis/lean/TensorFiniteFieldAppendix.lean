/-
附录「任意有限域」构造：行编码、层级 ν、伴随单射 d_r、深度、
偶深度分块、Vandermonde 基。基础框架见 TensorFiniteField。
-/
import TensorFiniteField

namespace Gf

variable {F : Type*} [Field F]

section Appendix

variable [Fintype F]

/-- m = |Fˣ| -/
abbrev gf_m (F : Type*) [Field F] [Fintype F] : ℕ := Fintype.card Fˣ

instance : NeZero (gf_m F) :=
  ⟨by simp [gf_m, Fintype.card_pos_iff]⟩

/-- 非单位元的列举 c₂,…,c_m（连同 c₁=1）：Fin m ≃ Fˣ 且 0 ↦ 1 -/
noncomputable def gf_markerEquiv : Fin (gf_m F) ≃ Fˣ :=
  let e : Fin (gf_m F) ≃ Fˣ := (Fintype.equivFinOfCardEq rfl).symm
  (Equiv.swap 0 (e.symm 1)).trans e

theorem gf_markerEquiv_zero : gf_markerEquiv (0 : Fin (gf_m F)) = 1 := by
  simp [gf_markerEquiv]

/-- 标记 c_r（r=0 时为 1，其余为非单位元的列举） -/
noncomputable abbrev gf_marker (r : Fin (gf_m F)) : Fˣ := gf_markerEquiv r

theorem gf_marker_zero : gf_marker (0 : Fin (gf_m F)) = 1 := gf_markerEquiv_zero

theorem gf_marker_injective : Function.Injective (gf_marker (F := F)) :=
  gf_markerEquiv.injective

theorem gf_marker_ne_one {r : Fin (gf_m F)} (hr : r ≠ 0) : gf_marker r ≠ 1 := by
  intro h
  apply hr
  apply gf_marker_injective
  rw [h, gf_marker_zero]

/-- 行编码：序列看作 ℕ×ℕ 数组的第 n 行 -/
abbrev gf_row (x : gf_Seq F) (n k : ℕ) : F := x (Nat.pairEquiv (n, k))

/-- 第 n 行终究恒为 1 -/
def gf_evOne (x : gf_Seq F) (n : ℕ) : Prop := ∃ N, ∀ k ≥ N, gf_row x n k = 1

theorem gf_evOne_of_E0 {x y : gf_Seq F} (h : gf_E0 x y) (n : ℕ) :
    gf_evOne x n ↔ gf_evOne y n := by
  have hfin : {k | gf_row x n k ≠ gf_row y n k}.Finite := by
    apply Set.Finite.subset
      (Set.Finite.preimage (f := fun k => Nat.pairEquiv (n, k))
        (fun a₁ a₂ hab => by
          have := Nat.pairEquiv.injective hab
          exact (Prod.mk.injEq .. |>.mp this).2) h)
    intro k hk
    exact hk
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have heq : ∀ k > B, gf_row x n k = gf_row y n k := by
    intro k hk
    by_contra hne
    exact absurd (hB hne) (not_le.mpr hk)
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨max N (B + 1), fun k hk => by
      rw [← heq k (by omega)]; exact hN k (by omega)⟩
  · rintro ⟨N, hN⟩
    exact ⟨max N (B + 1), fun k hk => by
      rw [heq k (by omega)]; exact hN k (by omega)⟩

/-- 层级 ν（代表元版）：第一个不终究恒 1 的行号，无则 0 -/
noncomputable def gf_nuRep (x : gf_Seq F) : ℕ :=
  if h : ∃ n, ¬gf_evOne x n then Nat.find h else 0

theorem gf_nuRep_eq_of_E0 {x y : gf_Seq F} (h : gf_E0 x y) :
    gf_nuRep x = gf_nuRep y := by
  unfold gf_nuRep
  by_cases hex : ∃ n, ¬gf_evOne x n
  · have hey : ∃ n, ¬gf_evOne y n := by
      obtain ⟨n, hn⟩ := hex
      exact ⟨n, fun hh => hn ((gf_evOne_of_E0 h n).mpr hh)⟩
    rw [dif_pos hex, dif_pos hey]
    apply le_antisymm
    · apply Nat.find_min'
      intro hh
      exact Nat.find_spec hex ((gf_evOne_of_E0 h _).mpr hh)
    · apply Nat.find_min'
      intro hh
      exact Nat.find_spec hey ((gf_evOne_of_E0 h _).mp hh)
  · have hey : ¬∃ n, ¬gf_evOne y n := by
      rintro ⟨n, hn⟩
      exact hex ⟨n, fun hh => hn ((gf_evOne_of_E0 h n).mp hh)⟩
    rw [dif_neg hex, dif_neg hey]

/-- 层级 ν : Q → ℕ，E₀ 不变故下降到商 -/
noncomputable def gf_nu (q : gf_Q F) : ℕ :=
  Quotient.lift (fun x : gf_X F => gf_nuRep x.1)
    (fun x y hxy => gf_nuRep_eq_of_E0 hxy) q

theorem gf_nu_mk (x : gf_X F) : gf_nu (gf_mk x) = gf_nuRep x.1 := rfl

/-- 伴随序列 δ_r(x)：第 ν+1 行恒为标记 c_r，
第 ν+2 行是 x 每坐标重复 r+1 次，其余行恒 1 -/
noncomputable def gf_deltaSeq (r : Fin (gf_m F)) (x : gf_X F) : gf_Seq F :=
  fun j =>
    let n := gf_nu (gf_mk x)
    let p := Nat.pairEquiv.symm j
    if p.1 = n + 1 then (gf_marker r : F)
    else if p.1 = n + 2 then x.1 (p.2 / (r.val + 1))
    else 1

noncomputable def gf_delta (r : Fin (gf_m F)) (x : gf_X F) : gf_X F :=
  ⟨gf_deltaSeq r x, by
    intro j
    unfold gf_deltaSeq
    split_ifs
    · exact Units.ne_zero _
    · exact x.2 _
    · exact one_ne_zero⟩

theorem gf_delta_row (r : Fin (gf_m F)) (x : gf_X F) (n k : ℕ) :
    gf_row (gf_delta r x).1 n k =
      if n = gf_nu (gf_mk x) + 1 then (gf_marker r : F)
      else if n = gf_nu (gf_mk x) + 2 then x.1 (k / (r.val + 1))
      else 1 := by
  show gf_deltaSeq r x (Nat.pairEquiv (n, k)) = _
  unfold gf_deltaSeq
  simp

/-- δ₀ = id，δ_r（r≠0）为伴随映射 -/
noncomputable def gf_deltaAll (r : Fin (gf_m F)) (x : gf_X F) : gf_X F :=
  if r = 0 then x else gf_delta r x

theorem gf_deltaAll_zero (x : gf_X F) : gf_deltaAll 0 x = x := if_pos rfl

theorem gf_deltaAll_of_ne {r : Fin (gf_m F)} (hr : r ≠ 0) (x : gf_X F) :
    gf_deltaAll r x = gf_delta r x := if_neg hr

theorem gf_delta_E0 {r : Fin (gf_m F)} {x y : gf_X F} (h : gf_E0 x.1 y.1) :
    gf_E0 (gf_delta r x).1 (gf_delta r y).1 := by
  have hnu : gf_nu (gf_mk x) = gf_nu (gf_mk y) := gf_nuRep_eq_of_E0 h
  set n := gf_nu (gf_mk x) with hn
  obtain ⟨B, hB⟩ := h.bddAbove
  apply Set.Finite.subset (Set.finite_Iio (Nat.pairEquiv (n + 2, (r.val + 1) * (B + 2))))
  intro j hj
  simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hj ⊢
  -- 若 j 的行号不是 n+2 或列号过大，则 δx 与 δy 在 j 处相等
  by_contra hge
  apply hj
  obtain ⟨⟨jn, jk⟩, rfl⟩ := Nat.pairEquiv.surjective j
  rw [gf_delta_row, gf_delta_row, ← hnu]
  by_cases hjn : jn = n + 1
  · simp [hjn]
  · by_cases hjn2 : jn = n + 2
    · simp only [hjn, hjn2, if_false, if_true]
      have hk : jk / (r.val + 1) > B := by
        by_contra hle
        push_neg at hle
        apply hge
        subst hjn2
        apply Nat.pairEquiv_lt_pairEquiv_right
        have : jk < (r.val + 1) * (B + 2) := by
          have h1 : jk / (r.val + 1) ≤ B := hle
          have h2 := Nat.div_add_mod jk (r.val + 1)
          have h3 : jk % (r.val + 1) < r.val + 1 := Nat.mod_lt _ (by omega)
          nlinarith [h1, h2, h3]
        exact this
      have : x.1 (jk / (r.val + 1)) = y.1 (jk / (r.val + 1)) := by
        by_contra hne
        exact absurd (hB hne) (not_le.mpr hk)
      rw [this]
    · simp [hjn, hjn2]

/-- δ_r 的比值公式：t_{δ_r y} = (∏_{i∈s} y_i/x_i)^{r+1} • t_{δ_r x} -/
theorem gf_t_delta_ratio {r : Fin (gf_m F)} (hr : r ≠ 0) {x y : gf_X F}
    (s : Finset ℕ) (hs : ∀ i ∉ s, y.1 i = x.1 i) :
    gf_t (gf_delta r y).1
      = (∏ i ∈ s, y.1 i / x.1 i) ^ (r.val + 1) • gf_t (gf_delta r x).1 := by
  have hE0 : gf_E0 x.1 y.1 := by
    apply Set.Finite.subset s.finite_toSet
    intro i hi
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hi ⊢
    by_contra hni
    exact hi (hs i hni).symm
  have hnu : gf_nu (gf_mk x) = gf_nu (gf_mk y) := gf_nuRep_eq_of_E0 hE0
  set n := gf_nu (gf_mk x) with hn
  set d := r.val + 1 with hd
  have hdpos : 0 < d := by omega
  set s' := (s.biUnion fun i => Finset.Ico (d * i) (d * (i + 1))).image
    (fun k => Nat.pairEquiv (n + 2, k)) with hs'
  have hprod : gf_t (gf_delta r y).1
      = (∏ j ∈ s', (gf_delta r y).1 j / (gf_delta r x).1 j) • gf_t (gf_delta r x).1 := by
    apply gf_t_eq_prod (gf_delta r x).2 (gf_delta r y).2
    intro j hj
    obtain ⟨⟨jn, jk⟩, rfl⟩ := Nat.pairEquiv.surjective j
    rw [gf_delta_row, gf_delta_row, ← hnu]
    by_cases hjn : jn = n + 1
    · simp [hjn]
    · by_cases hjn2 : jn = n + 2
      · simp only [hjn, hjn2, if_false, if_true]
        have hi : jk / d ∉ s := by
          intro hi
          apply hj
          rw [hs']
          apply Finset.mem_image.mpr
          refine ⟨jk, ?_, by rw [hjn2]⟩
          apply Finset.mem_biUnion.mpr
          refine ⟨jk / d, hi, ?_⟩
          rw [Finset.mem_Ico]
          constructor
          · exact Nat.mul_div_le jk d
          · have := Nat.div_lt_iff_lt_mul hdpos |>.mp
              (Nat.lt_succ_self (jk / d))
            calc jk < d * (jk / d + 1) := this
              _ = d * (jk / d + 1) := rfl
        exact hs _ hi
      · simp [hjn, hjn2]
  rw [hprod]
  congr 1
  rw [hs', Finset.prod_image]
  · rw [Finset.prod_biUnion]
    · rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_congr rfl (g := fun _ => y.1 i / x.1 i) ?_]
      · rw [Finset.prod_const, Nat.card_Ico]
        have : d * (i + 1) - d * i = d := by ring
        rw [this]
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hki : k / d = i := by
          rw [Nat.div_eq_of_lt_le] <;> omega
        show (gf_delta r y).1 (Nat.pairEquiv (n + 2, k))
            / (gf_delta r x).1 (Nat.pairEquiv (n + 2, k)) = y.1 i / x.1 i
        rw [gf_delta_row, gf_delta_row, ← hnu]
        simp only [show ¬(n + 2 = n + 1) by omega, if_false, if_true]
        rw [hki]
    · intro i _ i' _ hii'
      rw [Finset.disjoint_left]
      intro k hk hk'
      rw [Finset.mem_Ico] at hk hk'
      rcases lt_or_gt_of_ne hii' with hlt | hgt
      · have : d * (i + 1) ≤ d * i' := Nat.mul_le_mul_left d hlt
        omega
      · have : d * (i' + 1) ≤ d * i := Nat.mul_le_mul_left d hgt
        omega
  · intro k _ k' _ hkk'
    have := Nat.pairEquiv.injective hkk'
    exact (Prod.mk.injEq .. |>.mp this).2

/-- 伴随单射 d_r : Q → Q（r≠0） -/
noncomputable def gf_d (r : Fin (gf_m F)) (q : gf_Q F) : gf_Q F :=
  Quotient.lift (fun x : gf_X F => gf_mk (gf_delta r x))
    (fun x y hxy => Quotient.sound (gf_delta_E0 hxy)) q

theorem gf_d_mk (r : Fin (gf_m F)) (x : gf_X F) :
    gf_d r (gf_mk x) = gf_mk (gf_delta r x) := rfl

/-- d₀ = id，d_r（r≠0）伴随 -/
noncomputable def gf_dAll (r : Fin (gf_m F)) (q : gf_Q F) : gf_Q F :=
  if r = 0 then q else gf_d r q

theorem gf_dAll_zero (q : gf_Q F) : gf_dAll 0 q = q := if_pos rfl

theorem gf_dAll_of_ne {r : Fin (gf_m F)} (hr : r ≠ 0) (q : gf_Q F) :
    gf_dAll r q = gf_d r q := if_neg hr

theorem gf_dAll_mk (r : Fin (gf_m F)) (x : gf_X F) :
    gf_dAll r (gf_mk x) = gf_mk (gf_deltaAll r x) := by
  by_cases hr : r = 0
  · subst hr; simp [gf_dAll_zero, gf_deltaAll_zero]
  · rw [gf_dAll_of_ne hr, gf_deltaAll_of_ne hr, gf_d_mk]

/-- ν(d_r q) = ν(q) + 1：标记行是第一个不终究恒 1 的行 -/
theorem gf_nu_d {r : Fin (gf_m F)} (hr : r ≠ 0) (q : gf_Q F) :
    gf_nu (gf_d r q) = gf_nu q + 1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [gf_d_mk, gf_nu_mk, gf_nu_mk]
  set n := gf_nuRep x.1 with hn
  have hnot : ¬gf_evOne (gf_delta r x).1 (n + 1) := by
    rintro ⟨N, hN⟩
    have := hN N le_rfl
    rw [gf_delta_row] at this
    simp only [if_true] at this
    have : gf_marker r = 1 := by
      apply Units.ext
      exact this
    exact gf_marker_ne_one hr this
  have hlt : ∀ m < n + 1, gf_evOne (gf_delta r x).1 m := by
    intro m hm
    refine ⟨0, fun k _ => ?_⟩
    rw [gf_delta_row]
    have h1 : m ≠ n + 1 := by omega
    have h2 : m ≠ n + 2 := by omega
    simp [h1, h2]
  unfold gf_nuRep
  rw [dif_pos ⟨n + 1, hnot⟩]
  apply le_antisymm
  · exact Nat.find_min' _ hnot
  · by_contra hcon
    push_neg at hcon
    exact Nat.find_spec ⟨n + 1, hnot⟩ (hlt _ hcon)

theorem gf_nu_dAll {r : Fin (gf_m F)} (hr : r ≠ 0) (q : gf_Q F) :
    gf_nu (gf_dAll r q) = gf_nu q + 1 := by
  rw [gf_dAll_of_ne hr, gf_nu_d hr]

/-- δ_r 像互不相交且 d_r 单射：δ_r x E₀ δ_s y ⇒ r = s ∧ x E₀ y -/
theorem gf_delta_inj_disjoint {r s : Fin (gf_m F)} (hr : r ≠ 0) (hs : s ≠ 0)
    {x y : gf_X F} (h : gf_E0 (gf_delta r x).1 (gf_delta s y).1) :
    r = s ∧ gf_E0 x.1 y.1 := by
  have hnu : gf_nu (gf_mk x) = gf_nu (gf_mk y) := by
    have h1 : gf_nu (gf_mk (gf_delta r x)) = gf_nu (gf_mk x) + 1 := by
      rw [← gf_d_mk, gf_nu_d hr]
    have h2 : gf_nu (gf_mk (gf_delta s y)) = gf_nu (gf_mk y) + 1 := by
      rw [← gf_d_mk, gf_nu_d hs]
    have h3 : gf_mk (gf_delta r x) = gf_mk (gf_delta s y) := Quotient.sound h
    omega
  set n := gf_nu (gf_mk x) with hn
  obtain ⟨B, hB⟩ := h.bddAbove
  have hmarker : gf_marker r = gf_marker s := by
    have heq := hB (a := Nat.pairEquiv (n + 1, B + 1))
    have hnot : Nat.pairEquiv (n + 1, B + 1) ∉ {i | (gf_delta r x).1 i ≠ (gf_delta s y).1 i} := by
      intro hmem
      have := heq hmem
      have hlt : Nat.pairEquiv (n + 1, B + 1) > B := by
        have := Nat.pairEquiv_lt_pairEquiv_right (a := n + 1)
          (show B < B + 1 by omega)
        omega
      omega
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    rw [gf_delta_row, gf_delta_row, ← hnu] at hnot
    simp only [if_true] at hnot
    exact Units.ext hnot
  have hrs : r = s := gf_marker_injective hmarker
  subst hrs
  refine ⟨rfl, ?_⟩
  by_contra hinf
  rw [Set.not_finite] at hinf
  apply hinf
  -- x,y 差异集的像包含于 δ 差异集
  have hsub : (fun i => Nat.pairEquiv (n + 2, (r.val + 1) * i)) ''
      {i | x.1 i ≠ y.1 i} ⊆ {j | (gf_delta r x).1 j ≠ (gf_delta r y).1 j} := by
    rintro j ⟨i, hi, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [gf_delta_row, gf_delta_row, ← hnu]
    simp only [show ¬(n + 2 = n + 1) by omega, if_false, if_true]
    have : (r.val + 1) * i / (r.val + 1) = i :=
      Nat.mul_div_cancel_left i (by omega)
    rw [this]
    exact hi
  have hinj : Function.Injective (fun i => Nat.pairEquiv (n + 2, (r.val + 1) * i)) := by
    intro i₁ i₂ h12
    have := Nat.pairEquiv.injective h12
    have hmul : (r.val + 1) * i₁ = (r.val + 1) * i₂ :=
      (Prod.mk.injEq .. |>.mp this).2
    exact Nat.mul_right_cancel (by omega) hmul
  exact (h.infinite_of_injOn_mapsTo (Set.injOn_of_injective hinj) hsub).finite
    |>.elim (by exact Set.infinite_coe_iff.mpr hinf)

theorem gf_d_injective {r : Fin (gf_m F)} (hr : r ≠ 0) :
    Function.Injective (gf_d r) := by
  intro q₁ q₂ h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  rw [gf_d_mk, gf_d_mk] at h
  have hE0 : gf_E0 (gf_delta r x).1 (gf_delta r y).1 :=
    (Quotient.eq (r := gf_setoid F)).mp h
  exact Quotient.sound (gf_delta_inj_disjoint hr hr hE0).2

theorem gf_d_disjoint {r s : Fin (gf_m F)} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s)
    (q₁ q₂ : gf_Q F) : gf_d r q₁ ≠ gf_d s q₂ := by
  intro h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  rw [gf_d_mk, gf_d_mk] at h
  have hE0 : gf_E0 (gf_delta r x).1 (gf_delta s y).1 :=
    (Quotient.eq (r := gf_setoid F)).mp h
  exact hrs (gf_delta_inj_disjoint hr hs hE0).1

/-- 同一 q 的 d_r(q) 两两不同 -/
theorem gf_dAll_inj {r s : Fin (gf_m F)} {q : gf_Q F}
    (h : gf_dAll r q = gf_dAll s q) : r = s := by
  by_cases hr : r = 0
  · subst hr
    by_contra hs
    rw [gf_dAll_zero, gf_dAll_of_ne hs] at h
    have := gf_nu_d hs q
    rw [← h] at this
    omega
  · by_cases hs : s = 0
    · subst hs
      rw [gf_dAll_of_ne hr, gf_dAll_zero] at h
      have := gf_nu_d hr q
      rw [h] at this
      omega
    · by_contra hrs
      rw [gf_dAll_of_ne hr, gf_dAll_of_ne hs] at h
      exact gf_d_disjoint hr hs hrs q q h

/-- q 有父：q = d_r(p) 对某 r≠0 -/
def gf_parentExists (q : gf_Q F) : Prop :=
  ∃ r, r ≠ 0 ∧ ∃ p, gf_d r p = q

/-- 父（唯一，由 d_r 单射与像不交） -/
noncomputable def gf_parentOf (q : gf_Q F) : gf_Q F :=
  if h : gf_parentExists q then Classical.choose (Classical.choose_spec h).2 else q

theorem gf_parentOf_eq_of {r : Fin (gf_m F)} (hr : r ≠ 0) {p q : gf_Q F}
    (h : gf_d r p = q) : gf_parentOf q = p := by
  have hex : gf_parentExists q := ⟨r, hr, p, h⟩
  unfold gf_parentOf
  rw [dif_pos hex]
  obtain ⟨hr0, p0, hp0⟩ := Classical.choose_spec hex
  by_cases hrr : Classical.choose hex = r
  · subst hrr
    apply gf_d_injective hr
    rw [hp0, h]
  · exfalso
    exact gf_d_disjoint hr0 hr hrr p0 p (by rw [hp0, h])

theorem gf_parentExists_d {r : Fin (gf_m F)} (hr : r ≠ 0) (p : gf_Q F) :
    gf_parentExists (gf_d r p) := ⟨r, hr, p, rfl⟩

theorem gf_nu_parentOf {q : gf_Q F} (h : gf_parentExists q) :
    gf_nu (gf_parentOf q) + 1 = gf_nu q := by
  obtain ⟨r, hr, p, hp⟩ := h
  rw [gf_parentOf_eq_of hr hp, ← hp, gf_nu_d hr]

theorem gf_exists_parent_iter (q : gf_Q F) :
    ∃ k, ¬gf_parentExists (gf_parentOf^[k] q) := by
  refine ⟨gf_nu q, ?_⟩
  have key : ∀ k, ¬gf_parentExists (gf_parentOf^[k] q)
      ∨ gf_nu (gf_parentOf^[k] q) + k = gf_nu q := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      cases ih with
      | inl h =>
        left
        have : gf_parentOf (gf_parentOf^[k] q) = gf_parentOf^[k] q := by
          unfold gf_parentOf
          rw [dif_neg h]
        rw [Function.iterate_succ_apply', this]
        exact h
      | inr h =>
        by_cases hpar : gf_parentExists (gf_parentOf^[k] q)
        · right
          rw [Function.iterate_succ_apply']
          have := gf_nu_parentOf hpar
          omega
        · left
          have : gf_parentOf (gf_parentOf^[k] q) = gf_parentOf^[k] q := by
            unfold gf_parentOf
            rw [dif_neg hpar]
          rw [Function.iterate_succ_apply', this]
          exact hpar
  cases key (gf_nu q) with
  | inl h => exact h
  | inr h =>
    intro hpar
    have := gf_nu_parentOf hpar
    omega

/-- 深度：到无父祖先的距离（父链至多 ν 步终止） -/
noncomputable def gf_depth (q : gf_Q F) : ℕ :=
  Nat.find (gf_exists_parent_iter q)

theorem gf_depth_spec (q : gf_Q F) :
    ¬gf_parentExists (gf_parentOf^[gf_depth q] q) :=
  Nat.find_spec (gf_exists_parent_iter q)

theorem gf_depth_eq_zero_iff {q : gf_Q F} :
    gf_depth q = 0 ↔ ¬gf_parentExists q := by
  constructor
  · intro h
    have := gf_depth_spec q
    rw [h] at this
    simpa using this
  · intro h
    unfold gf_depth
    apply Nat.find_eq_zero.mpr
    simpa using h

/-- depth(d_r p) = depth(p) + 1 -/
theorem gf_depth_d {r : Fin (gf_m F)} (hr : r ≠ 0) (p : gf_Q F) :
    gf_depth (gf_d r p) = gf_depth p + 1 := by
  have hpar : gf_parentOf (gf_d r p) = p := gf_parentOf_eq_of hr rfl
  unfold gf_depth
  apply le_antisymm
  · apply Nat.find_min'
    show ¬gf_parentExists (gf_parentOf^[gf_depth p + 1] (gf_d r p))
    rw [Function.iterate_succ_apply', hpar]
    exact gf_depth_spec p
  · by_contra hcon
    push_neg at hcon
    have hlt : Nat.find (gf_exists_parent_iter (gf_d r p)) < gf_depth p + 1 := hcon
    set k := Nat.find (gf_exists_parent_iter (gf_d r p)) with hk
    have hspec := Nat.find_spec (gf_exists_parent_iter (gf_d r p))
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id] at hspec
      exact hspec (gf_parentExists_d hr p)
    | succ k =>
      rw [Function.iterate_succ_apply', hpar] at hspec
      have hklt : k < gf_depth p := by omega
      have hmin := Nat.find_min' (gf_exists_parent_iter p) hspec
      unfold gf_depth at hklt
      omega

/-- 块根：偶深度指标自身，奇深度指标的父 -/
noncomputable def gf_blockOf (i : gf_Q F) : {q : gf_Q F // Even (gf_depth q)} :=
  if h : Even (gf_depth i) then ⟨i, h⟩
  else ⟨gf_parentOf i, by
    have hpar : gf_parentExists i := by
      by_contra hnp
      exact h (by rw [gf_depth_eq_zero_iff.mpr hnp]; exact even_zero)
    obtain ⟨r, hr, p, hp⟩ := hpar
    have hdepth : gf_depth i = gf_depth (gf_parentOf i) + 1 := by
      rw [gf_parentOf_eq_of hr hp, ← hp, gf_depth_d hr]
    omega⟩

theorem gf_blockOf_of_even {i : gf_Q F} (h : Even (gf_depth i)) :
    gf_blockOf i = ⟨i, h⟩ := dif_pos h

theorem gf_blockOf_dAll (b : {q : gf_Q F // Even (gf_depth q)}) (r : Fin (gf_m F)) :
    gf_blockOf (gf_dAll r b.1) = b := by
  by_cases hr : r = 0
  · subst hr
    rw [gf_dAll_zero, gf_blockOf_of_even b.2]
  · rw [gf_dAll_of_ne hr]
    have hodd : ¬Even (gf_depth (gf_d r b.1)) := by
      rw [gf_depth_d hr]
      omega
    unfold gf_blockOf
    rw [dif_neg hodd, gf_parentOf_eq_of hr rfl]
    exact Subtype.ext rfl

/-- 纤维刻画：blockOf i = b ↔ i ∈ {d_r(b) : r} -/
theorem gf_blockOf_eq_iff {i : gf_Q F} {b : {q : gf_Q F // Even (gf_depth q)}} :
    gf_blockOf i = b ↔ ∃ r, gf_dAll r b.1 = i := by
  constructor
  · intro h
    by_cases hev : Even (gf_depth i)
    · rw [gf_blockOf_of_even hev] at h
      have : i = b.1 := congrArg Subtype.val h
      exact ⟨0, by rw [gf_dAll_zero, this]⟩
    · have hpar : gf_parentExists i := by
        by_contra hnp
        exact hev (by rw [gf_depth_eq_zero_iff.mpr hnp]; exact even_zero)
      obtain ⟨r, hr, p, hp⟩ := hpar
      have hparent : gf_parentOf i = b.1 := by
        have : gf_blockOf i = ⟨gf_parentOf i, by
          have hdepth : gf_depth i = gf_depth (gf_parentOf i) + 1 := by
            rw [gf_parentOf_eq_of hr hp, ← hp, gf_depth_d hr]
          omega⟩ := dif_neg hev
        rw [this] at h
        exact congrArg Subtype.val h
      refine ⟨r, ?_⟩
      rw [gf_dAll_of_ne hr, ← hp, gf_parentOf_eq_of hr hp, hparent]
  · rintro ⟨r, rfl⟩
    exact gf_blockOf_dAll b r


/-- w_r(u)：u ∈ L_q 非零，取 x ∈ q 使 t_x = u，w_r(u) = t_{δ_r(x)}；
与代表元选取无关（比值乘积为 1，重复后仍为 1） -/
noncomputable def gf_w (r : Fin (gf_m F)) (q : gf_Q F) (u : gf_V F) : gf_V F :=
  if h : ∃ x : gf_X F, gf_mk x = q ∧ gf_t x.1 = u
  then gf_t (gf_deltaAll r (Classical.choose h)).1 else 0

theorem gf_w_eq_of_rep {r : Fin (gf_m F)} {q : gf_Q F} {u : gf_V F}
    {x : gf_X F} (hxq : gf_mk x = q) (hxu : gf_t x.1 = u) :
    gf_w r q u = gf_t (gf_deltaAll r x).1 := by
  have hex : ∃ x : gf_X F, gf_mk x = q ∧ gf_t x.1 = u := ⟨x, hxq, hxu⟩
  unfold gf_w
  rw [dif_pos hex]
  obtain ⟨hx0q, hx0u⟩ := Classical.choose_spec hex
  set x0 := Classical.choose hex with hx0
  have hE0 : gf_E0 x0.1 x.1 := by
    have : gf_mk x0 = gf_mk x := by rw [hx0q, hxq]
    exact (Quotient.eq (r := gf_setoid F)).mp this
  have hratio : (∏ i ∈ hE0.toFinset, x.1 i / x0.1 i) = 1 := by
    have h1 : gf_t x.1 = (∏ i ∈ hE0.toFinset, x.1 i / x0.1 i) • gf_t x0.1 :=
      gf_t_eq_ratioProd x0.2 x.2 hE0
    rw [hxu, hx0u] at h1
    have hu0 : u ≠ 0 := by rw [← hxu]; exact gf_t_ne_zero x
    by_contra hne
    apply hu0
    have : ((∏ i ∈ hE0.toFinset, x.1 i / x0.1 i) - 1) • u = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  by_cases hr : r = 0
  · subst hr
    rw [gf_deltaAll_zero, gf_deltaAll_zero, hx0u, hxu]
  · rw [gf_deltaAll_of_ne hr, gf_deltaAll_of_ne hr]
    have h2 := gf_t_delta_ratio hr (x := x0) (y := x) hE0.toFinset (by
      intro i hi
      by_contra hne
      exact hi (by simp [hE0, hne]))
    rw [hratio, one_pow, one_smul] at h2
    exact h2.symm

theorem gf_w_mem_line {r : Fin (gf_m F)} {q : gf_Q F} {u : gf_V F}
    (hu : u ∈ gf_line q) (hu0 : u ≠ 0) :
    gf_w r q u ∈ gf_line (gf_dAll r q) ∧ gf_w r q u ≠ 0 := by
  obtain ⟨x, hxq, hxu⟩ := gf_exists_rep_of_mem_line hu hu0
  rw [gf_w_eq_of_rep hxq hxu, ← hxq, gf_dAll_mk, gf_line_mk]
  exact ⟨Submodule.mem_span_singleton_self _, gf_t_ne_zero _⟩

/-- w_r(λu) = λ^{r+1} w_r(u) -/
theorem gf_w_smul {r : Fin (gf_m F)} {q : gf_Q F} {u : gf_V F}
    (hu : u ∈ gf_line q) (hu0 : u ≠ 0) {lam : F} (hlam : lam ≠ 0) :
    gf_w r q (lam • u) = lam ^ (r.val + 1) • gf_w r q u := by
  obtain ⟨x, hxq, hxu⟩ := gf_exists_rep_of_mem_line hu hu0
  -- y：第 0 坐标乘 λ
  set y : gf_X F := ⟨Function.update x.1 0 (lam * x.1 0), by
    intro j
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; exact mul_ne_zero hlam (x.2 0)
    · rw [Function.update_of_ne hj]; exact x.2 j⟩ with hy
  have hyq : gf_mk y = q := by
    rw [← hxq]
    apply Quotient.sound
    show gf_E0 y.1 x.1
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro j hj
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
    by_contra hj0
    exact hj (by show Function.update x.1 0 (lam * x.1 0) j = x.1 j
      rw [Function.update_of_ne hj0])
  have hyt : gf_t y.1 = lam • u := by
    show gf_t (Function.update x.1 0 (lam * x.1 0)) = lam • u
    rw [gf_t_update_smul, Function.update_eq_self, hxu]
  rw [gf_w_eq_of_rep hyq hyt, gf_w_eq_of_rep hxq hxu]
  by_cases hr : r = 0
  · subst hr
    rw [gf_deltaAll_zero, gf_deltaAll_zero, hyt, hxu]
    simp
  · rw [gf_deltaAll_of_ne hr, gf_deltaAll_of_ne hr]
    have h2 := gf_t_delta_ratio hr (x := x) (y := y) {0} (by
      intro i hi
      simp only [Finset.mem_singleton] at hi
      show y.1 i = x.1 i
      show Function.update x.1 0 (lam * x.1 0) i = x.1 i
      rw [Function.update_of_ne hi])
    rw [Finset.prod_singleton] at h2
    have hdiv : y.1 0 / x.1 0 = lam := by
      show (lam * x.1 0) / x.1 0 = lam
      rw [mul_div_cancel_right₀ _ (x.2 0)]
    rw [hdiv] at h2
    exact h2

/-- 附录的基集合 B = ⋃_{q 偶深度} {Σ_r w_r(u) : u ∈ L_q ∖ {0}} -/
noncomputable def gf_B (F : Type*) [Field F] [Fintype F] : Set (gf_V F) :=
  ⋃ q ∈ {q : gf_Q F | Even (gf_depth q)},
    {v | ∃ u, u ∈ gf_line q ∧ u ≠ 0 ∧ v = ∑ r, gf_w r q u}

/-- 块族：偶深度 q 与 λ ∈ Fˣ ↦ Σ_r w_r(λ • t_{rep q}) -/
noncomputable def gf_family :
    (Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ) → gf_V F :=
  fun a => ∑ r, gf_w r a.1.1 ((a.2 : F) • gf_t (gf_rep a.1.1).1)

theorem gf_family_mem_B (a : Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ) :
    gf_family a ∈ gf_B F := by
  refine Set.mem_biUnion a.1.2 ⟨(a.2 : F) • gf_t (gf_rep a.1.1).1, ?_, ?_, rfl⟩
  · rw [← gf_mk_rep a.1.1, gf_line_mk]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact smul_ne_zero (Units.ne_zero _) (gf_t_ne_zero _)

theorem gf_range_family : Set.range (gf_family (F := F)) = gf_B F := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact gf_family_mem_B a
  · intro v hv
    obtain ⟨q, hq, u, hu, hu0, rfl⟩ := Set.mem_biUnion.mp hv
    have hq' : gf_mk (gf_rep q) = q := gf_mk_rep q
    rw [← hq', gf_mem_line_mk] at hu
    obtain ⟨c, rfl⟩ := hu
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hu0
    exact ⟨⟨⟨q, hq⟩, Units.mk0 c hc⟩, rfl⟩

/-- 块坐标系数 α_{b,r} = coord(w_r(t_{rep b})) 在 d_r(b) 处，非零 -/
noncomputable abbrev gf_alpha (b : {q : gf_Q F // Even (gf_depth q)})
    (r : Fin (gf_m F)) : F :=
  gf_coord (gf_w r b.1 (gf_t (gf_rep b.1).1)) (gf_dAll r b.1)

theorem gf_alpha_ne_zero (b : {q : gf_Q F // Even (gf_depth q)})
    (r : Fin (gf_m F)) : gf_alpha b r ≠ 0 := by
  apply gf_coord_apply_ne_zero_of_mem_line
  · exact (gf_w_mem_line (q := b.1) (by
      rw [← gf_mk_rep b.1, gf_line_mk]
      exact Submodule.mem_span_singleton_self _) (gf_t_ne_zero _)).1
  · exact (gf_w_mem_line (q := b.1) (by
      rw [← gf_mk_rep b.1, gf_line_mk]
      exact Submodule.mem_span_singleton_self _) (gf_t_ne_zero _)).2

theorem gf_coord_family_apply (b : {q : gf_Q F // Even (gf_depth q)})
    (lam : Fˣ) (r : Fin (gf_m F)) :
    gf_coord (gf_family ⟨b, lam⟩) (gf_dAll r b.1)
      = (lam : F) ^ (r.val + 1) * gf_alpha b r := by
  have hu : gf_t (gf_rep b.1).1 ∈ gf_line b.1 := by
    rw [← gf_mk_rep b.1, gf_line_mk]
    exact Submodule.mem_span_singleton_self _
  show gf_coord (∑ s, gf_w s b.1 ((lam : F) • gf_t (gf_rep b.1).1)) (gf_dAll r b.1) = _
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
  · rw [gf_w_smul hu (gf_t_ne_zero _) (Units.ne_zero lam), map_smul,
      Finsupp.smul_apply, smul_eq_mul]
  · intro s _ hsr
    have hmem := (gf_w_mem_line (q := b.1) (r := s)
      (Submodule.smul_mem _ _ hu)
      (smul_ne_zero (Units.ne_zero lam) (gf_t_ne_zero _))).1
    exact gf_coord_apply_eq_zero_of_mem_line hmem
      (fun h => hsr (gf_dAll_inj h.symm))
  · simp

theorem gf_coord_family_support (b : {q : gf_Q F // Even (gf_depth q)})
    (lam : Fˣ) :
    ((gf_coord (gf_family ⟨b, lam⟩)).support : Set (gf_Q F))
      ⊆ gf_blockOf ⁻¹' {b} := by
  intro i hi
  have hne : gf_coord (gf_family ⟨b, lam⟩) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  -- i 必须是某个 d_r(b)
  by_contra hcon
  apply hne
  show gf_coord (∑ s, gf_w s b.1 ((lam : F) • gf_t (gf_rep b.1).1)) i = 0
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s _
  have hu : gf_t (gf_rep b.1).1 ∈ gf_line b.1 := by
    rw [← gf_mk_rep b.1, gf_line_mk]
    exact Submodule.mem_span_singleton_self _
  have hmem := (gf_w_mem_line (q := b.1) (r := s)
    (Submodule.smul_mem _ _ hu)
    (smul_ne_zero (Units.ne_zero lam) (gf_t_ne_zero _))).1
  apply gf_coord_apply_eq_zero_of_mem_line hmem
  intro hi_eq
  apply hcon
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← hi_eq]
  exact gf_blockOf_dAll b s

/-- Vandermonde 矩阵转置行列式非零 -/
theorem gf_vandermonde_det_ne_zero :
    (Matrix.vandermonde (fun j : Fin (gf_m F) => (gf_marker j : F))).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [sub_ne_zero]
  intro h
  have : gf_marker j = gf_marker i := Units.ext h
  have := gf_marker_injective this
  omega

/-- 块内独立：Vandermonde 系统 -/
theorem gf_block_linearIndependent (b : {q : gf_Q F // Even (gf_depth q)}) :
    LinearIndependent F (fun lam : Fˣ => gf_coord (gf_family ⟨b, lam⟩)) := by
  rw [linearIndependent_iff]
  intro l hl
  -- 每行方程：Σ_λ l_λ λ^{r+1} = 0
  have heq : ∀ r : Fin (gf_m F),
      ∑ lam : Fˣ, l lam * (lam : F) ^ (r.val + 1) = 0 := by
    intro r
    have h0 : (Finsupp.linearCombination F
        (fun lam : Fˣ => gf_coord (gf_family ⟨b, lam⟩)) l) (gf_dAll r b.1) = 0 := by
      rw [hl]; simp
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply] at h0
    rw [Finsupp.sum] at h0
    rw [← Finset.sum_subset (Finset.subset_univ l.support)] at h0
    · have h0' : (∑ lam : Fˣ, l lam * ((lam : F) ^ (r.val + 1) * gf_alpha b r)) = 0 := by
        rw [← h0]
        apply Finset.sum_congr rfl
        intro lam _
        rw [Finsupp.smul_apply, smul_eq_mul, gf_coord_family_apply]
      have : (∑ lam : Fˣ, l lam * (lam : F) ^ (r.val + 1)) * gf_alpha b r = 0 := by
        rw [Finset.sum_mul]
        rw [← h0']
        apply Finset.sum_congr rfl
        intro lam _
        ring
      exact (mul_eq_zero.mp this).resolve_right (gf_alpha_ne_zero b r)
    · intro lam _ hlam
      rw [Finsupp.notMem_support_iff.mp hlam]
      simp
  -- 化为 Vandermonde 系统 a_j = l_{c_j} · c_j
  set a : Fin (gf_m F) → F := fun j => l (gf_marker j) * (gf_marker j : F) with ha
  have hsys : (Matrix.vandermonde (fun j : Fin (gf_m F) => (gf_marker j : F)))ᵀ *ᵥ a = 0 := by
    funext r
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply]
    have h := heq r
    rw [← Equiv.sum_comp gf_markerEquiv
      (fun lam : Fˣ => l lam * (lam : F) ^ (r.val + 1))] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    show (gf_marker j : F) ^ r.val * a j
        = l (gf_markerEquiv j) * (gf_markerEquiv j : F) ^ (r.val + 1)
    rw [ha]
    simp only []
    ring
  have ha0 : a = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero _ hsys
    rw [Matrix.det_transpose]
    exact gf_vandermonde_det_ne_zero
  ext lam
  obtain ⟨j, hj⟩ := gf_markerEquiv.surjective lam
  have : a j = 0 := by rw [ha0]; simp
  rw [ha] at this
  simp only [] at this
  rw [← hj] at this ⊢
  exact (mul_eq_zero.mp this).resolve_right (Units.ne_zero _)

/-- 块内张成：解 Vandermonde 系统 -/
theorem gf_block_span (b : {q : gf_Q F // Even (gf_depth q)})
    (f : gf_Q F →₀ F) (hf : (f.support : Set (gf_Q F)) ⊆ gf_blockOf ⁻¹' {b}) :
    f ∈ Submodule.span F (Set.range fun lam : Fˣ => gf_coord (gf_family ⟨b, lam⟩)) := by
  classical
  -- 解 Mᵀ a = (f(d_r b)/α_r)_r
  set M := (Matrix.vandermonde (fun j : Fin (gf_m F) => (gf_marker j : F)))ᵀ with hM
  have hdet : IsUnit M.det := by
    rw [hM, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr gf_vandermonde_det_ne_zero
  obtain ⟨a, ha⟩ := (Matrix.toLinearEquiv (Pi.basisFun F (Fin (gf_m F))) M hdet).surjective
    (fun r => f (gf_dAll r b.1) / gf_alpha b r)
  have ha' : M *ᵥ a = fun r => f (gf_dAll r b.1) / gf_alpha b r := by
    have := congrArg (fun g => (Pi.basisFun F (Fin (gf_m F))).repr g) ha
    simpa [Matrix.toLinearEquiv] using this
  -- 系数 l_λ = a_{c⁻¹λ}/λ
  set l : Fˣ →₀ F := Finsupp.ofSupportFinite
    (fun lam => a (gf_markerEquiv.symm lam) / (lam : F)) (Set.toFinite _) with hl
  refine ⟨l, ?_⟩
  rw [Finsupp.linearCombination_apply]
  ext i
  rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hi : gf_blockOf i = b
  · obtain ⟨r, hr⟩ := gf_blockOf_eq_iff.mp hi
    subst hr
    rw [← Finset.sum_subset (Finset.subset_univ l.support)]
    · rw [Finset.sum_congr rfl (g := fun lam : Fˣ =>
          l lam * ((lam : F) ^ (r.val + 1) * gf_alpha b r)) ?_]
      · have hsum : (∑ lam : Fˣ, l lam * ((lam : F) ^ (r.val + 1) * gf_alpha b r))
            = gf_alpha b r * ∑ j : Fin (gf_m F), (gf_marker j : F) ^ r.val * a j := by
          rw [Finset.mul_sum]
          rw [← Equiv.sum_comp gf_markerEquiv
            (fun lam : Fˣ => l lam * ((lam : F) ^ (r.val + 1) * gf_alpha b r))]
          apply Finset.sum_congr rfl
          intro j _
          show l (gf_markerEquiv j) * ((gf_markerEquiv j : F) ^ (r.val + 1) * gf_alpha b r)
              = gf_alpha b r * ((gf_marker j : F) ^ r.val * a j)
          have hlval : l (gf_markerEquiv j) = a j / (gf_marker j : F) := by
            show a (gf_markerEquiv.symm (gf_markerEquiv j)) / (gf_markerEquiv j : F) = _
            rw [Equiv.symm_apply_apply]
            rfl
          rw [hlval]
          field_simp
          ring
        rw [hsum]
        have hrow : ∑ j : Fin (gf_m F), (gf_marker j : F) ^ r.val * a j
            = f (gf_dAll r b.1) / gf_alpha b r := by
          have := congrFun ha' r
          rw [Matrix.mulVec, dotProduct] at this
          simpa [hM] using this
        rw [hrow]
        field_simp
      · intro lam _
        rw [Finsupp.smul_apply, smul_eq_mul, gf_coord_family_apply]
    · intro lam _ hlam
      rw [Finsupp.notMem_support_iff.mp hlam]
      simp
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      have : i ∈ (f.support : Set (gf_Q F)) := Finsupp.mem_support_iff.mpr hne
      exact hi (hf this)
    · intro lam _
      rw [Finsupp.smul_apply, smul_eq_mul]
      have hsupp := gf_coord_family_support b lam
      by_contra hne
      have hmem : i ∈ ((gf_coord (gf_family ⟨b, lam⟩)).support : Set (gf_Q F)) :=
        Finsupp.mem_support_iff.mpr (fun h => hne (by rw [h, mul_zero]))
      exact hi (hsupp hmem)


/-- 附录主定理：任意有限域 F，V_F 有基 B（偶深度分块 Vandermonde 基） -/
theorem gf_family_linearIndependent :
    LinearIndependent F (gf_family (F := F)) := by
  have hblock := (gf_block_basis (F := F) gf_blockOf
    (fun a : Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ =>
      gf_coord (gf_family a))
    (fun b lam => gf_coord_family_support b lam)
    (fun b => gf_block_linearIndependent b)
    (fun b f hf => gf_block_span b f hf)).1
  rw [linearIndependent_iff] at hblock ⊢
  intro l hl
  apply hblock
  have : Finsupp.linearCombination F
      (fun a : Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ =>
        gf_coord (gf_family a)) l
      = gf_coord (Finsupp.linearCombination F gf_family l) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul]
  rw [this, hl, map_zero]

theorem gf_family_span :
    Submodule.span F (Set.range (gf_family (F := F))) = ⊤ := by
  have hblock := (gf_block_basis (F := F) gf_blockOf
    (fun a : Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ =>
      gf_coord (gf_family a))
    (fun b lam => gf_coord_family_support b lam)
    (fun b => gf_block_linearIndependent b)
    (fun b f hf => gf_block_span b f hf)).2
  rw [eq_top_iff]
  intro v _
  have hv : gf_coord v ∈ Submodule.span F
      (Set.range fun a : Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ =>
        gf_coord (gf_family a)) := by
    rw [hblock]; exact Submodule.mem_top
  obtain ⟨l, hl⟩ := hv
  refine ⟨l, ?_⟩
  apply gf_coord.injective
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, map_sum] at hl ⊢
  rw [← hl]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]

/-- 附录结论：B 是 V_F 的 Hamel 基 -/
theorem gf_B_basis :
    ∃ b : Module.Basis (Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ) F (gf_V F),
      Set.range b = gf_B F :=
  ⟨Module.Basis.mk gf_family_linearIndependent
    (by rw [gf_family_span]), gf_range_family⟩

theorem gf_B_linearIndependent :
    LinearIndependent F (Subtype.val : gf_B F → gf_V F) ∧
    Submodule.span F (gf_B F) = ⊤ := by
  constructor
  · have hinj : Function.Injective (gf_family (F := F)) := by
      apply LinearIndependent.injective gf_family_linearIndependent
      intro a
      intro h0
      have hcoord := gf_coord_family_apply a.1 a.2 0
      rw [h0, map_zero] at hcoord
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hcoord
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero a.2))
        (gf_alpha_ne_zero a.1 0) hcoord.symm
    have e : (Σ b : {q : gf_Q F // Even (gf_depth q)}, Fˣ) ≃ gf_B F :=
      (Equiv.ofInjective _ hinj).trans (Equiv.setCongr gf_range_family)
    exact (linearIndependent_equiv' e (funext fun a => rfl)).mp
      gf_family_linearIndependent
  · rw [← gf_range_family]
    exact gf_family_span

end Appendix

end Gf
