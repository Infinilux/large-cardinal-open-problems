import PaiType
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.Tactic.FinCases
import Mathlib.ModelTheory.Encoding

/-!
# PAI 非极小不可分辨型：§3 紧致性与 §4 极小性

理论 `Γ = T ∪ PAI ∪ {∀x(Ix→φx) : φ∈p} ∪ {φ(a),φ(b),φ(c),φ(d) : φ∈p}`
加 pair 不等式。有限可满足性在标准 `ℕ` 中验证（Ramsey 细化），
有向并紧致性 + 向下 LS 得可数模型；§4 由 `a,b,c,d` 对
`y < x + x` 不一致得 `p` 非极小、无成员实现无界不可分辨型。
-/

open FirstOrder FirstOrder.Language

namespace Pai

/-- PAI 的非不可分辨部分：`T` 像、归纳、无界。 -/
def pai_PAIbase : pai_L0.Theory :=
  pai_e0.onTheory pai_T ∪
    {σ | ∃ (n : ℕ) (φ : pai_L0.Formula (Fin (n + 1))), σ = pai_indSentence φ} ∪
    {pai_unboundedSentence}

/-- 全部不可分辨句。 -/
def pai_indiscTheory : pai_L0.Theory :=
  {σ | ∃ (r : ℕ) (ψ : pai_LA.Formula (Fin r)), σ = pai_indiscSentence r ψ}

/-- PAI 理论。 -/
def pai_PAI : pai_L0.Theory := pai_PAIbase ∪ pai_indiscTheory

/-- pair 不等式句集：`0<a<b<a+a`，`0<c<d`，`c+c<d`。 -/
def pai_pairTheory : pai_L.Theory :=
  {pai_posConstSentence 0, pai_ltConstSentence 0 1,
   pai_ltAddConstSentence 1 0, pai_posConstSentence 2,
   pai_ltConstSentence 2 3, pai_addLtConstSentence 2 3}

/-- 理论 `Γ`。 -/
def pai_Gamma : pai_L.Theory :=
  pai_eI.onTheory pai_PAI ∪
    {σ | ∃ φ ∈ pai_p, σ = pai_IpSentence φ} ∪
    {σ | ∃ φ ∈ pai_p, ∃ i : Fin 4, σ = pai_constSentence φ i} ∪
    pai_pairTheory

/-- `Γ` 的分片指标：有限型片段 × 有限不可分辨公式族。 -/
abbrev pai_Idx := {p₀ : Finset (pai_LA.Formula (Fin 1)) //
    ∀ φ ∈ p₀, φ ∈ pai_p} × Finset (Σ r : ℕ, pai_LA.Formula (Fin r))

/-- `Γ` 分片：只含有限个不可分辨句与有限型片段。 -/
def pai_piece (idx : pai_Idx) : pai_L.Theory :=
  pai_eI.onTheory (pai_PAIbase ∪
      {σ | ∃ s ∈ idx.2, σ = pai_indiscSentence s.1 s.2}) ∪
    {σ | ∃ φ ∈ idx.1.1, σ = pai_IpSentence φ} ∪
    {σ | ∃ φ ∈ idx.1.1, ∃ i : Fin 4, σ = pai_constSentence φ i} ∪
    pai_pairTheory

/-- 分片单调。 -/
theorem pai_piece_mono {idx₁ idx₂ : pai_Idx}
    (h1 : idx₁.1.1 ⊆ idx₂.1.1) (h2 : idx₁.2 ⊆ idx₂.2) :
    pai_piece idx₁ ⊆ pai_piece idx₂ := by
  intro σ hσ
  simp only [pai_piece, Set.mem_union, Set.mem_setOf_eq] at hσ ⊢
  rcases hσ with ((h | h) | h) | h
  · refine Or.inl (Or.inl (Or.inl ?_))
    obtain ⟨τ, hτ, rfl⟩ := h
    refine ⟨τ, ?_, rfl⟩
    rcases hτ with hτ | hτ
    · exact Or.inl hτ
    · obtain ⟨s, hs, rfl⟩ := hτ
      exact Or.inr ⟨s, h2 hs, rfl⟩
  · obtain ⟨φ, hφ, rfl⟩ := h
    exact Or.inl (Or.inl (Or.inr ⟨φ, h1 hφ, rfl⟩))
  · obtain ⟨φ, hφ, i, rfl⟩ := h
    exact Or.inl (Or.inr ⟨φ, h1 hφ, i, rfl⟩)
  · exact Or.inr h

/-- `Γ` 是分片的有向并。 -/
theorem pai_Gamma_eq_iUnion : pai_Gamma = ⋃ idx : pai_Idx, pai_piece idx := by
  classical
  ext σ
  constructor
  · intro hσ
    simp only [pai_Gamma, Set.mem_union, Set.mem_setOf_eq] at hσ
    rcases hσ with ((h | h) | h) | h
    · obtain ⟨τ, hτ, rfl⟩ := h
      rcases hτ with hτ | hτ
      · refine Set.mem_iUnion.mpr ⟨⟨⟨∅, by simp⟩, ∅⟩, ?_⟩
        exact Or.inl (Or.inl (Or.inl ⟨τ, Or.inl hτ, rfl⟩))
      · obtain ⟨r, ψ, rfl⟩ := hτ
        refine Set.mem_iUnion.mpr ⟨⟨⟨∅, by simp⟩, {⟨r, ψ⟩}⟩, ?_⟩
        exact Or.inl (Or.inl (Or.inl
          ⟨pai_indiscSentence r ψ, Or.inr ⟨⟨r, ψ⟩, Finset.mem_singleton_self _, rfl⟩, rfl⟩))
    · obtain ⟨φ, hφ, rfl⟩ := h
      refine Set.mem_iUnion.mpr
        ⟨⟨⟨{φ}, by intro ψ hψ; rw [Finset.mem_singleton] at hψ; rw [hψ]; exact hφ⟩, ∅⟩, ?_⟩
      exact Or.inl (Or.inl (Or.inr ⟨φ, Finset.mem_singleton_self φ, rfl⟩))
    · obtain ⟨φ, hφ, i, rfl⟩ := h
      refine Set.mem_iUnion.mpr
        ⟨⟨⟨{φ}, by intro ψ hψ; rw [Finset.mem_singleton] at hψ; rw [hψ]; exact hφ⟩, ∅⟩, ?_⟩
      exact Or.inl (Or.inr ⟨φ, Finset.mem_singleton_self φ, i, rfl⟩)
    · refine Set.mem_iUnion.mpr ⟨⟨⟨∅, by simp⟩, ∅⟩, ?_⟩
      exact Or.inr h
  · intro hσ
    obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hσ
    simp only [pai_piece, Set.mem_union, Set.mem_setOf_eq] at hidx
    simp only [pai_Gamma, Set.mem_union, Set.mem_setOf_eq]
    rcases hidx with ((h | h) | h) | h
    · obtain ⟨τ, hτ, rfl⟩ := h
      refine Or.inl (Or.inl (Or.inl ⟨τ, ?_, rfl⟩))
      rcases hτ with hτ | hτ
      · exact Or.inl hτ
      · obtain ⟨s, _, rfl⟩ := hτ
        exact Or.inr ⟨s.1, s.2, rfl⟩
    · obtain ⟨φ, hφ, rfl⟩ := h
      exact Or.inl (Or.inl (Or.inr ⟨φ, idx.1.2 φ hφ, rfl⟩))
    · obtain ⟨φ, hφ, i, rfl⟩ := h
      exact Or.inl (Or.inr ⟨φ, idx.1.2 φ hφ, i, rfl⟩)
    · exact Or.inr h

/-- 分片有向。 -/
theorem pai_piece_directed : Directed (· ⊆ ·) pai_piece := by
  classical
  intro idx₁ idx₂
  refine ⟨⟨⟨idx₁.1.1 ∪ idx₂.1.1, ?_⟩, idx₁.2 ∪ idx₂.2⟩, ?_, ?_⟩
  · intro φ hφ
    rw [Finset.mem_union] at hφ
    rcases hφ with h | h
    · exact idx₁.1.2 φ h
    · exact idx₂.1.2 φ h
  · exact pai_piece_mono Finset.subset_union_left Finset.subset_union_left
  · exact pai_piece_mono Finset.subset_union_right Finset.subset_union_right


/-- 相邻严格递增推出 `StrictMono`（自然数元组）。 -/
theorem pai_strictMono_of_adjacent {r : ℕ} {x : Fin r → ℕ}
    (h : ∀ i : Fin (r - 1),
      x ⟨i.val, by have hi := i.2; omega⟩ <
        x ⟨i.val + 1, by have hi := i.2; omega⟩) :
    StrictMono x := by
  have key : ∀ d i : ℕ, ∀ (hi : i < r) (hid : i + d < r), 0 < d →
      x ⟨i, hi⟩ < x ⟨i + d, hid⟩ := by
    intro d
    induction d with
    | zero => intro i _ _ hd; omega
    | succ d ih =>
      intro i hi hid _
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        simpa using h ⟨i, by omega⟩
      · exact lt_trans (ih i hi (by omega) hd) (by
          have hstep := h ⟨i + d, by omega⟩
          simpa [Nat.add_assoc] using hstep)
  intro i j hij
  have hij' : i.val < j.val := hij
  have h1 := key (j.val - i.val) i.val i.2 (by omega) (by omega)
  have h2 : i.val + (j.val - i.val) = j.val := by omega
  simpa [h2] using h1

/-- 有限多个公式同时 Ramsey 细化。 -/
theorem pai_ramsey_finset (F : Finset (Σ r : ℕ, pai_LA.Formula (Fin r)))
    (A : Set ℕ) (hA : A.Infinite) :
    ∃ J ⊆ A, J.Infinite ∧ ∀ s ∈ F, ∀ x y : Fin s.1 → ℕ,
      StrictMono x → StrictMono y → (∀ i, x i ∈ J) → (∀ i, y i ∈ J) →
      (s.2.Realize x ↔ s.2.Realize y) := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨A, fun _ hx => hx, hA, fun s hs => by simp at hs⟩
  | insert s F hs ih =>
    obtain ⟨J₀, hJ₀A, hJ₀inf, hJ₀hom⟩ := ih
    obtain ⟨J, hJJ₀, hJinf, hhom⟩ := pai_ramsey s.1 J₀ hJ₀inf
      (fun x => decide (s.2.Realize x))
    refine ⟨J, fun x hx => hJ₀A (hJJ₀ hx), hJinf, ?_⟩
    intro t ht x y hx hy hxJ hyJ
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · have hdec := hhom x y hx hy hxJ hyJ
      by_cases hxx : t.2.Realize x <;> by_cases hyy : t.2.Realize y <;>
        simp [hxx, hyy] at hdec ⊢
    · exact hJ₀hom t ht x y hx hy
        (fun i => hJJ₀ (hxJ i)) (fun i => hJJ₀ (hyJ i))


/-- `ℕ` 上算术约化（经 `I := J`）的 realize 即标准算术 realize。 -/
theorem pai_red0A_nat_realize (J : Set ℕ) {α : Type*}
    (φ : pai_LA.Formula α) (v : α → ℕ) :
    @Formula.Realize pai_LA ℕ (@pai_red0A ℕ (pai_natL0 J)) α φ v ↔
      φ.Realize v :=
  ((@Formula.boundedFormula_realize_eq_realize pai_LA ℕ
      (@pai_red0A ℕ (pai_natL0 J)) α φ v default).symm.trans
    ((@pai_realize_e0 ℕ (pai_natL0 J) α 0 φ v default).symm.trans
      (pai_realize_e0_nat J φ v default))).trans
    (Formula.boundedFormula_realize_eq_realize φ v default)

/-- `ℕ` 上全语言算术约化的 realize 即标准算术 realize。 -/
theorem pai_redA_nat_realize (J : Set ℕ) (vals : Fin 4 → ℕ) {α : Type*}
    (φ : pai_LA.Formula α) (v : α → ℕ) :
    @Formula.Realize pai_LA ℕ (@pai_redA ℕ (pai_natL J vals)) α φ v ↔
      φ.Realize v :=
  ((@Formula.boundedFormula_realize_eq_realize pai_LA ℕ
      (@pai_redA ℕ (pai_natL J vals)) α φ v default).symm.trans
    ((@pai_realize_e ℕ (pai_natL J vals) α 0 φ v default).symm.trans
      (pai_realize_e_nat J vals φ v default))).trans
    (Formula.boundedFormula_realize_eq_realize φ v default)

/-- 句 realize 与 bounded realize（默认赋值）互转，`ℕ` 版。 -/
theorem pai_sentence_realize_of_bounded {L : Language} [L.Structure ℕ]
    (φ : L.Sentence)
    (h : BoundedFormula.Realize φ (@default (Empty → ℕ) Pi.instInhabited)
        (default : Fin 0 → ℕ)) :
      ℕ ⊨ φ := by
  unfold Sentence.Realize
  convert (Formula.boundedFormula_realize_eq_realize φ
    (@default (Empty → ℕ) Pi.instInhabited) (default : Fin 0 → ℕ)).mp h using 2

/-- 每分片在标准 `ℕ` 中可满足（原文 §3 有限可满足性）。 -/
theorem pai_piece_isSatisfiable (idx : pai_Idx) :
    (pai_piece idx).IsSatisfiable := by
  classical
  obtain ⟨⟨p₀, hp₀⟩, F⟩ := idx
  -- `A`：有限片段实现集的交，在 `U` 中故无限。
  set A := ⋂ φ ∈ p₀, {n : ℕ | φ.Realize (fun _ => n)} with hAdef
  have hAinf : A.Infinite := fun hfin =>
    pai_finite_not_mem_U hfin (pai_finset_inter_mem_U p₀ hp₀)
  obtain ⟨⟨a, b, ha0, hab, hb2, habreal⟩, ⟨c, d, hc0, hcd, hd2, hcdreal⟩⟩ :=
    pai_p_finite_pairs p₀ hp₀
  obtain ⟨J, hJA, hJinf, hJhom⟩ := pai_ramsey_finset F A hAinf
  -- `ℕ` 上 `I := J`、常元 `a,b,c,d` 的结构满足分片。
  letI := pai_natL J ![a, b, c, d]
  have hL0 : ∀ τ ∈ pai_PAIbase ∪
        {σ | ∃ s ∈ F, σ = pai_indiscSentence s.1 s.2},
      @Sentence.Realize pai_L0 ℕ (pai_natL0 J) τ := by
    intro τ hτ
    rcases hτ with hτ | hτ
    · simp only [pai_PAIbase, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_singleton_iff] at hτ
      rcases hτ with (hτ | hτ) | hτ
      · obtain ⟨φ, hφ, rfl⟩ := hτ
        exact @pai_sentence_realize_of_bounded pai_L0 (pai_natL0 J) _ ((pai_realize_e0_nat J φ default default).mpr
          ((Formula.boundedFormula_realize_eq_realize φ default default).mpr
            (by have h : ℕ ⊨ φ := hφ; unfold Sentence.Realize at h; convert h using 2)))
      · obtain ⟨n, φ, rfl⟩ := hτ
        rw [@pai_indSentence_realize n φ ℕ (pai_natL0 J)]
        intro params h0 hstep x
        induction x with
        | zero => exact h0
        | succ k ih => exact hstep k ih
      · subst hτ
        rw [@pai_unboundedSentence_realize ℕ (pai_natL0 J)]
        intro x
        by_contra hcon
        push_neg at hcon
        exact hJinf ((pai_finite_Iic x).subset fun y hy => by
          have hle : y ≤ x := Nat.le_of_not_lt (hcon y hy)
          exact hle)
    · obtain ⟨s, hs, rfl⟩ := hτ
      rw [@pai_indiscSentence_realize s.1 s.2 ℕ (pai_natL0 J)]
      intro x y hxI hyI hxlt hylt
      rw [pai_red0A_nat_realize, pai_red0A_nat_realize]
      exact hJhom s hs x y
        (pai_strictMono_of_adjacent hxlt) (pai_strictMono_of_adjacent hylt)
        hxI hyI
  haveI : ℕ ⊨ pai_piece ⟨⟨p₀, hp₀⟩, F⟩ := by
    refine ⟨fun σ hσ => ?_⟩
    simp only [pai_piece, Set.mem_union, Set.mem_setOf_eq] at hσ
    rcases hσ with ((hσ | hσ) | hσ) | hσ
    · obtain ⟨τ, hτ, rfl⟩ := hσ
      exact pai_sentence_realize_of_bounded _ ((pai_realize_eI_nat J ![a, b, c, d] τ default default).mpr
        ((@Formula.boundedFormula_realize_eq_realize pai_L0 ℕ (pai_natL0 J) Empty τ default default).mpr
            (by have h := hL0 τ hτ; unfold Sentence.Realize at h; convert h using 2)))
    · obtain ⟨φ, hφ, rfl⟩ := hσ
      rw [pai_IpSentence_realize]
      intro x hxI
      rw [pai_redA_nat_realize]
      exact Set.mem_iInter₂.mp (hJA hxI) φ hφ
    · obtain ⟨φ, hφ, i, rfl⟩ := hσ
      rw [pai_constSentence_realize, pai_redA_nat_realize]
      fin_cases i
      · exact (habreal φ hφ).1
      · exact (habreal φ hφ).2
      · exact (hcdreal φ hφ).1
      · exact (hcdreal φ hφ).2
    · simp only [pai_pairTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [pai_posConstSentence_realize]; exact ha0
      · rw [pai_ltConstSentence_realize]; exact hab
      · rw [pai_ltAddConstSentence_realize]; exact hb2
      · rw [pai_posConstSentence_realize]; exact hc0
      · rw [pai_ltConstSentence_realize]; exact hcd
      · rw [pai_addLtConstSentence_realize]; exact hd2
  exact Theory.Model.isSatisfiable ℕ

/-- `Γ` 可满足：分片有向并 + 紧致性。 -/
theorem pai_Gamma_isSatisfiable : pai_Gamma.IsSatisfiable := by
  haveI : Nonempty pai_Idx := ⟨⟨⟨∅, by simp⟩, ∅⟩⟩
  rw [pai_Gamma_eq_iUnion,
    Theory.isSatisfiable_directed_union_iff pai_piece_directed]
  exact fun idx => pai_piece_isSatisfiable idx


/-- 算术结构中的 `<`。 -/
def pai_ltA (M : Type*) [pai_LA.Structure M] (x y : M) : Prop :=
  @Structure.RelMap pai_LA M _ 2 paiRel.lt ![x, y]

/-- 无界不可分辨型（原文 §4）：在 `T` 的模型中，任意实现该型的集合
对增序元组齐性。无界性单独陈述（见主定理）。 -/
def pai_IsIndiscernibleType (q : Set (pai_LA.Formula (Fin 1))) : Prop :=
  ∀ (M : Type) [pai_LA.Structure M] [Nonempty M], M ⊨ pai_T →
    ∀ S : Set M, (∀ s ∈ S, ∀ φ ∈ q, φ.Realize (fun _ => s)) →
    ∀ (r : ℕ) (ψ : pai_LA.Formula (Fin r)) (x y : Fin r → M),
      (∀ i, x i ∈ S) → (∀ i, y i ∈ S) →
      (∀ i : Fin (r - 1), pai_ltA M (x ⟨i.val, by have hi := i.2; omega⟩)
        (x ⟨i.val + 1, by have hi := i.2; omega⟩)) →
      (∀ i : Fin (r - 1), pai_ltA M (y ⟨i.val, by have hi := i.2; omega⟩)
        (y ⟨i.val + 1, by have hi := i.2; omega⟩)) →
      (ψ.Realize x ↔ ψ.Realize y)

/-- 句 realize 与 bounded realize 互转（任意结构，空赋值）。 -/
theorem pai_sentence_realize_of_bounded_gen {L : Language} {M : Type*}
    [L.Structure M] (φ : L.Sentence)
    (h : BoundedFormula.Realize φ (fun e => (e.elim : M)) (fun i => (i.elim0 : M))) :
    M ⊨ φ := by
  unfold Sentence.Realize
  convert (Formula.boundedFormula_realize_eq_realize φ (fun e => (e.elim : M))
    (fun i => (i.elim0 : M))).mp h using 2

theorem pai_bounded_of_sentence_realize_gen {L : Language} {M : Type*}
    [L.Structure M] (φ : L.Sentence) (h : M ⊨ φ) :
    BoundedFormula.Realize φ (fun e => (e.elim : M)) (fun i => (i.elim0 : M)) := by
  unfold Sentence.Realize at h
  apply (Formula.boundedFormula_realize_eq_realize φ (fun e => (e.elim : M))
    (fun i => (i.elim0 : M))).mpr
  convert h using 2

/-- `Γ` 模型约化到 `L_A(I)` 是 PAI 模型。 -/
theorem pai_red0_models_PAI (M : Type*) [pai_L.Structure M] [M ⊨ pai_Gamma] :
    letI := pai_red0 M; M ⊨ pai_PAI := by
  letI := pai_red0 M
  refine ⟨fun τ hτ => ?_⟩
  have hmem : pai_eI.onBoundedFormula τ ∈ pai_Gamma :=
    Or.inl (Or.inl (Or.inl ⟨τ, hτ, rfl⟩))
  have hreal := pai_bounded_of_sentence_realize_gen _
    (Theory.realize_sentence_of_mem (M := M) pai_Gamma hmem)
  exact @pai_sentence_realize_of_bounded_gen pai_L0 M (pai_red0 M) _
    ((pai_realize_eI M τ (fun e => (e.elim : M)) (fun i => (i.elim0 : M))).mp hreal)

/-- `Γ` 模型算术约化是 `T = Th(ℕ)` 模型。 -/
theorem pai_redA_models_T (M : Type*) [pai_L.Structure M] [M ⊨ pai_Gamma] :
    letI := pai_redA M; M ⊨ pai_T := by
  letI := pai_redA M
  refine ⟨fun φ hφ => ?_⟩
  have hmem : pai_eI.onBoundedFormula (pai_e0.onBoundedFormula φ) ∈ pai_Gamma :=
    Or.inl (Or.inl (Or.inl ⟨pai_e0.onBoundedFormula φ,
      Or.inl (Or.inl (Or.inl ⟨φ, hφ, rfl⟩)), rfl⟩))
  have hreal := pai_bounded_of_sentence_realize_gen _
    (Theory.realize_sentence_of_mem (M := M) pai_Gamma hmem)
  have h1 := (pai_realize_eI M (pai_e0.onBoundedFormula φ)
    (fun e => (e.elim : M)) (fun i => (i.elim0 : M))).mp hreal
  have h2 := (@pai_realize_e0 M (pai_red0 M) Empty 0 φ
    (fun e => (e.elim : M)) (fun i => (i.elim0 : M))).mp h1
  exact @pai_sentence_realize_of_bounded_gen pai_LA M (pai_redA M) _ h2


/-- `Γ` 模型中 `I` 的成员完备型恰为 `p`。 -/
theorem pai_complete_type_of_mem_I (M : Type*) [pai_L.Structure M]
    [M ⊨ pai_Gamma] {i : M} (hi : i ∈ pai_Iset M)
    (φ : pai_LA.Formula (Fin 1)) :
    φ ∈ pai_p ↔ @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ (fun _ => i) := by
  have key : ∀ ψ ∈ pai_p,
      @Formula.Realize pai_LA M (pai_redA M) (Fin 1) ψ (fun _ => i) := by
    intro ψ hψ
    have hmem : pai_IpSentence ψ ∈ pai_Gamma :=
      Or.inl (Or.inl (Or.inr ⟨ψ, hψ, rfl⟩))
    have hreal := Theory.realize_sentence_of_mem (M := M) pai_Gamma hmem
    rw [pai_IpSentence_realize] at hreal
    exact hreal i hi
  constructor
  · exact fun hφ => key φ hφ
  · intro hreal
    by_contra hnot
    rcases pai_p_complete φ with h | h
    · exact hnot h
    · have hnotreal := key φ.not h
      simp only [Formula.Realize, BoundedFormula.realize_not] at hnotreal
      exact hnotreal hreal

/-- `Γ` 模型中常元 `a,b,c,d` 都实现 `p`。 -/
theorem pai_cval_realize_p (M : Type*) [pai_L.Structure M] [M ⊨ pai_Gamma]
    (i : Fin 4) (φ : pai_LA.Formula (Fin 1)) (hφ : φ ∈ pai_p) :
    @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ (fun _ => pai_cval M i) := by
  have hmem : pai_constSentence φ i ∈ pai_Gamma :=
    Or.inl (Or.inr ⟨φ, hφ, i, rfl⟩)
  have hreal := Theory.realize_sentence_of_mem (M := M) pai_Gamma hmem
  rw [pai_constSentence_realize] at hreal
  exact hreal

/-- `Γ` 模型满足 pair 不等式句。 -/
theorem pai_pair_realize (M : Type*) [pai_L.Structure M] [M ⊨ pai_Gamma]
    {σ : pai_L.Sentence} (hσ : σ ∈ pai_pairTheory) : M ⊨ σ :=
  Theory.realize_sentence_of_mem (M := M) pai_Gamma (Or.inr hσ)

/-- `<` 反对称句。 -/
def pai_ltAsymmSentence : pai_LA.Sentence :=
  ((BoundedFormula.rel paiRel.lt
      ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).imp
    (BoundedFormula.rel paiRel.lt
      ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)]).not).all.all

theorem pai_ltAsymmSentence_realize (M : Type*) [pai_LA.Structure M] :
    M ⊨ pai_ltAsymmSentence ↔
      ∀ x y : M, pai_ltA M x y → ¬ pai_ltA M y x := by
  simp only [pai_ltAsymmSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, pai_ltA, BoundedFormula.Realize,
    Term.realize, Sum.elim_inr]
  constructor
  · intro h x y hxy hyx
    exact h x y (by
      convert hxy using 2
      rename_i j; fin_cases j <;> simp [Fin.snoc]) (by
      convert hyx using 2
      rename_i j; fin_cases j <;> simp [Fin.snoc])
  · intro h x y hxy hyx
    exact h x y (by
      convert hxy using 2
      rename_i j; fin_cases j <;> simp [Fin.snoc]) (by
      convert hyx using 2
      rename_i j; fin_cases j <;> simp [Fin.snoc])

/-- `Γ` 模型中 `<` 反对称（经 `T = Th(ℕ)`）。 -/
theorem pai_ltM_asymm (M : Type*) [pai_L.Structure M] [M ⊨ pai_Gamma]
    {x y : M} (hxy : pai_ltM M x y) : ¬ pai_ltM M y x := by
  have hT := pai_redA_models_T M
  have hmem : pai_ltAsymmSentence ∈ pai_T :=
    (pai_ltAsymmSentence_realize ℕ).mpr (fun a b hab hba => by
      have h1 : a < b := hab
      have h2 : b < a := hba
      omega)
  have hreal : @Sentence.Realize pai_LA M (pai_redA M) pai_ltAsymmSentence :=
    @Theory.realize_sentence_of_mem pai_LA M (pai_redA M) pai_T hT _ hmem
  have hchar := (@pai_ltAsymmSentence_realize M (pai_redA M)).mp hreal
  exact hchar x y hxy


/-- 函数符号每元数有限。 -/
instance (n : ℕ) : Finite (paiFunc n) :=
  Finite.of_injective
    (fun f => match f with
      | .zero => (0 : Fin 4) | .one => 1 | .add => 2 | .mul => 3)
    (by intro f g h; cases f <;> cases g <;> simp_all)

/-- 关系符号每元数有限。 -/
instance (n : ℕ) : Finite (paiRelI n) :=
  Finite.of_injective
    (fun f => match f with | .lt => (0 : Fin 2) | .I => 1)
    (by intro f g h; cases f <;> cases g <;> simp_all)

/-- 全语言可数。 -/
theorem pai_L_card_le : pai_L.card ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0_iff.mpr inferInstance

/-- `Γ` 模型中数词互异，故载体无限。 -/
theorem pai_aleph0_le_card (M : Type) [pai_L.Structure M] [M ⊨ pai_Gamma] :
    Cardinal.aleph0 ≤ Cardinal.mk M := by
  classical
  set f : ℕ → M := fun n =>
    @Term.realize pai_LA M (pai_redA M) (Empty ⊕ Fin 0)
      (Sum.elim (fun e => (e.elim : M)) (fun i => (i.elim0 : M)))
      (pai_numTerm n) with hf
  have hinj : Function.Injective f := by
    intro n m h
    by_contra hne
    set φ : pai_LA.Sentence :=
      ((pai_numTerm (α := Empty ⊕ Fin 0) n).bdEqual
        (pai_numTerm (α := Empty ⊕ Fin 0) m)).not with hφdef
    have hmem : φ ∈ pai_T := by
      show ℕ ⊨ φ
      unfold Sentence.Realize
      simp only [hφdef, Formula.Realize, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, pai_numTerm_realize_nat]
      exact hne
    have hT := pai_redA_models_T M
    have hreal : @Sentence.Realize pai_LA M (pai_redA M) φ :=
      @Theory.realize_sentence_of_mem pai_LA M (pai_redA M) pai_T hT _ hmem
    have hbound := @pai_bounded_of_sentence_realize_gen pai_LA M (pai_redA M) φ hreal
    simp only [hφdef, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual] at hbound
    exact hbound h
  rw [← Cardinal.mk_nat]
  exact Cardinal.mk_le_of_injective hinj


/-- 主定理（原文 Enayat Question 7.2）：型 `p` 完备、非主、无常元上界、
有限片段有 close/far pair；存在可数 `(M,I) ⊨ PAI`，`M ⊨ Th(ℕ)`，
`I` 中每成员完备型恰为 `p`，`a,b,c,d` 实现 `p` 但对 `y < x + x`
不一致（`p` 非极小），且 `I` 中无成员实现无界不可分辨型。

编码差异（结论只强不弱）：算术部分取 `T = Th(ℕ)` 而非 PA；
超滤子在全体子集上取而非可数布尔代数上。 -/
theorem pai_main :
    (∀ φ : pai_LA.Formula (Fin 1), φ ∈ pai_p ∨ φ.not ∈ pai_p) ∧
    (∀ n : ℕ, ¬ ∀ φ ∈ pai_p, φ.Realize (fun _ => n)) ∧
    (∀ t : pai_LA.Term Empty, pai_ltClosedForm t ∉ pai_p) ∧
    (∀ p₀ : Finset (pai_LA.Formula (Fin 1)), (∀ φ ∈ p₀, φ ∈ pai_p) →
      (∃ a b, 0 < a ∧ a < b ∧ b < a + a ∧
        ∀ φ ∈ p₀, φ.Realize (fun _ => a) ∧ φ.Realize (fun _ => b)) ∧
      (∃ c d, 0 < c ∧ c < d ∧ c + c < d ∧
        ∀ φ ∈ p₀, φ.Realize (fun _ => c) ∧ φ.Realize (fun _ => d))) ∧
    ∃ (M : Type) (inst : pai_L.Structure M) (ne : Nonempty M),
      letI := inst
      Cardinal.mk M = Cardinal.aleph0 ∧ M ⊨ pai_Gamma ∧
      (letI := pai_red0 M; M ⊨ pai_PAI) ∧
      (letI := pai_redA M; M ⊨ pai_T) ∧
      (∀ i ∈ pai_Iset M, ∀ φ : pai_LA.Formula (Fin 1),
        φ ∈ pai_p ↔
          @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ (fun _ => i)) ∧
      (∀ (i : Fin 4) (φ : pai_LA.Formula (Fin 1)), φ ∈ pai_p →
        @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ
          (fun _ => pai_cval M i)) ∧
      @Formula.Realize pai_LA M (pai_redA M) (Fin 2) pai_closeForm
          ![pai_cval M 0, pai_cval M 1] ∧
      ¬ @Formula.Realize pai_LA M (pai_redA M) (Fin 2) pai_closeForm
          ![pai_cval M 2, pai_cval M 3] ∧
      pai_ltM M (pai_cval M 0) (pai_cval M 1) ∧
      pai_ltM M (pai_cval M 2) (pai_cval M 3) ∧
      ∀ i ∈ pai_Iset M, ∀ q : Set (pai_LA.Formula (Fin 1)),
        (∀ φ ∈ q, @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ
          (fun _ => i)) →
        (∀ n : ℕ, pai_gtNumForm n ∈ q) →
        ¬ pai_IsIndiscernibleType q := by
  classical
  refine ⟨fun φ => pai_p_complete φ, fun n => pai_p_nonprincipal n,
    fun t => pai_ltClosed_not_mem_p t, fun p₀ hp₀ => pai_p_finite_pairs p₀ hp₀,
    ?_⟩
  -- 紧致性得模型，向下 LS 得可数初等子结构。
  obtain ⟨M0⟩ := pai_Gamma_isSatisfiable
  obtain ⟨S, -, hScard⟩ := exists_elementarySubstructure_card_eq
    (L := pai_L) (M := ↥M0) ∅ Cardinal.aleph0 le_rfl (by simp)
    (by simpa using pai_L_card_le)
    (by simpa using pai_aleph0_le_card (↥M0))
  have hS_card : Cardinal.mk S = Cardinal.aleph0 := Cardinal.lift_inj.mp hScard
  haveI : Nonempty S :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hS_card]; exact Cardinal.aleph0_ne_zero)
  haveI : S ⊨ pai_Gamma := inferInstance
  -- pair 事实。
  have hltab : pai_ltM S (pai_cval S 0) (pai_cval S 1) := by
    have h := pai_pair_realize S (σ := pai_ltConstSentence 0 1)
      (by simp [pai_pairTheory])
    rwa [pai_ltConstSentence_realize] at h
  have hltcd : pai_ltM S (pai_cval S 2) (pai_cval S 3) := by
    have h := pai_pair_realize S (σ := pai_ltConstSentence 2 3)
      (by simp [pai_pairTheory])
    rwa [pai_ltConstSentence_realize] at h
  have hclose_true :
      @Formula.Realize pai_LA S (pai_redA S) (Fin 2) pai_closeForm
        ![pai_cval S 0, pai_cval S 1] := by
    rw [pai_closeForm_realize]
    have h := pai_pair_realize S (σ := pai_ltAddConstSentence 1 0)
      (by simp [pai_pairTheory])
    rw [pai_ltAddConstSentence_realize] at h
    simpa using h
  have hclose_false :
      ¬ @Formula.Realize pai_LA S (pai_redA S) (Fin 2) pai_closeForm
        ![pai_cval S 2, pai_cval S 3] := by
    intro hclose
    rw [pai_closeForm_realize] at hclose
    have h := pai_pair_realize S (σ := pai_addLtConstSentence 2 3)
      (by simp [pai_pairTheory])
    rw [pai_addLtConstSentence_realize] at h
    exact pai_ltM_asymm S h (by simpa using hclose)
  refine ⟨S, inferInstance, inferInstance, hS_card, inferInstance,
    pai_red0_models_PAI S, pai_redA_models_T S,
    fun i hi φ => pai_complete_type_of_mem_I S hi φ,
    fun i φ hφ => pai_cval_realize_p S i φ hφ,
    hclose_true, hclose_false, hltab, hltcd, ?_⟩
  -- §4：`I` 中成员实现的无界型含于 `p`，被 `a,b,c,d` 实现，
  -- 与不可分辨性矛盾。
  intro i hi q hq _hbound hind
  have hqsub : q ⊆ pai_p := fun φ hφ =>
    (pai_complete_type_of_mem_I S hi φ).mpr (hq φ hφ)
  have hiff := @hind S (pai_redA S) inferInstance (pai_redA_models_T S)
    {pai_cval S 0, pai_cval S 1, pai_cval S 2, pai_cval S 3}
    (by
      intro s hs φ hφ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact pai_cval_realize_p S 0 φ (hqsub hφ)
      · exact pai_cval_realize_p S 1 φ (hqsub hφ)
      · exact pai_cval_realize_p S 2 φ (hqsub hφ)
      · exact pai_cval_realize_p S 3 φ (hqsub hφ))
    2 pai_closeForm ![pai_cval S 0, pai_cval S 1] ![pai_cval S 2, pai_cval S 3]
    (by intro j; fin_cases j <;> simp)
    (by intro j; fin_cases j <;> simp)
    (by
      intro j
      fin_cases j
      show pai_ltM S (pai_cval S 0) (pai_cval S 1); exact hltab)
    (by
      intro j
      fin_cases j
      show pai_ltM S (pai_cval S 2) (pai_cval S 3); exact hltcd)
  exact hclose_false (hiff.mp hclose_true)

end Pai
