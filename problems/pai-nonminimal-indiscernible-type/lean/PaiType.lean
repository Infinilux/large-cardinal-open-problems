import PaiLanguage
import PaiDyadicUltrafilter
import PaiRamsey

/-!
# PAI 非极小不可分辨型：型 `p(x)`（原文 §2）

`T = Th(ℕ)`，`U` 为避开二进有界理想 `J` 的超滤子（已有模块），
`p(x) = {φ : {n | ℕ ⊨ φ(n)} ∈ U}`。证完备性、下界、非主性、
无常元上界、有限片段的 close/far pair。
-/

open FirstOrder FirstOrder.Language

namespace Pai

/-- `T = Th(ℕ)`：在 `ℕ` 中为真的算术句。 -/
def pai_T : pai_LA.Theory := {φ | ℕ ⊨ φ}

/-- 固定一个避开 `J` 的超滤子。 -/
noncomputable def pai_U : Ultrafilter ℕ :=
  Classical.choose pai_exists_ultrafilter

/-- `pai_U` 的性质：每成员不在 `J` 中且含 close/far pair。 -/
theorem pai_U_spec : ∀ A ∈ pai_U, ¬ pai_J A ∧
    (∃ a b, a ∈ A ∧ b ∈ A ∧ 0 < a ∧ a < b ∧ b < 2 * a) ∧
    (∃ c d, c ∈ A ∧ d ∈ A ∧ 0 < c ∧ c < d ∧ 2 * c < d) :=
  Classical.choose_spec pai_exists_ultrafilter

/-- 型 `p(x)`。 -/
def pai_p : Set (pai_LA.Formula (Fin 1)) :=
  {φ | {n : ℕ | φ.Realize (fun _ => n)} ∈ pai_U}

/-- 有限集不在 `pai_U` 中。 -/
theorem pai_finite_not_mem_U {A : Set ℕ} (h : A.Finite) : A ∉ pai_U :=
  fun hA => (pai_U_spec A hA).1 (pai_J_of_finite h)

/-- `p` 完备：每公式或其否定在 `p` 中。 -/
theorem pai_p_complete (φ : pai_LA.Formula (Fin 1)) :
    φ ∈ pai_p ∨ φ.not ∈ pai_p := by
  have hcompl : {n : ℕ | φ.not.Realize (fun _ => n)} =
      {n : ℕ | φ.Realize (fun _ => n)}ᶜ := by
    ext n
    simp [BoundedFormula.Realize, Formula.Realize]
  rcases pai_U.mem_or_compl_mem {n : ℕ | φ.Realize (fun _ => n)} with h | h
  · exact Or.inl h
  · exact Or.inr (show {n : ℕ | φ.not.Realize (fun _ => n)} ∈ pai_U from hcompl ▸ h)

/-- `p` 含一切标准下界 `x > n̄`。 -/
theorem pai_gtNum_mem_p (n : ℕ) : pai_gtNumForm n ∈ pai_p := by
  have hset : {m : ℕ | (pai_gtNumForm n).Realize (fun _ => m)} =
      {m : ℕ | n < m} := by
    ext m
    exact pai_gtNumForm_realize_nat n m
  show {m : ℕ | (pai_gtNumForm n).Realize (fun _ => m)} ∈ pai_U
  rw [hset]
  by_contra h
  have hc : {m : ℕ | n < m}ᶜ ∈ pai_U :=
    (pai_U.mem_or_compl_mem _).resolve_left h
  apply pai_finite_not_mem_U _ hc
  apply Set.Finite.subset (pai_finite_Iic n)
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hm
  exact hm

/-- `p` 无常元（闭项）上界：`x < t ∉ p`。 -/
theorem pai_ltClosed_not_mem_p (t : pai_LA.Term Empty) :
    pai_ltClosedForm t ∉ pai_p := by
  apply pai_finite_not_mem_U
  apply Set.Finite.subset (pai_finite_Iic (t.realize (fun e => e.elim)))
  intro m hm
  show m ≤ t.realize (fun e => e.elim)
  exact (pai_ltClosedForm_realize_nat t m).mp hm |>.le


/-- `p` 非主：无标准自然数实现全部 `p`。 -/
theorem pai_p_nonprincipal (n : ℕ) :
    ¬ ∀ φ ∈ pai_p, φ.Realize (fun _ => n) := by
  intro h
  have hgt := h (pai_gtNumForm n) (pai_gtNum_mem_p n)
  rw [pai_gtNumForm_realize_nat] at hgt
  exact lt_irrefl n hgt

/-- `p` 每公式不孤立：实现点处 `x > n̄` 失败而该式在 `p` 中。 -/
theorem pai_p_not_isolated (φ : pai_LA.Formula (Fin 1)) (hφ : φ ∈ pai_p) :
    ∃ ψ ∈ pai_p, ¬ ∀ n : ℕ, φ.Realize (fun _ => n) → ψ.Realize (fun _ => n) := by
  -- 取 `φ` 的一个实现点
  obtain ⟨n, hn⟩ : ∃ n, φ.Realize (fun _ => n) := by
    by_contra hcon
    push_neg at hcon
    have hempty : {n : ℕ | φ.Realize (fun _ => n)} = ∅ :=
      Set.eq_empty_of_forall_notMem hcon
    exact pai_finite_not_mem_U (hempty ▸ Set.finite_empty) hφ
  exact ⟨pai_gtNumForm n, pai_gtNum_mem_p n, fun h =>
    lt_irrefl n ((pai_gtNumForm_realize_nat n n).mp (h n hn))⟩

/-- 有限片段 `p₀ ⊆ p` 的实现集交在 `U` 中。 -/
theorem pai_finset_inter_mem_U (p₀ : Finset (pai_LA.Formula (Fin 1)))
    (hp₀ : ∀ φ ∈ p₀, φ ∈ pai_p) :
    (⋂ φ ∈ p₀, {n : ℕ | φ.Realize (fun _ => n)}) ∈ pai_U := by
  classical
  induction p₀ using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact Filter.univ_mem
  | insert φ p₀ hφ ih =>
    rw [Finset.set_biInter_insert]
    exact Filter.inter_mem (hp₀ φ (Finset.mem_insert_self φ p₀))
      (ih (fun ψ hψ => hp₀ ψ (Finset.mem_insert_of_mem hψ)))

/-- 有限片段同时有 close pair 与 far pair（原文 §2 末）。 -/
theorem pai_p_finite_pairs (p₀ : Finset (pai_LA.Formula (Fin 1)))
    (hp₀ : ∀ φ ∈ p₀, φ ∈ pai_p) :
    (∃ a b, 0 < a ∧ a < b ∧ b < a + a ∧
      ∀ φ ∈ p₀, φ.Realize (fun _ => a) ∧ φ.Realize (fun _ => b)) ∧
    (∃ c d, 0 < c ∧ c < d ∧ c + c < d ∧
      ∀ φ ∈ p₀, φ.Realize (fun _ => c) ∧ φ.Realize (fun _ => d)) := by
  set A := ⋂ φ ∈ p₀, {n : ℕ | φ.Realize (fun _ => n)} with hA
  obtain ⟨_, ⟨a, b, haA, hbA, ha0, hab, hb2⟩, ⟨c, d, hcA, hdA, hc0, hcd, h2d⟩⟩ :=
    pai_U_spec A (pai_finset_inter_mem_U p₀ hp₀)
  have hmem : ∀ n ∈ A, ∀ φ ∈ p₀, φ.Realize (fun _ => n) := by
    intro n hn φ hφ
    exact Set.mem_iInter₂.mp hn φ hφ
  refine ⟨⟨a, b, ha0, hab, by omega, fun φ hφ =>
    ⟨hmem a haA φ hφ, hmem b hbA φ hφ⟩⟩,
    ⟨c, d, hc0, hcd, by omega, fun φ hφ =>
    ⟨hmem c hcA φ hφ, hmem d hdA φ hφ⟩⟩⟩

end Pai
