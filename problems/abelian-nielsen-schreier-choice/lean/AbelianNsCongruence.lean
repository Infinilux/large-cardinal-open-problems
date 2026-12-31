import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Abel Nielsen–Schreier 与选择：§1 同余提升骨架

形式化范围：原文 `PaperProof.md` §1 的代数骨架。族 `(X_i)_{i∈I}` 非空、
模 `m_i ≥ 2`，`F = ℤ^{(⊔ i, X i)}`，同余核
`G = {u | ∀ i, m_i ∣ ∑_{x∈X_i} u(i,x)}`。给定 `G` 的一组基 `B`
（作为参数传入，不用选择公理取基），余数向量 `R_m` 与商向量 `W_m`
按基坐标逐个取余/整除定义；`m_i e_{(i,x)}` 的余数与 `x` 无关，
由此提升出的 `z_i` 与辅助点 `x` 无关，满足块和 `≡ 1 (mod m_i)`，
且 `{x | z_i(i,x) ≠ 0}` 有限非空（多重选择函数）。

未做：§2 多重选择 ⟹ AC、§3 无 Foundation 版、§5 环上 retract 版、
§6 纯子群版、§7 挠截面。Lean 本身含选择公理，原文「ZF 内无选择」
这一点不在此验证，只形式化组合/代数论证本身。各定义标 `noncomputable def` 仅因 Mathlib 的 `lsum`/`single`/
`linearCombination`/`Finsupp` 加法本身不可计算，非构造实例。
-/

variable {I : Type*} {X : I → Type*} {m : I → ℤ}

/-- 块和映射 `q : ℤ^{(⊔ i, X i)} → ℤ^{(I)}`，`e_{(i,x)} ↦ e_i`。 -/
noncomputable def ans_q : ((Σ i, X i) →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) :=
  Finsupp.lsum ℤ fun s => Finsupp.lsingle s.1

/-- 同余核 `G`：每块坐标和被对应模整除。 -/
def ans_G (X : I → Type*) (m : I → ℤ) : AddSubgroup ((Σ i, X i) →₀ ℤ) where
  carrier := {u | ∀ i, m i ∣ ans_q u i}
  add_mem' := fun hu hv i => by
    simpa [map_add, Finsupp.add_apply] using dvd_add (hu i) (hv i)
  zero_mem' := fun i => by simp
  neg_mem' := fun hu i => by
    simpa [map_neg, Finsupp.neg_apply] using dvd_neg.mpr (hu i)

/-- 标准基向量 `e_{(i,x)}`。 -/
noncomputable def ans_e (i : I) (x : X i) : (Σ i, X i) →₀ ℤ :=
  Finsupp.single ⟨i, x⟩ 1

theorem ans_q_e (i : I) (x : X i) : ans_q (ans_e i x) = Finsupp.single i 1 := by
  simp [ans_q, ans_e, Finsupp.lsum_single]

/-- 同块两标准向量之差在核内。 -/
theorem ans_e_sub_mem (i : I) (x y : X i) : ans_e i x - ans_e i y ∈ ans_G X m := by
  intro j
  rw [map_sub, ans_q_e, ans_q_e, sub_self]
  simp

/-- `m_i e_{(i,x)} ∈ G`。 -/
theorem ans_smul_e_mem (i : I) (x : X i) : m i • ans_e i x ∈ ans_G X m := by
  classical
  intro j
  rw [map_smul, ans_q_e, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

variable {ι : Type*} {G : AddSubgroup ((Σ i, X i) →₀ ℤ)}

/-- 余数向量 `R_n(u)`：基坐标逐个模 `n` 取余（标准余数，无需选代表元）。 -/
noncomputable def ans_R (b : Module.Basis ι ℤ G) (n : ℤ) (u : G) : G :=
  Finsupp.linearCombination ℤ b ((b.repr u).mapRange (· % n) (Int.zero_emod n))

/-- 商向量 `W_n(u)`：基坐标逐个整除 `n`。 -/
noncomputable def ans_W (b : Module.Basis ι ℤ G) (n : ℤ) (u : G) : G :=
  Finsupp.linearCombination ℤ b ((b.repr u).mapRange (· / n) (Int.zero_ediv n))

/-- 坐标恒等式 `u = R_n(u) + n·W_n(u)`，逐坐标即 `c = c % n + n * (c / n)`。 -/
theorem ans_R_add_smul_W (b : Module.Basis ι ℤ G) (n : ℤ) (u : G) :
    ans_R b n u + n • ans_W b n u = u := by
  apply b.repr.injective
  simp only [ans_R, ans_W, map_add, map_smul, Module.Basis.repr_linearCombination]
  ext j
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, smul_eq_mul, add_comm]
  exact Int.mul_ediv_add_emod _ _

/-- 余数在模 `nG` 的陪集上不变：`u - v ∈ nG ⟹ R_n(u) = R_n(v)`。 -/
theorem ans_R_eq_of_sub (b : Module.Basis ι ℤ G) (n : ℤ) {u v w : G} (h : u - v = n • w) :
    ans_R b n u = ans_R b n v := by
  have hr : b.repr u = b.repr v + n • b.repr w := by
    have h' : b.repr u - b.repr v = n • b.repr w := by
      simpa [map_sub, map_smul] using congrArg b.repr h
    rw [add_comm]
    exact eq_add_of_sub_eq h'
  rw [ans_R, ans_R, hr]
  congr 1
  ext j
  rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Int.add_mul_emod_self_left]

/-- 由辅助点 `x` 提升出的向量 `z = e_{(i,x)} - W_{m_i}(m_i e_{(i,x)})`。 -/
noncomputable def ans_z (b : Module.Basis ι ℤ (ans_G X m)) (i : I) (x : X i) : (Σ i, X i) →₀ ℤ :=
  ans_e i x + -((ans_W b (m i) ⟨m i • ans_e i x, ans_smul_e_mem i x⟩ : ans_G X m) :
    (Σ i, X i) →₀ ℤ)

/-- `m_i · z` 恰为余数向量 `R_{m_i}(m_i e_{(i,x)})`（在 `F` 中看）。 -/
theorem ans_smul_z (b : Module.Basis ι ℤ (ans_G X m)) (i : I) (x : X i) :
    m i • ans_z b i x
      = ((ans_R b (m i) ⟨m i • ans_e i x, ans_smul_e_mem i x⟩ : ans_G X m) :
          (Σ i, X i) →₀ ℤ) := by
  have h := ans_R_add_smul_W b (m i) ⟨m i • ans_e i x, ans_smul_e_mem i x⟩
  have h' := congrArg (fun g : ans_G X m => (g : (Σ i, X i) →₀ ℤ)) h
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul] at h'
  rw [ans_z, smul_add, smul_neg]
  nth_rewrite 1 [← h']
  abel

/-- 提升向量与辅助点无关：余数与 `x` 无关（差在 `m_i G` 内），
`F` 无挠迫使 `z` 本身与 `x` 无关。这一步正是原文避开选择的要害。 -/
theorem ans_z_indep (hm : ∀ i, 2 ≤ m i) (b : Module.Basis ι ℤ (ans_G X m)) (i : I) (x y : X i) :
    ans_z b i x = ans_z b i y := by
  have hR : ans_R b (m i) ⟨m i • ans_e i x, ans_smul_e_mem i x⟩
      = ans_R b (m i) ⟨m i • ans_e i y, ans_smul_e_mem i y⟩ := by
    apply ans_R_eq_of_sub b (m i)
      (w := ⟨ans_e i x - ans_e i y, ans_e_sub_mem i x y⟩)
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul]
    exact (smul_sub (m i) _ _).symm
  have hmul : m i • ans_z b i x = m i • ans_z b i y := by
    rw [ans_smul_z, ans_smul_z, hR]
  ext s
  have hs := congrFun (congrArg DFunLike.coe hmul) s
  simp only [Finsupp.smul_apply, smul_eq_mul] at hs
  exact mul_left_cancel₀ (by have := hm i; omega : m i ≠ 0) hs

/-- `e_{(i,x)} - z ∈ G`，其中 `z` 由同一点 `x` 提升。 -/
theorem ans_e_sub_z_mem (b : Module.Basis ι ℤ (ans_G X m)) (i : I) (x : X i) :
    ans_e i x - ans_z b i x ∈ ans_G X m := by
  have heq : ans_e i x - ans_z b i x
      = ((ans_W b (m i) ⟨m i • ans_e i x, ans_smul_e_mem i x⟩ : ans_G X m) :
          (Σ i, X i) →₀ ℤ) := by
    rw [ans_z]; abel
  rw [heq]
  exact (ans_W b (m i) ⟨m i • ans_e i x, ans_smul_e_mem i x⟩).2

/-- §1 提升引理（骨架版）：`G` 有一组基 ⟹ 存在 `z : ∀ i, F` 使每块
`e_{(i,x)} - z_i ∈ G`（对一切 `x`）、块和 `≡ 1 (mod m_i)`，
且 `{x | z_i(i,x) ≠ 0}` 有限非空。 -/
theorem ans_exists_z (hm : ∀ i, 2 ≤ m i) (hX : ∀ i, Nonempty (X i))
    (b : Module.Basis ι ℤ (ans_G X m)) :
    ∃ z : ∀ _i, (Σ i, X i) →₀ ℤ, ∀ i,
      (∀ x, ans_e i x - z i ∈ ans_G X m)
      ∧ m i ∣ 1 - ans_q (z i) i
      ∧ {x | z i ⟨i, x⟩ ≠ 0}.Finite
      ∧ {x | z i ⟨i, x⟩ ≠ 0}.Nonempty := by
  have key : ∀ i, ∃ w : (Σ i, X i) →₀ ℤ,
      (∀ x, ans_e i x - w ∈ ans_G X m)
      ∧ m i ∣ 1 - ans_q w i
      ∧ {x | w ⟨i, x⟩ ≠ 0}.Finite
      ∧ {x | w ⟨i, x⟩ ≠ 0}.Nonempty := by
    intro i
    obtain ⟨x₀⟩ := hX i
    refine ⟨ans_z b i x₀, fun x => ?_, ?_, ?_, ?_⟩
    · rw [← ans_z_indep hm b i x x₀]
      exact ans_e_sub_z_mem b i x
    · have h := ans_e_sub_z_mem b i x₀ i
      rwa [map_sub, ans_q_e, Finsupp.sub_apply, Finsupp.single_eq_same] at h
    · have hset : {x | ans_z b i x₀ ⟨i, x⟩ ≠ 0}
          = (Sigma.mk i) ⁻¹' ↑(ans_z b i x₀).support := by
        ext x
        simp [Finsupp.mem_support_iff]
      rw [hset]
      apply Set.Finite.preimage _ (Finset.finite_toSet _)
      intro x _ y _ hxy
      injection hxy
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hz : ∀ x, ans_z b i x₀ ⟨i, x⟩ = 0 := by
        intro x
        by_contra hx
        exact Set.eq_empty_iff_forall_notMem.mp hne x hx
      have hq : ans_q (ans_z b i x₀) i = 0 := by
        rw [ans_q, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply']
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : s.1 = i
        · obtain ⟨j, x⟩ := s
          simp only at hs
          subst hs
          simp [hz x]
        · simp [Ne.symm hs]
      have h := ans_e_sub_z_mem b i x₀ i
      rw [map_sub, ans_q_e, Finsupp.sub_apply, Finsupp.single_eq_same, hq,
        sub_zero] at h
      have hle := Int.le_of_dvd (by norm_num) h
      have := hm i
      omega
  choose z hz using key
  exact ⟨z, hz⟩
