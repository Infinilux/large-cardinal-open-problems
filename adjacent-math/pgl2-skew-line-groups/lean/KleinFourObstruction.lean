/- Favacchio, Problem 3.18；FiniteAbelianRealization.md 的 Klein 四元群排除。 -/
module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Matrix
open scoped MatrixGroups
namespace Sk

variable {K : Type*} [Field K] {ι : Type*}
public abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- 归一化模型的所有可逆差矩阵生成实际射影一般线性群的子群。 -/
@[expose] public def sk_group (M : ι → Mat K)
    (h : ∀ i j, i ≠ j → (M i-M j).det ≠ 0) : Subgroup (PGL(2,K)) :=
  Subgroup.closure {g | ∃ (i j : ι) (e : i ≠ j),
    g = ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (M i-M j) (h i j e))}

private theorem sk_square_scalar (A : GL (Fin 2) K) (h : ProjGenLinGroup.mk A ^ 2 = 1) :
    ∃ u : K, (A : Mat K)*(A : Mat K) = Matrix.scalar (Fin 2) u := by
  have h' : ProjGenLinGroup.mk (A*A) = 1 := by simpa [pow_two] using h
  have hc := ProjGenLinGroup.mk_eq_one.mp h'
  rw [GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨u,hu⟩ := hc
  exact ⟨u, by
    simpa only [GeneralLinearGroup.coe_scalar,GeneralLinearGroup.coe_mul] using
      congrArg (fun A : GL (Fin 2) K => (A : Mat K)) hu.symm⟩

/-- 两次平方同为标量矩阵，利用 (A−I)²=A²−2A+I 直接得到 A 为标量。 -/
private theorem sk_both_scalar (A : Mat K) (h2 : (2:K) ≠ 0)
    {a b : K} (ha : A*A = Matrix.scalar (Fin 2) a)
    (hb : (A-1)*(A-1) = Matrix.scalar (Fin 2) b) :
    ∃ c : K, A = Matrix.scalar (Fin 2) c := by
  have h : A+A = Matrix.scalar (Fin 2) (a-b+1) := calc
    A+A = A*A-(A-1)*(A-1)+1 := by noncomm_ring
    _ = _ := by rw [ha,hb,map_add,map_sub,map_one]
  refine ⟨(a-b+1)/2,?_⟩
  ext i j
  have he := congrArg (fun B : Mat K => B i j) h
  change A i j+A i j = Matrix.scalar (Fin 2) (a-b+1) i j at he
  by_cases e : i = j
  · simp [Matrix.scalar_apply,e] at he ⊢
    apply (eq_div_iff h2).mpr
    simpa [mul_two] using he
  · simp [Matrix.scalar_apply,e] at he ⊢
    exact (mul_eq_zero.mp (by simpa [mul_two] using he : A i j * 2 = 0)).resolve_right h2

private theorem sk_mk_scalar {A : GL (Fin 2) K} {c : K}
    (h : (A : Mat K) = Matrix.scalar (Fin 2) c) : ProjGenLinGroup.mk A = 1 := by
  have hc : c ≠ 0 := by
    intro hc
    have hn := GeneralLinearGroup.det_ne_zero A
    rw [h,hc,map_zero,Matrix.det_zero] at hn
    exact hn rfl
  have hu : A = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc) :=
    Units.ext (by simpa using h)
  rw [hu,ProjGenLinGroup.mk_scalar]

/-- 若生成群每个元素的平方等于 1，归一化的所有有限标签只能是标量，
所以整个实际差矩阵生成群必为平凡群。 -/
public theorem sk_involutions_trivial (M : ι → Mat K)
    (h : ∀ i j, i ≠ j → (M i-M j).det ≠ 0)
    (i₀ i₁ : ι) (h₀ : M i₀ = 0) (h₁ : M i₁ = 1) (h2 : (2:K) ≠ 0)
    (hs : ∀ g ∈ sk_group M h, g^2 = 1) : sk_group M h = ⊥ := by
  have hg (i j : ι) (e : i ≠ j) :
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (M i-M j) (h i j e)) ∈ sk_group M h :=
    Subgroup.subset_closure ⟨i,j,e,rfl⟩
  have hm : ∀ i, ∃ c : K, M i = Matrix.scalar (Fin 2) c := by
    intro i
    by_cases e₀ : i = i₀
    · exact ⟨0,by simp [e₀,h₀]⟩
    by_cases e₁ : i = i₁
    · exact ⟨1,by simp [e₁,h₁]⟩
    obtain ⟨a,ha⟩ := sk_square_scalar _ (hs _ (hg i i₀ e₀))
    obtain ⟨b,hb⟩ := sk_square_scalar _ (hs _ (hg i i₁ e₁))
    have ha' : M i*M i = Matrix.scalar (Fin 2) a := by
      change (M i-M i₀)*(M i-M i₀) = _ at ha
      simpa [h₀] using ha
    have hb' : (M i-1)*(M i-1) = Matrix.scalar (Fin 2) b := by
      change (M i-M i₁)*(M i-M i₁) = _ at hb
      simpa [h₁] using hb
    exact sk_both_scalar _ h2 ha' hb'
  apply le_antisymm _ bot_le
  apply (Subgroup.closure_le (⊥ : Subgroup (PGL(2,K)))).mpr
  rintro g ⟨i,j,e,rfl⟩
  obtain ⟨a,ha⟩ := hm i
  obtain ⟨b,hb⟩ := hm j
  apply Subgroup.mem_bot.mpr
  apply sk_mk_scalar (c := a-b)
  change M i-M j = _
  rw [ha,hb,map_sub]

/-- 特征不为 2 的任意域，归一化差矩阵生成群不能同构于 C₂×C₂。 -/
public theorem sk_no_klein_four (M : ι → Mat K)
    (h : ∀ i j, i ≠ j → (M i-M j).det ≠ 0)
    (i₀ i₁ : ι) (h₀ : M i₀ = 0) (h₁ : M i₁ = 1) (h2 : (2:K) ≠ 0) :
    ¬ Nonempty (sk_group M h ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  have hs (g : Multiplicative (ZMod 2 × ZMod 2)) : g^2 = 1 := by
    change (2:ℕ) • g.toAdd = 0
    rcases g.toAdd with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> decide
  have ht := sk_involutions_trivial M h i₀ i₁ h₀ h₁ h2 (fun g hg => by
    have he := e.injective (show e ((⟨g,hg⟩ : sk_group M h)^2) = e 1 by
      rw [map_pow,map_one,hs])
    exact congrArg Subtype.val he)
  let g := e.symm (Multiplicative.ofAdd (1,0))
  have hg : (g : PGL(2,K)) = 1 := Subgroup.mem_bot.mp (ht ▸ g.property)
  have hg' : g = 1 := Subtype.ext hg
  have hf : Multiplicative.ofAdd ((1:ZMod 2), (0:ZMod 2)) = 1 := by
    rw [← e.apply_symm_apply (Multiplicative.ofAdd (1,0))]
    change e g = 1
    rw [hg',map_one]
  exact (by decide : Multiplicative.ofAdd ((1:ZMod 2), (0:ZMod 2)) ≠ 1) hf

end Sk
