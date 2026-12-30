import WeakAntisymmetricKernelInvariant
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Feldvoss–Wagemann, arXiv:2411.01044, Remark 4.3.
The two truncated Leibniz bimodule tensor products need not be isomorphic,
over any field, even for ordinary bimodules of a one-dimensional abelian
Leibniz algebra. We use the genuine tensor product and quotient modules. -/
namespace LeibnizTruncations
open WeakLeibnizKernel
open scoped TensorProduct

variable (K : Type*) [Field K]
abbrev V := K × K

def J : V K →ₗ[K] V K :=
  (LinearMap.inl K K K).comp (LinearMap.snd K K K)

@[simp] theorem J_apply (v : V K) : J K v = (v.2,0) := rfl

def bracket : K →ₗ[K] K →ₗ[K] K := 0

def action (a : K) : K →ₗ[K] V K →ₗ[K] V K :=
  LinearMap.toSpanSingleton K (V K →ₗ[K] V K) (a • J K)

@[simp] theorem action_apply (a x : K) (v : V K) :
    action K a x v = (x*a*v.2,0) := by
  simp [action,LinearMap.toSpanSingleton,smul_smul,Prod.smul_mk,smul_eq_mul]

def weak (a b : K) : WeakActions (bracket K) (V K) where
  l := action K a
  r := action K b
  llm := by intro y x m; ext <;> simp [bracket]
  lml := by intro y x m; ext <;> simp [bracket]

/-- The remaining MLL identity for ordinary Leibniz bimodules. -/
theorem ordinary (a b : K) (x y : K) (m : V K) :
    (weak K a b).r (bracket K x y) m =
      (weak K a b).r y ((weak K a b).r x m) +
      (weak K a b).l x ((weak K a b).r y m) := by
  ext <;> simp [weak,bracket]

def A := weak K 0 1
def B := weak K (-2) 1

/-- Source's generators of the weak subbimodule T(M,N). -/
def generator (x y : K) (m n : V K) : V K ⊗[K] V K :=
  ((A K).l x m + (A K).r x m) ⊗ₜ[K] ((B K).r y n) +
    ((A K).r y m) ⊗ₜ[K] ((B K).l x n + (B K).r x n)

theorem gen_zero (x y : K) (m n : V K) : generator K x y m n = 0 := by
  have hA : (A K).l x m + (A K).r x m = x • J K m := by
    ext <;> simp [A,weak,Prod.smul_mk,smul_eq_mul]
  have hB : (B K).l x n + (B K).r x n = (-x) • J K n := by
    ext <;> simp [B,weak,Prod.smul_mk,smul_eq_mul]; ring
  have hrA : (A K).r y m = y • J K m := by ext <;> simp [A,weak,Prod.smul_mk,smul_eq_mul]
  have hrB : (B K).r y n = y • J K n := by ext <;> simp [B,weak,Prod.smul_mk,smul_eq_mul]
  rw [generator,hA,hB,hrA,hrB]
  simp only [TensorProduct.smul_tmul,TensorProduct.tmul_smul,smul_smul]
  rw [neg_mul,neg_smul,mul_comm y x,add_neg_cancel]

def stable (P : Submodule K (V K ⊗[K] V K)) : Prop :=
  ∀ t ∈ P, ∀ x : K,
    diagonal ((A K).l x) ((B K).l x) t ∈ P ∧
    diagonal ((A K).r x) ((B K).r x) t ∈ P

/-- Least weak subbimodule containing all the specified generators. -/
def T : Submodule K (V K ⊗[K] V K) :=
  sInf {P | stable K P ∧ ∀ x y m n, generator K x y m n ∈ P}

theorem T_eq_bot : T K = ⊥ := by
  apply le_antisymm _ bot_le
  apply sInf_le
  constructor
  · intro t ht x
    have he : t = 0 := (by simpa using ht)
    simp [he]
  · intro x y m n
    simp [gen_zero]

def T0 := Tzero (A K) (B K)

def e1 : V K := (1,0)
def e2 : V K := (0,1)
def witness : V K ⊗[K] V K := e1 K ⊗ₜ[K] e1 K

theorem witness_mem : witness K ∈ T0 K := by
  have hA : e1 K ∈ anti (A K) := by
    convert anti_generator (A K) 1 (e2 K) using 1
    ext <;> simp [e1,e2,A,weak]
  have hB : e1 K ∈ rightImages (B K) := by
    convert right_generator (B K) 1 (e2 K) using 1
    ext <;> simp [e1,e2,B,weak]
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨e1 K,hA,e1 K,hB,rfl⟩)

theorem witness_nonzero : witness K ≠ 0 := by
  intro h
  have he := congrArg (TensorProduct.map (LinearMap.fst K K K) (LinearMap.fst K K K)) h
  have hh := congrArg (TensorProduct.lid K K) he
  simp [witness,e1,TensorProduct.map_tmul] at hh

theorem T0_ne_bot : T0 K ≠ ⊥ := by
  intro h
  exact witness_nonzero K (by simpa [h] using witness_mem K)

theorem truncation_strict : T K < T0 K := by
  rw [T_eq_bot]
  exact bot_lt_iff_ne_bot.mpr (T0_ne_bot K)

/-- The original question in Remark 4.3, in the strongest sense:
the underlying quotient vector spaces are not even linearly isomorphic. -/
theorem remark_4_3_counterexample :
    ¬ Nonempty (((V K ⊗[K] V K) ⧸ T K) ≃ₗ[K] ((V K ⊗[K] V K) ⧸ T0 K)) := by
  rintro ⟨e⟩
  have h := LinearEquiv.finrank_eq e
  have ht := (T K).finrank_quotient_add_finrank
  have ht0 := (T0 K).finrank_quotient_add_finrank
  have hz : Module.finrank K (T K) = 0 := by
    rw [T_eq_bot,finrank_bot]
  have hn : Module.finrank K (T0 K) ≠ 0 := fun he =>
    T0_ne_bot K (Submodule.finrank_eq_zero.mp he)
  omega

#print axioms ordinary
#print axioms truncation_strict
#print axioms remark_4_3_counterexample

end LeibnizTruncations
