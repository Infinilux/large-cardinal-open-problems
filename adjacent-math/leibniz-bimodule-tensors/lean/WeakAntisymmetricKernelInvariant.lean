import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Feldvoss–Wagemann: antisymmetric kernel of weak Leibniz bimodules

Source: arXiv:2411.01044, discussion after Proposition 3.7 and Remark 4.1.
The weak identities (LLM) and (LML) suffice for invariance of the
antisymmetric kernel under both actions, and for the T₀ tensor subspace.
The proof below is stated even for an arbitrary bilinear bracket: it applies
in particular to every left Leibniz algebra with no extra assumption.
-/

namespace WeakLeibnizKernel
open Set
open scoped TensorProduct

variable {K L M N : Type*} [Field K]
  [AddCommGroup L] [Module K L]
  [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

structure WeakActions (br : L →ₗ[K] L →ₗ[K] L) (M : Type*)
    [AddCommGroup M] [Module K M] where
  l : L →ₗ[K] M →ₗ[K] M
  r : L →ₗ[K] M →ₗ[K] M
  llm : ∀ y x m, l y (l x m) = l (br y x) m + l x (l y m)
  lml : ∀ y x m, l y (r x m) = r (br y x) m + r x (l y m)

variable {br : L →ₗ[K] L →ₗ[K] L} (A : WeakActions br M)

def anti : Submodule K M :=
  Submodule.span K {m | ∃ x v, m = A.l x v + A.r x v}

def rightImages : Submodule K M :=
  Submodule.span K {m | ∃ x v, m = A.r x v}

theorem anti_generator (x : L) (v : M) : A.l x v + A.r x v ∈ anti A :=
  Submodule.subset_span ⟨x,v,rfl⟩

theorem right_generator (x : L) (v : M) : A.r x v ∈ rightImages A :=
  Submodule.subset_span ⟨x,v,rfl⟩

theorem anti_left (y : L) {m : M} (hm : m ∈ anti A) : A.l y m ∈ anti A := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨x,v,rfl⟩ := h
    rw [map_add,A.llm,A.lml]
    have he : A.l (br y x) v + A.l x (A.l y v) +
        (A.r (br y x) v + A.r x (A.l y v)) =
          (A.l (br y x) v + A.r (br y x) v) +
          (A.l x (A.l y v) + A.r x (A.l y v)) := by abel
    rw [he]
    exact (anti A).add_mem (anti_generator A _ _) (anti_generator A _ _)
  | zero => simp
  | add x z hx hz ihx ihz => rw [map_add]; exact (anti A).add_mem ihx ihz
  | smul c x hx ih => rw [map_smul]; exact (anti A).smul_mem _ ih

theorem anti_right (y : L) {m : M} (hm : m ∈ anti A) : A.r y m ∈ anti A := by
  have h := (anti A).sub_mem (anti_generator A y m) (anti_left A y hm)
  convert h using 1; abel

theorem right_left (y : L) {m : M} (hm : m ∈ rightImages A) :
    A.l y m ∈ rightImages A := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨x,v,rfl⟩ := h
    rw [A.lml]
    exact (rightImages A).add_mem (right_generator A _ _) (right_generator A _ _)
  | zero => simp
  | add x z hx hz ihx ihz => rw [map_add]; exact (rightImages A).add_mem ihx ihz
  | smul c x hx ih => rw [map_smul]; exact (rightImages A).smul_mem _ ih

theorem right_right (y : L) (m : M) : A.r y m ∈ rightImages A :=
  right_generator A y m

/-- The explicit question following Proposition 3.7. -/
theorem antisymmetric_kernel_invariant :
    ∀ y : L, ∀ m ∈ anti A, A.l y m ∈ anti A ∧ A.r y m ∈ anti A :=
  fun y _ hm => ⟨anti_left A y hm,anti_right A y hm⟩

variable (B : WeakActions br N)

def tensorSubspace (P : Submodule K M) (Q : Submodule K N) :
    Submodule K (M ⊗[K] N) :=
  Submodule.span K {t | ∃ m ∈ P, ∃ n ∈ Q, t = m ⊗ₜ[K] n}

def diagonal (f : M →ₗ[K] M) (g : N →ₗ[K] N) :
    (M ⊗[K] N) →ₗ[K] (M ⊗[K] N) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id g

theorem tensorSubspace_invariant (P : Submodule K M) (Q : Submodule K N)
    (f : M →ₗ[K] M) (g : N →ₗ[K] N)
    (hf : ∀ m ∈ P, f m ∈ P) (hg : ∀ n ∈ Q, g n ∈ Q)
    {t : M ⊗[K] N} (ht : t ∈ tensorSubspace P Q) :
    diagonal f g t ∈ tensorSubspace P Q := by
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨m,hm,n,hn,rfl⟩ := h
    simp only [diagonal,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_coe,id_eq]
    exact (tensorSubspace P Q).add_mem
      (Submodule.subset_span ⟨f m,hf m hm,n,hn,rfl⟩)
      (Submodule.subset_span ⟨m,hm,g n,hg n hn,rfl⟩)
  | zero => simp
  | add x z hx hz ihx ihz => rw [map_add]; exact (tensorSubspace P Q).add_mem ihx ihz
  | smul c x hx ih => rw [map_smul]; exact (tensorSubspace P Q).smul_mem _ ih

/-- Source's two tensor subspaces, interpreted as spans of their pure tensors
inside the ordinary tensor product. -/
def Tzero : Submodule K (M ⊗[K] N) :=
  tensorSubspace (anti A) (rightImages B) ⊔ tensorSubspace (rightImages A) (anti B)

theorem tzero_left (y : L) {t : M ⊗[K] N} (ht : t ∈ Tzero A B) :
    diagonal (A.l y) (B.l y) t ∈ Tzero A B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add]
  apply (Tzero A B).add_mem
  · exact Submodule.mem_sup_left (tensorSubspace_invariant _ _ _ _
      (fun _ h => anti_left A y h) (fun _ h => right_left B y h) ha)
  · exact Submodule.mem_sup_right (tensorSubspace_invariant _ _ _ _
      (fun _ h => right_left A y h) (fun _ h => anti_left B y h) hb)

theorem tzero_right (y : L) {t : M ⊗[K] N} (ht : t ∈ Tzero A B) :
    diagonal (A.r y) (B.r y) t ∈ Tzero A B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
  rw [map_add]
  apply (Tzero A B).add_mem
  · exact Submodule.mem_sup_left (tensorSubspace_invariant _ _ _ _
      (fun _ h => anti_right A y h) (fun n _ => right_right B y n) ha)
  · exact Submodule.mem_sup_right (tensorSubspace_invariant _ _ _ _
      (fun m _ => right_right A y m) (fun _ h => anti_right B y h) hb)

/-- The consequence raised in Remark 4.1: the actual T₀ subspace is invariant
under the diagonal left and right actions. -/
theorem tzero_invariant :
    ∀ y : L, ∀ t ∈ Tzero A B, diagonal (A.l y) (B.l y) t ∈ Tzero A B ∧
      diagonal (A.r y) (B.r y) t ∈ Tzero A B :=
  fun y _ ht => ⟨tzero_left A B y ht,tzero_right A B y ht⟩

#print axioms antisymmetric_kernel_invariant
#print axioms tzero_invariant

end WeakLeibnizKernel
