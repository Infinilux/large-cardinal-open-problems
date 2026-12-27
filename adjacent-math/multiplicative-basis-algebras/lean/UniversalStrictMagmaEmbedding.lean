import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open scoped BigOperators MonoidAlgebra

namespace StrictMagmaHost

abbrev Tag (n : ℕ) := Option (Fin n × Fin n × Fin n)
abbrev Label (n : ℕ) := Option (Fin n × Tag n)

def mulLabel {n : ℕ} : Label n → Label n → Label n
  | some (i, some (a, b, k)), some (j, β) =>
      if a = i ∧ b = j then some (k, β) else none
  | _, _ => none

instance (n : ℕ) : Mul (Label n) := ⟨mulLabel⟩

@[simp] theorem none_mul_label {n} (x : Label n) : (none : Label n) * x = none := rfl

@[simp] theorem label_mul_none {n} (x : Label n) : x * (none : Label n) = none := by
  cases x with
  | none => rfl
  | some y =>
    obtain ⟨i, a⟩ := y
    cases a <;> rfl

@[simp] theorem zeroTag_mul {n} (i j : Fin n) (β : Tag n) :
    (some (i, none) : Label n) * some (j, β) = none := rfl

@[simp] theorem tripTag_mul {n} (i j a b k : Fin n) (β : Tag n) :
    (some (i, some (a,b,k)) : Label n) * some (j, β) =
      if a = i ∧ b = j then some (k, β) else none := rfl

variable {K : Type*} [CommRing K] {n : ℕ}

abbrev Host (K : Type*) [Semiring K] (n : ℕ) := MonoidAlgebra K (Label n)

noncomputable def d (i : Fin n) (α : Tag n) : Host K n :=
  MonoidAlgebra.single (some (i, α)) (1 : K) - MonoidAlgebra.single (none : Label n) (1 : K)

theorem d_mul (i j : Fin n) (α β : Tag n) :
    (d i α : Host K n) * d j β =
      match α with
      | none => 0
      | some (a, b, k) => if a = i ∧ b = j then d k β else 0 := by
  classical
  cases α with
  | none =>
    simp [d, sub_mul, mul_sub, MonoidAlgebra.single_mul_single]
  | some t =>
    obtain ⟨a, b, k⟩ := t
    by_cases h : a = i ∧ b = j <;>
      simp [d, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, h]

def coefficients (c : Fin n → Fin n → Fin n → K) : Tag n → K
  | none => 1
  | some (a,b,k) => c a b k

noncomputable def vector (c : Fin n → Fin n → Fin n → K) (i : Fin n) : Host K n :=
  ∑ α : Tag n, coefficients c α • d i α

theorem vector_mul (c : Fin n → Fin n → Fin n → K) (i j : Fin n) :
    vector c i * vector c j = ∑ k : Fin n, c i j k • vector c k := by
  classical
  simp only [vector, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ β : Tag n, ∑ k : Fin n, c i j k • coefficients c β • d k β := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp [smul_mul_assoc, mul_smul_comm, d_mul, Fintype.sum_option,
        Fintype.sum_prod_type, coefficients, apply_ite, Finset.sum_ite_irrel]
      simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact smul_comm _ _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp [Finset.smul_sum]

theorem vector_apply (c : Fin n → Fin n → Fin n → K) (i j : Fin n) :
    (vector c i).coeff (some (j, none)) = if i = j then 1 else 0 := by
  classical
  simp [vector, d, Fintype.sum_option, coefficients, Finsupp.single_apply, Prod.ext_iff]

section Embedding

variable {A : Type*} [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis (Fin n) K A)

noncomputable def embedding : A →ₗ[K] Host K n :=
  b.constr K (vector fun i j k => b.repr (b i * b j) k)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem embedding_basis (i : Fin n) :
    embedding b (b i) = vector (fun i j k => b.repr (b i * b j) k) i :=
  b.constr_basis K _ i

omit [IsScalarTower K A A] [SMulCommClass K A A] in
theorem embedding_injective : Function.Injective (embedding b) := by
  let E (j : Fin n) : Host K n →ₗ[K] K :=
    (Finsupp.lapply (R := K) (some (j, none) : Label n)).comp
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have h (j : Fin n) :
      (E j).comp (embedding b) =
        (Finsupp.lapply (R := K) j).comp b.repr.toLinearMap := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, embedding_basis]
    change (vector (fun i j k => b.repr (b i * b j) k) i).coeff (some (j, none)) = b.repr (b i) j
    simp [vector_apply, Finsupp.single_apply]
  intro x y e
  apply b.repr.injective
  ext j
  have ej : (E j).comp (embedding b) x = (E j).comp (embedding b) y := congrArg (E j) e
  rw [h j] at ej
  exact ej

theorem embedding_mul (x y : A) :
    embedding b (x * y) = embedding b x * embedding b y := by
  have hb (i j : Fin n) :
      embedding b (b i * b j) = embedding b (b i) * embedding b (b j) := by
    rw [embedding_basis, embedding_basis, vector_mul]
    conv_lhs => arg 2; rw [← b.sum_repr (b i * b j)]
    simp only [map_sum, map_smul, embedding_basis]
  have h (u v : Fin n → K) :
      embedding b ((∑ i, u i • b i) * (∑ j, v j • b j)) =
        embedding b (∑ i, u i • b i) * embedding b (∑ j, v j • b j) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, hb]
  simpa only [b.sum_repr] using h (b.repr x) (b.repr y)

theorem exact_size (n : ℕ) : Fintype.card (Label n) = n * (n ^ 3 + 1) + 1 := by
  simp [Label, Tag, Fintype.card_option, Fintype.card_prod, pow_succ, Nat.mul_assoc,
    Nat.add_comm]

theorem universal (basis : Module.Basis (Fin n) K A) :
    ∃ f : A →ₗ[K] Host K n, Function.Injective f ∧ ∀ x y, f (x * y) = f x * f y :=
  ⟨embedding basis, embedding_injective basis, embedding_mul basis⟩

end Embedding

/-- The basis in the constructive version can always be chosen in finite dimension. -/
theorem universal_at_finrank (F A : Type*) [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A] :
    ∃ f : A →ₗ[F] Host F (Module.finrank F A),
      Function.Injective f ∧ ∀ x y, f (x * y) = f x * f y :=
  universal (Module.finBasis F A)

#print axioms universal_at_finrank
#print axioms universal
#print axioms exact_size

end StrictMagmaHost
