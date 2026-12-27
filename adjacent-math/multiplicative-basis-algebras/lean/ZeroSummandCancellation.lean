import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A multiplicative basis cancels an arbitrary zero-product direct factor.
The scalar field is arbitrary and neither associativity nor a unit is used. -/
namespace ZeroSummandCancellation

open Set Submodule

variable {K A Z : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup Z] [Module K Z]

/-- The product on A ⊕ Z with every product involving Z equal to zero. -/
def zeroSumMul (μ : A → A → A) (u v : A × Z) : A × Z :=
  (μ u.1 v.1, 0)

/-- Each product of basis vectors is zero or a scalar multiple of one basis vector. -/
def MultiplicativeOn {V : Type*} [AddCommGroup V] [Module K V]
    (μ : V → V → V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, μ u v = 0 ∨ ∃ (c : K) (w : V), w ∈ S ∧ μ u v = c • w

/-- A multiplicative basis, described as its underlying independent spanning set. -/
def HasMultiplicativeBasis {V : Type*} [AddCommGroup V]
    (K : Type*) [Field K] [Module K V] (μ : V → V → V) : Prop :=
  ∃ S : Set V, LinearIndepOn K id S ∧ span K S = ⊤ ∧ MultiplicativeOn (K := K) μ S

private theorem independence_of_zeroCoordinates {S : Set (A × Z)}
    (hS : LinearIndepOn K id S) :
    LinearIndepOn K id {a : A | (a,0) ∈ S} := by
  let U : Set A := {a | (a,0) ∈ S}
  let f : U → S := fun x => ⟨(x.val,0),x.property⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext
    (congrArg (fun z : S => z.val.1) h)
  apply LinearIndepOn.of_comp (LinearMap.inl K A Z)
  exact hS.linearIndependent.comp f hf

private theorem projectionSpans {S : Set (A × Z)} (hS : span K S = ⊤) :
    span K (Prod.fst '' S) = ⊤ := by
  let p := LinearMap.fst K A Z
  change span K (p '' S) = ⊤
  rw [← Submodule.map_span, hS, Submodule.map_top, LinearMap.range_eq_top]
  intro x
  exact ⟨(x,0),rfl⟩

/-- The forward direction does not even require bilinearity or zero laws for
`μ`; these are automatic when `μ` is algebra multiplication. -/
theorem cancelZeroSummand (μ : A → A → A) :
    HasMultiplicativeBasis K (zeroSumMul (Z := Z) μ) →
      HasMultiplicativeBasis K μ := by
  rintro ⟨S,hS,hsSpan,hsMul⟩
  let U : Set A := {a | (a,0) ∈ S}
  let P : Set A := Prod.fst '' S
  have hu : LinearIndepOn K id U := independence_of_zeroCoordinates hS
  have hUP : U ⊆ P := fun a ha => ⟨(a,0),ha,rfl⟩
  let T := hu.extend hUP
  have hUT : U ⊆ T := hu.subset_extend hUP
  have hTP : T ⊆ P := hu.extend_subset hUP
  refine ⟨T, hu.linearIndepOn_extend hUP,
    (hu.span_extend_eq_span hUP).trans (projectionSpans hsSpan), ?_⟩
  intro a ha b hb
  obtain ⟨u,huS,huEq⟩ := hTP ha
  obtain ⟨v,hvS,hvEq⟩ := hTP hb
  change u.1 = a at huEq
  change v.1 = b at hvEq
  rw [← huEq, ← hvEq]
  rcases hsMul u huS v hvS with h | ⟨c,w,hw,h⟩
  · exact Or.inl (congrArg Prod.fst h)
  · by_cases hc : c = 0
    · have he := congrArg Prod.fst h
      change μ u.1 v.1 = c • w.1 at he
      exact Or.inl (by simpa [hc] using he)
    · have hz := (congrArg Prod.snd h).symm
      change c • w.2 = 0 at hz
      have hwz : w.2 = 0 := by
        calc w.2 = (c⁻¹ * c) • w.2 := by rw [inv_mul_cancel₀ hc, one_smul]
          _ = c⁻¹ • (c • w.2) := mul_smul _ _ _
          _ = 0 := by rw [hz, smul_zero]
      have hwU : w.1 ∈ U := by
        change (w.1, 0) ∈ S
        rwa [show (w.1,0) = w from Prod.ext rfl hwz.symm]
      exact Or.inr ⟨c,w.1,hUT hwU,congrArg Prod.fst h⟩

/-- Independent spanning sets and the usual Mathlib indexed bases give the
same notion of multiplicativity. -/
theorem ofIndexedBasis {ι V : Type*} [AddCommGroup V] [Module K V]
    (μ : V → V → V) (b : Module.Basis ι K V)
    (h : ∀ i j, μ (b i) (b j) = 0 ∨ ∃ (c : K) (k : ι), μ (b i) (b j) = c • b k) :
    HasMultiplicativeBasis K μ := by
  refine ⟨Set.range b, ?_, b.span_eq, ?_⟩
  · exact b.linearIndependent.linearIndepOn_id
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases h i j with h | ⟨c,k,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c,b k,⟨k,rfl⟩,h⟩

/-- The converse adjoins any vector-space basis of the zero-product factor. -/
theorem adjoinZeroSummand (μ : A → A → A)
    (hl : ∀ a, μ 0 a = 0) (hr : ∀ a, μ a 0 = 0) :
    HasMultiplicativeBasis K μ → HasMultiplicativeBasis K (zeroSumMul (Z := Z) μ) := by
  rintro ⟨S,hs,hsSpan,hsMul⟩
  have hSpan : ⊤ ≤ span K (Set.range ((↑) : S → A)) := by
    rw [Subtype.range_coe, hsSpan]
  let b : Module.Basis S K A := Module.Basis.mk hs.linearIndependent hSpan
  have hb (i : S) : b i = i.val := Module.Basis.mk_apply _ _ _
  let bz := Module.Basis.ofVectorSpace K Z
  let bp := b.prod bz
  have inl (i : S) : bp (Sum.inl i) = (i.val,0) := by
    apply Prod.ext
    · exact (b.prod_apply_inl_fst bz i).trans (hb i)
    · exact b.prod_apply_inl_snd bz i
  have inr (i) : bp (Sum.inr i) = (0,bz i) := by
    apply Prod.ext
    · exact b.prod_apply_inr_fst bz i
    · exact b.prod_apply_inr_snd bz i
  apply ofIndexedBasis _ bp
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [inl, inl]
      rcases hsMul i.val i.property j.val j.property with h | ⟨c,k,hk,he⟩
      · exact Or.inl (by simp [zeroSumMul,h])
      · exact Or.inr ⟨c, Sum.inl ⟨k,hk⟩,
          by rw [inl]; simp [zeroSumMul, he]⟩
    | inr j =>
      exact Or.inl (by rw [inl,inr]; simp [zeroSumMul,hr])
  | inr i =>
    cases j with
    | inl j => exact Or.inl (by rw [inr,inl]; simp [zeroSumMul,hl])
    | inr j => exact Or.inl (by rw [inr,inr]; simp [zeroSumMul,hl])

/-- A zero-product direct factor can neither create nor destroy a multiplicative
basis. This is for arbitrary vector spaces, not only finite-dimensional ones. -/
theorem zeroSummand_iff (μ : A → A → A) (hl : ∀ a, μ 0 a = 0)
    (hr : ∀ a, μ a 0 = 0) :
    HasMultiplicativeBasis K (zeroSumMul (Z := Z) μ) ↔ HasMultiplicativeBasis K μ :=
  ⟨cancelZeroSummand μ, adjoinZeroSummand μ hl hr⟩

/-- For the ordinary nonunital, nonassociative multiplication, the zero laws
are supplied by the ring structure. -/
theorem algebraZeroSummand_iff {B : Type*} [NonUnitalNonAssocRing B] [Module K B] :
    HasMultiplicativeBasis K (zeroSumMul (Z := Z) (· * · : B → B → B)) ↔
      HasMultiplicativeBasis K (· * · : B → B → B) :=
  zeroSummand_iff _ (zero_mul) (mul_zero)

#print axioms cancelZeroSummand
#print axioms adjoinZeroSummand
#print axioms algebraZeroSummand_iff

end ZeroSummandCancellation
