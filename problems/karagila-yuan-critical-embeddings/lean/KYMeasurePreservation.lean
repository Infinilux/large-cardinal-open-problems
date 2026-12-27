import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Ground-indexed relation and family coding, and measure preservation
for the preparatory power-set-preserving collapse in Karagila–Yuan §6.
All carriers and coding embeddings here are fixed ground data. Equality
or inclusion of represented power sets is a hypothesis, not a forcing
construction. -/

namespace KYMeasurePreservation
open Cardinal
universe u
variable {K J : Type u}

/-- One κ-sized carrier can hold a code for a product with any carrier
of size at most κ. This is a metatheoretic cardinal fact; a model must
have the chosen coding map in its ground data. -/
theorem exists_product_code (hK : ℵ₀ ≤ #K) (hJ : #J ≤ #K) :
    Nonempty ((J × K) ↪ K) := by
  apply (Cardinal.le_def _ _).mp
  simpa [Cardinal.mk_prod] using Cardinal.mul_le_of_le hK hJ (le_rfl : #K ≤ #K)

def encodeFamily (c : (J × K) ↪ K) (F : J → Set K) : Set K :=
  c '' { t : J × K | t.2 ∈ F t.1 }

def decodeFamily (c : (J × K) ↪ K) (b : Set K) : J → Set K :=
  fun i => {x | c (i,x) ∈ b}

@[simp] theorem mem_encodeFamily (c : (J × K) ↪ K) (F : J → Set K) (i : J) (x : K) :
    c (i,x) ∈ encodeFamily c F ↔ x ∈ F i := by
  constructor
  · rintro ⟨t, ht, he⟩
    have h : t = (i,x) := c.injective he
    subst t
    exact ht
  · intro h
    exact ⟨(i,x),h,rfl⟩

@[simp] theorem decode_encode_family (c : (J × K) ↪ K) (F : J → Set K) :
    decodeFamily c (encodeFamily c F) = F := by
  funext i
  ext x
  exact mem_encodeFamily c F i x

def GraphFamily (f : J → K) : J → Set K := fun i => {f i}

def encodeGraph (c : (J × K) ↪ K) (f : J → K) : Set K := encodeFamily c (GraphFamily f)

theorem encodeGraph_injective (c : (J × K) ↪ K) :
    Function.Injective (encodeGraph c) := by
  intro f g h
  funext i
  have heq : GraphFamily f = GraphFamily g := by
    simpa [encodeGraph] using congrArg (decodeFamily c) h
  have hi : f i ∈ GraphFamily g i := by
    rw [← heq]
    exact rfl
  exact hi

/-- A ground power-set presentation supports an exactly specified coding
map. The same map is used in the extension presentation. -/
def AdmitsFamily (M : Set (Set K)) (c : (J × K) ↪ K) (F : J → Set K) : Prop :=
  encodeFamily c F ∈ M

def AdmitsGraph (M : Set (Set K)) (c : (J × K) ↪ K) (f : J → K) : Prop :=
  encodeGraph c f ∈ M

theorem no_new_families {G E : Set (Set K)} (h : E ⊆ G) (c : (J × K) ↪ K)
    {F : J → Set K} (hF : AdmitsFamily E c F) : AdmitsFamily G c F := h hF

theorem no_new_graphs {G E : Set (Set K)} (h : E ⊆ G) (c : (J × K) ↪ K)
    {f : J → K} (hf : AdmitsGraph E c f) : AdmitsGraph G c f := h hf

/-- Formulated separately so that an actual ground/extension
presentation may identify representation with the graph code using its
own set-theoretic coding and decoding closure. -/
theorem no_new_indexed_families_of_coding
    {G E : Set (Set K)} (h : E ⊆ G) (c : (J × K) ↪ K)
    (groundFamily extFamily : Set (J → Set K))
    (hG : ∀ F, encodeFamily c F ∈ G → F ∈ groundFamily)
    (hE : ∀ F ∈ extFamily, encodeFamily c F ∈ E) :
    extFamily ⊆ groundFamily := by
  intro F hF
  exact hG F (h (hE F hF))

def Diagonal [LT K] (F : K → Set K) : Set K := { x | ∀ i < x, x ∈ F i }

/-- The measure is preserved as the same set of subsets, rather than a
new extension of the ground measure. Normality is expressed by
diagonal intersections; completeness uses strictly fewer than κ sets.
The family codes are supplied ground data. -/
structure GroundMeasure [LT K] (M U : Set (Set K)) where
  contained : U ⊆ M
  empty_out : (∅ : Set K) ∉ U
  univ_in : (Set.univ : Set K) ∈ U
  upward : ∀ ⦃s t : Set K⦄, s ∈ U → t ∈ M → s ⊆ t → t ∈ U
  inter : ∀ ⦃s t : Set K⦄, s ∈ U → t ∈ U → s ∩ t ∈ U
  dichotomy : ∀ ⦃s : Set K⦄, s ∈ M → s ∈ U ∨ sᶜ ∈ U
  nonprincipal : ∀ k : K, ({k} : Set K) ∉ U
  complete : ∀ (J : Type u) (c : (J × K) ↪ K) (F : J → Set K), #J < #K →
    AdmitsFamily M c F → (∀ j, F j ∈ U) → (⋂ j, F j) ∈ U
  normal : ∀ (c : (K × K) ↪ K) (F : K → Set K),
    AdmitsFamily M c F → (∀ k, F k ∈ U) → Diagonal F ∈ U

/-- With no new subsets of κ, preserving ground sets and the coding
data preserves the original normal κ-complete nonprincipal measure. -/
theorem GroundMeasure.preserve [LT K] {G E U : Set (Set K)} (μ : GroundMeasure G U)
    (hGE : G ⊆ E) (hEG : E ⊆ G) : GroundMeasure E U where
  contained := Set.Subset.trans μ.contained hGE
  empty_out := μ.empty_out
  univ_in := μ.univ_in
  upward := by
    intro s t hS hT hST
    exact μ.upward hS (hEG hT) hST
  inter := μ.inter
  dichotomy := by
    intro t hT
    exact μ.dichotomy (hEG hT)
  nonprincipal := μ.nonprincipal
  complete J c F hJ hF hU := μ.complete J c F hJ (no_new_families hEG c hF) hU
  normal c F hF hU := μ.normal c F (no_new_families hEG c hF) hU

/-- Transfer of the actual indexed completeness and normality
properties to an extension's independently specified family predicate,
using closure under encoding there and closure under decoding in the
ground. This does not define "new family" by fiat. -/
theorem transfer_indexed_measure_laws [LT K] {G E U : Set (Set K)}
    (μ : GroundMeasure G U) (hEG : E ⊆ G)
    (extFamilies : ∀ J : Type u, Set (J → Set K))
    (encodesExt : ∀ (J : Type u) (c : (J × K) ↪ K) (F : J → Set K),
      F ∈ extFamilies J → encodeFamily c F ∈ E) :
    (∀ (J : Type u) (_c : (J × K) ↪ K) (F : J → Set K),
       #J < #K → F ∈ extFamilies J → (∀ j, F j ∈ U) → (⋂ j, F j) ∈ U) ∧
    (∀ (_c : (K × K) ↪ K) (F : K → Set K),
       F ∈ extFamilies K → (∀ k, F k ∈ U) → Diagonal F ∈ U) := by
  constructor
  · intro J c F hJ hF hU
    exact μ.complete J c F hJ (hEG (encodesExt J c F hF)) hU
  · intro c F hF hU
    exact μ.normal c F (hEG (encodesExt K c F hF)) hU

end KYMeasurePreservation

#print axioms KYMeasurePreservation.exists_product_code
#print axioms KYMeasurePreservation.decode_encode_family
#print axioms KYMeasurePreservation.no_new_indexed_families_of_coding
#print axioms KYMeasurePreservation.GroundMeasure.preserve
#print axioms KYMeasurePreservation.transfer_indexed_measure_laws
