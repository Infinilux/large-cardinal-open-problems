import CHConstruction
import Mathlib.Data.Nat.Pairing

/-!
# Cieślak, Question 5.5 (arXiv:2609.28669v1)

Under actual CH, an E-Luzin subset of the actual Cantor probability space
has a globally Borel map, continuous on the subset, with pointwise
dominating image in Baire space. This is stronger than the requested
counterexample to eventual nondomination. No forcing consistency theorem
is postulated; the theorem is explicitly conditional on CH.
-/
namespace ELuzin
open Set Function Filter MeasureTheory ProbabilityTheory Cardinal
open scoped ENNReal Topology
noncomputable section

def flatten (x : Grid) : Cantor := fun k => x (Nat.unpair k).1 (Nat.unpair k).2
def reshape (x : Cantor) : Grid := fun i j => x (Nat.pair i j)

@[simp] lemma reshape_flatten (x : Grid) : reshape (flatten x)=x := by
  funext i j
  simp [reshape,flatten]
@[simp] lemma flatten_reshape (x : Cantor) : flatten (reshape x)=x := by
  funext k
  simp [flatten,reshape]

lemma flatten_continuous : Continuous flatten := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (continuous_apply _)
lemma reshape_continuous : Continuous reshape := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_apply _

def cantorHomeo : Grid ≃ₜ Cantor where
  toFun := flatten
  invFun := reshape
  left_inv := reshape_flatten
  right_inv := flatten_reshape
  continuous_toFun := flatten_continuous
  continuous_invFun := reshape_continuous

abbrev PairIndex := Sigma (fun _ : ℕ => ℕ)
def pairCode (k : ℕ) : PairIndex := ⟨(Nat.unpair k).1,(Nat.unpair k).2⟩
lemma pairCode_inj : Injective pairCode := by
  intro i j h
  have h' := congrArg (fun p : PairIndex => Nat.pair p.1 p.2) h
  simpa [pairCode] using h'

def gridUncurry (x : Grid) : PairIndex→Bool := fun p => x p.1 p.2
def reindex (x : PairIndex→Bool) : Cantor := fun k => x (pairCode k)

lemma gridUncurry_map : ν.map gridUncurry =
    Measure.infinitePi (fun _ : PairIndex => coin) := by
  exact Measure.infinitePi_map_piCurry_symm (X:=fun (_ : ℕ) (_ : ℕ) => Bool) (fun _ _ => coin)

lemma reindex_map :
    (Measure.infinitePi (fun _ : PairIndex => coin)).map reindex = μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : PairIndex => coin) pairCode_inj

lemma flatten_map : ν.map flatten=μ := by
  have h1 : Measurable gridUncurry := Measurable.of_eval
    (fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _))
  have h2 : Measurable reindex := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have h := reindex_map
  rw [← gridUncurry_map,Measure.map_map h2 h1] at h
  exact h

lemma flatten_preimage_measure (B : Set Cantor) (hB : MeasurableSet B) :
    ν (flatten ⁻¹' B)=μ B := by
  rw [← Measure.map_apply flatten_continuous.measurable hB,flatten_map]

lemma transport_null_generated {A : Set Cantor} (h : ClosedNullGenerated μ A) :
    ClosedNullGenerated ν (flatten ⁻¹' A) := by
  obtain ⟨K,hK,hsub⟩ := h
  refine ⟨fun i => flatten ⁻¹' K i,?_,?_⟩
  · intro i
    exact ⟨(hK i).1.preimage flatten_continuous,
      (flatten_preimage_measure (K i) (hK i).1.measurableSet).trans (hK i).2⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hsub hx)
    exact mem_iUnion.2 ⟨i,hi⟩

lemma transport_luzin {X : Set Grid} (h : ELuzinSet ν X) : ELuzinSet μ (flatten '' X) := by
  refine ⟨?_,?_⟩
  · intro hc
    exact h.1 (Set.countable_of_injective_of_countable_image cantorHomeo.injective.injOn hc)
  · intro A hA
    have hc := (h.2 _ (transport_null_generated hA)).image flatten
    apply hc.mono
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩

/-- Exact original space and ideal, with the stronger continuous-on-X
counterexample and the stronger pointwise domination property. The
Borel map is defined on the whole Cantor space. -/
theorem question55_CH (CH : (𝔠 : Cardinal.{0})=ℵ₁) :
    ∃ X : Set Cantor, ELuzinSet μ X ∧
      ∃ f : Cantor→ℕ→ℕ, Measurable f ∧ Continuous (fun x : X => f x.val) ∧
        ∀ g : ℕ→ℕ,∃ x∈X,∀ n,g n≤f x n := by
  obtain ⟨X,hX,hG,hd⟩ := grid_construct_CH CH
  let Y := flatten '' X
  let f := domMap ∘ reshape
  refine ⟨Y,transport_luzin hX,f,domMap_measurable.comp reshape_continuous.measurable,?_,?_⟩
  · have hp : ∀ x : Y,reshape x.val∈goodDomain := by
      rintro ⟨y,⟨x,hx,rfl⟩⟩
      simpa using hG hx
    exact domMap_continuous.comp
      ((reshape_continuous.comp continuous_subtype_val).subtype_mk hp)
  · intro g
    obtain ⟨x,hx,hg⟩ := hd g
    exact ⟨flatten x,mem_image_of_mem _ hx,by simpa [f,Function.comp_apply] using hg⟩

/-- In particular the original eventual domination property fails. -/
theorem question55_CH_eventual (CH : (𝔠 : Cardinal.{0})=ℵ₁) :
    ∃ X : Set Cantor, ELuzinSet μ X ∧
      ∃ f : Cantor→ℕ→ℕ, Measurable f ∧ Continuous (fun x : X => f x.val) ∧
        ∀ g : ℕ→ℕ,∃ x∈X,∀ᶠ n in atTop,g n≤f x n := by
  obtain ⟨X,hX,f,hm,hc,hd⟩ := question55_CH CH
  exact ⟨X,hX,f,hm,hc,fun g => by
    obtain ⟨x,hx,hg⟩ := hd g
    exact ⟨x,hx,Filter.Eventually.of_forall hg⟩⟩

#print axioms flatten_map
#print axioms question55_CH
#print axioms question55_CH_eventual
end
end ELuzin
