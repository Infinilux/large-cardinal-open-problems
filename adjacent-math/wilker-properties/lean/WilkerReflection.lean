import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

namespace WilkerProperties

open Set TopologicalSpace

def Wilker (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (K U V : Set X), IsCompact K → IsOpen U → IsOpen V → K ⊆ U ∪ V →
    ∃ A B : Set X, IsCompact A ∧ IsCompact B ∧ A ⊆ U ∧ B ⊆ V ∧ K ⊆ A ∪ B

def Saturated {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ y, (∀ U : Set X, IsOpen U → K ⊆ U → y ∈ U) → y ∈ K

structure UpperHyperspace (X : Type*) [TopologicalSpace X] where
  carrier : Set X
  nonempty : carrier.Nonempty
  compact : IsCompact carrier
  saturated : Saturated carrier

def box {X : Type*} [TopologicalSpace X] (U : Set X) : Set (UpperHyperspace X) :=
  {K | K.carrier ⊆ U}

instance {X : Type*} [TopologicalSpace X] : TopologicalSpace (UpperHyperspace X) :=
  generateFrom {S | ∃ U : Set X, IsOpen U ∧ S = box U}

theorem isOpen_box {X : Type*} [TopologicalSpace X] {U : Set X} (h : IsOpen U) :
    IsOpen (box U) :=
  isOpen_generateFrom_of_mem ⟨U,h,rfl⟩

def principal {X : Type*} [TopologicalSpace X] (x : X) : Set X :=
  {y | ∀ U : Set X, IsOpen U → x∈U → y∈U}

theorem principal_mem {X : Type*} [TopologicalSpace X] (x : X) :
    x∈principal x := fun _ _ h => h

theorem principal_compact {X : Type*} [TopologicalSpace X] (x : X) :
    IsCompact (principal x) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc (principal_mem x))
  exact ⟨{i},fun y hy => by
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_singleton_self _,hy _ (ho i) hi⟩⟩⟩

theorem principal_saturated {X : Type*} [TopologicalSpace X] (x : X) :
    Saturated (principal x) :=
  fun _ hy O hO hx => hy O hO (fun _ z => z O hO hx)

def principalMap {X : Type*} [TopologicalSpace X] (x : X) : UpperHyperspace X :=
  ⟨principal x, ⟨x,principal_mem x⟩,principal_compact x,principal_saturated x⟩

theorem principalMap_preimage_box {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : principalMap ⁻¹' box U = U := by
  ext x
  constructor
  · intro hx
    exact hx (principal_mem x)
  · intro hx
    exact fun _ hy => hy U hU hx

theorem principalMap_continuous {X : Type*} [TopologicalSpace X] :
    Continuous (principalMap : X → UpperHyperspace X) := by
  show @Continuous X (UpperHyperspace X) _ (generateFrom _) principalMap
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U,hU,rfl⟩
  simpa only [principalMap_preimage_box hU] using hU

def unionFamily {X : Type*} [TopologicalSpace X] (E : Set (UpperHyperspace X)) : Set X :=
  {x | ∃ K ∈ E, x ∈ K.carrier}

/-- Compact families of compact sets have compact union in the upper
Vietoris topology, proved directly by two finite subcover extractions. -/
theorem compact_unionFamily {X : Type*} [TopologicalSpace X]
    {E : Set (UpperHyperspace X)} (hE : IsCompact E) :
    IsCompact (unionFamily E) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hc
  let V : Finset ι → Set X := fun s => ⋃ i∈s, U i
  have hVo s : IsOpen (V s) := isOpen_biUnion (fun i _ => ho i)
  have hcover : E ⊆ ⋃ s : Finset ι, box (V s) := by
    intro K hK
    have hU : K.carrier ⊆ ⋃ i, U i := fun x hx => hc ⟨K,hK,hx⟩
    obtain ⟨s,hs⟩ := K.compact.elim_finite_subcover U ho hU
    exact mem_iUnion.mpr ⟨s,hs⟩
  obtain ⟨F,hF⟩ := hE.elim_finite_subcover (fun s : Finset ι => box (V s))
    (fun s => isOpen_box (hVo s)) hcover
  refine ⟨F.biUnion id,?_⟩
  rintro x ⟨K,hK,hx⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hF hK)
  obtain ⟨hsF,hsK⟩ := mem_iUnion.mp hs
  have hv : x∈V s := hsK hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hv
  obtain ⟨his,hix⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨s,hsF,his⟩,hix⟩⟩

/-- Full ordinary-W implication in Q5.4, with no T₀ restriction. -/
theorem wilker_of_upperVietoris {X : Type*} [TopologicalSpace X]
    (h : Wilker (UpperHyperspace X)) : Wilker X := by
  intro K U V hK hU hV hcover
  have hsub : principalMap '' K ⊆ box U ∪ box V := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hcover hx with hxU | hxV
    · exact Or.inl (fun _ hy => hy U hU hxU)
    · exact Or.inr (fun _ hy => hy V hV hxV)
  obtain ⟨A,B,hA,hB,hAU,hBV,hAB⟩ := h _ _ _
    (hK.image principalMap_continuous) (isOpen_box hU) (isOpen_box hV) hsub
  refine ⟨unionFamily A,unionFamily B,compact_unionFamily hA,compact_unionFamily hB,?_,?_,?_⟩
  · rintro x ⟨C,hC,hx⟩
    exact (hAU hC) hx
  · rintro x ⟨C,hC,hx⟩
    exact (hBV hC) hx
  · intro x hx
    rcases hAB ⟨x,hx,rfl⟩ with ha | hb
    · exact Or.inl ⟨principalMap x,ha,principal_mem x⟩
    · exact Or.inr ⟨principalMap x,hb,principal_mem x⟩

end WilkerProperties

#print axioms WilkerProperties.wilker_of_upperVietoris

