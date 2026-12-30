import RootIntervalChain
import Mathlib.Order.Birkhoff
import Mathlib.Order.Filter.Finite

/-! A finite labelled layer space gives exactly the nonempty upset filters.
All assumptions are purely topological/trace conditions, subsequently proved
for the concrete coordinate space; no filter classification is assumed. -/
namespace FiniteOpenFilterLattices
open Set Filter AscendingOpenFilters
open scoped Topology

variable {P X : Type*} [PartialOrder P] [TopologicalSpace X] (r : X) (D : P → Set X)

def canonical (S : Set P) : Set X := {x | ∃ p∈S,x∈D p}

structure LayerAxioms : Prop where
  root_out : ∀ p, r∉D p
  label_unique : ∀ {p q x}, x∈D p → x∈D q → p=q
  covers : ∀ x, x≠r → ∃ p, x∈D p
  root_meets : ∀ G : Set X, IsOpen G → r∈G → ∀ p, (G∩D p).Nonempty
  decide : ∀ p (A : Set X), ∃ G : Set X, IsOpen G ∧ r∈G ∧ (G∩D p⊆A ∨ G∩D p⊆Aᶜ)
  propagates : ∀ p q, p≤q → ∀ O : Set X, IsOpen O → (O∩D p).Nonempty → (O∩D q).Nonempty
  upset_open : ∀ S : Set P, IsUpperSet S → IsOpen (canonical D S)

def positive (p : P) (O : Set X) : Prop :=
  ∀ G : Set X, IsOpen G → r∈G → (G∩D p∩O).Nonempty

omit [PartialOrder P] [TopologicalSpace X] in
theorem canonical_mono : Monotone (canonical D) :=
  fun _ _ h _ ⟨p,hp,hxp⟩ => ⟨p,h hp,hxp⟩

theorem canonical_univ (h : LayerAxioms r D) : canonical D univ = ({r}:Set X)ᶜ := by
  ext x
  constructor
  · rintro ⟨p,_,hxp⟩ he
    exact h.root_out p (he ▸ hxp)
  · intro hx
    obtain ⟨p,hp⟩ := h.covers x hx
    exact ⟨p,mem_univ p,hp⟩

omit [PartialOrder P] [TopologicalSpace X] in
theorem canonical_empty : canonical D (∅:Set P) = ∅ := by
  ext x; simp [canonical]

theorem positive_upwards (h : LayerAxioms r D) {O : Set X} (hO : IsOpen O) :
    IsUpperSet {p | positive r D p O} := by
  intro p q hpq hp G hG hr
  obtain ⟨x,hx⟩ := hp G hG hr
  obtain ⟨y,hy⟩ := h.propagates p q hpq (G∩O) (hG.inter hO) ⟨x,⟨hx.1.1,hx.2⟩,hx.1.2⟩
  exact ⟨y,⟨hy.1.1,hy.2⟩,hy.1.2⟩

theorem sign_neighborhood (h : LayerAxioms r D) (O : Set X) (p : P) :
    ∃ G : Set X, IsOpen G ∧ r∈G ∧ ∀ x∈G, x∈D p → (x∈O ↔ positive r D p O) := by
  obtain ⟨G,hG,hr,hcase⟩ := h.decide p O
  refine ⟨G,hG,hr,?_⟩
  rcases hcase with hyes|hno
  · have hp : positive r D p O := by
      intro H hH hrH
      obtain ⟨x,hx⟩ := h.root_meets (H∩G) (hH.inter hG) ⟨hrH,hr⟩ p
      exact ⟨x,⟨hx.1.1,hx.2⟩,hyes ⟨hx.1.2,hx.2⟩⟩
    exact fun x hx hxp => ⟨fun _ => hp,fun _ => hyes ⟨hx,hxp⟩⟩
  · have hp : ¬positive r D p O := by
      intro hp
      obtain ⟨x,hx⟩ := hp G hG hr
      exact hno hx.1 hx.2
    exact fun x hx hxp => ⟨fun hO => False.elim (hno ⟨hx,hxp⟩ hO),
      fun hh => False.elim (hp hh)⟩

theorem finite_germ [Finite P] (h : LayerAxioms r D) {O : Set X} (_hO : IsOpen O) :
    ∃ G : Set X, IsOpen G ∧ r∈G ∧
      G∩({r}:Set X)ᶜ∩O=G∩canonical D {p | positive r D p O} := by
  classical
  choose G hG using sign_neighborhood r D h O
  let H := ⋂ p,G p
  have hH : IsOpen H := isOpen_iInter_of_finite fun p => (hG p).1
  have hr : r∈H := Set.mem_iInter.mpr fun p => (hG p).2.1
  refine ⟨H,hH,hr,?_⟩
  ext x
  constructor
  · rintro ⟨⟨hxH,hxr⟩,hxO⟩
    obtain ⟨p,hxp⟩ := h.covers x hxr
    exact ⟨hxH,⟨p,((hG p).2.2 x (Set.mem_iInter.mp hxH p) hxp).mp hxO,hxp⟩⟩
  · rintro ⟨hxH,p,hp,hxp⟩
    exact ⟨⟨hxH,fun he => h.root_out p (he ▸ hxp)⟩,
      ((hG p).2.2 x (Set.mem_iInter.mp hxH p) hxp).mpr hp⟩

def layerFilter (S : Set P) : Filter X := withSet (𝓝 r) (canonical D S)

omit [PartialOrder P] in
theorem mem_layerFilter {S : Set P} {A : Set X} :
    A∈layerFilter r D S ↔ ∃ G : Set X, IsOpen G ∧ r∈G ∧ G∩canonical D S⊆A := by
  rw [layerFilter,mem_withSet]
  constructor
  · rintro ⟨B,hB,hsub⟩
    obtain ⟨G,hGB,hG,hr⟩ := mem_nhds_iff.mp hB
    exact ⟨G,hG,hr,(Set.inter_subset_inter_left _ hGB).trans hsub⟩
  · rintro ⟨G,hG,hr,hsub⟩
    exact ⟨G,hG.mem_nhds hr,hsub⟩

theorem layerFilter_root (h : LayerAxioms r D) {S : Set P} (hS : S.Nonempty) (hu : IsUpperSet S) :
    RootInterval r (layerFilter r D S) := by
  refine ⟨⟨?_,withSet_open (fun A hA => ?_) (h.upset_open S hu)⟩,withSet_le _ _,?_⟩
  · intro h0
    obtain ⟨G,hG,hr,hsub⟩ := (mem_layerFilter r D).mp h0
    obtain ⟨p,hp⟩ := hS
    obtain ⟨x,hx⟩ := h.root_meets G hG hr p
    exact hsub ⟨hx.1,⟨p,hp,hx.2⟩⟩
  · obtain ⟨G,hGA,hG,hr⟩ := mem_nhds_iff.mp hA
    exact ⟨G,hG,hG.mem_nhds hr,hGA⟩
  · apply mem_of_superset (withSet_contains (𝓝 r) (canonical D S))
    rw [←canonical_univ r D h]
    exact canonical_mono D (subset_univ _)

theorem layerFilter_order (h : LayerAxioms r D) (R S : Set P) :
    layerFilter r D R ≤ layerFilter r D S ↔ R⊆S := by
  constructor
  · intro hl p hp
    have hV : canonical D S∈layerFilter r D R := hl (withSet_contains _ _)
    obtain ⟨G,hG,hr,hsub⟩ := (mem_layerFilter r D).mp hV
    obtain ⟨x,hx⟩ := h.root_meets G hG hr p
    obtain ⟨q,hq,hxq⟩ := hsub ⟨hx.1,⟨p,hp,hx.2⟩⟩
    exact (h.label_unique hx.2 hxq).symm ▸ hq
  · intro hRS A hA
    obtain ⟨G,hG,hr,hsub⟩ := (mem_layerFilter r D).mp hA
    exact (mem_layerFilter r D).mpr ⟨G,hG,hr,(Set.inter_subset_inter_right _ (canonical_mono D hRS)).trans hsub⟩

theorem finite_interval_classification [Finite P] (h : LayerAxioms r D)
    {F : Filter X} (hF : RootInterval r F) :
    ∃ S : Set P, S.Nonempty ∧ IsUpperSet S ∧ F=layerFilter r D S := by
  classical
  let T : Set (Set P) := {S | IsUpperSet S ∧ canonical D S∈F}
  have hT : (univ:Set P)∈T := by
    refine ⟨fun _ _ _ _ => mem_univ _,?_⟩
    rw [canonical_univ r D h]
    exact hF.2.2
  let S0 := ⋂₀ T
  have hS0upper : IsUpperSet S0 := by
    intro p q hpq hp
    exact Set.mem_sInter.mpr fun S hS => hS.1 hpq (Set.mem_sInter.mp hp S hS)
  have he : canonical D S0 = ⋂ S : T, canonical D S.val := by
    ext x
    constructor
    · rintro ⟨p,hp,hxp⟩
      exact Set.mem_iInter.mpr (fun S => ⟨p,Set.mem_sInter.mp hp S.val S.property,hxp⟩)
    · intro hx
      obtain ⟨p,_,hxp⟩ := Set.mem_iInter.mp hx ⟨univ,hT⟩
      refine ⟨p,Set.mem_sInter.mpr ?_,hxp⟩
      intro S hS
      obtain ⟨q,hq,hxq⟩ := Set.mem_iInter.mp hx ⟨S,hS⟩
      exact (h.label_unique hxp hxq).symm ▸ hq
  have hS0F : canonical D S0∈F := by
    rw [he]
    exact Filter.iInter_mem.mpr fun S : T => S.property.2
  have hS0ne : S0.Nonempty := by
    obtain ⟨x,p,hp,_⟩ := proper_nonempty hF.1.1 hS0F
    exact ⟨p,hp⟩
  refine ⟨S0,hS0ne,hS0upper,le_antisymm ?_ ?_⟩
  · intro A hA
    obtain ⟨G,hG,hr,hsub⟩ := (mem_layerFilter r D).mp hA
    exact mem_of_superset (inter_mem (hF.2.1 (hG.mem_nhds hr)) hS0F) hsub
  · intro A hA
    obtain ⟨O,hO,hOF,hOA⟩ := hF.1.2 A hA
    obtain ⟨G,hG,hr,hgerm⟩ := finite_germ r D h hO
    have hGF := hF.2.1 (hG.mem_nhds hr)
    let S : Set P := {p | positive r D p O}
    have hSF : canonical D S∈F := by
      apply mem_of_superset (show G∩canonical D S∈F by rw [←hgerm]; exact inter_mem (inter_mem hGF hF.2.2) hOF)
      exact inter_subset_right
    have hST : S∈T := ⟨positive_upwards r D h hO,hSF⟩
    have hsmall : S0⊆S := Set.sInter_subset_of_mem hST
    refine (mem_layerFilter r D).mpr ⟨G,hG,hr,?_⟩
    exact (Set.inter_subset_inter_right _ (canonical_mono D hsmall)).trans
      (by rw [←hgerm]; exact inter_subset_right.trans hOA)

abbrev UpsetPoset (P : Type*) [PartialOrder P] :=
  OrderDual {S : Set P // S.Nonempty ∧ IsUpperSet S}

noncomputable def layerMap (h : LayerAxioms r D) (S : UpsetPoset P) : RootIntervalPoset r :=
  ⟨layerFilter r D S.val,layerFilter_root r D h S.property.1 S.property.2⟩

theorem layerMap_order (h : LayerAxioms r D) (S R : UpsetPoset P) :
    layerMap r D h S≤layerMap r D h R ↔ S≤R :=
  layerFilter_order r D h R.val S.val

noncomputable def finiteLayerIso [Finite P] (h : LayerAxioms r D) :
    UpsetPoset P ≃o RootIntervalPoset r :=
  OrderIso.ofBijective (layerMap r D h)
    ⟨fun S R he => le_antisymm ((layerMap_order r D h S R).mp he.le)
      ((layerMap_order r D h R S).mp he.ge),fun F => by
      obtain ⟨S,hn,hu,he⟩ := finite_interval_classification r D h F.property
      exact ⟨⟨S,hn,hu⟩,Subtype.ext he.symm⟩⟩
    (layerMap_order r D h)

end FiniteOpenFilterLattices
