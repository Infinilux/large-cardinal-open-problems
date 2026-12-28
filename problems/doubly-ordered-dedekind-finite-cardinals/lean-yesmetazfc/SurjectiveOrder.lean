import PowerDedekindFinite

namespace ShenZhou
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- A model-owned graph of a partial surjection from Y onto X. -/
set_predicate PartialOnto_d / partialonto_m (Y X f) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(f) ∧
    (∀ y x, Formula.satisfies_orderedPairMem_iff(y,x,f) → y∈Y ∧ x∈X) ∧
    ∀ x∈X, ∃ y∈Y, Formula.satisfies_orderedPairMem_iff(y,x,f)⟫

/-- The direction is that of the source cardinal preorder. -/
set_predicate SurjLE_d / surjle_m (X Y) in M using Z,I :=
  ⟪∃ f, partialonto_sat_l(Y,X,f)⟫

set_predicate TotalValue_d / totalvalue_m (f a y x) in M using Z.1,I :=
  ⟪Formula.satisfies_orderedPairMem_iff(y,x,f) ∨
     ((∀ z, ¬ Formula.satisfies_orderedPairMem_iff(y,z,f)) ∧ Formula.satisfies_extensionalEq_iff_eq(x,a))⟫

/-- A nonempty target allows a partial surjection to be made total;
only one fixed target point is used. -/
theorem totalize {Y X f a : M.Domain}
    (hf : PartialOnto_d Z Y X f) (ha : M.mem a X) :
    ∃ g, M.IsSetFunctionFromTo I g Y X ∧ M.IsSetSurjectiveOnto I g Y X := by
  obtainₛ g,hg,gr := ⟪y∈Y ↦ x∈X | TotalValue_d(f,a,y,x)⟫ using I
  case total =>
    intro y _
    classical
    by_cases h : ∃ x, M.PairMember I y x f
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,Or.inl hx⟩
    · exact ⟨a,Or.inr ⟨fun x hx => h ⟨x,hx⟩,rfl⟩⟩
  case unique =>
    rintro y _ x x' (h|⟨h,rfl⟩) (h'|⟨h',rfl⟩)
    · exact hf.1.2 y x x' h h'
    · exact False.elim (h' x h)
    · exact False.elim (h x' h')
    · rfl
  case bound =>
    rintro y x _ (h|⟨_,eq⟩)
    · exact (hf.2.1 y x h).2
    · exact eq.symm ▸ ha
  exact ⟨g,hg,fun x hx => by
    obtain ⟨y,hy,hyx⟩ := hf.2.2 x hx
    exact ⟨y,hy,(gr y x).mpr ⟨hy,Or.inl hyx⟩⟩⟩

/-- Mutual partial surjectivity of power Dedekind-finite sets
forces equipotence. In fact it suffices that the first set is PDF. -/
theorem mutual_surjLE_equinumerous {ω X Y : M.Domain} (hw : M.IsOmega ω)
    (hPDF : PowerDF_d Z ω X) (hXY : SurjLE_d Z X Y) (hYX : SurjLE_d Z Y X) :
    M.Equinumerous I X Y := by
  obtain ⟨f,hf⟩ := hYX
  obtain ⟨g,hg⟩ := hXY
  classical
  by_cases hX : ∃ x, M.mem x X
  · obtain ⟨a,ha⟩ := hX
    obtain ⟨b,hb,_⟩ := hg.2.2 a ha
    obtain ⟨F,hF,hFs⟩ := totalize Z hf hb
    obtain ⟨G,hG,hGs⟩ := totalize Z hg ha
    obtain ⟨H,hH,hr⟩ := ZF.exists_compositionFunction Z I hF hG
    have onto : M.IsSetSurjectiveOnto I H X X := fun v hv => by
      obtain ⟨y,hy,hyv⟩ := hGs v hv
      obtain ⟨x,hx,hxy⟩ := hFs y hy
      exact ⟨x,hx,(hr x v).mpr ⟨hx,y,hxy,hyv⟩⟩
    have hi := powerDF_surjective_injective Z hw hPDF hH onto
    have hFi : M.IsSetInjective I F := fun x x' y hxy hx'y => by
      obtain ⟨v,_,hyv⟩ := hG.2.2 y (hF.output_mem_of_pairMember hxy)
      exact hi x x' v ((hr x v).mpr ⟨hF.input_mem_of_pairMember hxy,y,hxy,hyv⟩)
        ((hr x' v).mpr ⟨hF.input_mem_of_pairMember hx'y,y,hx'y,hyv⟩)
    exact ⟨F,⟨hF,hFi⟩,hFs⟩
  · have hY : ∀ y, ¬ M.mem y Y := fun y hy => by
      obtain ⟨x,hx,_⟩ := hf.2.2 y hy
      exact hX ⟨x,hx⟩
    have eq := Z.1.eq_of_same_members X Y (fun a => ⟨fun h => False.elim (hX ⟨a,h⟩),
      fun h => False.elim (hY a h)⟩)
    subst Y
    obtain ⟨id,hid⟩ := ZF.exists_identityBijection Z I X
    exact ⟨id,hid⟩

#print axioms mutual_surjLE_equinumerous
end ShenZhou
