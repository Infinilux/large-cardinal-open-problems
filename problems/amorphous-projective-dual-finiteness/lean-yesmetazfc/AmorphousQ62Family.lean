import AmorphousSmallPowers

/-! Literal family quantified in Question 6.2. The power denotation is the
actual function-space set; the witness index one alone supplies the gap
between square and first power. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Q62Family_d / q62family_m (ω) in M using Z,I :=
  ⟪∃ V f, Formula.satisfies_isFunctionFromTo_iff(f,ω,V) ∧
    ∀ n∈ω, ∃ A X m H K,
      Formula.satisfies_orderedPairMem_iff(n,A,f) ∧ amorphous_sat_l(ω,A) ∧
      powerseteq_sat_l(A,X) ∧ m∈ω ∧ Formula.satisfies_isSuccessor_iff(m,n) ∧
      Formula.satisfies_isFunctionSpace_iff(H,n,X) ∧
      Formula.satisfies_isFunctionSpace_iff(K,m,X) ∧
      ¬ duallydedekindinfinite_sat_l(H) ∧ duallydedekindinfinite_sat_l(K)⟫

/-- Any family of the type asked for gives, at index one, an amorphous A
whose power set is dually Dedekind finite but its Cartesian square is not. -/
theorem q62_family_first_gap {ω : M.Domain} (hw : M.IsOmega ω)
    (h : Q62Family_d Z ω) :
    ∃ A X Y, Amorphous_d Z ω A ∧ M.IsPowerSetOf X A ∧
      M.IsCartesianProduct I Y X X ∧ ¬ DuallyDedekindInfinite_d Z X ∧ DuallyDedekindInfinite_d Z Y := by
  obtain ⟨one,⟨zero,hzero,hOneSucc⟩,hOneω⟩ := hw.exists_ordinalOne_mem
  have hOne x : M.mem x one ↔ x=zero := (hOneSucc x).trans
    ⟨fun h => h.elim (fun hz => (hzero x hz).elim) (Z.1.eq_of_same_members x zero),
     fun eq => Or.inr (fun y => eq ▸ Iff.rfl)⟩
  have hne : zero≠one := fun eq => hzero zero (eq.symm ▸ hOneSucc.predecessor_mem)
  obtain ⟨V,f,hf,hfamily⟩ := h
  obtain ⟨A,X,two,H,K,hnA,hA,hX,hTwoω,hTwoSucc,hH,hK,hHfin,hKinf⟩ := hfamily one hOneω
  have hTwo x : M.mem x two ↔ x=zero ∨ x=one := (hTwoSucc x).trans
    ⟨fun h => h.elim (fun hx => Or.inl ((hOne x).mp hx))
       (fun hc => Or.inr (Z.1.eq_of_same_members x one hc)),
      fun h => h.elim (fun eq => Or.inl ((hOne x).mpr eq))
       (fun eq => Or.inr (fun y => eq ▸ Iff.rfl))⟩
  obtainₛ Y,hY := ⟪X × X⟫ using I
  obtain ⟨e,he⟩ := singleton_function_space_bijection Z hOne hH
  obtain ⟨g,hg⟩ := two_function_space_bijection Z hne hTwo hK hY
  exact ⟨A,X,Y,hA,hX,hY,fun hXinf => hHfin ((ddi_bijection_iff Z he).mpr hXinf),
    (ddi_bijection_iff Z hg).mp hKinf⟩

end HuMaoShen

#print axioms HuMaoShen.q62_family_first_gap
