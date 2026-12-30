import AmorphousProjective

/-! The actual internal pregeometry of §3 of Hu--Mao--Shen.
Both its domain and its operation are sets of the ambient ZF model;
local automorphisms and their extensions are actual internal permutations. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate FinSubsetFamily_d / finsubsetfamily_m (ω A F) in M using I :=
  ⟪∀ S, S∈F ↔ S⊆A ∧ Finite_d(ω,S)⟫

set_predicate InsertEq_d / inserteq_m (S a T) in M using Z.1 :=
  ⟪∀ x, x∈T ↔ x∈S ∨ Formula.satisfies_extensionalEq_iff_eq(x,a)⟫

set_predicate PregeomPreserves_d / pregeompreserves_m (F f e T) in M using Z,I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(e,T,T) ∧
    ∀ S∈F, S⊆T → ∃ S'∈F, S'⊆T ∧ imageeq_sat_l(e,S,S') ∧
      ∃ C D, Formula.satisfies_orderedPairMem_iff(S,C,f) ∧
        Formula.satisfies_orderedPairMem_iff(S',D,f) ∧ imageeq_sat_l(e,C,D)⟫

set_predicate PregeomClosure_d / pregeomclosure_m (F f) in M using Z.1,I :=
  ⟪(∀ S C, Formula.satisfies_orderedPairMem_iff(S,C,f) → S⊆C) ∧
    (∀ S T C D, S⊆T → Formula.satisfies_orderedPairMem_iff(S,C,f) →
      Formula.satisfies_orderedPairMem_iff(T,D,f) → C⊆D) ∧
    (∀ S C D, Formula.satisfies_orderedPairMem_iff(S,C,f) →
      Formula.satisfies_orderedPairMem_iff(C,D,f) → Formula.satisfies_extensionalEq_iff_eq(C,D))⟫

set_predicate PregeomExchange_d / pregeomexchange_m (A f) in M using Z,I :=
  ⟪∀ S C, Formula.satisfies_orderedPairMem_iff(S,C,f) →
    ∀ a∈A, ∀ b∈A, a∉C → b∉C →
      ∀ Sa Sb Ca Cb, inserteq_sat_l(S,a,Sa) → inserteq_sat_l(S,b,Sb) →
        Formula.satisfies_orderedPairMem_iff(Sa,Ca,f) →
        Formula.satisfies_orderedPairMem_iff(Sb,Cb,f) → (b∈Ca ↔ a∈Cb)⟫

set_predicate PregeomLocal_d / pregeomlocal_m (F f) in M using Z,I :=
  ⟪∀ S T, Formula.satisfies_orderedPairMem_iff(S,S,f) →
    Formula.satisfies_orderedPairMem_iff(T,T,f) → S⊆T →
    ∀ a∈T, ∀ b∈T, a∉S → b∉S →
      ∃ e, pregeompreserves_sat_l(F,f,e,T) ∧
        (∀ x∈S, Formula.satisfies_orderedPairMem_iff(x,x,e)) ∧
        Formula.satisfies_orderedPairMem_iff(a,b,e) ∧
        ∀ U, Formula.satisfies_orderedPairMem_iff(U,U,f) → T⊆U →
          ∃ g, pregeompreserves_sat_l(F,f,g,U) ∧ e⊆g⟫

set_predicate Pregeometry_d / pregeometry_m (ω A F f) in M using Z,I :=
  ⟪finsubsetfamily_sat_l(ω,A,F) ∧ Formula.satisfies_isFunctionFromTo_iff(f,F,F) ∧
    pregeomclosure_sat_l(F,f) ∧ pregeomexchange_sat_l(A,f) ∧ pregeomlocal_sat_l(F,f)⟫

set_predicate SingletonImage_d / singletonimage_m (f a x) in M using Z.1,I :=
  ⟪∃ S C, (∀ y, y∈S ↔ Formula.satisfies_extensionalEq_iff_eq(y,a)) ∧
    Formula.satisfies_orderedPairMem_iff(S,C,f) ∧ x∈C⟫

set_predicate MapDegenerate_d / mapdegenerate_m (F f) in M using Z,I :=
  ⟪∀ S∈F, (∃ a∈S, a∈S) → ∀ C, Formula.satisfies_orderedPairMem_iff(S,C,f) →
      ∀ x, x∈C ↔ ∃ a∈S, singletonimage_sat_l(f,a,x)⟫

set_predicate ProjectiveType_d / projectivetype_m (ω A) in M using Z,I :=
  ⟪amorphous_sat_l(ω,A) ∧ ∃ F f, pregeometry_sat_l(ω,A,F,f) ∧ ¬ mapdegenerate_sat_l(F,f)⟫

/-- The definable image map under an internal permutation of a finite carrier. -/
theorem pregeom_finite_image {ω F A e T S : M.Domain}
    (hw : M.IsOmega ω) (hF : FinSubsetFamily_d Z ω A F)
    (hTA : M.MemberSubset T A) (he : M.IsSetBijectionFromTo I e T T)
    (hS : M.mem S F) (hST : M.MemberSubset S T) :
    ∃ V, M.mem V F ∧ M.MemberSubset V T ∧ ImageEq_d Z e S V := by
  obtainₛ V,hV := ⟪y∈T | ∃ x∈S, Formula.satisfies_orderedPairMem_iff(x,y,e)⟫ using I
  have hVT : M.MemberSubset V T := fun y hy => ((hV y).mp hy).1
  have hImage : ImageEq_d Z e S V := fun y => (hV y).trans
    ⟨fun h => h.2,fun ⟨x,hx,hxy⟩ => ⟨he.1.1.output_mem_of_pairMember hxy,x,hx,hxy⟩⟩
  obtainₛ r,hr,hread := ⟪x∈S ↦ y∈V | Formula.satisfies_orderedPairMem_iff(x,y,e)⟫ using I
  case total =>
    intro x hx
    obtain ⟨y,_,hxy⟩ := he.1.1.2.2 x (hST x hx)
    exact ⟨y,hxy⟩
  case bound =>
    intro x y hx hxy
    exact (hImage y).mpr ⟨x,hx,hxy⟩
  have hVfin := ZF.finite_image_l I Z hw ((hF S).mp hS).2 hr (fun y hy => by
    obtain ⟨x,hx,hxy⟩ := (hImage y).mp hy
    exact ⟨x,hx,(hread x y).mpr ⟨hx,hxy⟩⟩)
  exact ⟨V,(hF V).mpr ⟨fun y hy => hTA y (hVT y hy),hVfin⟩,hVT,hImage⟩

/-- Partial elementarity supplies genuine closure automorphisms on finite
closed subspaces, not just permutations respecting singleton closure. -/
theorem pe_preserves_ODclosure {ω A P F f T e : M.Domain}
    (hw : M.IsOmega ω) (hAo : Ob_d P A) (hF : FinSubsetFamily_d Z ω A F)
    (hf : M.IsSetFunctionFromTo I f F F)
    (hread : ∀ S C, M.PairMember I S C f ↔ M.mem S F ∧ Closure_d Z ω A P S C)
    (hTA : M.MemberSubset T A) (hcT : Closure_d Z ω A P T T)
    (he : PE_d Z ω P e T T) :
    PregeomPreserves_d Z F f e T := by
  refine ⟨he.1,?_⟩
  intro S hS hST
  obtain ⟨V,hV,hVT,hImg⟩ := pregeom_finite_image Z hw hF hTA he.1 hS hST
  obtain ⟨C,_,hSC⟩ := hf.2.2 S hS
  obtain ⟨D,_,hVD⟩ := hf.2.2 V hV
  have hc : Closure_d Z ω A P S C := ((hread S C).mp hSC).2
  have hd : Closure_d Z ω A P V D := ((hread V D).mp hVD).2
  have hCT := closure_mono Z hST hc hcT
  have hDT := closure_mono Z hVT hd hcT
  have transfer {a b} (ha : M.mem a T) (hb : M.mem b T) (hab : M.PairMember I a b e) :
      M.mem a C ↔ M.mem b D :=
    (hc a).trans ((pe_alg_image Z hw hAo hTA hTA he ((hF S).mp hS).2 hST hVT hImg ha hb hab).trans (hd b).symm)
  refine ⟨V,hV,hVT,hImg,C,D,hSC,hVD,?_⟩
  intro b
  constructor
  · intro hb
    obtain ⟨a,ha,hab⟩ := he.1.2 b (hDT b hb)
    exact ⟨a,(transfer ha (hDT b hb) hab).mpr hb,hab⟩
  · rintro ⟨a,ha,hab⟩
    exact (transfer (hCT a ha) (he.1.1.1.output_mem_of_pairMember hab) hab).mp ha

/-- The OD[P] finite algebraic closure is a set-valued operation on the
model's actual set of finite subsets and satisfies all three axioms of §3. -/
theorem ODclosure_pregeometry {ω A P : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A) :
    ∃ F f, Pregeometry_d Z ω A F f ∧
      ∀ S C, M.PairMember I S C f ↔ M.mem S F ∧ Closure_d Z ω A P S C := by
  obtainₛ Power,hPower := ⟪𝒫(A)⟫
  obtainₛ F,hF₀ := ⟪S∈Power | Finite_d(ω,S)⟫ using I
  have hF : FinSubsetFamily_d Z ω A F := fun S =>
    (hF₀ S).trans (and_congr_left (fun _ => hPower S))
  obtainₛ f,hf,hread := ⟪S∈F ↦ C∈F | closure_sat_l(ω,A,P,S,C)⟫ using I
  case total =>
    intro S hS
    obtain ⟨C,hC,_,_⟩ := closure_exists Z hw hA (A:=A) (P:=P) ((hF S).mp hS).2
    exact ⟨C,hC⟩
  case unique =>
    intro S _ C D hc hd
    exact closure_unique Z hc hd
  case bound =>
    intro S C hS hc
    obtain ⟨D,hd,hDA,hDfin⟩ := closure_exists Z hw hA (A:=A) (P:=P) ((hF S).mp hS).2
    exact (closure_unique Z hc hd).symm ▸ (hF D).mpr ⟨hDA,hDfin⟩
  have cl {S C} (h : M.PairMember I S C f) := ((hread S C).mp h).2
  have fin {S C} (h : M.PairMember I S C f) :=
    (hF S).mp (hf.input_mem_of_pairMember h)
  have out {S C} (h : M.PairMember I S C f) :=
    (hF C).mp (hf.output_mem_of_pairMember h)
  refine ⟨F,f,⟨hF,hf,⟨?_,?_,?_⟩,?_,?_⟩,hread⟩
  · intro S C hSC
    exact closure_extensive Z hw (fin hSC).2 (fin hSC).1 (cl hSC)
  · intro S T C D hST hSC hTD
    exact closure_mono Z hST (cl hSC) (cl hTD)
  · intro S C D hSC hCD
    exact closure_idempotent Z hw hAo (fin hSC).2 (out hSC).2 (out hSC).1 (cl hSC) (cl hCD)
  · intro S C hSC a ha b hb haC hbC Sa Sb Ca Cb hSa hSb hSaCa hSbCb
    exact ⟨closure_exchange Z hw hA hAo (fin hSC).2 (fin hSC).1 (cl hSC)
      ha hb haC hbC hSa hSb (cl hSaCa) (cl hSbCb),
      closure_exchange Z hw hA hAo (fin hSC).2 (fin hSC).1 (cl hSC)
      hb ha hbC haC hSb hSa (cl hSbCb) (cl hSaCa)⟩
  · intro S T hSS hTT hST a ha b hb haS hbS
    obtain ⟨e,he,hefix,heab⟩ := local_homogeneous_PE Z hw hA hAo
      (fin hTT).2 (fin hTT).1 (cl hSS) (cl hTT) hST ha hb haS hbS
    refine ⟨e,pe_preserves_ODclosure Z hw hAo hF hf hread (fin hTT).1 (cl hTT) he,hefix,heab,?_⟩
    intro U hUU hTU
    obtain ⟨g,hg,heg⟩ := pe_extend_closed Z hw hA hAo
      (fin hUU).2 (fin hUU).1 (cl hUU) hTU hTU he
    exact ⟨g,pe_preserves_ODclosure Z hw hAo hF hf hread (fin hUU).1 (cl hUU) hg,heg⟩

/-- An amorphous set with no nondegenerate pregeometry has degenerate
OD[P] closure for every actual parameter P for which A is OD[P]. -/
theorem not_projective_implies_degenerate {ω A P : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A) (hAo : Ob_d P A)
    (hnot : ¬ ProjectiveType_d Z ω A) :
    Degenerate_d Z ω A P := by
  obtain ⟨F,f,hgeo,hread⟩ := ODclosure_pregeometry Z hw hA hAo
  have hdeg : MapDegenerate_d Z F f := by
    exact Classical.byContradiction (fun hn => hnot ⟨hA,F,f,hgeo,hn⟩)
  have hF := hgeo.1
  have hf := hgeo.2.1
  have singleton {a x} (ha : M.mem a A) :
      SingletonImage_d Z f a x ↔ SingletonAlg_d Z ω A P a x := by
    obtainₛ U,hU := ⟪{a}⟫
    have hUF : M.mem U F := (hF U).mpr ⟨fun y hy => ((hU y).mp hy).symm ▸ ha,singleton_finite Z hw hU⟩
    obtain ⟨D,_,hUD⟩ := hf.2.2 U hUF
    have hd := ((hread U D).mp hUD).2
    refine ⟨?_,?_⟩
    · rintro ⟨S,C,hS,hSC,hx⟩
      have hEq := Z.1.eq_of_same_members S U (fun y => (hS y).trans (hU y).symm)
      subst S
      exact (singleton_alg_iff Z hU).mpr (((hread U C).mp hSC).2 x |>.mp hx)
    · intro hx
      exact ⟨U,D,hU,hUD,(hd x).mpr ((singleton_alg_iff Z hU).mp hx)⟩
  intro S hSA hSfin hSne x
  have hSF : M.mem S F := (hF S).mpr ⟨hSA,hSfin⟩
  obtain ⟨C,_,hSC⟩ := hf.2.2 S hSF
  have hc := ((hread S C).mp hSC).2
  exact (hc x).symm.trans ((hdeg S hSF hSne C hSC x).trans
    ⟨fun ⟨a,ha,hx⟩ => ⟨a,ha,(singleton (hSA a ha)).mp hx⟩,
     fun ⟨a,ha,hx⟩ => ⟨a,ha,(singleton (hSA a ha)).mpr hx⟩⟩)

#print axioms HuMaoShen.ODclosure_pregeometry
#print axioms HuMaoShen.not_projective_implies_degenerate

end HuMaoShen
