import KY.Sentence
import KY.Code
/-! A sufficient ground-language task, with no occurrence of a
nonclosure assertion or an ultrapower conclusion in its definition. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate RestrictionsCode / restrictionsFormula[𝒞] (ω κ F) in M using J :=
  ⟪∀ D, ∃ δ X Y j k, v_sat_l(δ,X) ∧ Formula.satisfies_isLimitOrdinal_iff(δ) ∧ D ∈ X ∧
    RankMap(ω,κ,X,Y,j,k) ∧
    ∀ A, (∀ x ∈ A, x ∈ κ) → ∀ B, (Rd_entry_d(A,B,j) ↔ Rd_entry_d(A,B,F))⟫

set_predicate Columns / columnsFormula (ω κ X V A C O) in M :=
  ⟪(∀ x ∈ A, x ∈ κ) ∧ Cof(κ,A) ∧ V ∈ X ∧ A ∈ X ∧ C ∈ X ∧ Fn0_d(A,V,C) ∧
    (∀ w, Bans(A,V,C,ω,w)) ∧ (∀ n ∈ ω, ∃ f, InOrbit(O,n,f)) ∧
    (∀ n ∈ ω, ∀ f, InOrbit(O,n,f) → f ∈ X ∧ Fn0_d(A,V,f) ∧ Selects(A,V,C,n,f)) ∧
    ∀ n ∈ ω, ∀ f g, InOrbit(O,n,f) → InOrbit(O,n,g) → ∃ γ ∈ κ, Tail(A,V,γ,f,g)⟫

set_predicate Construction / constructionFormula[𝒞] () bound in M using J :=
  ⟪∃ ω κ V X F A C O, Formula.satisfies_isOmega_iff(ω) ∧ v_sat_l(κ,V) ∧
    Formula.satisfies_isPowerSet_iff(X,V) ∧
    (∃ Y j k, RankMap(ω,κ,X,Y,j,k)) ∧
    RestrictionsCode(ω,κ,F) ∧ Layered(ω) ∧ Columns(ω,κ,X,V,A,C,O)⟫
end

noncomputable def constructionSentence : Sentence :=
  ⟨constructionFormula kpair_convention_l,constructionFormula_freeClosed _⟩

theorem constructionIff : M.Models (Plus constructionSentence) ↔
    ∃ z : M.Models ZF, Construction (kp_pair_l (ZF.modelsKP z)) :=
  modelsPlus fun z => constructionFormula_sat_l _ z.1

theorem fromConstruction (h : Construction I) :
    M.Models Target ∧
    ∃ (ω κ V U : M.Domain) (up : Ultrapower Z κ U), M.IsOmega ω ∧ V_d I κ V ∧
      UncodedInTarget Z up ω V := by
  obtain ⟨ω,κ,V,X,F,A,C,O,hw,rank,pow,existence,restr,lay,
    sub,cof,low,ind,fam,graph,ban,inh,sel,tail⟩ := h
  have cols : OrbitData ω κ X V A C O :=
    ⟨sub,cof,low,ind,fam,graph,fun w _ => ban w,inh,sel,tail⟩
  have lifting : Lift Z ω κ F := by
    intro D
    obtain ⟨δ,X',Y,j,k,r,l,d,⟨pure,trans,crit⟩,coh⟩ := restr D
    exact ⟨δ,X',Y,j,k,r,l,d,pure,trans,crit,coh⟩
  obtain ⟨U,up,m⟩ := ultrapower Z hw (asRestrictions Z lifting) lay
  have misses : Omits I ω κ X V := by
    rintro Y j k ⟨p,t,c⟩
    obtain ⟨_,e⟩ := asPredicate Z p
    exact smallMissingGraph Z hw e (transPower Z rank pow) t c rank cols
  obtain ⟨_,_,_,wk,_⟩ := derive Z hw (asRestrictions Z lifting)
  have raw := rawOmitted Z up m.1.1 wk cols ban
  exact ⟨targetIff.mpr ⟨Z,ω,κ,V,X,U,hw,rank,pow,existence,up.measure,lay,up.wf,misses⟩,
    ω,κ,V,U,up,hw,rank,codeOmission Z up raw⟩

theorem constructionTransfer (con : Consistent (Plus constructionSentence)) :
    Consistent Target := by
  obtain ⟨_,h,_⟩ := countableModel (.inl .extensionality) con
  obtain ⟨z,data⟩ := constructionIff.mp h
  exact FirstOrderSemantics.consistent_l (fromConstruction z data).1
end KY
