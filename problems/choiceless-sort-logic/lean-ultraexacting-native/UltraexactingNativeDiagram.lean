import UltraexactingNativeFamilies
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters

/-! Native elementary-diagram family for the reverse constant-expansion
compactness direction. -/
namespace UltraNative
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Name_d / name_m (X tag names) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(names,X,X) ∧
    ∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,names) →
      OrderedPairConvention.Interpretation.satisfies_code_iff(y,tag,x)⟫

theorem name_inj {X tag names : M.Domain} (h : Name_d I X tag names) :
    M.IsSetInjectionFromTo I names X X :=
  ⟨h.1,fun x y z hx hy => (I.injective (h.2 x z hx) (h.2 y z hy)).2⟩

theorem name_unique (Z : M.Models ZF) {X tag names names' : M.Domain}
    (h : Name_d I X tag names) (h' : Name_d I X tag names') : names=names' := by
  apply h.1.1.1.eq_of_pairMember_iff Z.1 h'.1.1.1
  intro x y
  constructor
  · intro hxy
    obtain ⟨z,_,hz⟩ := h'.1.2.2 x (h.1.input_mem_of_pairMember hxy)
    exact (I.unique (h'.2 x z hz) (h.2 x y hxy)) ▸ hz
  · intro hxy
    obtain ⟨z,_,hz⟩ := h.1.2.2 x (h'.1.input_mem_of_pairMember hxy)
    exact (I.unique (h.2 x z hz) (h'.2 x y hxy)) ▸ hz

section Flat
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

theorem name_exists {ω ν X tag : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (ht : M.mem tag X) : ∃ names, Name_d J X tag names := by
  have hων : M.MemberSubset ω ν := (v_ordinal_l J hV).transitive ω
    (ZF.v_ordinal_height_l Z hV (hω.isOrdinal (ZF.modelsKP Z)) hωX)
  obtainₛ (point) names,hn,he := ⟪x∈X ↦ y∈X | OrderedPairConvention.Interpretation.satisfies_code_iff(y,tag,x)⟫ using J
  case value =>
    intro x hx
    obtain ⟨y,hy,hcode⟩ := fp_rank_pair_l J Z hω hV hων ht hx
    exact ⟨y,hy,hcode,fun z hz => J.unique hcode hz⟩
  exact ⟨names,hn,fun x y h => ((he x y).mp h).2⟩

end Flat

/-- Constants named by any x have the actual value x; the fresh cut
constant may receive a freely chosen rank element. -/
set_predicate LocalNames_d / localnames_m (X names cut i zero g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,X,X) ∧
    (∀ x l, Formula.satisfies_orderedPairMem_iff(x,l,names) →
      Formula.satisfies_orderedPairMem_iff(l,x,g)) ∧
    Formula.satisfies_orderedPairMem_iff(cut,i,g)⟫

set_predicate NameValue_d / namevalue_m (names cut i zero l x) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(x,l,names) ∨
    (Formula.satisfies_extensionalEq_iff_eq(l,cut) ∧ Formula.satisfies_extensionalEq_iff_eq(x,i)) ∨
    ((¬ ∃ y, Formula.satisfies_orderedPairMem_iff(y,l,names)) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(l,cut) ∧ Formula.satisfies_extensionalEq_iff_eq(x,zero))⟫

theorem local_names_exists (Z : M.Models ZF)
    {X tag tags' names cut i zero : M.Domain}
    (hn : Name_d I X tag names) (hc : I.Codes cut tags' zero)
    (different : tag ≠ tags') (cutX : M.mem cut X) (iX : M.mem i X) (zeroX : M.mem zero X) :
    ∃ g, LocalNames_d I X names cut i zero g := by
  classical
  have noName : ∀ x, ¬ M.PairMember I x cut names := by
    intro x hx
    exact different (I.injective (hn.2 x cut hx) hc).1
  have hinj := name_inj I hn
  obtainₛ (point) g,hg,he := ⟪l∈X ↦ x∈X | NameValue_d(names,cut,i,zero,l,x)⟫ using I
  case value =>
    intro l hl
    by_cases h : ∃ x, M.PairMember I x l names
    · obtain ⟨x,hx⟩ := h
      refine ⟨x,hn.1.input_mem_of_pairMember hx,Or.inl hx,?_⟩
      rintro y (hy|⟨rfl,he⟩|⟨hno,_,_⟩)
      · exact (hinj.2 y x l hy hx).symm
      · exact (noName x hx).elim
      · exact (hno ⟨x,hx⟩).elim
    · by_cases he : l=cut
      · subst l
        refine ⟨i,iX,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
        rintro y (hy|⟨_,hyi⟩|⟨_,hne,_⟩)
        · exact (noName y hy).elim
        · exact hyi.symm
        · exact (hne rfl).elim
      · refine ⟨zero,zeroX,Or.inr (Or.inr ⟨h,he,rfl⟩),?_⟩
        rintro y (hy|⟨he',_⟩|⟨_,_,hye⟩)
        · exact (h ⟨y,hy⟩).elim
        · exact (he he').elim
        · exact hye.symm
  refine ⟨g,hg,?_,?_⟩
  · intro x l hxl
    exact (he l x).mpr ⟨hn.1.output_mem_of_pairMember hxl,Or.inl hxl⟩
  · exact (he cut i).mpr ⟨cutX,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩

set_predicate Diagram_d / diagram_m (ω X c names pos neg nt q) in M using I :=
  ⟪(∃ a b f t u, FormulaRead_d(ω,X,q,a,b,f,t) ∧
      Formula.satisfies_isFunctionFromTo_iff(u,ω,X) ∧ Fseq_recode_d(names,u,f) ∧
      ((Formula.satisfies_extensionalEq_iff_eq(t,pos) ∧ Satisfies_d(ω,c,a,u)) ∨
       (Formula.satisfies_extensionalEq_iff_eq(t,neg) ∧ ¬ Satisfies_d(ω,c,a,u)))) ∨
    (∃ x y l r, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧
      Formula.satisfies_orderedPairMem_iff(x,l,names) ∧ Formula.satisfies_orderedPairMem_iff(y,r,names) ∧
      DirectCode_d(q,nt,l,r))⟫

theorem diagram_valid {ω X c names tag pos neg mt nt q : M.Domain}
    (hn : Name_d I X tag names) (hd : Diagram_d I ω X c names pos neg nt q) :
    Valid_d I ω X pos neg mt nt q := by
  rcases hd with ⟨a,b,f,t,u,rd,hu,rec,hs⟩|⟨x,y,l,r,hn',hl,hr,code⟩
  · exact Or.inl ⟨a,b,f,t,rd,hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  · exact Or.inr (Or.inr ⟨l,hn.1.output_mem_of_pairMember hl,r,hn.1.output_mem_of_pairMember hr,code⟩)

theorem diagram_local_sat (Z : M.Models ZF)
    {ω X c R names tag cut i zero g pos neg mt nt q : M.Domain}
    (hω : M.IsOmega ω) (hM : Smdl_d I c X R)
    (hn : Name_d I X tag names) (hlocal : LocalNames_d I X names cut i zero g)
    (tags : TagsDistinct_d pos neg mt nt) (hd : Diagram_d I ω X c names pos neg nt q) :
    ConstraintSat_d I ω X c g pos neg mt nt q := by
  rcases hd with ⟨a,b,f,t,u,rd,hu,rec,hs⟩|⟨x,y,l,r,hne,hl,hr,cd⟩
  · obtain ⟨v,hv,hrec⟩ := ZF.fseq_compose_l I Z hlocal.1 (rec.function_l I Z hn.1 hu)
    have eq : v=u := hv.1.1.eq_of_pairMember_iff Z.1 hu.1.1 (fun k x => by
      constructor
      · intro h
        obtain ⟨l,hfl,hgx⟩ := (hrec.2 k x).mp h
        obtain ⟨y,huy,hyl⟩ := (rec.2 k l).mp hfl
        exact (hlocal.1.1.2 l y x (hlocal.2.1 y l hyl) hgx) ▸ huy
      · intro h
        obtain ⟨l,_,hxl⟩ := hn.1.2.2 x (hu.output_mem_of_pairMember h)
        exact (hrec.2 k x).mpr ⟨l,(rec.2 k l).mpr ⟨x,h,hxl⟩,hlocal.2.1 x l hxl⟩)
    exact Or.inl ((signed_sat_iff I Z hω hM hlocal.1 rd hrec).mpr (eq.symm ▸ hs))
  · exact (pure_ne_constraint I tags hlocal.1.1 cd (hlocal.2.1 x l hl) (hlocal.2.1 y r hr)).mpr hne

#print axioms name_exists
#print axioms local_names_exists
#print axioms diagram_local_sat

section Extract
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

theorem direct_code_exists {ω ν X t l r : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (ht : M.mem t X) (hl : M.mem l X) (hr : M.mem r X) :
    ∃ q, M.mem q X ∧ DirectCode_d J q t l r := by
  have hων : M.MemberSubset ω ν := (v_ordinal_l J hV).transitive ω
    (ZF.v_ordinal_height_l Z hV (hω.isOrdinal (ZF.modelsKP Z)) hωX)
  obtain ⟨p,hp,cp⟩ := fp_rank_pair_l J Z hω hV hων hl hr
  obtain ⟨q,hq,cq⟩ := fp_rank_pair_l J Z hω hV hων ht hp
  exact ⟨q,hq,p,cq,cp⟩

/-- Every full internal elementary diagram realized by a constant expansion
produces an actual injective elementary self-map of the coded structure.
The proof concerns the whole internal formula-code set. -/
theorem diagram_embedding {ω ν X c R names tag g pos neg mt nt : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (hM : Smdl_d J c X R) (hn : Name_d J X tag names)
    (hg : M.IsSetFunctionFromTo J g X X)
    (tags : TagsDistinct_d pos neg mt nt)
    (hp : M.mem pos X) (hnX : M.mem neg X) (hnt : M.mem nt X)
    (hdiag : ∀ q, M.mem q X → Diagram_d J ω X c names pos neg nt q →
      ConstraintSat_d J ω X c g pos neg mt nt q) :
    ∃ j, Fseq_recode_d J g names j ∧ Smap_d J ω c c X X j := by
  classical
  obtain ⟨j,hj,rec⟩ := ZF.fseq_compose_l J Z hg hn.1
  have inj : M.IsSetInjectionFromTo J j X X := by
    refine ⟨hj,?_⟩
    intro x y w hx hy
    apply Classical.byContradiction
    intro hne
    obtain ⟨l,hxl,hgl⟩ := (rec.2 x w).mp hx
    obtain ⟨r,hyr,hgr⟩ := (rec.2 y w).mp hy
    obtain ⟨q,hq,cd⟩ := direct_code_exists Z hω hV hωX hnt (hn.1.output_mem_of_pairMember hxl) (hn.1.output_mem_of_pairMember hyr)
    have d : Diagram_d J ω X c names pos neg nt q := Or.inr ⟨x,y,l,r,hne,hxl,hyr,cd⟩
    exact ((pure_ne_constraint J tags hg.1 cd hgl hgr).mp (hdiag q hq d)) rfl
  obtain ⟨C,hC⟩ := scode_exists_l J Z hω
  refine ⟨j,rec,inj,C,hC,?_⟩
  intro a f v ha hf hv hmap
  obtain ⟨n,F,r,hCode⟩ := (hC a).mp ha
  obtain ⟨u,hu,ru⟩ := ZF.fseq_compose_l J Z hn.1 hf
  have recV : Fseq_recode_d J g u v := by
    refine ⟨hv.1.1,fun i z => ⟨?_,?_⟩⟩
    · intro hz
      have hi := hv.input_mem_of_pairMember hz
      obtain ⟨x,xX,hx⟩ := hf.2.2 i hi
      obtain ⟨y,yX,hy⟩ := hj.2.2 x xX
      obtain ⟨l,hnx,hgl⟩ := (rec.2 x y).mp hy
      have hy' := hmap i hi x y hx hy
      have eq := hv.1.2 i y z hy' hz
      exact ⟨l,(ru.2 i l).mpr ⟨x,hx,hnx⟩,eq ▸ hgl⟩
    · rintro ⟨l,hil,hgz⟩
      obtain ⟨x,hix,hnx⟩ := (ru.2 i l).mp hil
      exact hmap i (hf.input_mem_of_pairMember hix) x z hix ((rec.2 x z).mpr ⟨l,hnx,hgz⟩)
  constructor
  · intro ht
    obtain ⟨q,b,hq,rd⟩ := formula_read_exists Z hω hV hωX hCode hu hp
    have d : Diagram_d J ω X c names pos neg nt q := Or.inl ⟨a,b,u,pos,f,rd,hf,ru,Or.inl ⟨rfl,ht⟩⟩
    have hh := (pure_signed_constraint J Z hω hM hg tags.2.1 tags.2.2.1 rd recV).mp (hdiag q hq d)
    exact hh.elim And.right (fun h => (tags.1 h.1).elim)
  · intro ht
    apply Classical.byContradiction
    intro hno
    obtain ⟨q,b,hq,rd⟩ := formula_read_exists Z hω hV hωX hCode hu hnX
    have d : Diagram_d J ω X c names pos neg nt q := Or.inl ⟨a,b,u,neg,f,rd,hf,ru,Or.inr ⟨rfl,hno⟩⟩
    have hh := (pure_signed_constraint J Z hω hM hg tags.2.2.2.1 tags.2.2.2.2.1 rd recV).mp (hdiag q hq d)
    exact hh.elim (fun h => tags.1 h.1.symm) (fun h => h.2 ht)
end Extract

#print axioms diagram_embedding

set_predicate DiagramStage_d / diagramstage_m (ω X c names cut pos neg mt nt μ i q) in M using I :=
  ⟪Diagram_d(ω,X,c,names,pos,neg,nt,q) ∨
    (∃ l, Formula.satisfies_orderedPairMem_iff(μ,l,names) ∧ DirectCode_d(q,mt,cut,l)) ∨
    (∃ ξ∈μ, ξ∈i ∧ ∃ l, Formula.satisfies_orderedPairMem_iff(ξ,l,names) ∧ DirectCode_d(q,mt,l,cut))⟫

theorem diagramstage_valid {ω X c names tag cut pos neg mt nt μ i q : M.Domain}
    (hn : Name_d I X tag names) (hc : M.mem cut X)
    (h : DiagramStage_d I ω X c names cut pos neg mt nt μ i q) :
    Valid_d I ω X pos neg mt nt q := by
  rcases h with hd|⟨l,hl,code⟩|⟨ξ,hξ,hi,l,hl,code⟩
  · exact diagram_valid I hn hd
  · exact Or.inr (Or.inl ⟨cut,hc,l,hn.1.output_mem_of_pairMember hl,code⟩)
  · exact Or.inr (Or.inl ⟨l,hn.1.output_mem_of_pairMember hl,cut,hc,code⟩)

theorem diagramstage_increase {ω X c names cut pos neg mt nt μ i k q : M.Domain}
    (ho : M.IsOrdinal k) (hi : M.mem i k)
    (h : DiagramStage_d I ω X c names cut pos neg mt nt μ i q) :
    DiagramStage_d I ω X c names cut pos neg mt nt μ k q := by
  rcases h with h|h|⟨ξ,hξ,hξi,l,hl,cd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ξ,hξ,ho.transitive i hi ξ hξi,l,hl,cd⟩)

theorem diagramstage_local_sat (Z : M.Models ZF)
    {ω X c R names cut zero pos neg mt nt μ i : M.Domain}
    (hω : M.IsOmega ω) (hM : Smdl_d I c X R)
    (hn : Name_d I X pos names) (hc : I.Codes cut neg zero)
    (tags : TagsDistinct_d pos neg mt nt)
    (cutX : M.mem cut X) (iX : M.mem i X) (zeroX : M.mem zero X)
    (hi : M.mem i μ) :
    ∃ g, M.IsSetFunctionFromTo I g X X ∧ ∀ q,
      DiagramStage_d I ω X c names cut pos neg mt nt μ i q →
      ConstraintSat_d I ω X c g pos neg mt nt q := by
  obtain ⟨g,hg⟩ := local_names_exists I Z hn hc tags.1 cutX iX zeroX
  refine ⟨g,hg.1,?_⟩
  intro q h
  rcases h with hd|⟨l,hl,code⟩|⟨ξ,hξ,hξi,l,hl,code⟩
  · exact diagram_local_sat I Z hω hM hn hg tags hd
  · exact (pure_mem_constraint I tags hg.1.1 code hg.2.2 (hg.2.1 μ l hl)).mpr hi
  · exact (pure_mem_constraint I tags hg.1.1 code (hg.2.1 ξ l hl) hg.2.2).mpr hξi

/-- The entire joint diagram family is a single definable subset of the
original rank, not a separately chosen sequence of models. -/
set_predicate DiagramFamily_d / diagramfamily_m (ω X lam c names cut pos neg mt nt B) in M using I :=
  ⟪∀ r, r∈B ↔ r∈X ∧ ∃ μ∈lam, ω∈μ ∧ ∃ i∈μ, ∃ q∈X, ∃ p,
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,q) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r,μ,p) ∧
    DiagramStage_d(ω,X,c,names,cut,pos,neg,mt,nt,μ,i,q)⟫

theorem diagramfamily_exists (Z : M.Models ZF)
    {ω X lam c names cut pos neg mt nt : M.Domain} :
    ∃ B, DiagramFamily_d I ω X lam c names cut pos neg mt nt B := by
  obtainₛ B,hB := ⟪r∈X | ∃ μ∈lam, ω∈μ ∧ ∃ i∈μ, ∃ q∈X, ∃ p,
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,i,q) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r,μ,p) ∧
    DiagramStage_d(ω,X,c,names,cut,pos,neg,mt,nt,μ,i,q)⟫ using I
  exact ⟨B,hB⟩

section FamilyRead
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

theorem diagramfamily_entry {ω ν X lam c names cut pos neg mt nt B μ i q : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (hlamX : M.mem lam X)
    (hB : DiagramFamily_d J ω X lam c names cut pos neg mt nt B)
    (hμ : M.mem μ lam) (hw : M.mem ω μ) (hi : M.mem i μ) (hq : M.mem q X) :
    FamilyEntry_d J B μ i q ↔ DiagramStage_d J ω X c names cut pos neg mt nt μ i q := by
  constructor
  · rintro ⟨p,r,cp,cr,hr⟩
    obtain ⟨_,μ',hμ',hw',i',hi',q',hq',p',cp',cr',hs⟩ := (hB r).mp hr
    obtain ⟨rfl,rfl⟩ := J.injective cr cr'
    obtain ⟨rfl,rfl⟩ := J.injective cp cp'
    exact hs
  · intro hs
    have ht := v_transitive_l J hV
    have hμX := ht lam hlamX μ hμ
    have hiX := ht μ hμX i hi
    have hων : M.MemberSubset ω ν := (v_ordinal_l J hV).transitive ω
      (ZF.v_ordinal_height_l Z hV (hω.isOrdinal (ZF.modelsKP Z)) hωX)
    obtain ⟨p,hp,cp⟩ := fp_rank_pair_l J Z hω hV hων hiX hq
    obtain ⟨r,hr,cr⟩ := fp_rank_pair_l J Z hω hV hων hμX hp
    exact ⟨p,r,cp,cr,(hB r).mpr ⟨hr,μ,hμ,hw,i,hi,q,hq,p,cp,cr,hs⟩⟩

theorem diagramfamily_local {ω ν X lam c R names cut zero pos neg mt nt B : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (hlam : M.IsOrdinal lam) (hlamX : M.mem lam X)
    (hM : Smdl_d J c X R)
    (hn : Name_d J X pos names) (hc : J.Codes cut neg zero)
    (tags : TagsDistinct_d pos neg mt nt) (cutX : M.mem cut X) (zeroX : M.mem zero X)
    (hB : DiagramFamily_d J ω X lam c names cut pos neg mt nt B) :
    LocalFamily_d J ω X lam c B pos neg mt nt := by
  intro μ hμ hw i hi
  have ht := v_transitive_l J hV
  have iX := ht μ (ht lam hlamX μ hμ) i hi
  have read {k q} (hk : M.mem k μ) (hq : M.mem q X) :=
    diagramfamily_entry Z hω hV hωX hlamX hB hμ hw hk hq
  refine ⟨?_,?_,?_⟩
  · intro q hq h
    exact diagramstage_valid J hn cutX ((read hi hq).mp h)
  · intro k hk hik q hq h
    exact (read hk hq).mpr (diagramstage_increase J ((hlam.mem hμ).mem hk) hik ((read hi hq).mp h))
  · obtain ⟨g,hg,hs⟩ := diagramstage_local_sat J Z hω hM hn hc tags cutX iX zeroX hi
    exact ⟨g,hg,fun q hq h => hs q ((read hi hq).mp h)⟩
end FamilyRead

#print axioms diagramfamily_local
end UltraNative
