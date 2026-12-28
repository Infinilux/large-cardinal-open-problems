import UltraexactingRankCodes
import YesMetaZFC.Model.SetTheory.Types.CanonicalCode
import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.SetTheory.FlatPairing.Finite
import YesMetaZFC.SetTheory.FlatPairing.RankObjects
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecode
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! Fully internal finite formula-with-constant-labels constraints.
All formula codes and all finite prefix lengths use the object's ω.
The semantics uses actual internal satisfaction after an actual function
composition of a constant interpretation and an assignment of labels.
-/
namespace UltraNative
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate SignedCode_d / signedcode_m (q z b p t) in M using I :=
  ⟪∃ w v, OrderedPairConvention.Interpretation.satisfies_code_iff(q,t,w) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(w,z,v) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(v,b,p)⟫

set_predicate FormulaRead_d / formularead_m (ω X q a b f t) in M using I :=
  ⟪∃ z p n F r, SignedCode_d(q,z,b,p,t) ∧ Sc_num_d(ω,a,z) ∧ Sformula_d(ω,a,n,F,r) ∧
    Sbound_d(F,b) ∧ b∈ω ∧ Formula.satisfies_isFunctionFromTo_iff(f,ω,X) ∧ Fs_code_d(ω,X,f,b,p)⟫

set_predicate SignedSat_d / signedsat_m (ω X c g pos neg q) in M using I :=
  ⟪∃ a b f t h, FormulaRead_d(ω,X,q,a,b,f,t) ∧ Fseq_recode_d(g,f,h) ∧
    ((Formula.satisfies_extensionalEq_iff_eq(t,pos) ∧ Satisfies_d(ω,c,a,h)) ∨
     (Formula.satisfies_extensionalEq_iff_eq(t,neg) ∧ ¬ Satisfies_d(ω,c,a,h)))⟫

theorem signedcode_unique {q z b p t z' b' p' t' : M.Domain}
    (h : SignedCode_d I q z b p t) (h' : SignedCode_d I q z' b' p' t') :
    z=z' ∧ b=b' ∧ p=p' ∧ t=t' := by
  obtain ⟨w,v,hq,hw,hv⟩ := h
  obtain ⟨w',v',hq',hw',hv'⟩ := h'
  obtain ⟨ht,rfl⟩ := I.injective hq hq'
  obtain ⟨hz,rfl⟩ := I.injective hw hw'
  obtain ⟨hb,hp⟩ := I.injective hv hv'
  exact ⟨hz,hb,hp,ht⟩

theorem recode_agree {b f f' g h h' : M.Domain}
    (ff' : Senv_agree_d I b f f')
    (hh : Fseq_recode_d I g f h) (hh' : Fseq_recode_d I g f' h') :
    Senv_agree_d I b h h' := by
  intro i y hi
  exact (hh.2 i y).trans ((exists_congr fun x => and_congr (ff' i x hi) Iff.rfl).trans (hh'.2 i y).symm)

/-- Truth does not depend on the chosen complete assignment beyond a genuine
internal support bound for the finite formula program. -/
theorem supported_sat_agree (Z : M.Models ZF)
    {ω X c R a n F r b f f' : M.Domain}
    (hM : Smdl_d I c X R) (hCode : Sformula_d I ω a n F r)
    (hBound : Sbound_d I F b)
    (hf : M.IsSetFunctionFromTo I f ω X) (hf' : M.IsSetFunctionFromTo I f' ω X)
    (agree : Senv_agree_d I b f f') :
    Satisfies_d I ω c a f ↔ Satisfies_d I ω c a f' := by
  obtainₛ E,hE := ⟪ω ⟶ X⟫ using I
  exact (satisfies_decode_l I Z.1 hM hCode hE).trans
    ((ssat_agree_l I Z hCode.2.1 hBound hE hCode.2.2 ((hE f).mpr hf) ((hE f').mpr hf') agree).trans
      (satisfies_decode_l I Z.1 hM hCode hE).symm)

/-- Every native formula code with any actual constant-label assignment has a
rank-safe signed-constraint code; no external standardness assumption. -/
theorem formula_read_exists (Z : M.Models ZF)
    {ω ν X a n F r f t : M.Domain}
    (hω : M.IsOmega ω)
    (hV : V_d (fp_interpretation_l (ZF.models_kpi_l Z)) ν X) (hωX : M.mem ω X)
    (hA : Sformula_d (fp_interpretation_l (ZF.models_kpi_l Z)) ω a n F r)
    (hf : M.IsSetFunctionFromTo (fp_interpretation_l (ZF.models_kpi_l Z)) f ω X)
    (ht : M.mem t X) :
    ∃ q b, M.mem q X ∧ FormulaRead_d (fp_interpretation_l (ZF.models_kpi_l Z)) ω X q a b f t := by
  let J := fp_interpretation_l (ZF.models_kpi_l Z)
  have hων : M.MemberSubset ω ν := (v_ordinal_l J hV).transitive ω
    (ZF.v_ordinal_height_l Z hV (hω.isOrdinal (ZF.modelsKP Z)) hωX)
  obtain ⟨z,hz⟩ := sc_num_exists_l J Z hω hA
  obtain ⟨b,hb,hBound⟩ := sbound_exists_l J Z hω hA.2.1
  obtain ⟨p,hp,hprefix⟩ := fp_finite_rank_l J Z hω hV hων hf hb
  have zX := v_transitive_l J hV ω hωX z (sc_num_natural_l J Z hω hz)
  have bX := v_transitive_l J hV ω hωX b hb
  obtain ⟨v,hv,cv⟩ := fp_rank_pair_l J Z hω hV hων bX hp
  obtain ⟨w,hw,cw⟩ := fp_rank_pair_l J Z hω hV hων zX hv
  obtain ⟨q,hq,cq⟩ := fp_rank_pair_l J Z hω hV hων ht hw
  exact ⟨q,b,hq,z,p,n,F,r,⟨w,v,cq,cw,cv⟩,hz,hA,hBound,hb,hf,hprefix⟩

#print axioms supported_sat_agree
#print axioms formula_read_exists

theorem formula_read_agree (Z : M.Models ZF)
    {ω X q a b f t a' b' f' t' : M.Domain}
    (hω : M.IsOmega ω)
    (h : FormulaRead_d I ω X q a b f t)
    (h' : FormulaRead_d I ω X q a' b' f' t') :
    a=a' ∧ b=b' ∧ t=t' ∧ Senv_agree_d I b f f' := by
  obtain ⟨z,p,n,F,r,hcode,hnum,hA,hB,hbw,hf,hpref⟩ := h
  obtain ⟨z',p',n',F',r',hcode',hnum',hA',hB',hbw',hf',hpref'⟩ := h'
  obtain ⟨rfl,rfl,rfl,ht⟩ := signedcode_unique I hcode hcode'
  exact ⟨sc_num_injective_l I Z hω hnum hnum',rfl,ht,(hpref.prefix_l I Z hω hf hf' hpref').mp rfl⟩

/-- Independently of the chosen representative assignment of constant
labels, the signed sentence is evaluated by the actual composed values. -/
theorem signed_sat_iff (Z : M.Models ZF)
    {ω X c R g pos neg q a b f t v : M.Domain}
    (hω : M.IsOmega ω) (hM : Smdl_d I c X R)
    (hg : M.IsSetFunctionFromTo I g X X)
    (read : FormulaRead_d I ω X q a b f t)
    (rec : Fseq_recode_d I g f v) :
    SignedSat_d I ω X c g pos neg q ↔
      (t=pos ∧ Satisfies_d I ω c a v) ∨ (t=neg ∧ ¬ Satisfies_d I ω c a v) := by
  constructor
  · rintro ⟨a',b',f',t',v',read',rec',hsat⟩
    obtain ⟨eqA,eqB,eqT,agree⟩ := formula_read_agree I Z hω read read'
    subst a'; subst b'; subst t'
    obtain ⟨z,p,n,F,r,hcode,hnum,hA,hB,hbw,hf,hpref⟩ := read
    obtain ⟨z',p',n',F',r',hcode',hnum',hA',hB',hbw',hf',hpref'⟩ := read'
    have hv := rec.function_l I Z hg hf
    have hv' := rec'.function_l I Z hg hf'
    have eq := supported_sat_agree I Z hM hA hB hv hv' (recode_agree I agree rec rec')
    exact (or_congr (and_congr_right fun _ => eq.symm) (and_congr_right fun _ => not_congr eq.symm)).mp hsat
  · intro h
    exact ⟨a,b,f,t,v,read,rec,h⟩

set_predicate DirectCode_d / directcode_m (q t l r) in M using I :=
  ⟪∃ p, OrderedPairConvention.Interpretation.satisfies_code_iff(q,t,p) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(p,l,r)⟫

set_predicate ConstraintSat_d / constraintsat_m (ω X c g pos neg memtag netag q) in M using I :=
  ⟪SignedSat_d(ω,X,c,g,pos,neg,q) ∨
    (∃ l r x y, DirectCode_d(q,memtag,l,r) ∧
      Formula.satisfies_orderedPairMem_iff(l,x,g) ∧
      Formula.satisfies_orderedPairMem_iff(r,y,g) ∧ x∈y) ∨
    (∃ l r x y, DirectCode_d(q,netag,l,r) ∧
      Formula.satisfies_orderedPairMem_iff(l,x,g) ∧
      Formula.satisfies_orderedPairMem_iff(r,y,g) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

theorem directcode_unique {q t l r t' l' r' : M.Domain}
    (h : DirectCode_d I q t l r) (h' : DirectCode_d I q t' l' r') :
    t=t' ∧ l=l' ∧ r=r' := by
  obtain ⟨p,hp,hq⟩ := h
  obtain ⟨p',hp',hq'⟩ := h'
  obtain ⟨ht,rfl⟩ := I.injective hp hp'
  exact ⟨ht,I.injective hq hq'⟩

theorem formula_direct_tag {ω X q a b f t t' l r : M.Domain}
    (h : FormulaRead_d I ω X q a b f t)
    (h' : DirectCode_d I q t' l r) : t=t' := by
  obtain ⟨z,p,n,F,k,hcode,_,_,_,_,_,_⟩ := h
  obtain ⟨w,v,hq,_,_⟩ := hcode
  obtain ⟨u,hu,_⟩ := h'
  exact (I.injective hq hu).1

theorem pure_signed_constraint (Z : M.Models ZF)
    {ω X c R g pos neg mt nt q a b f t v : M.Domain}
    (hω : M.IsOmega ω) (hM : Smdl_d I c X R)
    (hg : M.IsSetFunctionFromTo I g X X)
    (tm : t ≠ mt) (tn : t ≠ nt)
    (read : FormulaRead_d I ω X q a b f t)
    (rec : Fseq_recode_d I g f v) :
    ConstraintSat_d I ω X c g pos neg mt nt q ↔
      (t=pos ∧ Satisfies_d I ω c a v) ∨ (t=neg ∧ ¬ Satisfies_d I ω c a v) := by
  constructor
  · rintro (hs|⟨l,r,x,y,hcode,_,_,_⟩|⟨l,r,x,y,hcode,_,_,_⟩)
    · exact (signed_sat_iff I Z hω hM hg read rec).mp hs
    · exact (tm (formula_direct_tag I read hcode)).elim
    · exact (tn (formula_direct_tag I read hcode)).elim
  · intro h
    exact Or.inl ((signed_sat_iff I Z hω hM hg read rec).mpr h)

#print axioms signed_sat_iff
#print axioms pure_signed_constraint

section PrefixTransport
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

set_predicate PrefixMapped_d / prefixmapped_m (H G j i) in M using I :=
  ⟪∀ u v, Formula.satisfies_orderedPairMem_iff(i,u,H) →
    Formula.satisfies_orderedPairMem_iff(i,v,G) → Formula.satisfies_orderedPairMem_iff(u,v,j)⟫

/-- The whole internally finite prefix, including prefixes of nonstandard
finite length, moves correctly. The induction is in the model's ω. -/
theorem prefix_image {ω ν X B j f f' b p p' : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d J ω X B X B j)
    (fix : ∀ n, M.mem n ω → M.PairMember J n n j)
    (hf : M.IsSetFunctionFromTo J f ω X)
    (recode : Fseq_recode_d J j f f')
    (cp : Fs_code_d J ω X f b p) (jp : M.PairMember J p p' j) :
    Fs_code_d J ω X f' b p' := by
  obtain ⟨c,R,d,S,hX,hY,hj⟩ := emb
  have hf' := recode.function_l J Z hj.1.1 hf
  have hων : M.MemberSubset ω ν := (v_ordinal_l J hV).transitive ω
    (ZF.v_ordinal_height_l Z hV (hω.isOrdinal (ZF.modelsKP Z)) hωX)
  obtain ⟨H,hH,hpb⟩ := cp
  obtain ⟨G,hG,_⟩ := fp_trace_rank_l J Z hω hV hων hf'
  have mapped : ∀ i, M.mem i ω → PrefixMapped_d J H G j i := by
    apply hω.induction (fun i => PrefixMapped_d J H G j i)
    · obtainₛ D,hD := ⟪i∈ω | PrefixMapped_d(H,G,j,i)⟫ using J
      exact ⟨D,hD⟩
    · intro z hz u v hu hv
      obtain ⟨e,he,heω⟩ := hω.1.1
      have hzω := Z.1.eq_of_same_members e z (fun a => iff_of_false (he a) (hz a)) ▸ heω
      have eu := hH.1.1.2 z u z hu (hH.2.1 z hz)
      have ev := hG.1.1.2 z v z hv (hG.2.1 z hz)
      exact eu.symm ▸ ev.symm ▸ fix z hzω
    · intro i hi ih k succ u v hu hv
      obtain ⟨l,lX,hil⟩ := hH.1.2.2 i hi
      obtain ⟨r,rX,hir⟩ := hG.1.2.2 i hi
      obtain ⟨x,xX,hix⟩ := hf.2.2 i hi
      obtain ⟨y,yX,hiy⟩ := hf'.2.2 i hi
      have jlr := ih l r hil hir
      obtain ⟨x',hx',jxy⟩ := (recode.2 i y).mp hiy
      have eq := hf.1.2 i x' x hx' hix
      subst x'
      have code := hH.2.2 i k l u x succ hil hu hix
      have code' := hG.2.2 i k r v y succ hir hv hiy
      obtain ⟨w,wX,juw⟩ := hj.1.1.2.2 u (hH.1.output_mem_of_pairMember hu)
      have flat := (ue_embed_flat_pair J Z hω hV hωX ⟨c,R,d,S,hX,hY,hj⟩ jlr jxy juw).mp ((fp_fixed_l Z.1 hω).mp code)
      have ew := flat.unique_l Z.1 ((fp_fixed_l Z.1 hω).mp code')
      exact ew ▸ juw
  have hb := hH.1.input_mem_of_pairMember hpb
  obtain ⟨q,hq,hbq⟩ := hG.1.2.2 b hb
  have jpq := mapped b hb p q hpb hbq
  exact ⟨G,hG,(hj.1.1.1.2 p q p' jpq jp) ▸ hbq⟩

theorem formula_read_image {ω ν X B j q q' a b f t f' : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d J ω X B X B j)
    (fix : ∀ n, M.mem n ω → M.PairMember J n n j)
    (ht : M.PairMember J t t j)
    (image : M.PairMember J q q' j)
    (read : FormulaRead_d J ω X q a b f t)
    (rec : Fseq_recode_d J j f f') :
    FormulaRead_d J ω X q' a b f' t := by
  obtain ⟨c,R,d,S,hX,hY,hj⟩ := emb
  obtain ⟨z,p,n,F,k,code,hnum,hA,hB,hb,hf,hpref⟩ := read
  obtain ⟨w,v,cq,cw,cv⟩ := code
  have flatq := (fp_fixed_l Z.1 hω).mp cq
  have flatw := (fp_fixed_l Z.1 hω).mp cw
  have flatv := (fp_fixed_l Z.1 hω).mp cv
  have qX := hj.1.1.input_mem_of_pairMember image
  obtain ⟨_,wX⟩ := flatq.inverse_rank_l J Z hω.1 hV qX
  obtain ⟨_,vX⟩ := flatw.inverse_rank_l J Z hω.1 hV wX
  obtain ⟨_,pX⟩ := flatv.inverse_rank_l J Z hω.1 hV vX
  obtain ⟨w',_,jw⟩ := hj.1.1.2.2 w wX
  obtain ⟨v',_,jv⟩ := hj.1.1.2.2 v vX
  obtain ⟨p',_,jp⟩ := hj.1.1.2.2 p pX
  have jz := fix z (sc_num_natural_l J Z hω hnum)
  have jb := fix b hb
  have E : Spred_emb_d J ω X B X B j := ⟨c,R,d,S,hX,hY,hj⟩
  have codeq := (fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E ht jw image).mp flatq)
  have codew := (fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E jz jv jw).mp flatw)
  have codev := (fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E jb jp jv).mp flatv)
  refine ⟨z,p',n,F,k,⟨w',v',codeq,codew,codev⟩,hnum,hA,hB,hb,
    rec.function_l J Z hj.1.1 hf,?_⟩
  exact prefix_image Z hω hV hωX E fix hf rec hpref jp
end PrefixTransport

#print axioms prefix_image
#print axioms formula_read_image

set_predicate TagsDistinct_d / tagsdistinct_m (pos neg mt nt) in M :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(pos,neg) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(pos,mt) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(pos,nt) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(neg,mt) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(neg,nt) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(mt,nt)⟫

set_predicate Valid_d / valid_m (ω X pos neg mt nt q) in M using I :=
  ⟪(∃ a b f t, FormulaRead_d(ω,X,q,a,b,f,t) ∧
      (Formula.satisfies_extensionalEq_iff_eq(t,pos) ∨ Formula.satisfies_extensionalEq_iff_eq(t,neg))) ∨
    (∃ l∈X, ∃ r∈X, DirectCode_d(q,mt,l,r)) ∨
    (∃ l∈X, ∃ r∈X, DirectCode_d(q,nt,l,r))⟫

theorem recode_assoc (hE : Extensional M) {f j g' g f' u v : M.Domain}
    (hg : Fseq_recode_d I g' j g) (hf' : Fseq_recode_d I j f f')
    (hu : Fseq_recode_d I g f u) (hv : Fseq_recode_d I g' f' v) : u=v := by
  apply hu.1.eq_of_pairMember_iff hE hv.1
  intro i x
  constructor
  · intro hi
    obtain ⟨y,hfy,hgy⟩ := (hu.2 i x).mp hi
    obtain ⟨z,hjz,hgz⟩ := (hg.2 y x).mp hgy
    exact (hv.2 i x).mpr ⟨z,(hf'.2 i z).mpr ⟨y,hfy,hjz⟩,hgz⟩
  · intro hi
    obtain ⟨z,hfz,hgz⟩ := (hv.2 i x).mp hi
    obtain ⟨y,hfy,hjz⟩ := (hf'.2 i z).mp hfz
    exact (hu.2 i x).mpr ⟨y,hfy,(hg.2 y x).mpr ⟨z,hjz,hgz⟩⟩

theorem pure_mem_constraint {ω X c g pos neg mt nt q l r x y : M.Domain}
    (tags : TagsDistinct_d pos neg mt nt)
    (gfun : M.IsSetFunction I g)
    (code : DirectCode_d I q mt l r)
    (hx : M.PairMember I l x g) (hy : M.PairMember I r y g) :
    ConstraintSat_d I ω X c g pos neg mt nt q ↔ M.mem x y := by
  constructor
  · rintro (⟨a,b,f,t,h,rd,_,hs⟩|⟨l',r',x',y',cd,hx',hy',hm⟩|⟨l',r',x',y',cd,_,_,_⟩)
    · have e := formula_direct_tag I rd code
      rcases hs with ⟨eq,_⟩|⟨eq,_⟩
      · exact (tags.2.1 (eq.symm.trans e)).elim
      · exact (tags.2.2.2.1 (eq.symm.trans e)).elim
    · obtain ⟨_,hl,hr⟩ := directcode_unique I cd code
      subst l'; subst r'
      have ex := gfun.2 l x' x hx' hx
      have ey := gfun.2 r y' y hy' hy
      exact ex ▸ ey ▸ hm
    · exact (tags.2.2.2.2.2 (directcode_unique I code cd).1).elim
  · intro h; exact Or.inr (Or.inl ⟨l,r,x,y,code,hx,hy,h⟩)

theorem pure_ne_constraint {ω X c g pos neg mt nt q l r x y : M.Domain}
    (tags : TagsDistinct_d pos neg mt nt)
    (gfun : M.IsSetFunction I g)
    (code : DirectCode_d I q nt l r)
    (hx : M.PairMember I l x g) (hy : M.PairMember I r y g) :
    ConstraintSat_d I ω X c g pos neg mt nt q ↔ x≠y := by
  constructor
  · rintro (⟨a,b,f,t,h,rd,_,hs⟩|⟨l',r',x',y',cd,_,_,_⟩|⟨l',r',x',y',cd,hx',hy',hn⟩)
    · have e := formula_direct_tag I rd code
      rcases hs with ⟨eq,_⟩|⟨eq,_⟩
      · exact (tags.2.2.1 (eq.symm.trans e)).elim
      · exact (tags.2.2.2.2.1 (eq.symm.trans e)).elim
    · exact (tags.2.2.2.2.2 (directcode_unique I cd code).1).elim
    · obtain ⟨_,hl,hr⟩ := directcode_unique I cd code
      subst l'; subst r'
      have ex := gfun.2 l x' x hx' hx
      have ey := gfun.2 r y' y hy' hy
      exact ex ▸ ey ▸ hn
  · intro h; exact Or.inr (Or.inr ⟨l,r,x,y,code,hx,hy,h⟩)

section Pullback
variable (Z : M.Models ZF)
local_alias "J" => fp_interpretation_l (ZF.models_kpi_l Z)

/-- Direct atomic constraints also move under the actual rank embedding. -/
theorem direct_image {ω ν X B j q q' t l r : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d J ω X B X B j)
    (ht : M.PairMember J t t j)
    (image : M.PairMember J q q' j) (code : DirectCode_d J q t l r) :
    ∃ l' r', DirectCode_d J q' t l' r' ∧
      M.PairMember J l l' j ∧ M.PairMember J r r' j := by
  obtain ⟨c,R,d,S,hX,hY,hj⟩ := emb
  obtain ⟨p,cq,cp⟩ := code
  have fq := (fp_fixed_l Z.1 hω).mp cq
  have fp := (fp_fixed_l Z.1 hω).mp cp
  obtain ⟨_,pX⟩ := fq.inverse_rank_l J Z hω.1 hV (hj.1.1.input_mem_of_pairMember image)
  obtain ⟨lX,rX⟩ := fp.inverse_rank_l J Z hω.1 hV pX
  obtain ⟨p',_,jp⟩ := hj.1.1.2.2 p pX
  obtain ⟨l',_,jl⟩ := hj.1.1.2.2 l lX
  obtain ⟨r',_,jr⟩ := hj.1.1.2.2 r rX
  have E : Spred_emb_d J ω X B X B j := ⟨c,R,d,S,hX,hY,hj⟩
  exact ⟨l',r',⟨p',(fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E ht jp image).mp fq),
    (fp_fixed_l Z.1 hω).mpr ((ue_embed_flat_pair J Z hω hV hωX E jl jr jp).mp fp)⟩,jl,jr⟩

/-- Actual constant expansion pullback. No assertion that the ambient
native formula is preserved under an arbitrary external relabelling is
used: the finite prefix transport and the two internal compositions
supply the equality of evaluated assignments. -/
theorem constraint_pullback {ω ν X B j c R g g' pos neg mt nt q q' : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d J ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d J ω X B X B j)
    (fix : ∀ n, M.mem n ω → M.PairMember J n n j)
    (hpfix : M.PairMember J pos pos j) (hnfix : M.PairMember J neg neg j)
    (hmfix : M.PairMember J mt mt j) (htfix : M.PairMember J nt nt j)
    (tags : TagsDistinct_d pos neg mt nt)
    (hM : Smdl_d J c X R)
    (hg' : M.IsSetFunctionFromTo J g' X X)
    (rec : Fseq_recode_d J g' j g)
    (image : M.PairMember J q q' j)
    (valid : Valid_d J ω X pos neg mt nt q)
    (hs : ConstraintSat_d J ω X c g' pos neg mt nt q') :
    ConstraintSat_d J ω X c g pos neg mt nt q := by
  obtain ⟨c₀,R₀,d₀,S₀,hX,hY,hj⟩ := emb
  have hg := rec.function_l J Z hg' hj.1.1
  have E : Spred_emb_d J ω X B X B j := ⟨c₀,R₀,d₀,S₀,hX,hY,hj⟩
  rcases valid with ⟨a,b,f,t,rd,hsign⟩|⟨l,hl,r,hr,cd⟩|⟨l,hl,r,hr,cd⟩
  · have tfix : M.PairMember J t t j := hsign.elim (fun e => e.symm ▸ hpfix) (fun e => e.symm ▸ hnfix)
    have tm : t ≠ mt := hsign.elim (fun e => e.symm ▸ tags.2.1) (fun e => e.symm ▸ tags.2.2.2.1)
    have tn : t ≠ nt := hsign.elim (fun e => e.symm ▸ tags.2.2.1) (fun e => e.symm ▸ tags.2.2.2.2.1)
    obtain ⟨z,p,n,F,r,cd,hnum,hA,hB,hbw,hf,hpref⟩ := rd
    have rd0 : FormulaRead_d J ω X q a b f t := ⟨z,p,n,F,r,cd,hnum,hA,hB,hbw,hf,hpref⟩
    obtain ⟨f',hf',recode⟩ := ZF.fseq_compose_l J Z hj.1.1 hf
    have rdf := formula_read_image Z hω hV hωX E fix tfix image rd0 recode
    obtain ⟨v,hv,rv⟩ := ZF.fseq_compose_l J Z hg hf
    obtain ⟨v',hv',rv'⟩ := ZF.fseq_compose_l J Z hg' hf'
    have eq := recode_assoc J Z.1 rec recode rv rv'
    have htruth := (pure_signed_constraint J Z hω hM hg' tm tn rdf rv').mp hs
    exact (pure_signed_constraint J Z hω hM hg tm tn rd0 rv).mpr (eq.symm ▸ htruth)
  · obtain ⟨l',r',cd',jl,jr⟩ := direct_image Z hω hV hωX E hmfix image cd
    obtain ⟨x,_,hx⟩ := hg'.2.2 l' (hj.1.1.output_mem_of_pairMember jl)
    obtain ⟨y,_,hy⟩ := hg'.2.2 r' (hj.1.1.output_mem_of_pairMember jr)
    exact (pure_mem_constraint J tags hg.1 cd ((rec.2 l x).mpr ⟨l',jl,hx⟩) ((rec.2 r y).mpr ⟨r',jr,hy⟩)).mpr
      ((pure_mem_constraint J tags hg'.1 cd' hx hy).mp hs)
  · obtain ⟨l',r',cd',jl,jr⟩ := direct_image Z hω hV hωX E htfix image cd
    obtain ⟨x,_,hx⟩ := hg'.2.2 l' (hj.1.1.output_mem_of_pairMember jl)
    obtain ⟨y,_,hy⟩ := hg'.2.2 r' (hj.1.1.output_mem_of_pairMember jr)
    exact (pure_ne_constraint J tags hg.1 cd ((rec.2 l x).mpr ⟨l',jl,hx⟩) ((rec.2 r y).mpr ⟨r',jr,hy⟩)).mpr
      ((pure_ne_constraint J tags hg'.1 cd' hx hy).mp hs)

end Pullback

#print axioms constraint_pullback
end UltraNative
