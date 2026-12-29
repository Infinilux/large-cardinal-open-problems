import KM7Average
import KM7ExactList
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! The generalized (DC) version uses internal countability, not Lean's
external notion of countable types. This module proves the ordinal-image,
DC countable-union, cocountable averaging and conditional exact-list
parts of the co-small argument in the original addendum. Adapted from
the collaborator's KM7Amorphous, KM7Average and KM7ExactList proofs.
The actual DC symmetric model and comparison tower are not yet proved. -/
namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def Small (ω E : M.Domain) : Prop := M.CardinalLessOrEqual I E ω

def Almost (ω B : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ E, Small Z ω E ∧ ∀ u, M.mem u B → ¬ M.mem u E → P u

def Amorphous (ω B : M.Domain) : Prop :=
  ¬ Small Z ω B ∧ ∀ A, M.MemberSubset A B →
    Small Z ω A ∨ Almost Z ω B (fun u => M.mem u A)

variable {ω B : M.Domain}
include Z

theoremₛ smallSubset {A D : M.Domain} (s : Small Z ω A) (sub : M.MemberSubset D A) : Small Z ω D := by
  obtain ⟨f,hf⟩ := s
  obtain ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I sub
  exact ZF.exists_compositionInjection Z I hg hf

theoremₛ Almost.hit {P : M.Domain → Prop} (am : Amorphous Z ω B) (a : Almost Z ω B P) : ∃ u, M.mem u B ∧ P u := by
  obtain ⟨E,ef,good⟩ := a
  apply Classical.byContradiction
  intro no
  exact am.1 (smallSubset Z ef (fun u hu => Classical.byContradiction (fun hn => no ⟨u,hu,good u hu hn⟩)))

theoremₛ Almost.inter {P Q : M.Domain → Prop} (hw : M.IsOmega ω)
    (a : Almost Z ω B P) (b : Almost Z ω B Q) : Almost Z ω B (fun u => P u ∧ Q u) := by
  obtain ⟨E,ef,he⟩ := a
  obtain ⟨F,ff,hf⟩ := b
  obtainₛ G,hG := ⟪E ∪ F⟫
  exact ⟨G,ZF.countable_union_two_l I Z hw ef ff hG,fun u hu ng =>
    ⟨he u hu (fun h => ng ((hG u).mpr (.inl h))),hf u hu (fun h => ng ((hG u).mpr (.inr h)))⟩⟩

theoremₛ Almost.mono {P Q : M.Domain → Prop} (a : Almost Z ω B P)
    (imp : ∀ u, M.mem u B → P u → Q u) : Almost Z ω B Q := by
  obtain ⟨E,ef,he⟩ := a
  exact ⟨E,ef,fun u hu hn => imp u hu (he u hu hn)⟩

theoremₛ Almost.ofAll {P : M.Domain → Prop} (hw : M.IsOmega ω)
    (h : ∀ u, M.mem u B → P u) : Almost Z ω B P := by
  obtainₛ E,he := ⟪∅[M]⟫
  exact ⟨E,ZF.finite_countable_l I Z hw (ZF.finite_empty_l I Z hw he),fun u hu _ => h u hu⟩

theoremₛ Almost.large {D : M.Domain} (am : Amorphous Z ω B) (hw : M.IsOmega ω)
    (h : Almost Z ω B (fun u => M.mem u D)) : ¬ Small Z ω D := by
  intro d
  have a : Almost Z ω B (fun u => ¬ M.mem u D) := ⟨D,d,fun _ _ p => p⟩
  obtain ⟨_,_,x,y⟩ := Almost.hit Z am (Almost.inter Z hw h a)
  exact y x

/-- Every uncountable well-orderable set splits into two disjoint internally
uncountable subsets, using ZF cardinal multiplication, without choice. -/
theoremₛ splitUncountable {δ R : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal δ)
    (bound : M.CardinalLessOrEqual I R δ) (large : ¬ Small Z ω R) :
    ∃ E F, M.MemberSubset E R ∧ M.MemberSubset F R ∧ ¬ Small Z ω E ∧ ¬ Small Z ω F ∧
      ∀ x, M.mem x E → ¬ M.mem x F := by
  obtain ⟨η,g,card,gb⟩ := ZF.bounded_cardinal_l I Z ord bound
  have nonη : ¬ Small Z ω η := by
    intro h
    obtain ⟨i,ib⟩ := ZF.exists_inverseBijection Z I gb
    obtain ⟨j,ji⟩ := h
    exact large (ZF.exists_compositionInjection Z I ib.1 ji)
  have ωη : M.MemberSubset ω η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) card.1 with eq|lt|gt
    · exact eq ▸ fun _ h => h
    · exact card.1.transitive ω lt
    · exact (nonη (ZF.exists_inclusionInjection Z I ((hw.isOrdinal (ZF.modelsKP Z)).transitive η gt))).elim
  have ic : M.IsInfiniteCardinal I ω η := ⟨card,ZF.exists_inclusionInjection Z I ωη⟩
  obtainₛ W,hW := ⟪η × η⟫ using I
  obtain ⟨h,hh⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z I
    ⟨card,Structure.Equinumerous.refl Z I η⟩ hW
    (ZF.infiniteCardinal_selfMultiplication Z I hw (ZF.omega_cardinal_l I Z hw) ic)
  obtain ⟨j,inj⟩ := ZF.exists_compositionInjection Z I hh gb.1
  obtain ⟨a,_,aω⟩ := hw.1.1
  obtain ⟨b,succ,bω⟩ := hw.1.2 a aω
  have ne : a ≠ b := fun e => KP.mem_irrefl_d (ZF.modelsKP Z) a (e.symm ▸ succ.predecessor_mem)
  have slice (i : M.Domain) (hi : M.mem i η) : ∃ E, M.MemberSubset E R ∧ M.CardinalLessOrEqual I η E ∧
      ∀ x, M.mem x E ↔ ∃ α p, M.mem α η ∧ M.mem p W ∧ KPair_d M p α i ∧ M.PairMember I p x j := by
    obtainₛ E,hE,f,ff,read := ⟪α ∈ η ↦ x | ∃ p ∈ W, KPair_d(p,α,i) ∧ ⟨p,x⟩[_] ∈ j⟫ using I
    case total =>
      intro α hα
      obtain ⟨p,hp⟩ := I.total α i
      have pw := (hW p).mpr ⟨α,hα,i,hi,hp⟩
      obtain ⟨x,_,px⟩ := inj.1.2.2 p pw
      exact ⟨x,p,pw,hp,px⟩
    case unique =>
      intro α _ x y hx hy
      obtain ⟨p,_,hp,px⟩ := hx
      obtain ⟨q,_,hq,qy⟩ := hy
      have eq := kpair_unique_l M Z.1 hp hq
      subst q
      exact inj.1.1.2 p x y px qy
    refine ⟨E,?_,⟨f,ff,?_⟩,fun x => (hE x).trans ⟨fun ⟨α,hα,p,hp,tag,px⟩ => ⟨α,p,hα,hp,tag,px⟩,fun ⟨α,p,hα,hp,tag,px⟩ => ⟨α,hα,p,hp,tag,px⟩⟩⟩
    · intro x hx
      obtain ⟨α,_,p,_,_,px⟩ := (hE x).mp hx
      exact inj.1.output_mem_of_pairMember px
    · intro α β x ax bx
      obtain ⟨p,_,hp,px⟩ := ((read α x).mp ax).2
      obtain ⟨q,_,hq,qx⟩ := ((read β x).mp bx).2
      have eq := inj.2 p q x px qx
      subst q
      exact (kpair_injective_l M hp hq).1
  obtain ⟨E,er,ei,eRead⟩ := slice a (ωη a aω)
  obtain ⟨F,fr,fi,fRead⟩ := slice b (ωη b bω)
  have uncount {A : M.Domain} (inj : M.CardinalLessOrEqual I η A) : ¬ Small Z ω A := by
    intro h
    obtain ⟨f,hf⟩ := inj
    obtain ⟨g,hg⟩ := h
    exact nonη (ZF.exists_compositionInjection Z I hf hg)
  refine ⟨E,F,er,fr,uncount ei,uncount fi,?_⟩
  intro x ex fx
  obtain ⟨α,p,_,_,pa,px⟩ := (eRead x).mp ex
  obtain ⟨β,q,_,_,qb,qx⟩ := (fRead x).mp fx
  have eq := inj.2 p q x px qx
  subst q
  exact ne (kpair_injective_l M pa qb).2

/-- Every ordinal-valued function on a subset of a countably amorphous
set has an internally countable range. This needs no choice at all. -/
theoremₛ smallOrdinalRange {D R δ f : M.Domain} (hw : M.IsOmega ω)
    (am : Amorphous Z ω B) (sub : M.MemberSubset D B) (ord : M.IsOrdinal δ)
    (bound : M.MemberSubset R δ) (fn : M.IsSetFunctionFromTo I f D R)
    (on : M.IsSetSurjectiveOnto I f D R) : Small Z ω R := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨E,F,er,fr,ne,nf,dis⟩ := splitUncountable Z hw ord (ZF.exists_inclusionInjection Z I bound) no
  have preImage (A C : M.Domain) (ar : M.MemberSubset A R)
      (spec : ∀ x, M.mem x C ↔ M.mem x D ∧ ∃ y, M.mem y A ∧ M.PairMember I x y f)
      (small : Small Z ω C) : Small Z ω A := by
    obtainₛ g,hg := ⟪f ↾ C⟫ using I
    have gf := hg.isSetFunctionFromTo fn (fun x hx => ((spec x).mp hx).1)
    have ga : M.IsSetFunctionFromTo I g C A := by
      refine ⟨gf.1,gf.2.1,?_⟩
      intro x hx
      obtain ⟨_,y,ya,xy⟩ := (spec x).mp hx
      exact ⟨y,ya,(hg.2 x y).mpr ⟨hx,xy⟩⟩
    have onto : M.IsSetSurjectiveOnto I g C A := by
      intro y ya
      obtain ⟨x,xd,xy⟩ := on y (ar y ya)
      exact ⟨x,(spec x).mpr ⟨xd,y,ya,xy⟩,(hg.2 x y).mpr ⟨(spec x).mpr ⟨xd,y,ya,xy⟩,xy⟩⟩
    exact ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) small ga onto
  obtainₛ C,hC := ⟪x ∈ D | ∃ y ∈ E, ⟨x,y⟩[_] ∈ f⟫ using I
  rcases am.2 C (fun x hx => sub x ((hC x).mp hx).1) with small|⟨T,tSmall,big⟩
  · exact ne (preImage E C er hC small)
  · obtainₛ A,hA := ⟪x ∈ D | ∃ y ∈ F, ⟨x,y⟩[_] ∈ f⟫ using I
    have aT : M.MemberSubset A T := by
      intro x hx
      obtain ⟨xd,y,yF,xy⟩ := (hA x).mp hx
      apply Classical.byContradiction
      intro nt
      obtain ⟨_,z,zE,xz⟩ := (hC x).mp (big x (sub x xd) nt)
      exact dis z zE (fn.1.2 x y z xy xz ▸ yF)
    exact nf (preImage F A fr hA (smallSubset Z tSmall aT))

#print axioms splitUncountable
#print axioms smallOrdinalRange
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω : M.Domain}
include Z
/-- Internal countable choice from internal DC. The state contains the next
natural-number index, including nonstandard indices in arbitrary models. -/
theoremₛ dcUniformize (hw : M.IsOmega ω) (dc : Dc_d I ω) {Y F : M.Domain}
    (total : ∀ n, M.mem n ω → ∃ y, M.mem y Y ∧ M.PairMember I n y F) :
    ∃ f, M.IsSetFunctionFromTo I f ω Y ∧ ∀ n y, M.PairMember I n y f → M.PairMember I n y F := by
  obtainₛ P,hP := ⟪ω × Y⟫ using I
  obtainₛ S,hS := ⟪p ∈ P | p ∈ F⟫
  have state p : M.mem p S ↔ ∃ n y, M.mem n ω ∧ M.mem y Y ∧ KPair_d M p n y ∧ M.PairMember I n y F := by
    constructor
    · intro hs
      obtain ⟨hp,hf⟩ := (hS p).mp hs
      obtain ⟨n,hn,y,hy,np⟩ := (hP p).mp hp
      exact ⟨n,y,hn,hy,np,p,np,hf⟩
    · rintro ⟨n,y,hn,hy,np,q,nq,qf⟩
      exact (hS p).mpr ⟨(hP p).mpr ⟨n,hn,y,hy,np⟩,kpair_unique_l M Z.1 np nq ▸ qf⟩
  obtainₛ T,hT := ⟪S × S⟫ using I
  obtainₛ R,hR := ⟪v ∈ T | ∃ p q i j x y, KPair_d(v,p,q) ∧ KPair_d(p,i,x) ∧ KPair_d(q,j,y) ∧ Formula.satisfies_isSuccessor_iff(j,i)⟫
  have edge p q : M.PairMember I p q R ↔ M.mem p S ∧ M.mem q S ∧
      ∃ i j x y, KPair_d M p i x ∧ KPair_d M q j y ∧ M.SuccessorOf j i := by
    constructor
    · rintro ⟨v,tag,vr⟩
      obtain ⟨vt,p',q',i,j,x,y,tag',pi,qj,suc⟩ := (hR v).mp vr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      obtain ⟨p',hp,q',hq,tag'⟩ := (hT v).mp vt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨hp,hq,i,j,x,y,pi,qj,suc⟩
    · rintro ⟨hp,hq,i,j,x,y,pi,qj,suc⟩
      obtain ⟨v,tag⟩ := I.total p q
      exact ⟨v,tag,(hR v).mpr ⟨(hT v).mpr ⟨p,hp,q,hq,tag⟩,p,q,i,j,x,y,tag,pi,qj,suc⟩⟩
  obtain ⟨z,zEmpty,zω⟩ := hw.1.1
  obtain ⟨x,hx,zx⟩ := total z zω
  obtain ⟨start,st⟩ := I.total z x
  have sS := (state start).mpr ⟨z,x,zω,hx,st,zx⟩
  obtain ⟨g,chain⟩ := dc S R start sS (fun p hp => by
    obtain ⟨n,y,hn,hy,np,ny⟩ := (state p).mp hp
    obtain ⟨j,suc,jω⟩ := hw.1.2 n hn
    obtain ⟨a,ha,ja⟩ := total j jω
    obtain ⟨q,jq⟩ := I.total j a
    have qs := (state q).mpr ⟨j,a,jω,ha,jq,ja⟩
    exact ⟨q,qs,(edge p q).mpr ⟨hp,qs,n,j,y,a,np,jq,suc⟩⟩)
  have index : ∀ n, M.mem n ω → ∀ p, M.PairMember I n p g → ∃ y, M.mem y Y ∧ KPair_d M p n y ∧ M.PairMember I n y F := by
    apply hw.induction (fun n => ∀ p, M.PairMember I n p g → ∃ y, M.mem y Y ∧ KPair_d M p n y ∧ M.PairMember I n y F)
    · obtainₛ Q,hQ := ⟪n ∈ ω | ∀ p, ⟨n,p⟩[_] ∈ g → ∃ y ∈ Y, KPair_d(p,n,y) ∧ ⟨n,y⟩[_] ∈ F⟫ using I
      exact ⟨Q,hQ⟩
    · intro z' he p zp
      have eq : z' = z := Z.1.eq_of_same_members z' z (fun x => iff_of_false (he x) (zEmpty x))
      subst z'
      have pe := chain.1.1.2 z p start zp (chain.2.1 z zEmpty)
      exact ⟨x,hx,pe.symm ▸ st,zx⟩
    · intro n hn ih j suc p jp
      obtain ⟨v,_,nv⟩ := chain.1.2.2 n hn
      obtain ⟨y,hy,vn,ny⟩ := ih v nv
      obtain ⟨_,_,i,j',a,c,vi,pj',succ'⟩ := (edge v p).mp (chain.2.2 n j v p suc nv jp)
      obtain ⟨ni,ya⟩ := kpair_injective_l M vn vi
      subst i
      have je := Structure.SuccessorOf.eq Z.1 suc succ'
      subst j'
      obtain ⟨j',c',_,hc,pj'',jc⟩ := (state p).mp (chain.1.output_mem_of_pairMember jp)
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pj' pj''
      exact ⟨c,hc,pj',jc⟩
  obtainₛ (point) f,ff,read := ⟪n ∈ ω ↦ y ∈ Y | ∃ p, ⟨n,p⟩[_] ∈ g ∧ KPair_d(p,n,y)⟫ using I
  case value =>
    intro n hn
    obtain ⟨p,_,np⟩ := chain.1.2.2 n hn
    obtain ⟨y,hy,hp,_⟩ := index n hn p np
    refine ⟨y,hy,⟨p,np,hp⟩,?_⟩
    intro y' hy'
    obtain ⟨q,nq,qy⟩ := hy'
    have pq := chain.1.1.2 n p q np nq
    subst q
    exact (kpair_injective_l M hp qy).2
  refine ⟨f,ff,fun n y ny => ?_⟩
  obtain ⟨p,np,py⟩ := ((read n y).mp ny).2
  obtain ⟨a,ha,pa,na⟩ := index n (ff.input_mem_of_pairMember ny) p np
  exact (kpair_injective_l M pa py).2 ▸ na

#print axioms dcUniformize
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω : M.Domain}
include Z

/-- A countable union of internal countable sets is internally countable
under DC. Every indexing and packing function is a ZF object. -/
theoremₛ dcCountableUnion (hw : M.IsOmega ω) (dc : Dc_d I ω) {A U : M.Domain}
    (hA : Small Z ω A) (hU : M.IsUnionOf U A)
    (hc : ∀ T, M.mem T A → Small Z ω T) : Small Z ω U := by
  classical
  obtain ⟨f,hf⟩ := hA
  obtainₛ P,hP := ⟪U × ω⟫ using I
  obtainₛ K,hK := ⟪𝒫(P)⟫
  obtainₛ V,hV := ⟪ω × K⟫ using I
  obtainₛ R,hR := ⟪p ∈ V | ∃ n j, KPair_d(p,n,j) ∧
    ∀ T ∈ A, ⟨T,n⟩[_] ∈ f → Formula.satisfies_isInjectionFromTo_iff(j,T,ω)⟫ using I
  have read n j : M.PairMember I n j R ↔ M.mem n ω ∧ M.mem j K ∧
      ∀ T, M.mem T A → M.PairMember I T n f → M.IsSetInjectionFromTo I j T ω := by
    constructor
    · rintro ⟨p,hp,pr⟩
      obtain ⟨pv,n',j',tag,h⟩ := (hR p).mp pr
      obtain ⟨n'',hn,j'',hj,tag'⟩ := (hV p).mp pv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp tag
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp tag'
      exact ⟨hn,hj,h⟩
    · rintro ⟨hn,hj,h⟩
      obtain ⟨p,hp⟩ := I.total n j
      exact ⟨p,hp,(hR p).mpr ⟨(hV p).mpr ⟨n,hn,j,hj,hp⟩,n,j,hp,h⟩⟩
  have total n (hn : M.mem n ω) : ∃ j, M.mem j K ∧ M.PairMember I n j R := by
    by_cases hit : ∃ T, M.mem T A ∧ M.PairMember I T n f
    · obtain ⟨T,ta,tn⟩ := hit
      obtain ⟨j,hj⟩ := hc T ta
      have jk : M.mem j K := (hK j).mpr (fun p pj => by
        obtain ⟨a,i,tag⟩ := hj.1.1.1 p pj
        have ai : M.PairMember I a i j := ⟨p,tag,pj⟩
        exact (hP p).mpr ⟨a,(hU a).mpr ⟨T,ta,hj.1.input_mem_of_pairMember ai⟩,i,hj.1.output_mem_of_pairMember ai,tag⟩)
      exact ⟨j,jk,(read n j).mpr ⟨hn,jk,fun T' _ t'n => (hf.2 T T' n tn t'n) ▸ hj⟩⟩
    · obtainₛ j,hj := ⟪∅[M]⟫
      have jk := (hK j).mpr (fun p hp => (hj p hp).elim)
      exact ⟨j,jk,(read n j).mpr ⟨hn,jk,fun T ht h => (hit ⟨T,ht,h⟩).elim⟩⟩
  obtain ⟨g,hg,gr⟩ := dcUniformize Z hw dc total
  have selected {n j T} (tj : M.PairMember I T n f) (ta : M.mem T A) (nj : M.PairMember I n j g) : M.IsSetInjectionFromTo I j T ω :=
    ((read n j).mp (gr n j nj)).2.2 T ta tj
  obtainₛ W,hW := ⟪ω × ω⟫ using I
  obtainₛ (point) H,hH,pack := ⟪x ∈ U ↦ q ∈ W | ∃ n i T j, KPair_d(q,n,i) ∧ T ∈ A ∧ x ∈ T ∧
    ⟨T,n⟩[_] ∈ f ∧ ⟨n,j⟩[_] ∈ g ∧ ⟨x,i⟩[_] ∈ j ∧
    (∀ m ∈ n, ¬ (∃ V ∈ A, x ∈ V ∧ ⟨V,m⟩[_] ∈ f))⟫ using I
  case value =>
    intro x hx
    obtain ⟨T,ta,xt⟩ := (hU x).mp hx
    obtain ⟨n,hn,tn⟩ := hf.1.2.2 T ta
    obtainₛ D,hD := ⟪i ∈ ω | ∃ V ∈ A, x ∈ V ∧ ⟨V,i⟩[_] ∈ f⟫ using I
    obtain ⟨m,hm,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨n,(hD n).mpr ⟨hn,T,ta,xt,tn⟩⟩
    obtain ⟨mw,V,va,xv,vm⟩ := (hD m).mp hm
    have low : ∀ i, M.mem i m → ¬ ∃ V, M.mem V A ∧ M.mem x V ∧ M.PairMember I V i f := by
      intro i im h
      exact min i ((hD i).mpr ⟨(hw.isOrdinal (ZF.modelsKP Z)).transitive m mw i im,h⟩) im
    obtain ⟨j,_,mj⟩ := hg.2.2 m mw
    obtain ⟨i,iw,xi⟩ := (selected vm va mj).1.2.2 x xv
    obtain ⟨q,tag⟩ := I.total m i
    refine ⟨q,(hW q).mpr ⟨m,mw,i,iw,tag⟩,⟨m,i,V,j,tag,va,xv,vm,mj,xi,low⟩,?_⟩
    intro q' h'
    obtain ⟨m',i',V',j',tag',v'a,xv',v'm',m'j',xi',low'⟩ := h'
    have m'w := hf.1.output_mem_of_pairMember v'm'
    rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 mw m'w with eq|lt|gt
    · subst m'
      have ve := hf.2 V V' m vm v'm'
      have je := hg.1.2 m j j' mj m'j'
      subst V'; subst j'
      have ii := (selected vm va mj).1.1.2 x i i' xi xi'
      subst i'
      exact kpair_unique_l M Z.1 tag tag'
    · exact (low' m lt ⟨V,va,xv,vm⟩).elim
    · exact (low m' gt ⟨V',v'a,xv',v'm'⟩).elim
  have packing : M.IsSetInjectionFromTo I H U W := by
    refine ⟨hH,?_⟩
    intro x y q xq yq
    obtain ⟨_,n,i,T,j,tag,ta,xt,tn,nj,xi,_⟩ := (pack x q).mp xq
    obtain ⟨_,m,l,V,e,tag',va,yv,vm,me,yl,_⟩ := (pack y q).mp yq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    have TV := hf.2 T V n tn vm
    subst V
    have je := hg.1.2 n j e nj me
    subst e
    exact (selected tn ta nj).2 x y i xi yl
  obtainₛ id, idf := ⟪idₛ(ω)⟫ using I
  obtain ⟨q,hq⟩ := ZF.countable_product_l I Z hw ⟨id,idf.1⟩ ⟨id,idf.1⟩ hW
  exact ZF.exists_compositionInjection Z I packing hq

#print axioms dcCountableUnion
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω B : M.Domain}
include Z
/-! The countably-amorphous version of the ordinal pigeonhole lemma takes
least values internally; DC is used exactly for a union of countably many
small fibers. -/
theoremₛ ordinalPigeon {D δ Q}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (am : Amorphous Z ω B)
    (sub : M.MemberSubset D B) (inf : ¬ Small Z ω D) (ord : M.IsOrdinal δ)
    (total : ∀ x, M.mem x D → ∃ i, M.mem i δ ∧ M.PairMember I x i Q) :
    ∃ i, M.mem i δ ∧ Almost Z ω B (fun x => M.mem x D ∧ M.PairMember I x i Q) := by
  classical
  obtainₛ (point) f,fn,fr := ⟪x ∈ D ↦ i ∈ δ |
    i ∈ δ ∧ ⟨x,i⟩[_] ∈ Q ∧ ∀ j ∈ i, ¬ ⟨x,j⟩[_] ∈ Q⟫ using I
  case total =>
    intro x hx
    obtainₛ T,ht := ⟪i ∈ δ | ⟨x,i⟩[_] ∈ Q⟫ using I
    obtain ⟨i,hit,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ((total x hx).imp (fun i h => (ht i).mpr h))
    obtain ⟨hi,xi⟩ := (ht i).mp hit
    have low : ∀ j, M.mem j i → ¬ M.PairMember I x j Q := fun j hj xj =>
      min j ((ht j).mpr ⟨ord.transitive i hi j hj,xj⟩) hj
    exact ⟨i,hi,xi,low⟩
  case unique =>
    intro x _ i j p h
    obtain ⟨hi,xi,low⟩ := p
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord.mem hi) (ord.mem h.1) with e|e|e
    · exact e
    · exact (h.2.2 i e xi).elim
    · exact (low j e h.2.1).elim
  obtainₛ R,hr := ⟪ranₛ(f)⟫
  have rf : M.IsSetFunctionFromTo I f D R :=
    ⟨fn.1,fn.2.1,fun x hx => (fn.2.2 x hx).imp fun i h => ⟨(hr i).mpr ⟨x,h.2⟩,h.2⟩⟩
  have on : M.IsSetSurjectiveOnto I f D R := fun i hi =>
    ((hr i).mp hi).imp fun _ h => ⟨fn.input_mem_of_pairMember h,h⟩
  have rs : M.MemberSubset R δ := fun i hi =>
    ((hr i).mp hi).elim fun _ h => fn.output_mem_of_pairMember h
  have fin := smallOrdinalRange Z hw am sub ord rs rf on
  obtainₛ F,hF,g,gg,gr := ⟪i ∈ R ↦ V | ∀ x, x ∈ V ↔ x ∈ D ∧ ⟨x,i⟩[_] ∈ f⟫ using I
  case total =>
    intro i _
    obtainₛ V,hV := ⟪x ∈ D | ⟨x,i⟩[_] ∈ f⟫ using I
    exact ⟨V,hV⟩
  case unique =>
    intro i _ V W v w
    exact Z.1.eq_of_same_members V W (fun x => (v x).trans (w x).symm)
  have ff := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) fin gg (fun V hv => by
    obtain ⟨i,hi,h⟩ := (hF V).mp hv
    exact ⟨i,hi,(gr i V).mpr ⟨hi,h⟩⟩)
  have union : M.IsUnionOf D F := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi,xi⟩ := rf.2.2 x hx
      obtain ⟨V,hv,iv⟩ := gg.2.2 i hi
      exact ⟨V,hv,(((gr i V).mp iv).2 x).mpr ⟨hx,xi⟩⟩
    · rintro ⟨V,hv,xv⟩
      obtain ⟨_,_,v⟩ := (hF V).mp hv
      exact ((v x).mp xv).1
  apply Classical.byContradiction
  intro no
  apply inf
  refine dcCountableUnion Z hw dc ff union ?_
  intro V hv
  obtain ⟨i,hi,v⟩ := (hF V).mp hv
  rcases am.2 V (fun x hx => sub x ((v x).mp hx).1) with h|h
  · exact h
  exact False.elim (no ⟨i,rs i hi,Almost.mono Z h (fun x _ hx =>
    ⟨((v x).mp hx).1,((fr x i).mp ((v x).mp hx).2).2.2.1⟩)⟩)

#print axioms ordinalPigeon
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def IsAverage (ω B κ U : M.Domain) : Prop :=
  ∀ X, M.mem X U ↔ M.MemberSubset X κ ∧ Almost Z ω B (fun u => M.mem X u)

include Z
theoremₛ averageExists (ω B κ : M.Domain) : ∃ U, IsAverage Z ω B κ U := by
  obtainₛ U,hU := ⟪X ∈ 𝒫(κ) | ∃ E, Formula.satisfies_cardinalLessOrEqual_iff(E,ω) ∧ ∀ u ∈ B, u ∉ E → X ∈ u⟫ using I
  exact ⟨U,hU⟩

private theoremₛ relationPigeon {ω B D δ P Q}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (am : Amorphous Z ω B)
    (sub : M.MemberSubset D B) (inf : ¬ Small Z ω D) (ord : M.IsOrdinal δ)
    (pq : M.IsCartesianProduct I P D δ)
    (R : M.Domain → M.Domain → Prop)
    (read : ∀ p, M.mem p Q ↔ M.mem p P ∧ ∃ x, M.mem x D ∧ ∃ i, M.mem i δ ∧ I.Codes p x i ∧ R x i)
    (total : ∀ x, M.mem x D → ∃ i, M.mem i δ ∧ R x i) :
    ∃ i, M.mem i δ ∧ Almost Z ω B (fun x => M.mem x D ∧ R x i) := by
  have all : ∀ x, M.mem x D → ∃ i, M.mem i δ ∧ M.PairMember I x i Q := by
    intro x hx
    obtain ⟨i,hi,r⟩ := total x hx
    obtain ⟨p,hp⟩ := I.total x i
    exact ⟨i,hi,p,hp,(read p).mpr ⟨(pq p).mpr ⟨x,hx,i,hi,hp⟩,x,hx,i,hi,hp,r⟩⟩
  obtain ⟨i,hi,c⟩ := ordinalPigeon Z hw dc am sub inf ord all
  refine ⟨i,hi,Almost.mono Z c ?_⟩
  rintro x _ ⟨hx,p,pi,pq'⟩
  obtain ⟨_,y,_,j,_,pj,r⟩ := (read p).mp pq'
  obtain ⟨rfl,rfl⟩ := I.injective pi pj
  exact ⟨hx,r⟩

variable {ω B κ U : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω) (am : Amorphous Z ω B)
  (members : ∀ u, M.mem u B → Nm_measure_d κ u) (avg : IsAverage Z ω B κ U)
include hw dc am members avg

omit dc in
theoremₛ averageUltra : Maximal_d (ℳ := M) κ U := by
  have up : IsFilter_d (ℳ := M) κ U := by
    refine ⟨fun X hx => ((avg X).mp hx).1,
      (avg κ).mpr ⟨fun _ h => h, Almost.ofAll Z hw (fun u hu => (members u hu).ultra.1.2.1)⟩,?_,?_⟩
    · intro X Y hx xy yk
      exact (avg Y).mpr ⟨yk,Almost.mono Z ((avg X).mp hx).2
        (fun u hu xu => (members u hu).ultra.1.2.2.1 X Y xu xy yk)⟩
    · intro X Y hx hy
      obtainₛ L,hl := ⟪x ∈ X | x ∈ Y⟫
      have lx : M.MemberSubset L X := fun x h => ((hl x).mp h).1
      refine ⟨L,(avg L).mpr ⟨fun x h => ((avg X).mp hx).1 x (lx x h),?_⟩,
        lx,fun x h => ((hl x).mp h).2⟩
      exact Almost.mono Z (Almost.inter Z hw ((avg X).mp hx).2 ((avg Y).mp hy).2)
        (fun u hu h => inter_mem_d (members u hu).ultra.1 h.1 h.2 hl)
  have prop : Proper_d (ℳ := M) U := by
    intro X hx
    obtain ⟨u,hu,xu⟩ := Almost.hit Z am ((avg X).mp hx).2
    exact (members u hu).ultra.2.1 X xu
  apply maximal_of_decides_d (ZF.modelsKP Z) up prop
  intro X Y xk comp
  obtainₛ D,hd := ⟪u ∈ B | X ∈ u⟫
  rcases am.2 D (fun u h => ((hd u).mp h).1) with small|big
  · right
    obtainₛ P,hp := ⟪𝒫(κ)⟫
    refine (avg Y).mpr ⟨fun x h => ((comp x).mp h).1,D,small,fun u hu hn => ?_⟩
    exact (maximal_decides_d (ZF.modelsKP Z) hp (members u hu).ultra xk comp).resolve_left
      (fun h => hn ((hd u).mpr ⟨hu,h⟩))
  · exact .inl ((avg X).mpr ⟨xk, Almost.mono Z big (fun u _ h => ((hd u).mp h).2)⟩)

omit hw dc in
theoremₛ averageNonprincipal : Ed_nonprincipal_d U := by
  intro x s one h
  obtain ⟨u,hu,su⟩ := Almost.hit Z am ((avg s).mp h).2
  exact (members u hu).nonprincipal x s one su

/- Cofinite many factors contain every value of the same internal sequence.
If not, choose the first failed coordinate by ordinalPigeon. -/
omit members in
theoremₛ commonSequence (ok : M.IsOrdinal κ) {μ F}
    (lt : M.mem μ κ) (fn : Fn0_d μ U F) :
    Almost Z ω B (fun u => Fn0_d μ u F) := by
  classical
  obtainₛ D,hd := ⟪u ∈ B | ∃ i ∈ μ, ∃ s ∈ U, rd_entry0_sat_l(i,s,F) ∧ s ∉ u⟫
  by_cases fin : Small Z ω D
  · refine ⟨D,fin,fun u hu hn => fn.retarget_l ?_⟩
    intro i s h
    exact Classical.byContradiction (fun ns => hn ((hd u).mpr
      ⟨hu,i,(fn.bound_l h).1,s,(fn.bound_l h).2,h,ns⟩))
  obtainₛ P,hp := ⟪D × μ⟫ using I
  obtainₛ Q,hq := ⟪p ∈ P | ∃ u ∈ D, ∃ i ∈ μ, kpair0_sat_l(p,u,i) ∧
    ∃ s ∈ U, rd_entry0_sat_l(i,s,F) ∧ s ∉ u⟫
  obtain ⟨i,hi,fail⟩ := relationPigeon Z hw dc am (fun u h => ((hd u).mp h).1) fin
    (ok.mem lt) hp (fun u i => ∃ s, M.mem s U ∧ Rd_entry_d i s F ∧ ¬ M.mem s u)
    hq (fun u h => ((hd u).mp h).2)
  obtain ⟨s,hs,si⟩ := fn.2.1 i hi
  obtain ⟨u,_,⟨_,r,hr,ri,rn⟩,su⟩ :=
    Almost.hit Z am (Almost.inter Z hw fail ((avg s).mp hs).2)
  exact (rn (fn.2.2 i hi s hs r hr si ri ▸ su)).elim

theoremₛ averageComplete (ok : M.IsOrdinal κ) : Ed_complete_d κ κ U := by
  intro μ lt F fn
  obtainₛ L,hl := ⟪x ∈ κ | Ed_all_d(μ,U,F,x)⟫
  refine ⟨L,(avg L).mpr ⟨fun x h => ((hl x).mp h).1,?_⟩,hl⟩
  apply Almost.mono Z (commonSequence Z hw dc am avg ok lt fn)
  intro u hu fu
  obtain ⟨R,ru,hr⟩ := (members u hu).complete μ lt F fu
  have eq : L = R := Z.1.eq_of_same_members L R (fun x =>
    (hl x).trans ((and_congr_right fun _ =>
      show Ed_all_d μ U F x ↔ Ed_all_d μ u F x from
        ⟨fun h i hi s _ isf => h i hi s (fn.bound_l isf).2 isf,
          fun h i hi s _ isf => h i hi s (fu.bound_l isf).2 isf⟩).trans (hr x).symm))
  exact eq ▸ ru

theoremₛ averageNormal (ok : M.IsOrdinal κ) : Nm_normal_d κ U := by
  intro A f au fn reg
  obtain ⟨ak,big⟩ := (avg A).mp au
  obtainₛ D,hd := ⟪u ∈ B | A ∈ u⟫
  have inf := Almost.large Z am hw (Almost.mono Z big (Q := fun u => M.mem u D)
    (fun u hu a => (hd u).mpr ⟨hu,a⟩))
  obtainₛ P,hp := ⟪D × κ⟫ using I
  obtainₛ Q,hq := ⟪p ∈ P | ∃ u ∈ D, ∃ i ∈ κ, kpair0_sat_l(p,u,i) ∧
    ∃ Y ∈ u, ∀ x, x ∈ Y ↔ x ∈ A ∧ rd_entry0_sat_l(x,i,f)⟫
  obtain ⟨i,hi,good⟩ := relationPigeon Z hw dc am (fun u h => ((hd u).mp h).1) inf
    ok hp (fun u i => ∃ Y, M.mem Y u ∧ ∀ x, M.mem x Y ↔ M.mem x A ∧ Rd_entry_d x i f)
    hq (fun u h => by
      obtain ⟨ub,ua⟩ := (hd u).mp h
      obtain ⟨i,Y,ki,yu,hy⟩ := (members u ub).normal A f ua fn reg
      exact ⟨i,ki,Y,yu,hy⟩)
  obtainₛ L,hl := ⟪x ∈ A | rd_entry0_sat_l(x,i,f)⟫
  refine ⟨i,L,hi,(avg L).mpr ⟨fun x h => ak x ((hl x).mp h).1,Almost.mono Z good ?_⟩,hl⟩
  rintro u _ ⟨_,Y,yu,hy⟩
  have eq := Z.1.eq_of_same_members L Y (fun x => (hl x).trans (hy x).symm)
  exact eq ▸ yu

theoremₛ cocountableNormalMeasure (ok : M.IsOrdinal κ) : Nm_measure_d κ U :=
  ⟨averageUltra Z hw am members avg,averageNonprincipal Z am members avg,
   averageComplete Z hw dc am members avg ok,averageNormal Z hw dc am members avg ok⟩

#print axioms averageExists
#print axioms cocountableNormalMeasure
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal
universe u v
variable {M : Structure.{u}} {L : Type v} {κ B : M.Domain} {S A : L → M.Domain}
theoremₛ rejects (C : K7.CellOrbit κ B S A) (Z : M.Models ZF) {ω U} (hw : M.IsOmega ω) (am : Amorphous Z ω B)
    (avg : IsAverage Z ω B κ U) (i : L) : ¬ M.mem (S i) U := by
  intro h
  obtainₛ E,he := ⟪∅[M]⟫
  let a := A i
  obtainₛ P,hp := ⟪{a}⟫
  have fin := ZF.finite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw
    (ZF.finite_empty_l (kp_pair_l (ZF.modelsKP Z)) Z hw he)
    (fun x => (hp x).trans (or_iff_right (he x)).symm)
  have outside : Almost Z ω B (fun u => ¬ M.mem u P) := ⟨P,ZF.finite_countable_l (kp_pair_l (ZF.modelsKP Z)) Z hw fin,fun _ _ t => t⟩
  obtain ⟨u,ub,hit,out⟩ := Almost.hit Z am (Almost.inter Z hw ((avg _).mp h).2 outside)
  obtain ⟨j,rfl⟩ := (C.all u).mp ub
  exact out ((hp _).mpr (congrArg A (C.sameCell hit).symm))

theorem extra (C : K7.CellOrbit κ B S A) (Z : M.Models ZF) {ω U} (hw : M.IsOmega ω) (am : Amorphous Z ω B)
    (avg : IsAverage Z ω B κ U) : ¬ M.mem U B := by
  intro h
  obtain ⟨i,rfl⟩ := (C.all U).mp h
  exact rejects C Z hw am avg i (C.hit i)

#print axioms rejects
#print axioms extra
end K7.Countable

namespace K7.Countable
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel LargeCardinal
universe u v
variable {M : Structure.{u}} {L : Type v} {κ B : M.Domain} {S A : L → M.Domain}
theoremₛ exactList (Z : M.Models ZF) {ω} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (am : Amorphous Z ω B) (C : K7.CellOrbit κ B S A)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω)
    (determined : ∀ {U V}, Nm_measure_d κ U → Nm_measure_d κ V →
      (∀ i, M.mem (S i) U ↔ M.mem (S i) V) → U = V) :
    ∃ U D₀, IsAverage Z ω B κ U ∧ Nm_measure_d κ U ∧ ¬ M.mem U B ∧
      (∀ i, ¬ M.mem (S i) U) ∧ (∀ V, M.mem V D₀ ↔ Nm_measure_d κ V) ∧
      (∀ V, M.mem V D₀ ↔ M.mem V B ∨ V = U) ∧ Amorphous Z ω D₀ := by
  classical
  obtain ⟨U,avg⟩ := averageExists Z ω B κ
  have nu := cocountableNormalMeasure Z hw dc am C.measures avg ok
  have avoid := rejects C Z hw am avg
  obtainₛ P,hp := ⟪{U}⟫
  obtainₛ D₀,hd := ⟪B ∪ P⟫
  have read (V) : M.mem V D₀ ↔ M.mem V B ∨ V = U := (hd V).trans (or_congr Iff.rfl (hp V))
  refine ⟨U,D₀,avg,nu,extra C Z hw am avg,avoid,?_,read,?_⟩
  · intro V
    refine (read V).trans ⟨fun h => h.elim (C.measures V) (fun e => e ▸ nu),fun nv => ?_⟩
    by_cases hit : ∃ i, M.mem (S i) V
    · obtain ⟨i,hi⟩ := hit
      have eq := determined nv (C.normal i) (fun j =>
        ⟨fun h => by
          have e : i = j := Classical.byContradiction
            (fun ne => noDisjoint nv hi h (C.disjoint i j ne))
          exact e ▸ C.hit i,
        fun h => C.sameCell h ▸ hi⟩)
      exact .inl ((C.all V).mpr ⟨i,eq.symm⟩)
    · exact .inr (determined nv nu
        (fun i => iff_of_false (fun h => hit ⟨i,h⟩) (avoid i)))
  · let I₀ := kp_pair_l (ZF.modelsKP Z)
    have pSmall : Small Z ω P := by
      obtainₛ O,ho := ⟪∅[M]⟫
      exact ZF.finite_countable_l I₀ Z hw (ZF.finite_insert_l I₀ Z hw (ZF.finite_empty_l I₀ Z hw ho)
        (fun x => (hp x).trans (or_iff_right (ho x)).symm))
    refine ⟨fun fin => am.1 (smallSubset Z fin (fun x hx => (read x).mpr (.inl hx))),?_⟩
    intro X sub
    obtainₛ Y,hy := ⟪x ∈ B | x ∈ X⟫
    rcases am.2 Y (fun y h => ((hy y).mp h).1) with fin|⟨E,ef,big⟩
    · obtainₛ R,hr := ⟪Y ∪ P⟫
      have rf := ZF.countable_union_two_l I₀ Z hw fin pSmall hr
      exact .inl (smallSubset Z rf (fun x hx => (hr x).mpr
        (((read x).mp (sub x hx)).imp (fun xb => (hy x).mpr ⟨xb,hx⟩) (hp x).mpr)))
    · obtainₛ R,hr := ⟪E ∪ P⟫
      have rf := ZF.countable_union_two_l I₀ Z hw ef pSmall hr
      refine .inr ⟨R,rf,fun x hx hn => ?_⟩
      have xb := ((hd x).mp hx).resolve_right (fun h => hn ((hr x).mpr (.inr h)))
      exact ((hy x).mp (big x xb (fun h => hn ((hr x).mpr (.inl h))))).2

#print axioms exactList
end K7.Countable
