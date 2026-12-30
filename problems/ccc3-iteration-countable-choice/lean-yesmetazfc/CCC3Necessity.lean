import CCC3AtomicNames

namespace CCC3Native
open YesMetaZFC.SetTheory Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate SingletonDemand_d / demand_m (ω X T x a) in M using Z,I :=
  ⟪∃ n s,kpair_sat_l(x,n,s) ∧ n∈ω ∧ a∈X ∧
    Formula.satisfies_orderedPairMem_iff(n,a,T) ∧
    ∀ b,Formula.satisfies_orderedPairMem_iff(n,b,s) ↔ Formula.satisfies_extensionalEq_iff_eq(b,a)⟫

theorem demand_unique {ω X T x a b : M.Domain}
    (ha : SingletonDemand_d Z ω X T x a) (hb : SingletonDemand_d Z ω X T x b) : a=b := by
  obtain ⟨n,s,hx,hn,hax,hta,hsa⟩ := ha
  obtain ⟨m,t,hy,hm,hbx,htb,hts⟩ := hb
  obtain ⟨rfl,rfl⟩ := I.injective hx hy
  exact (hts a).mp ((hsa a).mpr rfl)

theorem demand_predense {ω X T P C W J L : M.Domain} (hw : M.IsOmega ω)
    (hT : ∀ n,M.mem n ω → ∃ a,M.mem a X ∧ M.PairMember I n a T)
    (hP : ∀ p,M.mem p P ↔ M.mem p ω ∨ p=ω)
    (hC : M.IsCartesianProduct I C ω X)
    (hW : ∀ s,M.mem s W ↔ Section_d Z ω C s)
    (hJ : M.IsCartesianProduct I J P W)
    (hL : ∀ x y,M.PairMember I x y L ↔ M.mem x J ∧ M.mem y J ∧ SectionLe_d Z ω x y) :
    ∃ D,(∀ x,M.mem x D ↔ M.mem x J ∧ ∃ a,SingletonDemand_d Z ω X T x a) ∧ Predense_d Z J L D := by
  obtainₛ D,hD := ⟪x∈J | ∃ a,SingletonDemand_d(ω,X,T,x,a)⟫ using I
  refine ⟨D,hD,fun x hx => ((hD x).mp hx).1,fun x hx => ?_⟩
  obtain ⟨p,hp,s,hs,hxs⟩ := (hJ x).mp hx
  have near : ∃ n,M.mem n ω ∧ (n=p ∨ p=ω) := by
    rcases (hP p).mp hp with h|rfl
    · exact ⟨p,h,.inl rfl⟩
    · obtain ⟨e,_,he⟩ := hw.1.1
      exact ⟨e,he,.inr rfl⟩
  obtain ⟨n,hn,hnp⟩ := near
  obtain ⟨a,ha,hta⟩ := hT n hn
  obtain ⟨t,ht,read⟩ := section_single Z hw hC hn ha
  have htW := (hW t).mpr ht
  have hnP := (hP n).mpr (.inl hn)
  obtain ⟨y,hy⟩ := I.total n t
  have hyJ := (hJ y).mpr ⟨n,hnP,t,htW,hy⟩
  have hyD := (hD y).mpr ⟨hyJ,a,n,t,hy,hn,ha,hta,fun b => (read n b).trans (by simp)⟩
  obtainₛ u,hu := ⟪s ∪ t⟫
  have huW := (hW u).mpr (section_union Z hw ((hW s).mp hs) ht hu)
  obtain ⟨z,hz⟩ := I.total n u
  have hzJ := (hJ z).mpr ⟨n,hnP,u,huW,hz⟩
  refine ⟨y,hyD,z,hzJ,(hL z x).mpr ⟨hzJ,hx,(sectionle_read Z hz hxs).mpr ⟨hnp,.inr ⟨hn,?_⟩⟩⟩,
    (hL z y).mpr ⟨hzJ,hyJ,(sectionle_read Z hz hy).mpr ⟨.inl rfl,.inr ⟨hn,?_⟩⟩⟩⟩
  · intro b ⟨v,hv,hvs⟩
    exact ⟨v,hv,(hu v).mpr (.inl hvs)⟩
  · intro b ⟨v,hv,hvt⟩
    exact ⟨v,hv,(hu v).mpr (.inr hvt)⟩

theorem section_ccc3_choice {ω X P C W J L : M.Domain} (hw : M.IsOmega ω)
    (hP : ∀ p,M.mem p P ↔ M.mem p ω ∨ p=ω)
    (hC : M.IsCartesianProduct I C ω X)
    (hW : ∀ s,M.mem s W ↔ Section_d Z ω C s)
    (hJ : M.IsCartesianProduct I J P W)
    (hL : ∀ x y,M.PairMember I x y L ↔ M.mem x J ∧ M.mem y J ∧ SectionLe_d Z ω x y)
    (hccc : CCC3_d Z ω J L)
    {T : M.Domain} (hT : ∀ n,M.mem n ω → ∃ a,M.mem a X ∧ M.PairMember I n a T) :
    ∃ f,M.IsSetFunctionFromTo I f ω X ∧ ∀ n a,M.PairMember I n a f → M.PairMember I n a T := by
  obtain ⟨D,hD,hd⟩ := demand_predense Z hw hT hP hC hW hJ hL
  obtain ⟨E,hED,ec,he⟩ := hccc D hd
  obtainₛ F,hF,read := ⟪d∈E ↦ a∈X | SingletonDemand_d(ω,X,T,d,a)⟫ using I
  case total => exact fun d hd => ((hD d).mp (hED d hd)).2
  case unique => exact fun d _ a b ha hb => demand_unique Z ha hb
  case bound => exact fun d a hd ha => by obtain ⟨n,s,_,_,hx,_,_⟩ := ha; exact hx
  have has : ∀ n,M.mem n ω → ∃ d,M.mem d E ∧ ∃ a,M.mem a X ∧
      M.PairMember I n a T ∧ M.PairMember I d a F := by
    intro n hn
    obtain ⟨s,hs⟩ := KP.exists_empty K
    have hsW := (hW s).mpr (section_empty Z hw hs)
    have hnP := (hP n).mpr (.inl hn)
    obtain ⟨x,hx⟩ := I.total n s
    have hxJ := (hJ x).mpr ⟨n,hnP,s,hsW,hx⟩
    obtain ⟨d,hd,z,hz,hzx,hzd⟩ := he.2 x hxJ
    obtain ⟨_,a,m,t,hdt,hm,hax,hmT,hsing⟩ := (hD d).mp (hED d hd)
    obtain ⟨p,hp,u,hu,hzu⟩ := (hJ z).mp hz
    have pn := ((sectionle_read Z hzu hx).mp ((hL z x).mp hzx).2.2).1
    have pm := ((sectionle_read Z hzu hdt).mp ((hL z d).mp hzd).2.2).1
    have ne : n≠ω := fun e => KP.mem_irrefl_d K ω (e ▸ hn)
    have me : m≠ω := fun e => KP.mem_irrefl_d K ω (e ▸ hm)
    have eq : n=m := (pn.resolve_right ne).symm.trans (pm.resolve_right me)
    exact ⟨d,hd,a,hax,eq.symm ▸ hmT,(read d a).mpr ⟨hd,m,t,hdt,hm,hax,hmT,hsing⟩⟩
  obtainₛ V,hV := ⟪ω × E⟫ using I
  obtainₛ Avail,hAvail := ⟪v∈V | ∃ n d,kpair_sat_l(v,n,d) ∧ ∃ a,a∈X ∧
    Formula.satisfies_orderedPairMem_iff(n,a,T) ∧ Formula.satisfies_orderedPairMem_iff(d,a,F)⟫ using I
  have rr n d : M.PairMember I n d Avail ↔ M.mem n ω ∧ M.mem d E ∧
      ∃ a,M.mem a X ∧ M.PairMember I n a T ∧ M.PairMember I d a F := by
    constructor
    · rintro ⟨v,hv,ha⟩
      obtain ⟨hvV,n',d',hc,a,hax,hta,hda⟩ := (hAvail v).mp ha
      obtain ⟨n'',hn,d'',hd,h'⟩ := (hV v).mp hvV
      obtain ⟨rfl,rfl⟩ := I.injective hv hc
      obtain ⟨rfl,rfl⟩ := I.injective hv h'
      exact ⟨hn,hd,a,hax,hta,hda⟩
    · rintro ⟨hn,hd,a,hax,hta,hda⟩
      obtain ⟨v,hv⟩ := I.total n d
      exact ⟨v,hv,(hAvail v).mpr ⟨(hV v).mpr ⟨n,hn,d,hd,hv⟩,n,d,hv,a,hax,hta,hda⟩⟩
  exact choice_from_countable_cover Z hw ec has hF.1.2 Avail rr

end CCC3Native
