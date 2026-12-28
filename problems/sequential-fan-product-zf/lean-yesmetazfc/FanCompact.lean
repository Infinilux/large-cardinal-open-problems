import RussellRanges

namespace SequentialFan
open YesMetaZFC.SetTheory InnerModel Definitional.Project Descriptive Topology Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate Increasing_d / increasing_m (e ω) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(e,ω,ω) ∧
    ∀ i j a b, i∈j → Formula.satisfies_orderedPairMem_iff(i,a,e) →
      Formula.satisfies_orderedPairMem_iff(j,b,e) → a∈b⟫
set_predicate Subseq_d / subseq_m (ω f g) in M using Z,I :=
  ⟪∃ e, Increasing_d(e,ω) ∧ ∀ i y, Formula.satisfies_orderedPairMem_iff(i,y,g) ↔
      i∈ω ∧ ∃ j, Formula.satisfies_orderedPairMem_iff(i,j,e) ∧ Formula.satisfies_orderedPairMem_iff(j,y,f)⟫
set_predicate SeqCompactOn_d / seqCompactOn_m (ω S τ) in M using Z,I :=
  ⟪∀ f, Formula.satisfies_isFunctionFromTo_iff(f,ω,S) →
      ∃ g, Formula.satisfies_isFunctionFromTo_iff(g,ω,S) ∧ Subseq_d(ω,f,g) ∧
        ∃ x∈S, Conv_d(ω,τ,g,x)⟫
set_predicate LocSeqCompact_d / locSeqCompact_m (ω X τ) in M using Z,I :=
  ⟪∀ x∈X, ∀ V∈τ, x∈V → ∃ U∈τ, ∃ C,
      x∈U ∧ C⊆V ∧ Tp_closed_d(X,τ,C) ∧ U⊆C ∧
      (∀ z∈C, ∀ W∈τ, z∈W → ∃ y∈U, y∈W) ∧ SeqCompactOn_d(ω,C,τ)⟫
/-- Strictly increasing internal enumeration of an infinite index set, and its actual subsequence. -/
theorem subseq_on {ω X J f : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω X) (hJ : M.MemberSubset J ω)
    (hinf : ¬ Finite_d I ω J) :
    ∃ g e, M.IsSetFunctionFromTo I g ω X ∧ Subseq_d Z ω f g ∧
      M.IsSetBijectionFromTo I e ω J ∧
      (∀ i y, M.PairMember I i y g ↔ M.mem i ω ∧ ∃ j, M.PairMember I i j e ∧ M.PairMember I j y f) := by
  obtain ⟨e,he,inc⟩ := sp_increasing_enum_l I Z hw hJ hinf
  have ee : M.IsSetFunctionFromTo I e ω ω := ⟨he.1.1.1,he.1.1.2.1,fun i hi => (he.1.1.2.2 i hi).imp
    (fun j hj => ⟨hJ j hj.1,hj.2⟩)⟩
  obtainₛ g,hg,read := ⟪f ∘ e⟫ via ee,hf
  exact ⟨g,e,hg,⟨e,⟨ee,inc⟩,read⟩,he,read⟩

theorem const_conv {ω X τ g x : M.Domain} (hw : M.IsOmega ω)
    (_hf : M.IsSetFunctionFromTo I g ω X)
    (hc : ∀ i y, M.PairMember I i y g → y=x) : Conv_d Z ω τ g x := by
  intro U hU hx
  obtain ⟨e,_,he⟩ := hw.1.1
  exact ⟨e,he,fun k hk _ y hy => hc k y hy ▸ hx⟩

/-- Restriction of a sequence to an infinite fibre supplies a constant subsequence. -/
theorem subseq_constant {ω X τ f x J : M.Domain} (hw : M.IsOmega ω)
    (hf : M.IsSetFunctionFromTo I f ω X)
    (hJ : ∀ j, M.mem j J ↔ M.mem j ω ∧ M.PairMember I j x f)
    (hinf : ¬ Finite_d I ω J) :
    ∃ g, M.IsSetFunctionFromTo I g ω X ∧ Subseq_d Z ω f g ∧ M.mem x X ∧ Conv_d Z ω τ g x := by
  obtain ⟨g,e,hg,hs,he,read⟩ := subseq_on Z hw hf (fun j hj => ((hJ j).mp hj).1) hinf
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨j,hj,hzj⟩ := he.1.1.2.2 z hz
  refine ⟨g,hg,hs,hf.output_mem_of_pairMember ((hJ j).mp hj).2,const_conv Z hw hg ?_⟩
  intro i y hiy
  obtain ⟨_,k,hik,hky⟩ := (read i y).mp hiy
  exact hf.1.2 k y x hky ((hJ k).mp (he.1.1.output_mem_of_pairMember hik)).2

/-- If every fibre of a sequence's level function is finite, the levels
eventually exceed any prescribed natural number. -/
theorem levels_escape {ω g : M.Domain} (hw : M.IsOmega ω)
    (hg : M.IsSetFunctionFromTo I g ω ω)
    (finite : ∀ n V, M.mem n ω → Fibre_d Z g n V → Finite_d I ω V) :
    ∀ m, M.mem m ω → ∃ j, M.mem j ω ∧ ∀ i, M.mem i ω → M.mem j i →
      ∀ n, M.PairMember I i n g → M.mem m n := by
  intro m hm
  obtain ⟨s,hs,hsω⟩ := hw.1.2 m hm
  obtainₛ J,hJ := ⟪i∈ω | ∃ n∈s, Formula.satisfies_orderedPairMem_iff(i,n,g)⟫ using I
  obtainₛ r,hr := ⟪g ↾ J⟫ using I
  have rr := hr.isSetFunctionFromTo hg (fun i hi => ((hJ i).mp hi).1)
  have rS : M.IsSetFunctionFromTo I r J s := ⟨rr.1,rr.2.1,fun i hi => by
    obtain ⟨_,n,hn,hin⟩ := (hJ i).mp hi
    exact ⟨n,hn,(hr.2 i n).mpr ⟨hi,hin⟩⟩⟩
  have finJ : Finite_d I ω J := finite_preimage Z hw rS
    ⟨s,hsω,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ (fun n V hn hv => by
      obtainₛ W,hW := ⟪i∈ω | Formula.satisfies_orderedPairMem_iff(i,n,g)⟫ using I
      have wf : Fibre_d Z g n W := fun i => (hW i).trans ⟨And.right,fun h => ⟨hg.input_mem_of_pairMember h,h⟩⟩
      exact ZF.finite_subset_l I Z (finite n W ((hw.isOrdinal K).transitive s hsω n hn) wf)
        (fun i hi => (wf i).mpr ((hr.2 i n).mp ((hv i).mp hi)).2))
  obtain ⟨j,hj,bound⟩ := (fe_fin_iff_bound_l I Z hw (fun i hi => ((hJ i).mp hi).1)).mp finJ
  refine ⟨j,hj,fun i hi hji n hin => ?_⟩
  have hn := hg.output_mem_of_pairMember hin
  rcases (hw.isOrdinal K).compare_eq_l Z.1 hm hn with e|hlt|hgt
  · exact (KP.mem_irrefl_d K j ((hw.members_areOrdinals K j hj).transitive i
      (bound i ((hJ i).mpr ⟨hi,n,e ▸ hs.predecessor_mem,hin⟩)) j hji)).elim
  · exact hlt
  · exact (KP.mem_irrefl_d K j ((hw.members_areOrdinals K j hj).transitive i
      (bound i ((hJ i).mpr ⟨hi,n,(hs n).mpr (Or.inl hgt),hin⟩)) j hji)).elim

/-- Every internal sequence in the Russell fan has a convergent subsequence. -/
theorem Fan.compact {ω B ν P X τ : M.Domain} (hw : M.IsOmega ω)
    (hr : Russell_d Z ω B ν) (h : Fan Z ω B P X τ) :
    SeqCompactOn_d Z ω X τ := by
  intro f hf
  obtainₛ J₀,hJ₀ := ⟪j∈ω | Formula.satisfies_orderedPairMem_iff(j,P,f)⟫ using I
  classical
  by_cases h₀ : ¬ Finite_d I ω J₀
  · obtain ⟨g,hg,hs,hp,hc⟩ := subseq_constant Z hw hf hJ₀ h₀
    exact ⟨g,hg,hs,P,hp,hc⟩
  have h₀ : Finite_d I ω J₀ := Classical.byContradiction h₀
  obtainₛ J,hJ := ⟪j∈ω | j∉J₀⟫
  have subJ : M.MemberSubset J ω := fun j hj => ((hJ j).mp hj).1
  have infJ : ¬ Finite_d I ω J := by
    intro fin
    have ff := ZF.finite_union_l I Z hw h₀ fin (Z := ω) (fun x => by
      refine ⟨fun hx => (Classical.em (M.mem x J₀)).elim Or.inl (fun hn => Or.inr ((hJ x).mpr ⟨hx,hn⟩)),?_⟩
      exact fun hh => hh.elim (fun h => ((hJ₀ x).mp h).1) (subJ x))
    obtain ⟨n,hn,le⟩ := ff
    exact ZF.omega_not_le_finite_l I Z hw n hn le
  obtainₛ r,hr' := ⟪f ↾ J⟫ using I
  have rr := hr'.isSetFunctionFromTo hf subJ
  have rP : M.IsSetFunctionFromTo I r J P := ⟨rr.1,rr.2.1,fun j hj => by
    obtain ⟨p,hp,hjp⟩ := rr.2.2 j hj
    rcases (h.points p).mp hp with e|hp
    · exact (((hJ j).mp hj).2 ((hJ₀ j).mpr ⟨subJ j hj,e ▸ ((hr'.2 j p).mp hjp).2⟩)).elim
    · exact ⟨p,hp,hjp⟩⟩
  obtain ⟨b,k,hb,hk,coords⟩ := ZF.function_coords_l I Z rP (fun p hp => by
    obtain ⟨i,hi,j,hj,hp⟩ := (h.prod p).mp hp
    exact ⟨i,j,hi,hj,hp⟩)
  obtainₛ R,hR := ⟪ranₛ(b)⟫
  have finR := Russell.partial_range_fin Z hw hr subJ hb hR
  have bR : M.IsSetFunctionFromTo I b J R := ⟨hb.1,hb.2.1,fun i hi => (hb.2.2 i hi).imp
    fun v hv => ⟨(hR v).mpr ⟨i,hv.2⟩,hv.2⟩⟩
  have ex : ∃ v V, Fibre_d Z b v V ∧ ¬ Finite_d I ω V := by
    apply Classical.byContradiction
    intro no
    exact infJ (finite_preimage Z hw bR finR (fun v V _ hv => Classical.byContradiction (fun h => no ⟨v,V,hv,h⟩)))
  obtain ⟨v,V,hV,infV⟩ := ex
  have subV : M.MemberSubset V ω := fun j hj => subJ j (hb.input_mem_of_pairMember ((hV j).mp hj))
  obtain ⟨g,e,hg,hs,he,read⟩ := subseq_on Z hw hf subV infV
  have gP : M.IsSetFunctionFromTo I g ω P := ⟨hg.1,hg.2.1,fun i hi => by
    obtain ⟨p,hp,hip⟩ := hg.2.2 i hi
    obtain ⟨_,j,hij,hjp⟩ := (read i p).mp hip
    have hjJ := hb.input_mem_of_pairMember ((hV j).mp (he.1.1.output_mem_of_pairMember hij))
    obtain ⟨p',hp',hjp'⟩ := rP.2.2 j hjJ
    exact ⟨p,hf.1.2 j p' p ((hr'.2 j p').mp hjp').2 hjp ▸ hp',hip⟩⟩
  obtain ⟨b',k',hb',hk',coords'⟩ := ZF.function_coords_l I Z gP (fun p hp => by
    obtain ⟨i,hi,j,hj,hp⟩ := (h.prod p).mp hp
    exact ⟨i,j,hi,hj,hp⟩)
  have fixed i p n (hip : M.PairMember I i p g) (hin : M.PairMember I i n k') : I.Codes p v n := by
    obtain ⟨_,j,hij,hjp⟩ := (read i p).mp hip
    have hjv := (hV j).mp (he.1.1.output_mem_of_pairMember hij)
    have hjr := (hr'.2 j p).mpr ⟨hb.input_mem_of_pairMember hjv,hjp⟩
    obtain ⟨u,hu,m,hm,hp⟩ := (h.prod p).mp (gP.output_mem_of_pairMember hip)
    have eqv := hb.1.2 j u v (coords j p u m hjr hp).1 hjv
    have eqn := hk'.1.2 i m n (coords' i p u m hip hp).2 hin
    exact eqv ▸ eqn ▸ hp
  have gsub : ∀ p, (∃ i, M.PairMember I i p g) → M.mem p P :=
    fun p ⟨i,hi⟩ => gP.output_mem_of_pairMember hi
  -- If there is an infinite constant point fibre in g, pull its indices
  -- back to the original f via e, so the resulting map is a true subsequence of f.
  by_cases ex' : ∃ p L, Fibre_d Z g p L ∧ ¬ Finite_d I ω L
  · obtain ⟨p,L,hL,infL⟩ := ex'
    obtainₛ E,hE := ⟪j∈ω | Formula.satisfies_orderedPairMem_iff(j,p,f)⟫ using I
    have infE : ¬ Finite_d I ω E := by
      intro fin
      obtainₛ j,hj := ⟪e ↾ L⟫ using I
      have jl := hj.isSetFunctionFromTo he.1.1 (fun i hi => hg.input_mem_of_pairMember ((hL i).mp hi))
      have jE : M.IsSetFunctionFromTo I j L E := ⟨jl.1,jl.2.1,fun i hi => by
        obtain ⟨n,hn,hin⟩ := jl.2.2 i hi
        obtain ⟨_,m,him,hmp⟩ := (read i p).mp ((hL i).mp hi)
        have e' := he.1.1.1.2 i m n him ((hj.2 i n).mp hin).2
        exact ⟨n,(hE n).mpr ⟨subV n hn,e' ▸ hmp⟩,hin⟩⟩
      obtain ⟨n,hn,inj,hi⟩ := fin
      exact infL ⟨n,hn,ZF.exists_compositionInjection Z I ⟨jE,fun i k n hi hk =>
        he.1.2 i k n ((hj.2 i n).mp hi).2 ((hj.2 k n).mp hk).2⟩ hi⟩
    obtain ⟨s,hs',hss,hp,hpc⟩ := subseq_constant Z hw hf hE infE
    exact ⟨s,hs',hss,p,hp,hpc⟩
  · have finlev n L (hn : M.mem n ω) (hL : Fibre_d Z k' n L) : Finite_d I ω L := by
      obtain ⟨p,hp⟩ := I.total v n
      obtainₛ T,hT := ⟪i∈ω | Formula.satisfies_orderedPairMem_iff(i,p,g)⟫ using I
      have fibre : Fibre_d Z g p T := fun i => (hT i).trans ⟨And.right,fun hip => ⟨hg.input_mem_of_pairMember hip,hip⟩⟩
      have sub : M.MemberSubset L T := by
        intro i hi
        have hin := (hL i).mp hi
        obtain ⟨q,_,hiq⟩ := hg.2.2 i (hk'.input_mem_of_pairMember hin)
        exact (fibre i).mpr (I.unique (fixed i q n hiq hin) hp ▸ hiq)
      exact ZF.finite_subset_l I Z (Classical.byContradiction (fun hf => ex' ⟨p,T,fibre,hf⟩)) sub
    refine ⟨g,hg,hs,P,h.apex Z,?_⟩
    intro U hU hp
    have hv : M.mem v B := by
      obtain ⟨z,_,hz⟩ := hw.1.1
      obtain ⟨j,hj,hzj⟩ := he.1.1.2.2 z hz
      exact hb.output_mem_of_pairMember ((hV j).mp hj)
    obtain ⟨m,hm,tail⟩ := ((h.opens U).mp hU).2 hp v hv
    obtain ⟨j,hj,esc⟩ := levels_escape Z hw hk' finlev m hm
    refine ⟨j,hj,fun i hi hji p hip => ?_⟩
    obtain ⟨n,hn,hin⟩ := hk'.2.2 i hi
    exact tail n hn (esc i hi hji n hin) p (fixed i p n hip hin)

/-- Closed subspaces are sequentially compact relative to the ambient topology. -/
theorem closed_compact {ω X τ C : M.Domain} (hw : M.IsOmega ω)
    (h : SeqCompactOn_d Z ω X τ) (hC : Tp_closed_d X τ C) : SeqCompactOn_d Z ω C τ := by
  intro f hf
  have fX : M.IsSetFunctionFromTo I f ω X := ⟨hf.1,hf.2.1,fun i hi => (hf.2.2 i hi).imp
    fun y hy => ⟨hC.1 y hy.1,hy.2⟩⟩
  obtain ⟨g,hg,hs,x,hx,hconv⟩ := h f fX
  have gC : M.IsSetFunctionFromTo I g ω C := ⟨hg.1,hg.2.1,fun i hi => by
    obtain ⟨y,hy,hiy⟩ := hg.2.2 i hi
    obtain ⟨e,he,read⟩ := hs
    obtain ⟨_,j,hij,hjy⟩ := (read i y).mp hiy
    exact ⟨y,hf.output_mem_of_pairMember hjy,hiy⟩⟩
  have hxC : M.mem x C := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨U,hU,read⟩ := hC.2
    obtain ⟨m,hm,tail⟩ := hconv U hU ((read x).mpr ⟨hx,hn⟩)
    obtain ⟨n,hs,hn⟩ := hw.1.2 m hm
    obtain ⟨y,hy,hny⟩ := gC.2.2 n hn
    exact ((read y).mp (tail n hn hs.predecessor_mem y hny)).2 hy
  exact ⟨g,gC,hs,x,hxC,hconv⟩

theorem Fan.local_compact {ω B ν P X τ : M.Domain} (hw : M.IsOmega ω)
    (hr : Russell_d Z ω B ν) (h : Fan Z ω B P X τ) :
    LocSeqCompact_d Z ω X τ := by
  have compact := h.compact Z hw hr
  intro x hx V hV hxV
  rcases (h.points x).mp hx with e|hx
  · have closed : Tp_closed_d X τ V := by
      obtainₛ W,hW := ⟪y∈X | y∉V⟫
      exact ⟨((h.opens V).mp hV).1,W,(h.opens W).mpr
        ⟨fun y hy => ((hW y).mp hy).1,fun hp => (((hW P).mp hp).2 (e ▸ hxV)).elim⟩,hW⟩
    exact ⟨V,hV,V,hxV,fun _ h => h,closed,fun _ h => h,
      fun z hz W hW hzW => ⟨z,hz,hzW⟩,closed_compact Z hw compact closed⟩
  · obtainₛ U,hU := ⟪{x}⟫
    obtainₛ W,hW := ⟪y∈X | y∉U⟫
    have hW' y : M.mem y W ↔ M.mem y X ∧ y≠x := (hW y).trans (and_congr_right (fun _ => not_congr (hU y)))
    have hUτ := h.single_open Z hx hU
    have closed : Tp_closed_d X τ U := ⟨((h.opens U).mp hUτ).1,W,h.point_compl_open Z hw hx hW',hW⟩
    exact ⟨U,hUτ,U,(hU x).mpr rfl,fun y hy => ((hU y).mp hy).symm ▸ hxV,closed,fun _ h => h,
      fun z hz W hW hzW => ⟨z,hz,hzW⟩,closed_compact Z hw compact closed⟩

end SequentialFan
