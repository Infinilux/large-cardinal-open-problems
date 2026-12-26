import Goldberg.Q52SampleMeasure
import Goldberg.Q52WellorderedUltrafilters
import Goldberg.ClosedParameterAnswer
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! Candidate-selection constraints for Q5.2. All compression tables and
measure projections are actual sets of the original ZF model. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section CompressionSyntax
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
set_predicate CompressionValue / compressionValue_m[𝒞] (p e b d x v) in M using K :=
  ⟪∃ a, Formula.satisfies_orderedPairMem_iff(x,a,p) ∧
    ((b ∈ a ∧ ∃ g, Formula.satisfies_orderedPairMem_iff(x,g,e) ∧
        Formula.satisfies_orderedPairMem_iff(b,v,g)) ∨
      (b ∉ a ∧ Formula.satisfies_extensionalEq_iff_eq(v,d)))⟫

set_predicate CompressionConstant / compressionConstant_m[𝒞] (U p e b d v) in M using K :=
  ⟪∃ A ∈ U, ∀ x ∈ A, CompressionValue(p,e,b,d,x,v)⟫
end CompressionSyntax

/-- Uniformly large ordinal projection is incompatible with a genuine
sample field injecting its value into a fixed smaller ordinal.
In particular, if δ=κ⁺, adding actual injections of the projected ordinal
into κ cannot preserve a δ-complete atom. Completeness alone is enough:
normality, Łoś, choice of injection witnesses, and choice of large sets
are not assumptions. -/
theorem no_complete_uniform_compressed_samples
    {δ κ X U p e E d : M.Domain}
    (card : M.IsCardinal J δ) (κδ : M.mem κ δ) (dκ : M.mem d κ)
    (ult : Maximal_d (ℳ := M) X U) (complete : OrdComplete z δ U)
    (pf : M.IsSetFunctionFromTo J p X δ) (ef : M.IsSetFunctionFromTo J e X E)
    (inject : ∀ x a g, M.PairMember J x a p → M.PairMember J x g e →
      M.IsSetInjectionFromTo J g a κ)
    (tails : ∀ b, M.mem b δ → ∃ A, M.mem A U ∧
      ∀ x a, M.mem x A → M.PairMember J x a p → M.mem b a) : False := by
  have read {b x v : M.Domain} (xX : M.mem x X) (h : CompressionValue J p e b d x v) :
      M.mem v κ := by
    obtain ⟨a,xa,case'⟩ := h
    rcases case' with ⟨_,g,xg,bv⟩ | ⟨_,rfl⟩
    · exact (inject x a g xa xg).1.output_mem_of_pairMember bv
    · exact dκ
  have uniq {b x v w : M.Domain}
      (hv : CompressionValue J p e b d x v) (hw : CompressionValue J p e b d x w) : v = w := by
    obtain ⟨a,xa,hv⟩ := hv
    obtain ⟨a',xa',hw⟩ := hw
    obtain rfl := pf.1.2 x a a' xa xa'
    rcases hv with ⟨ba,g,xg,bv⟩ | ⟨nb,rfl⟩ <;>
      rcases hw with ⟨ba',g',xg',bw⟩ | ⟨nb',rfl⟩
    · obtain rfl := ef.1.2 x g g' xg xg'
      exact (inject x a g xa xg).1.1.2 b v w bv bw
    · exact (nb' ba).elim
    · exact (nb ba').elim
    · rfl
  have all (b : M.Domain) (bδ : M.mem b δ) :
      ∃ v, M.mem v κ ∧ CompressionConstant J U p e b d v := by
    obtainₛ f,ff,fr := ⟪x ∈ X ↦ v ∈ κ | CompressionValue(p,e,b,d,x,v)⟫ using J
    · intro x xX
      obtain ⟨a,_,xa⟩ := pf.2.2 x xX
      by_cases ba : M.mem b a
      · obtain ⟨g,_,xg⟩ := ef.2.2 x xX
        obtain ⟨v,_,bv⟩ := (inject x a g xa xg).1.2.2 b ba
        exact ⟨v,a,xa,.inl ⟨ba,g,xg,bv⟩⟩
      · exact ⟨d,a,xa,.inr ⟨ba,rfl⟩⟩
    · intro x _ v w hv hw
      exact uniq hv hw
    · intro x v xX h
      exact read xX h
    obtain ⟨A,AU,v,hr⟩ := large_constant_of_ordinal_complete z ult complete κδ ff
    obtain ⟨x,xA⟩ := ult.2.1 A AU
    exact ⟨v,ff.output_mem_of_pairMember (hr x xA),A,AU,fun x xA => ((fr x v).mp (hr x xA)).2⟩
  have cu {b v w} (h : CompressionConstant J U p e b d v) (h' : CompressionConstant J U p e b d w) :
      v = w := by
    obtain ⟨A,AU,hr⟩ := h
    obtain ⟨B,BU,hr'⟩ := h'
    obtain ⟨T,TU,ta,tb⟩ := ult.1.2.2.2 A B AU BU
    obtain ⟨x,xt⟩ := ult.2.1 T TU
    exact uniq (hr x (ta x xt)) (hr' x (tb x xt))
  obtainₛ f,ff,fr := ⟪b ∈ δ ↦ v ∈ κ | CompressionConstant(U,p,e,b,d,v)⟫ using J
  case bound =>
    intro b v bδ hv
    obtain ⟨w,wκ,hw⟩ := all b bδ
    exact (cu hv hw).symm ▸ wκ
  apply ZF.cardinal_not_le_member_l J z card κδ
  refine ⟨f,ff,fun b c v bv cv => ?_⟩
  obtain ⟨A,AU,ar⟩ := ((fr b v).mp bv).2
  obtain ⟨B,BU,br⟩ := ((fr c v).mp cv).2
  obtain ⟨D,DU,dr⟩ := tails b (ff.input_mem_of_pairMember bv)
  obtain ⟨L,LU,lr⟩ := tails c (ff.input_mem_of_pairMember cv)
  obtain ⟨Y,YU,ya,yb⟩ := ult.1.2.2.2 A B AU BU
  obtain ⟨Z,ZU,zy,zd⟩ := ult.1.2.2.2 Y D YU DU
  obtain ⟨T,TU,tz,tl⟩ := ult.1.2.2.2 Z L ZU LU
  obtain ⟨x,xt⟩ := ult.2.1 T TU
  have xy := zy x (tz x xt)
  have xX := ult.1.1 T TU x xt
  obtain ⟨a,_,xa⟩ := pf.2.2 x xX
  obtain ⟨g,_,xg⟩ := ef.2.2 x xX
  have ba := dr x a (zd x (tz x xt)) xa
  have ca := lr x a (tl x xt) xa
  have value {i : M.Domain} (ia : M.mem i a) (h : CompressionValue J p e i d x v) :
      M.PairMember J i v g := by
    obtain ⟨a',xa',cases'⟩ := h
    obtain rfl := pf.1.2 x a a' xa xa'
    rcases cases' with ⟨_,g',xg',iv⟩ | ⟨ni,_⟩
    · obtain rfl := ef.1.2 x g g' xg xg'
      exact iv
    · exact (ni ia).elim
  exact (inject x a g xa xg).2 b c v (value ba (ar x (ya x xy))) (value ca (br x (yb x xy)))


section LiftSyntax
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
set_predicate CompressionCore / compressionCore_m[𝒞] (δ X p A B) in M using K :=
  ⟪∀ a, a ∈ B ↔ a ∈ δ ∧ ∀ x ∈ X, Formula.satisfies_orderedPairMem_iff(x,a,p) → x ∈ A⟫
end LiftSyntax

/-- Lift a filter along an actual surjective projection, without choosing
any points of its fibres. Ordinal completeness belongs to the lifted
filter itself before one asks about any atom. -/
theorem compression_lift_complete {δ X U p : M.Domain}
    (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (complete : OrdComplete z δ U)
    (pf : M.IsSetFunctionFromTo J p X δ)
    (onto : M.IsSetSurjectiveOnto J p X δ) :
    ∃ F, IsFilter_d (ℳ := M) X F ∧ Proper_d F ∧ OrdComplete z δ F ∧
      (∀ A, M.mem A F ↔ M.MemberSubset A X ∧
        ∃ B, M.mem B U ∧ CompressionCore J δ X p A B) := by
  obtainₛ F,fr := ⟪A ∈ 𝒫(X) | ∃ B ∈ U, CompressionCore(δ,X,p,A,B)⟫ using J
  have core_up {A B : M.Domain} (AU : M.mem A F)
      (AB : M.MemberSubset A B) (BX : M.MemberSubset B X) : M.mem B F := by
    obtain ⟨_,D,DU,dr⟩ := (fr A).mp AU
    obtainₛ C,cr := ⟪a ∈ δ | ∀ x ∈ X, Formula.satisfies_orderedPairMem_iff(x,a,p) → x ∈ B⟫ using J
    exact (fr B).mpr ⟨BX,C,fil.2.2.1 D C DU
      (fun a ad => (cr a).mpr ⟨fil.1 D DU a ad,fun x xX xa => AB x (((dr a).mp ad).2 x xX xa)⟩)
      (fun a ac => ((cr a).mp ac).1),cr⟩
  have pre {D : M.Domain} (DU : M.mem D U) :
      ∃ B, M.mem B F ∧ ∀ x, M.mem x B ↔ M.mem x X ∧
        ∃ a, M.mem a D ∧ M.PairMember J x a p := by
    obtainₛ B,br := ⟪x ∈ X | ∃ a ∈ D, Formula.satisfies_orderedPairMem_iff(x,a,p)⟫ using J
    refine ⟨B,(fr B).mpr ⟨fun x xb => ((br x).mp xb).1,D,DU,fun a => ?_⟩,br⟩
    refine ⟨fun ad => ⟨fil.1 D DU a ad,fun x xX xa => (br x).mpr ⟨xX,a,ad,xa⟩⟩,?_⟩
    intro ⟨aδ,hr⟩
    obtain ⟨x,xX,xa⟩ := onto a aδ
    obtain ⟨b,bD,xb⟩ := ((br x).mp (hr x xX xa)).2
    exact (pf.1.2 x a b xa xb).symm ▸ bD
  have ffil : IsFilter_d (ℳ := M) X F := by
    refine ⟨fun A h => ((fr A).mp h).1,
      (fr X).mpr ⟨fun _ h => h,δ,fil.2.1,fun a => ⟨fun aδ => ⟨aδ,fun _ h _ => h⟩,And.left⟩⟩,
      fun A B AF ab bx => core_up AF ab bx,?_⟩
    intro A B aF bF
    obtain ⟨_,C,CU,cr⟩ := (fr A).mp aF
    obtain ⟨_,D,DU,dr⟩ := (fr B).mp bF
    obtain ⟨L,LU,lc,ld⟩ := fil.2.2.2 C D CU DU
    obtain ⟨Y,YF,yr⟩ := pre LU
    refine ⟨Y,YF,fun x xy => ?_,fun x xy => ?_⟩
    · obtain ⟨xX,a,aL,xa⟩ := (yr x).mp xy
      exact ((cr a).mp (lc a aL)).2 x xX xa
    · obtain ⟨xX,a,aL,xa⟩ := (yr x).mp xy
      exact ((dr a).mp (ld a aL)).2 x xX xa
  refine ⟨F,ffil,?_,?_,fr⟩
  · intro A AF
    obtain ⟨_,B,BU,br⟩ := (fr A).mp AF
    obtain ⟨a,aB⟩ := proper B BU
    obtain ⟨x,xX,xa⟩ := onto a (fil.1 B BU a aB)
    exact ⟨x,((br a).mp aB).2 x xX xa⟩
  · intro γ g γδ gg
    obtainₛ (point) h,hf,hr := ⟪i ∈ γ ↦ B ∈ U |
      ∃ A, Formula.satisfies_orderedPairMem_iff(i,A,g) ∧ CompressionCore(δ,X,p,A,B)⟫ using J
    case value =>
      intro i hi
      obtain ⟨A,AF,iA⟩ := gg.2.2 i hi
      obtain ⟨_,B,BU,br⟩ := (fr A).mp AF
      refine ⟨B,BU,⟨A,iA,br⟩,?_⟩
      intro C hc
      obtain ⟨A',iA',cr⟩ := hc
      obtain rfl := gg.1.2 i A A' iA iA'
      exact z.1.eq_of_same_members B C (fun a => (br a).trans (cr a).symm)
    obtain ⟨L,LU,sub⟩ := complete γ h γδ hf
    obtain ⟨Y,YF,yr⟩ := pre LU
    refine ⟨Y,YF,fun i A hi iA x xy => ?_⟩
    obtain ⟨xX,a,aL,xa⟩ := (yr x).mp xy
    obtain ⟨B,_,iB⟩ := hf.2.2 i hi
    obtain ⟨A',iA',br⟩ := ((hr i B).mp iB).2
    obtain rfl := gg.1.2 i A A' iA iA'
    exact ((br a).mp (sub i B hi iB a aL)).2 x xX xa

/-- The natural enrichment by injection records is a proper complete
filter, but never atomic when the projected cardinal admits compression
into a fixed smaller one on every sample. This is precisely why replacing
the countable sample space in Q5.1 by arbitrary injection records is not
an automatically valid application of Q5.1. -/
theorem compression_enriched_lift_not_atomic
    {δ κ X U p e E d : M.Domain}
    (reg : M.IsRegularCardinal J δ) (κδ : M.mem κ δ) (dκ : M.mem d κ)
    (ult : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (uniform : ∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a)
    (pf : M.IsSetFunctionFromTo J p X δ) (onto : M.IsSetSurjectiveOnto J p X δ)
    (ef : M.IsSetFunctionFromTo J e X E)
    (inject : ∀ x a g, M.PairMember J x a p → M.PairMember J x g e →
      M.IsSetInjectionFromTo J g a κ) :
    ∃ F, IsFilter_d (ℳ := M) X F ∧ Proper_d F ∧ OrdComplete z δ F ∧
      ¬ Atomic M X F := by
  obtain ⟨F,fil,proper,comp,fr⟩ := compression_lift_complete z ult.1 ult.2.1 complete pf onto
  refine ⟨F,fil,proper,comp,fun atom => ?_⟩
  obtain ⟨B,_,_,V,vult,ext⟩ := atom X (fun _ h => h) (fun D DF =>
    (proper D DF).imp fun x xd => ⟨xd,fil.1 D DF x xd⟩)
  have vc := atom_extension_complete z fil comp ext
  apply no_complete_uniform_compressed_samples z reg.isCardinal κδ dκ vult vc pf ef inject
  intro b bδ
  obtainₛ C,cr := ⟪a ∈ δ | b ∈ a⟫
  have CU := tail_large_of_uniform z ult uniform bδ cr
  obtainₛ A,ar := ⟪x ∈ X | ∃ a ∈ C, Formula.satisfies_orderedPairMem_iff(x,a,p)⟫ using J
  have AF : M.mem A F := (fr A).mpr ⟨fun x xa => ((ar x).mp xa).1,C,CU,fun a => by
    refine ⟨fun ac => ⟨((cr a).mp ac).1,fun x xX xa => (ar x).mpr ⟨xX,a,ac,xa⟩⟩,?_⟩
    intro ⟨aδ,hr⟩
    obtain ⟨x,xX,xa⟩ := onto a aδ
    obtain ⟨a',ac,xa'⟩ := ((ar x).mp (hr x xX xa)).2
    exact (pf.1.2 x a a' xa xa').symm ▸ ac⟩
  have AV := (ext A).mpr ⟨fil.1 A AF,A,AF,fun _ h _ => h⟩
  refine ⟨A,AV,fun x a xa xpa => ?_⟩
  obtain ⟨a',ac,xpa'⟩ := ((ar x).mp xa).2
  exact (pf.1.2 x a a' xpa xpa').symm ▸ ((cr a').mp ac).2


/-- At a successor δ=κ⁺ the full injection-record carrier and both
projections are actual internal sets: x is a pair (a,g) with a<δ and
g:a↪κ. There is no choice of one g per a. This carrier supports a
proper δ-complete lift of any uniform δ-complete measure on δ but
cannot support an atom of that lift. -/
theorem actual_successor_compression_carrier_not_atomic
    {δ κ U d : M.Domain}
    (reg : M.IsRegularCardinal J δ) (succ : M.IsCardinalSuccessor J δ κ)
    (dκ : M.mem d κ)
    (ult : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (uniform : ∀ A b, M.mem A U → M.mem b δ → ∃ a, M.mem a A ∧ M.mem b a) :
    ∃ X E p e F, M.IsSetFunctionFromTo J p X δ ∧ M.IsSetSurjectiveOnto J p X δ ∧
      M.IsSetFunctionFromTo J e X E ∧
      (∀ x a g, M.PairMember J x a p → M.PairMember J x g e →
        M.IsSetInjectionFromTo J g a κ) ∧
      IsFilter_d (ℳ := M) X F ∧ Proper_d F ∧ OrdComplete z δ F ∧ ¬ Atomic M X F := by
  let K := ZF.modelsKP z
  obtainₛ D,dr := ⟪δ × κ⟫ using J
  obtainₛ E,er := ⟪𝒫(D)⟫
  obtainₛ P,pr := ⟪δ × E⟫ using J
  obtainₛ X,xr := ⟪x ∈ P |
    ∃ a ∈ δ, ∃ g ∈ E, KPair_d(x,a,g) ∧ co_inj0_sat_l(a,κ,g)⟫
  obtainₛ (point) p,pf,phr := ⟪x ∈ X ↦ a ∈ δ | ∃ g ∈ E, KPair_d(x,a,g)⟫
  · intro x xX
    obtain ⟨_,a,aδ,g,gE,xag,_⟩ := (xr x).mp xX
    exact ⟨a,aδ,⟨g,gE,xag⟩,fun b ⟨h,_,xbg⟩ => (kpair_injective_l M xag xbg).1⟩
  have onto : M.IsSetSurjectiveOnto J p X δ := by
    intro a aδ
    obtain ⟨g,gi⟩ := ZF.cardinal_succ_bound_l J z succ aδ
    have gE : M.mem g E := (er g).mpr (fun q qg => by
      obtain ⟨b,c,bc⟩ := gi.1.1.1 q qg
      have bg : M.PairMember J b c g := ⟨q,bc,qg⟩
      exact (dr q).mpr ⟨b,reg.isCardinal.1.transitive a aδ b (gi.1.input_mem_of_pairMember bg),
        c,gi.1.output_mem_of_pairMember bg,bc⟩)
    obtain ⟨x,xag⟩ := (kp_pair_l K).total a g
    have xp := (pr x).mpr ⟨a,aδ,g,gE,xag⟩
    have xX := (xr x).mpr ⟨xp,a,aδ,g,gE,xag,(co_inj0_iff_l K).mpr gi⟩
    exact ⟨x,xX,(phr x a).mpr ⟨xX,g,gE,xag⟩⟩
  obtainₛ (point) e,ef,ehr := ⟪x ∈ X ↦ g ∈ E | ∃ a ∈ δ, KPair_d(x,a,g)⟫
  · intro x xX
    obtain ⟨_,a,aδ,g,gE,xag,_⟩ := (xr x).mp xX
    exact ⟨g,gE,⟨a,aδ,xag⟩,fun h ⟨b,_,xbh⟩ => (kpair_injective_l M xag xbh).2⟩
  have inject x a g (xa : M.PairMember J x a p) (xg : M.PairMember J x g e) :
      M.IsSetInjectionFromTo J g a κ := by
    obtain ⟨g',_,xag'⟩ := ((phr x a).mp xa).2
    obtain ⟨a',_,xa'g⟩ := ((ehr x g).mp xg).2
    obtain ⟨_,a₀,_,g₀,_,xag₀,gi⟩ := (xr x).mp (pf.input_mem_of_pairMember xa)
    obtain ⟨ea,_⟩ := kpair_injective_l M xag' xag₀
    obtain ⟨_,eg⟩ := kpair_injective_l M xa'g xag₀
    exact eg.symm ▸ ea.symm ▸ (co_inj0_iff_l K).mp gi
  obtain ⟨F,fil,proper,comp,no⟩ := compression_enriched_lift_not_atomic z reg succ.2.1 dκ ult complete uniform pf onto ef inject
  exact ⟨X,E,p,e,F,pf,onto,ef,inject,fil,proper,comp,no⟩


section ActualSampleSeed
set_predicate SampleGoodClub / sampleGoodClub_m (D A B) in M :=
  ⟪∃ C ∈ D, ∀ x ∈ A, x ⊆ C → x ∈ B⟫
set_predicate SampleBadClub / sampleBadClub_m (D A B) in M :=
  ⟪∃ C ∈ D, ∀ x ∈ A, x ⊆ C → x ∉ B⟫
set_predicate SampleInside / sampleInside_m (A C B) in M :=
  ⟪∀ x ∈ A, x ⊆ C → x ∈ B⟫
set_predicate SampleOutside / sampleOutside_m (A C B) in M :=
  ⟪∀ x ∈ A, x ⊆ C → x ∉ B⟫
end ActualSampleSeed

/-- A sample atom, including the full countable-sample carrier, has
well-founded internal reduced products in all ordinal ranges. This
retains the original source and is not merely well-foundedness of
its minimum-coordinate pushforward. -/
theorem sample_atom_full_wellfounded_of_asc
    {ω θ Vθ Pθ κ δ X S F A G ξ : M.Domain}
    (hw : M.IsOmega ω) (wθ : M.mem ω θ)
    (asc : AlmostSupercompactLimit z ω θ)
    (rθ : V_d J θ Vθ) (pθ : M.IsPowerSetOf Pθ Vθ)
    (hart : M.IsHartogsNumber J κ Pθ) (κδ : M.mem κ δ)
    (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (ultra : Maximal_d (ℳ := M) X G)
    (aG : M.mem A G)
    (generated : ∀ B, M.mem B G ↔ M.MemberSubset B X ∧
      ∃ U, M.mem U F ∧ ∀ x, M.mem x U → M.mem x A → M.mem x B)
    (oξ : M.IsOrdinal ξ) :
    ReducedWellFoundedOn z X ξ G := by
  let K := ZF.modelsKP z
  obtainₛ D,dr := ⟪C ∈ 𝒫(δ) | OmegaClub(ω,δ,C)⟫ using J
  have clubs C : M.mem C D ↔ OmegaClub J ω δ C :=
    ⟨fun h => ((dr C).mp h).2,fun h => (dr C).mpr ⟨h.1,h⟩⟩
  have good B (BG : M.mem B G) : SampleGoodClub D A B := by
    obtain ⟨_,U,UF,u⟩ := (generated B).mp BG
    obtain ⟨C,cc,h⟩ := presentation_underClub z hw wδ reg p U UF
    exact ⟨C,(clubs C).mpr cc,fun x xa xc => u x (h x (ultra.1.1 A aG x xa) xc) xa⟩
  have gen : M.MemberSubset F G := fun B BF => (generated B).mpr
    ⟨p.filter.1 B BF,B,BF,fun _ h _ => h⟩
  obtainₛ PX,pX := ⟪𝒫(X)⟫
  have bad B (bx : M.MemberSubset B X) (nBG : ¬ M.mem B G) : SampleBadClub D A B := by
    obtainₛ T,hr := ⟪x ∈ X | x ∉ B⟫
    have TG := (maximal_decides_d K pX ultra bx hr).resolve_left nBG
    obtain ⟨C,cd,inc⟩ := good T TG
    exact ⟨C,cd,fun x xa xc => ((hr x).mp (inc x xa xc)).2⟩
  obtain ⟨p₀,h₀⟩ := (kp_pair_l K).total X G
  obtain ⟨p₁,h₁⟩ := (kp_pair_l K).total D A
  obtain ⟨p₂,h₂⟩ := (kp_pair_l K).total p₀ p₁
  obtain ⟨q,hq⟩ := (kp_pair_l K).total p₂ ξ
  obtain ⟨β,W,rW,lW,qW,θW,_,_⟩ := limit_rank_for_parameters z
    (A := q) (ρ := θ) (lam := θ) (ζ := θ)
  obtain ⟨α,V,c,d,R,T,j,q₀,αθ,rV,lV,src,dst,map,_,eq⟩ :=
    asc ω β W q wθ (ZF.v_ordinal_height_l z rW (v_ordinal_l J rθ) θW) rW lW qW
  have tv := v_transitive_l J rV
  have tw := v_transitive_l J rW
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  obtain ⟨r₂,ξ₀,_,_,_,e₂,eξ⟩ := map.kpair_preimage_l z hw tv tw src dst eq hq
  obtain ⟨r₀,r₁,_,_,_,e₀,e₁⟩ := map.kpair_preimage_l z hw tv tw src dst e₂ h₂
  obtain ⟨X₀,G₀,xv,gv,_,ex,eg⟩ := map.kpair_preimage_l z hw tv tw src dst e₀ h₀
  obtain ⟨D₀,A₀,dv,av,_,ed,ea⟩ := map.kpair_preimage_l z hw tv tw src dst e₁ h₁
  have oξ₀ : M.IsOrdinal ξ₀ := by
    have tr := bd (KP.ord0_m (.bound 0)) (KP.ord0_delta_l ..) (by decide)
      (⟨fun _ => ξ₀,fun _ => ξ₀⟩ : Env M 1) (⟨fun _ => ξ,fun _ => ξ⟩ : Env M 1) (fun _ => eξ)
    rw [KP.ord0_sat_l K,KP.ord0_sat_l K] at tr
    exact tr.mpr oξ
  obtainₛ H,hr := ⟪C ∈ D | ∃ b ∈ V, rd_entry0_sat_l(b,C,j)⟫
  have smallV := boundedIndex_below_hartogs z Classical.em rθ pθ hart κδ reg αθ lV rV
  have smallH := boundedIndex_of_graph_image z Classical.em wδ smallV (fn0_of_function_l K map.1.1)
    (fun C ch => ((hr C).mp ch).2)
  obtain ⟨C,cc,cr⟩ := omegaClub_intersection J z hw wδ reg smallH
    (fun C CH => (clubs C).mp ((hr C).mp CH).1)
  obtainₛ Y,yr := ⟪x ∈ X | x ⊆ C⟫
  have YG := gen Y (p.contains Y ((p.base Y).mpr ⟨C,cc,yr⟩))
  obtain ⟨I,IG,ia,iy⟩ := ultra.1.2.2.2 A Y aG YG
  obtain ⟨x,xi⟩ := ultra.2.1 I IG
  have xa := ia x xi
  have xx := ((yr x).mp (iy x xi)).1
  have xC := ((yr x).mp (iy x xi)).2
  have meet {L₀ : M.Domain} (ld : M.mem L₀ D₀) :
      ∃ L, Rd_entry_d L₀ L j ∧ M.MemberSubset x L := by
    have lv := tv D₀ dv L₀ ld
    obtain ⟨L,_,eL⟩ := map.1.1.2.2 L₀ lv
    have lD := (map.member_l J z hw src dst eL ed).mp ld
    have lH := (hr L).mpr ⟨lD,L₀,lv,eL⟩
    exact ⟨L,eL,fun y yx => ((cr y).mp (xC y yx)).2 L lH⟩
  have goodDelta (B₀ B : M.Domain) (be : Rd_entry_d B₀ B j) :
      SampleGoodClub D₀ A₀ B₀ ↔ SampleGoodClub D A B := by
    have tr := bd (sampleGoodClub_m (.bound 0) (.bound 1) (.bound 2))
      (.existsMem _ (.forallMem _ (.imp (.atom ..) (.mem ..)))) (by decide)
      (triple M D₀ A₀ B₀) (triple M D A B)
      (Fin.cases ed (Fin.cases ea (Fin.cases be (fun i => Fin.elim0 i))))
    rw [sampleGoodClub_sat_l,sampleGoodClub_sat_l] at tr
    exact tr
  have badDelta (B₀ B : M.Domain) (be : Rd_entry_d B₀ B j) :
      SampleBadClub D₀ A₀ B₀ ↔ SampleBadClub D A B := by
    have tr := bd (sampleBadClub_m (.bound 0) (.bound 1) (.bound 2))
      (.existsMem _ (.forallMem _ (.imp (.atom ..) (.neg (.mem ..))))) (by decide)
      (triple M D₀ A₀ B₀) (triple M D A B)
      (Fin.cases ed (Fin.cases ea (Fin.cases be (fun i => Fin.elim0 i))))
    rw [sampleBadClub_sat_l,sampleBadClub_sat_l] at tr
    exact tr
  have trace : Ed_filter_d J j x X₀ G₀ := by
    intro B₀
    constructor
    · intro BG
      have bv := tv G₀ gv B₀ BG
      obtain ⟨B,_,be⟩ := map.1.1.2.2 B₀ bv
      have bg := (map.member_l J z hw src dst be eg).mp BG
      have sub := (map.subset_l z hw tv tw src dst be ex).mpr (ultra.1.1 B bg)
      obtain ⟨L₀,ld,into⟩ := (goodDelta B₀ B be).mpr (good B bg)
      obtain ⟨L,le,xL⟩ := meet ld
      have mem : ∀ x, M.mem x A → M.MemberSubset x L → M.mem x B := by
        have tr := bd (sampleInside_m (.bound 0) (.bound 1) (.bound 2))
          (.forallMem _ (.imp (.atom ..) (.mem ..))) (by decide)
          (triple M A₀ L₀ B₀) (triple M A L B)
          (Fin.cases ea (Fin.cases le (Fin.cases be (fun i => Fin.elim0 i))))
        rw [sampleInside_sat_l,sampleInside_sat_l] at tr
        exact tr.mp into
      exact ⟨sub,B,be,mem x xa xL⟩
    · rintro ⟨sub,B,be,xb⟩
      apply Classical.byContradiction
      intro no
      have bX := (map.subset_l z hw tv tw src dst be ex).mp sub
      have nBG := fun h => no ((map.member_l J z hw src dst be eg).mpr h)
      obtain ⟨L₀,ld,avoid⟩ := (badDelta B₀ B be).mpr (bad B bX nBG)
      obtain ⟨L,le,xL⟩ := meet ld
      have mem : ∀ x, M.mem x A → M.MemberSubset x L → ¬ M.mem x B := by
        have tr := bd (sampleOutside_m (.bound 0) (.bound 1) (.bound 2))
          (.forallMem _ (.imp (.atom ..) (.neg (.mem ..)))) (by decide)
          (triple M A₀ L₀ B₀) (triple M A L B)
          (Fin.cases ea (Fin.cases le (Fin.cases be (fun i => Fin.elim0 i))))
        rw [sampleOutside_sat_l,sampleOutside_sat_l] at tr
        exact tr.mp avoid
      exact mem x xa xL xb
  exact derived_filter_image_reduced_wellfounded z hw rV lV rW lW src dst map
    ex xx eξ oξ₀ eg trace

#print axioms sample_atom_full_wellfounded_of_asc

#print axioms actual_successor_compression_carrier_not_atomic

#print axioms compression_lift_complete
#print axioms compression_enriched_lift_not_atomic

#print axioms no_complete_uniform_compressed_samples
end Goldberg.Internal
