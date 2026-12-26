import Goldberg.MahloNormalMeasure
import YesMetaZFC.SetTheory.Ord.SubsetRank
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import Goldberg.ScottLemma211
import Goldberg.AscCover
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # The small-family step of Goldberg's well-founded extension argument

This module works in an arbitrary internal ZF model. The membership profile
of each ordinal is a set. Its first representative is canonical, and their
ordinal order type is small by the Hartogs bound. No representatives of
arbitrary families of sets are chosen. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

private set_predicate MissingProfile / missingProfile_m (S a p) in M :=
  ⟪∀ B, B ∈ p ↔ B ∈ S ∧ a ∉ B⟫

private set_predicate FirstProfile / firstProfile_m (f a) in M :=
  ⟪∃ p, rd_entry0_sat_l(a,p,f) ∧ ∀ b ∈ a, ¬ rd_entry0_sat_l(b,p,f)⟫

private set_predicate ProfileExclusion / profileExclusion_m (δ f a E) in M :=
  ⟪∃ p, rd_entry0_sat_l(a,p,f) ∧
    ∀ x, x ∈ E ↔ x ∈ δ ∧ ((∀ B ∈ p, ⊥) ∨ ¬ rd_entry0_sat_l(x,p,f))⟫

/-- Goldberg 3.5, in the small-family form used by 3.6. If there is no
injection of ε into the powerset of S, the ε-complete ordinal filter
has a single large set contained in every member of S. -/
theorem ordinal_filter_small_family_intersection
    {δ ε F S P : M.Domain} (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε)
    (fil : IsFilter_d (ℳ := M) δ F) (complete : OrdComplete z ε F)
    (sub : M.MemberSubset S F) (power : M.IsPowerSetOf P S)
    (small : ¬ M.CardinalLessOrEqual J ε P) :
    ∃ A, M.mem A F ∧ ∀ B, M.mem B S → M.MemberSubset A B := by
  let K := ZF.modelsKP z
  have profiles (a : M.Domain) : ∃ p, MissingProfile (M := M) S a p := by
    obtainₛ p,hp := ⟪B ∈ S | a ∉ B⟫
    exact ⟨p,hp⟩
  obtainₛ f,ff,hf := ⟪a ∈ δ ↦ p ∈ P | MissingProfile(S,a,p)⟫ using J
  · intro a _ p q hp hq
    exact z.1.eq_of_same_members p q (fun B => (hp B).trans (hq B).symm)
  · intro a p _ hp
    exact (power p).mpr fun B hB => ((hp B).mp hB).1
  obtainₛ R,hR := ⟪a ∈ δ | FirstProfile(f,a)⟫ using J
  have rδ : M.MemberSubset R δ := fun a ha => ((hR a).mp ha).1
  have firstUnique {a b p : M.Domain} (ha : M.mem a R) (hb : M.mem b R)
      (ap : M.PairMember J a p f) (bp : M.PairMember J b p f) : a = b := by
    have neg {x y : M.Domain} (hx : M.mem x R) (yx : M.mem y x)
        (xp : M.PairMember J x p f) (yp : M.PairMember J y p f) : False := by
      obtain ⟨q,xq,no⟩ := ((hR x).mp hx).2
      exact no y yx ((ff.1.2 x p q xp xq) ▸ yp)
    rcases od.compare_eq_l z.1 (rδ a ha) (rδ b hb) with eq | ab | ba
    · exact eq
    · exact (neg hb ab bp ap).elim
    · exact (neg ha ba ap bp).elim
  obtainₛ F₀,F₀fn,F₀r := ⟪a ∈ R ↦ p ∈ P | rd_entry0_sat_l(a,p,f)⟫ using J
  · intro a ha
    obtain ⟨p,_,ap⟩ := ff.2.2 a (rδ a ha)
    exact ⟨p,ap⟩
  · intro a _ p q ap aq
    exact ff.1.2 a p q ap aq
  · intro _ p _ ap
    exact ff.output_mem_of_pairMember ap
  have rinj : M.IsSetInjectionFromTo J F₀ R P := ⟨F₀fn,fun a b p ap bp =>
    firstUnique ((F₀r a p).mp ap).1 ((F₀r b p).mp bp).1 ((F₀r a p).mp ap).2 ((F₀r b p).mp bp).2⟩
  obtain ⟨γ,r,rank⟩ := or_subset_rank_l J z od rδ
  obtain ⟨l,lb,lr⟩ := ZF.exists_inverseBijectionWithPairs z J rank.2.1
  have γP : M.CardinalLessOrEqual J γ P := ZF.exists_compositionInjection z J lb.1 rinj
  have γε : M.mem γ ε := by
    rcases KP.ordinal_trichotomy_l K rank.1 oe with eq | lt | gt
    · exact (small (eq ▸ γP)).elim
    · exact lt
    · obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J (rank.1.transitive ε gt)
      obtain ⟨g,gi⟩ := γP
      exact (small (ZF.exists_compositionInjection z J hi gi)).elim
  have excludes (a : M.Domain) (ad : M.mem a δ) :
      ∃ E, ProfileExclusion (M := M) δ f a E ∧ M.mem E F := by
    obtain ⟨p,_,ap⟩ := ff.2.2 a ad
    obtainₛ E,hE := ⟪x ∈ δ | (∀ B ∈ p, ⊥) ∨ ¬ rd_entry0_sat_l(x,p,f)⟫ using J
    refine ⟨E,⟨p,ap,hE⟩,?_⟩
    rcases Classical.em (∃ B, M.mem B p) with ⟨B,hB⟩ | np
    · have BS := (((hf a p).mp ap).2 B |>.mp hB).1
      refine fil.2.2.1 B E (sub B BS) (fun x xB => (hE x).mpr
        ⟨fil.1 B (sub B BS) x xB,.inr fun xp => ?_⟩) (fun x xE => ((hE x).mp xE).1)
      exact (((hf x p).mp xp).2 B |>.mp hB).2 xB
    · have eq := z.1.eq_of_same_members E δ (fun x => ⟨fun hx => ((hE x).mp hx).1,
        fun xd => (hE x).mpr ⟨xd,.inl fun B BP => np ⟨B,BP⟩⟩⟩)
      exact eq.symm ▸ fil.2.1
  obtainₛ g,gg,hg := ⟪i ∈ γ ↦ E ∈ F | ∃ a, rd_entry0_sat_l(i,a,l) ∧ ProfileExclusion(δ,f,a,E) ∧ E ∈ F⟫ using J
  · intro i hi
    obtain ⟨a,ar,ia⟩ := lb.1.1.2.2 i hi
    obtain ⟨E,ex,EF⟩ := excludes a (rδ a ar)
    exact ⟨E,a,ia,ex,EF⟩
  · intro i _ E D hE hD
    obtain ⟨a,ia,⟨p,ap,readE⟩,_⟩ := hE
    obtain ⟨b,ib,⟨q,bq,readD⟩,_⟩ := hD
    obtain rfl := lb.1.1.1.2 i a b ia ib
    obtain rfl := ff.1.2 a p q ap bq
    exact z.1.eq_of_same_members E D (fun x => (readE x).trans (readD x).symm)
  · intro i E _ he
    exact he.choose_spec.2.2
  obtain ⟨A,AF,all⟩ := complete γ g γε gg
  refine ⟨A,AF,fun B BS x xA => ?_⟩
  apply Classical.byContradiction
  intro nxB
  have xd := fil.1 A AF x xA
  obtain ⟨p,_,xp⟩ := ff.2.2 x xd
  have Bp := ((hf x p).mp xp).2 B |>.mpr ⟨BS,nxB⟩
  obtainₛ T,hT := ⟪b ∈ δ | rd_entry0_sat_l(b,p,f)⟫ using J
  obtain ⟨a,aT,min⟩ := od.least_eq_l z.1 (fun b hb => ((hT b).mp hb).1)
    ⟨x,(hT x).mpr ⟨xd,xp⟩⟩
  obtain ⟨ad,ap⟩ := (hT a).mp aT
  have ra : M.mem a R := (hR a).mpr ⟨ad,p,ap,fun b ba bp => by
    rcases min b ((hT b).mpr ⟨od.transitive a ad b ba,bp⟩) with eq | lt
    · exact KP.mem_irrefl_d K a (eq ▸ ba)
    · exact KP.mem_irrefl_d K a ((od.mem ad).transitive b ba a lt)⟩
  obtain ⟨i,iγ,ia⟩ := lb.2 a ra
  obtain ⟨E,_,iE⟩ := gg.2.2 i iγ
  obtain ⟨a',ia',ex,_⟩ := ((hg i E).mp iE).2
  obtain rfl := lb.1.1.1.2 i a a' ia ia'
  obtain ⟨q,aq,hE⟩ := ex
  obtain rfl := ff.1.2 a p q ap aq
  exact (((hE x).mp (all i E iγ iE x xA)).2).elim (fun np => np B Bp) (fun no => no xp)



/-- Internal ordinal reduced well-foundedness, with independent domain
and ordinal range. Every internally coded nonempty family has a minimum
modulo the filter. -/
def ReducedWellFoundedOn (D η U : M.Domain) : Prop :=
  ∀ S, (∀ f, M.mem f S → M.IsSetFunctionFromTo J f D η) →
    (∃ f, M.mem f S) → ∃ f, M.mem f S ∧ ∀ g, M.mem g S → ¬ BelowMod U g f

private set_predicate KPrecomposition / kPrecomposition_m (D f g u) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x,y,u) ↔
    x ∈ D ∧ ∃ a, rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(a,y,g)⟫

/-- A Katětov map transfers internal well-foundedness even without
selecting any representatives of quotient classes. The set of composed
graphs is obtained directly by separation in a function space. -/
theorem push_reduced_wellfounded
    {D E η f W U : M.Domain} (ff : M.IsSetFunctionFromTo J f D E)
    (push : Fi_push_d J E f W U) (wf : ReducedWellFoundedOn z D η W) :
    ReducedWellFoundedOn z E η U := by
  intro S sf nonemptyS
  obtain ⟨P,hP⟩ := ZF.exists_functionSpace z J D η
  obtainₛ C,hC := ⟪u ∈ P | ∃ g ∈ S, KPrecomposition(D,f,g,u)⟫ using J
  have existsC (g : M.Domain) (gs : M.mem g S) :
      ∃ u, M.mem u C ∧ KPrecomposition (M := M) D f g u := by
    obtain ⟨u,uf,read⟩ := ZF.exists_compositionFunction z J ff (sf g gs)
    exact ⟨u,(hC u).mpr ⟨(hP u).mpr uf,g,gs,read⟩,read⟩
  obtain ⟨g,gs⟩ := nonemptyS
  obtain ⟨u,uc,_⟩ := existsC g gs
  obtain ⟨v,vc,vmin⟩ := wf C (fun v hv => (hP v).mp ((hC v).mp hv).1) ⟨u,uc⟩
  obtain ⟨_,g',g's,read⟩ := (hC v).mp vc
  refine ⟨g',g's,fun h hs ⟨A,AU,ha⟩ => ?_⟩
  obtain ⟨w,wc,wr⟩ := existsC h hs
  obtain ⟨_,B,BW,hB⟩ := (push A).mp AU
  refine vmin w wc ⟨B,BW,fun x hx => ?_⟩
  obtain ⟨a,aA,xa⟩ := (hB x).mp hx
  obtain ⟨y,t,ay,atg,yt⟩ := ha a aA
  have xd := ff.input_mem_of_pairMember xa
  exact ⟨y,t,(wr x y).mpr ⟨xd,a,xa,ay⟩,(read x t).mpr ⟨xd,a,xa,atg⟩,yt⟩

private set_predicate KPullRow / kPullRow_m (f g W i B) in M :=
  ⟪B ∈ W ∧ ∃ A, rd_entry0_sat_l(i,A,g) ∧ (∀ x, x ∈ B ↔ ∃ y ∈ A, rd_entry0_sat_l(x,y,f))⟫

/-- The preimages of a genuine internal family are assembled by uniqueness,
so a Katětov map also preserves the precise ordinal-indexed completeness. -/
theorem push_ordinal_complete
    {D E ν f W U : M.Domain} (ff : M.IsSetFunctionFromTo J f D E)
    (push : Fi_push_d J E f W U) (big : IsFilter_d (ℳ := M) D W)
    (complete : OrdComplete z ν W) :
    OrdComplete z ν U := by
  intro γ g γν gg
  obtainₛ h,hh,read := ⟪i ∈ γ ↦ B ∈ W | KPullRow(f,g,W,i,B)⟫ using J
  · intro i hi
    obtain ⟨A,AU,iA⟩ := gg.2.2 i hi
    obtain ⟨_,B,BW,pre⟩ := (push A).mp AU
    exact ⟨B,BW,A,iA,pre⟩
  · intro i _ B C hB hC
    obtain ⟨_,A,iA,preB⟩ := hB
    obtain ⟨_,A',iA',preC⟩ := hC
    obtain rfl := gg.1.2 i A A' iA iA'
    exact z.1.eq_of_same_members B C (fun x => (preB x).trans (preC x).symm)
  · intro _ _ _ hB
    exact hB.1
  obtain ⟨L,LW,all⟩ := complete γ h γν hh
  obtainₛ R,hR := ⟪y ∈ E | ∃ x ∈ L, rd_entry0_sat_l(x,y,f)⟫ using J
  have sub : M.MemberSubset R E := fun y yr => ((hR y).mp yr).1
  obtain ⟨B,pre⟩ := fe_pull_exists_l J z ff R
  have BW : M.mem B W := by
    refine big.2.2.1 L B LW (fun x xL => ?_)
      (fun x hx => ((pre x).mp hx).elim fun y hy => ff.input_mem_of_pairMember hy.2)
    obtain ⟨y,ye,xy⟩ := ff.2.2 x (big.1 L LW x xL)
    exact (pre x).mpr ⟨y,(hR y).mpr ⟨ye,x,xL,xy⟩,xy⟩
  refine ⟨R,(push R).mpr ⟨sub,B,BW,pre⟩,fun i A hi iA y yr => ?_⟩
  obtain ⟨_,x,xL,xy⟩ := (hR y).mp yr
  obtain ⟨C,_,iC⟩ := hh.2.2 i hi
  obtain ⟨_,A',iA',preC⟩ := ((read i C).mp iC).2
  obtain rfl := gg.1.2 i A A' iA iA'
  obtain ⟨y',y'A,xy'⟩ := (preC x).mp (all i C hi iC x xL)
  exact (ff.1.2 x y y' xy xy').symm ▸ y'A

set_predicate KHit / kHit_m (F σ a) in M :=
  ⟪∀ B ∈ σ, B ∈ F → a ∈ B⟫

private set_predicate KLeastOrDefault / kLeastOrDefault_m (δ F σ b a) in M :=
  ⟪(KHit(F,σ,a) ∧ ∀ t ∈ a, ¬ KHit(F,σ,t)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ ∀ t ∈ δ, ¬ KHit(F,σ,t))⟫

/-- Kunen's least-point map (Goldberg 3.4). Fineness is used only on
the cones of the filter members, and all choices of points are canonical. -/
theorem ordinal_filter_katetov
    {δ F Space W D₀ : M.Domain} (od : M.IsOrdinal δ)
    (fil : IsFilter_d (ℳ := M) δ F) (proper : Proper_d F)
    (big : IsFilter_d (ℳ := M) Space W) (D₀W : M.mem D₀ W)
    (hit : ∀ σ, M.mem σ D₀ → ∃ a, M.mem a δ ∧ KHit (M := M) F σ a)
    (fine : ∀ B, M.mem B F →
       ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :
    ∃ f, M.IsSetFunctionFromTo J f Space δ ∧
      ∀ B, M.mem B F → ∃ A, M.mem A W ∧ Fe_pull_d J f B A := by
  let K := ZF.modelsKP z
  obtain ⟨b,bδ⟩ := proper δ fil.2.1
  have total (σ : M.Domain) : ∃ a, M.mem a δ ∧ KLeastOrDefault (M := M) δ F σ b a := by
    obtainₛ A,hA := ⟪a ∈ δ | KHit(F,σ,a)⟫
    rcases Classical.em (∃ a, M.mem a A) with ha | no
    · obtain ⟨a,aA,min⟩ := od.least_eq_l z.1 (fun x hx => ((hA x).mp hx).1) ha
      obtain ⟨ad,ah⟩ := (hA a).mp aA
      refine ⟨a,ad,.inl ⟨ah,fun t ta ht => ?_⟩⟩
      rcases min t ((hA t).mpr ⟨od.transitive a ad t ta,ht⟩) with eq | lt
      · exact KP.mem_irrefl_d K a (eq ▸ ta)
      · exact KP.mem_irrefl_d K a ((od.mem ad).transitive t ta a lt)
    · exact ⟨b,bδ,.inr ⟨rfl,fun t td th => no ⟨t,(hA t).mpr ⟨td,th⟩⟩⟩⟩
  obtainₛ f,ff,hf := ⟪σ ∈ Space ↦ a ∈ δ | a ∈ δ ∧ KLeastOrDefault(δ,F,σ,b,a)⟫ using J
  · intro σ _ a b' ⟨aδ,ha⟩ ⟨b'δ,hb⟩
    rcases ha with ⟨ha,hmin⟩ | ⟨rfl,hn⟩ <;> rcases hb with ⟨hb,hmin'⟩ | ⟨rfl,hn'⟩
    · rcases od.compare_eq_l z.1 aδ b'δ with e | lt | gt
      · exact e
      · exact (hmin' a lt ha).elim
      · exact (hmin b' gt hb).elim
    · exact (hn' a aδ ha).elim
    · exact (hn b' b'δ hb).elim
    · rfl
  refine ⟨f,ff,fun B BF => ?_⟩
  obtain ⟨D,DW,cone⟩ := fine B BF
  obtain ⟨Y,YW,yd,yd₀⟩ := big.2.2.2 D D₀ DW D₀W
  obtain ⟨A,pre⟩ := fe_pull_exists_l J z ff B
  refine ⟨A,big.2.2.1 Y A YW (fun σ sy => ?_)
    (fun x hx => ((pre x).mp hx).elim fun y hy => ff.input_mem_of_pairMember hy.2),pre⟩
  obtain ⟨a,_,sa⟩ := ff.2.2 σ (big.1 Y YW σ sy)
  rcases ((hf σ a).mp sa).2.2 with ⟨ah,_⟩ | ⟨_,no⟩
  · exact (pre σ).mpr ⟨a,ah B (cone σ (yd σ sy)) BF,sa⟩
  · obtain ⟨t,td,th⟩ := hit σ (yd₀ σ sy)
    exact (no t td th).elim

/-- The extension part of Goldberg 3.6. The source fine ultrafilter
and its concentration hypothesis are precise inputs; the output is
an actual ultrafilter extending F, with completeness and internal
reduced well-foundedness preserved. No wellordering of the set of
all complete ultrafilters is asserted here. -/
theorem ordinal_filter_wellfounded_extension
    {δ ε ν η F Space W D₀ : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε)
    (fil : IsFilter_d (ℳ := M) δ F) (proper : Proper_d F)
    (complete : OrdComplete z ε F)
    (big : Maximal_d (ℳ := M) Space W) (bigComplete : OrdComplete z ν W)
    (wf : ReducedWellFoundedOn z Space η W) (D₀W : M.mem D₀ W)
    (small : ∀ σ, M.mem σ D₀ → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J ε P)
    (fine : ∀ B, M.mem B F →
       ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :
    ∃ U, M.MemberSubset F U ∧ Maximal_d (ℳ := M) δ U ∧
      OrdComplete z ν U ∧ ReducedWellFoundedOn z δ η U := by
  have hit (σ : M.Domain) (hs : M.mem σ D₀) :
      ∃ a, M.mem a δ ∧ KHit (M := M) F σ a := by
    obtain ⟨P,pow,no⟩ := small σ hs
    obtainₛ T,hT := ⟪B ∈ σ | B ∈ F⟫
    obtainₛ Q,hQ := ⟪𝒫(T)⟫
    have qP : M.MemberSubset Q P := fun A AQ =>
      (pow A).mpr fun x hx => ((hT x).mp ((hQ A).mp AQ x hx)).1
    have noQ : ¬ M.CardinalLessOrEqual J ε Q := by
      rintro ⟨g,gi⟩
      obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J qP
      exact no (ZF.exists_compositionInjection z J gi hi)
    obtain ⟨A,AF,sub⟩ := ordinal_filter_small_family_intersection z od oe fil complete
      (fun B BT => ((hT B).mp BT).2) hQ noQ
    obtain ⟨a,aA⟩ := proper A AF
    exact ⟨a,fil.1 A AF a aA,fun B BS BF => sub B ((hT B).mpr ⟨BS,BF⟩) a aA⟩
  obtain ⟨f,ff,pull⟩ := ordinal_filter_katetov z od fil proper big.1 D₀W hit fine
  obtain ⟨U,push,u⟩ := fi_push_ultra_l J z ff big
  refine ⟨U,fun B BF => (push B).mpr ?_,u,
    push_ordinal_complete z ff push big.1 bigComplete,push_reduced_wellfounded z ff push wf⟩
  obtain ⟨A,AW,pre⟩ := pull B BF
  exact ⟨fil.1 B BF,A,AW,pre⟩

/-- Maximality identifies the extension with the given measurable
ultrafilter. Thus a fine well-founded source upgrades this very
ultrafilter to ordinal-reduced well-foundedness and yields a genuine
normal measure, with no new completeness assumption on the pushforward. -/
theorem normal_measure_of_measurable_and_fine_source
    {ω δ ν F Space W D₀ : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal J ω δ) (ultra : Maximal_d (ℳ := M) δ F)
    (complete : OrdComplete z δ F) (free : Nonprincipal δ F)
    (big : Maximal_d (ℳ := M) Space W) (bigComplete : OrdComplete z ν W)
    (wf : ReducedWellFoundedOn z Space δ W) (D₀W : M.mem D₀ W)
    (small : ∀ σ, M.mem σ D₀ → ∃ P, M.IsPowerSetOf P σ ∧
      ¬ M.CardinalLessOrEqual J δ P)
    (fine : ∀ B, M.mem B F →
       ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :
    M.IsRegularCardinal J δ ∧ ∃ U, Maximal_d (ℳ := M) δ U ∧
      OrdNormal z δ U ∧
      (∀ C, YesMetaZFC.SetTheory.Ideal.Oc_club_d δ C → M.mem C U) := by
  obtain ⟨V,sub,vultra,_,vwf⟩ := ordinal_filter_wellfounded_extension z
    inf.1.1 inf.1.1 ultra.1 ultra.2.1 complete big bigComplete wf D₀W small fine
  have eq := z.1.eq_of_same_members V F
    (fun A => ⟨ultra.2.2 V vultra.1 vultra.2.1 sub A,sub A⟩)
  exact wellfounded_measurable_normal_measure z hw inf ultra complete free
    (show OrdReducedWellFounded z δ F from eq ▸ vwf)

private set_predicate KBelowEverywhere / kBelowEverywhere_m (A η f g) in M satisfies kBelowEverywhere_sat :=
  ⟪∀ x ∈ A, ∃ y ∈ η, ∃ v ∈ η, rd_entry0_sat_l(x,y,f) ∧
    rd_entry0_sat_l(x,v,g) ∧ y ∈ v⟫

private theorem kBelowEverywhere_delta {n : Nat} (A η f g : Term n) :
    Formula.IsDelta0 (kBelowEverywhere_m A η f g) :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.mem ..)))))

/-- The source part of Goldberg's Lemma 3.7. A seed-derived ultrafilter
from a limit-rank embedding has well-founded internal reduced products
for each ordinal range in the domain. The evaluator image is a set of
the ambient model, so actual internal subsets have minima; no assumption
that the ambient model is externally well-founded is used. -/
theorem derived_filter_reduced_wellfounded
    {ω α V W c d R T j D D' a η η' U : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (tw : M.TransitiveSet W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W j)
    (dedge : Rd_entry_d D D' j) (seed : M.mem a D')
    (ηedge : Rd_entry_d η η' j) (oη : M.IsOrdinal η)
    (trace : Ed_filter_d J j a D U) :
    ReducedWellFoundedOn z D η U := by
  let tv := v_transitive_l J hv
  let K := ZF.modelsKP z
  have od' := map.ordinal_l z hw tv tw src dst ηedge oη
  have bound : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  have dv := map.1.1.input_mem_of_pairMember dedge
  have ev := map.1.1.input_mem_of_pairMember ηedge
  obtain ⟨B,bV,db,eb⟩ := v_joint_bound_l J hv dv ev
  have eval {f : M.Domain} (ff : M.IsSetFunctionFromTo J f D η) :
      ∃ y, M.mem y η' ∧ Ee_value_d j a f y ∧
        ∀ y', Ee_value_d j a f y' → y' = y := by
    have fV := v_relation_mem_l J hv lv bV (F := f) (fun p pp => by
      obtain ⟨b,t,hp⟩ := ff.1.1 p pp
      have bt : M.PairMember J b t f := ⟨p,hp,pp⟩
      exact ⟨b,db b (ff.input_mem_of_pairMember bt),t,eb t (ff.output_mem_of_pairMember bt),hp⟩)
    obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fV
    have ff' := fn0_function_l K ((map.function_l z hw tv tw src dst dedge ηedge fe).mp
      (fn0_of_function_l K ff))
    obtain ⟨y,yη,ay⟩ := ff'.2.2 a seed
    refine ⟨y,yη,⟨f',fe,ay⟩,fun y' ⟨t,ft,ay'⟩ => ?_⟩
    have eq := map.1.1.1.2 f t f' ft fe
    exact ff'.1.2 a y' y (eq ▸ ay') ay
  have order {f g y v : M.Domain} (ff : M.IsSetFunctionFromTo J f D η)
      (gf : M.IsSetFunctionFromTo J g D η)
      (ef : Ee_value_d j a f y) (eg : Ee_value_d j a g v) :
      BelowMod U f g → M.mem y v := by
    rintro ⟨A,AU,hA⟩
    obtain ⟨ad,A',Ae,aa⟩ := (trace A).mp AU
    obtain ⟨f',fe,ay⟩ := ef
    obtain ⟨g',ge,av⟩ := eg
    have ff' := fn0_function_l K ((map.function_l z hw tv tw src dst dedge ηedge fe).mp
      (fn0_of_function_l K ff))
    have gf' := fn0_function_l K ((map.function_l z hw tv tw src dst dedge ηedge ge).mp
      (fn0_of_function_l K gf))
    have ant : KBelowEverywhere (M := M) A η f g := by
      intro x hx
      obtain ⟨p,q,xp,xq,pq⟩ := hA x hx
      exact ⟨p,ff.output_mem_of_pairMember xp,q,gf.output_mem_of_pairMember xq,xp,xq,pq⟩
    have tr := bound (kBelowEverywhere_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (kBelowEverywhere_delta ..) (by decide)
      (quadruple M A η f g) (quadruple M A' η' f' g')
      (Fin.cases Ae (Fin.cases ηedge (Fin.cases fe (Fin.cases ge (fun i => Fin.elim0 i)))))
    rw [kBelowEverywhere_sat z.1,kBelowEverywhere_sat z.1] at tr
    obtain ⟨p,_,q,_,ap,aq,pq⟩ := tr.mp ant a aa
    exact ff'.1.2 a p y ap ay ▸ (gf'.1.2 a q v aq av ▸ pq)
  intro S sf hs
  obtainₛ A,hA := ⟪y ∈ η' | ∃ f ∈ S, Ee_value_d(j,a,f,y)⟫
  have nonemptyA : ∃ y, M.mem y A := by
    obtain ⟨f,fs⟩ := hs
    obtain ⟨y,yη,ey,_⟩ := eval (sf f fs)
    exact ⟨y,(hA y).mpr ⟨yη,f,fs,ey⟩⟩
  obtain ⟨y,yA,least⟩ := od'.least_eq_l z.1 (fun y hy => ((hA y).mp hy).1) nonemptyA
  obtain ⟨yη,f,fs,ey⟩ := (hA y).mp yA
  refine ⟨f,fs,fun g gs lt => ?_⟩
  obtain ⟨v,vη,ez,_⟩ := eval (sf g gs)
  have vy := order (sf g gs) (sf f fs) ez ey lt
  rcases least v ((hA v).mpr ⟨vη,g,gs,ez⟩) with eq | gt
  · exact KP.mem_irrefl_d K y (eq ▸ vy)
  · exact KP.mem_irrefl_d K y ((od'.mem yη).transitive v vy y gt)

private set_predicate KBoundedReduction / kBoundedReduction_m (U η f g) in M :=
  ⟪∃ A ∈ U, KBelowEverywhere(A,η,f,g)⟫

private theorem kBoundedReduction_delta {n : Nat} (U η f g : Term n) :
    Formula.IsDelta0 (kBoundedReduction_m U η f g) :=
  .existsMem _ (kBelowEverywhere_delta ..)

private set_predicate KFamilyMin / kFamilyMin_m (D η U S) in M satisfies kFamilyMin_sat :=
  ⟪(∀ f ∈ S, fn0_sat_l(D,η,f)) → (∃ f ∈ S, ¬ ⊥) →
    ∃ f ∈ S, ∀ g ∈ S, ¬ KBoundedReduction(U,η,g,f)⟫

private theorem kFamilyMin_delta {n : Nat} (D η U S : Term n) :
    Formula.IsDelta0 (kFamilyMin_m D η U S) :=
  .imp (.forallMem _ (fn0_delta_l ..)) (.imp (.existsMem _ (.neg .falsum))
    (.existsMem _ (.forallMem _ (.neg (kBoundedReduction_delta ..)))))

private noncomputable def kInternalWf_m {n : Nat} (D η U : Term n) : Formula 1 n :=
  .forallE (kFamilyMin_m D.weaken η.weaken U.weaken .newest)

private theorem kInternalWf_iff
    {α V : M.Domain} (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V})
    {n : Nat} (ρ : Env (rt_model_l V ne) n) (D η U : Term n) :
    Formula.satisfies ρ (kInternalWf_m D η U) ↔
      ReducedWellFoundedOn z (D.eval ρ).val (η.eval ρ).val (U.eval ρ).val := by
  let K := ZF.modelsKP z
  have tv := v_transitive_l J hv
  let d := (D.eval ρ).val
  let e := (η.eval ρ).val
  let u := (U.eval ρ).val
  have read (S : (rt_model_l V ne).Domain) :
      Formula.satisfies (ρ.push S) (kFamilyMin_m D.weaken η.weaken U.weaken .newest) ↔
      KFamilyMin (M := M) d e u S.val := by
    have h := rt_model_delta_l tv ne (kFamilyMin_delta D.weaken η.weaken U.weaken .newest) (ρ.push S)
    rw [kFamilyMin_sat z.1] at h
    have terms (A : Term n) :
        A.weaken.eval (image_env_l Subtype.val (ρ.push S)) = (A.eval ρ).val := by
      cases A <;> rfl
    rw [terms,terms,terms] at h
    exact h
  have reduce (f g : M.Domain) (ff : Fn0_d d e f) (gf : Fn0_d d e g) :
      KBoundedReduction (M := M) u e f g ↔ BelowMod u f g := by
    constructor
    · rintro ⟨A,AU,all⟩
      exact ⟨A,AU,fun x hx => by
        obtain ⟨y,_,v,_,xy,xv,yv⟩ := all x hx
        exact ⟨y,v,xy,xv,yv⟩⟩
    · rintro ⟨A,AU,all⟩
      exact ⟨A,AU,fun x hx => by
        obtain ⟨y,v,xy,xv,yv⟩ := all x hx
        exact ⟨y,(ff.bound_l xy).2,v,(gf.bound_l xv).2,xy,xv,yv⟩⟩
  simp only [kInternalWf_m,Formula.satisfies_forall_iff,read]
  constructor
  · intro h S sf neS
    obtain ⟨P,pv,space⟩ := v_fspace_exists_l J K hv lv (D.eval ρ).property (η.eval ρ).property
    have SS : M.mem S V := v_subset_mem_l J hv pv
      (fun f fs => (space f).mpr (fn0_of_function_l K (sf f fs)))
    have f0 : ∀ f, M.mem f S → Fn0_d d e f := fun f fs => fn0_of_function_l K (sf f fs)
    obtain ⟨f,fs,fmin⟩ := h ⟨S,SS⟩ f0 (neS.imp fun _ fs => ⟨fs,id⟩)
    exact ⟨f,fs,fun g gs lt => fmin g gs ((reduce g f (f0 g gs) (f0 f fs)).mpr lt)⟩
  · intro h S sf ns
    obtain ⟨f,fs,min⟩ := h S.val (fun f fs => fn0_function_l K (sf f fs))
      (ns.imp fun f hf => hf.1)
    exact ⟨f,fs,fun g gs lt => min g gs ((reduce g f (sf g gs) (sf f fs)).mp lt)⟩

/-- Bounded-range version of Goldberg 3.7: in the target limit-rank
segment, the image of the derived ultrafilter is genuinely
η'-well-founded for η' = j(η). This conclusion is absolute to the
ambient model because every subset of the function space lies within
the target rank. General unrestricted ranges are not asserted. -/
theorem derived_filter_image_reduced_wellfounded
    {ω α β V W c d R T j D D' a η η' U U' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (hw' : V_d J β W) (lw : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W j)
    (dedge : Rd_entry_d D D' j) (seed : M.mem a D')
    (ηedge : Rd_entry_d η η' j) (oη : M.IsOrdinal η)
    (uedge : Rd_entry_d U U' j) (trace : Ed_filter_d J j a D U) :
    ReducedWellFoundedOn z D' η' U' := by
  have tw := v_transitive_l J hw'
  let dv : {x // M.mem x V} := ⟨D,map.1.1.input_mem_of_pairMember dedge⟩
  let dw : {x // M.mem x W} := ⟨D',map.1.1.output_mem_of_pairMember dedge⟩
  let nv : Nonempty {x // M.mem x V} := ⟨dv⟩
  let nw : Nonempty {x // M.mem x W} := ⟨dw⟩
  let ρ : Env (rt_model_l V nv) 3 := triple (rt_model_l V nv) dv
    ⟨η,map.1.1.input_mem_of_pairMember ηedge⟩ ⟨U,map.1.1.input_mem_of_pairMember uedge⟩
  let τ : Env (rt_model_l W nw) 3 := triple (rt_model_l W nw) dw
    ⟨η',map.1.1.output_mem_of_pairMember ηedge⟩ ⟨U',map.1.1.output_mem_of_pairMember uedge⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ nv nw
    (kInternalWf_m (.bound 0) (.bound 1) (.bound 2)) (by decide) ρ τ
    (Fin.cases dedge (Fin.cases ηedge (Fin.cases uedge (fun i => Fin.elim0 i))))
  exact (kInternalWf_iff z hw' lw nw τ (.bound 0) (.bound 1) (.bound 2)).mp
    (transfer.mp ((kInternalWf_iff z hv lv nv ρ (.bound 0) (.bound 1) (.bound 2)).mpr
      (derived_filter_reduced_wellfounded z hw hv lv tw src dst map dedge seed ηedge oη trace)))

private set_predicate KUltraBounded / kUltraBounded_m (D P U) in M satisfies kUltraBounded_sat :=
  ⟪U ⊆ P ∧ D ∈ U ∧
    (∀ A ∈ U, ∃ x ∈ A, ¬ ⊥) ∧
    (∀ A ∈ U, ∀ B ∈ P, A ⊆ B → B ∈ U) ∧
    (∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, C ⊆ A ∧ C ⊆ B) ∧
    ∀ A ∈ P, ∀ B ∈ P, (∀ x ∈ D, x ∈ B ↔ x ∉ A) → A ∈ U ∨ B ∈ U⟫

private theorem kUltraBounded_delta {n : Nat} (D P U : Term n) :
    Formula.IsDelta0 (kUltraBounded_m D P U) :=
  .conj (.atom ..) (.conj (.mem ..)
    (.conj (.forallMem _ (.existsMem _ (.neg .falsum)))
      (.conj (.forallMem _ (.forallMem _ (.imp (.atom ..) (.mem ..))))
        (.conj (.forallMem _ (.forallMem _ (.existsMem _ (.conj (.atom ..) (.atom ..)))))
          (.forallMem _ (.forallMem _ (.imp (.forallMem _ (.iff (.mem ..) (.neg (.mem ..))))
            (.disj (.mem ..) (.mem ..)))))))))

include z in
private theorem kUltraBounded_iff {D P U : M.Domain} (pow : M.IsPowerSetOf P D) :
    KUltraBounded (M := M) D P U ↔ Maximal_d (ℳ := M) D U := by
  let K := ZF.modelsKP z
  constructor
  · rintro ⟨sub,top,proper,up,meets,decides⟩
    apply maximal_of_decides_d K
      ⟨fun A AU => (pow A).mp (sub A AU),top,fun A B AU ab bd => up A AU B ((pow B).mpr bd) ab,fun A B AU BU => meets A AU B BU⟩
      (fun A AU => (proper A AU).imp fun x hx => hx.1)
    intro A B ad hc
    exact decides A ((pow A).mpr ad) B ((pow B).mpr fun x hx => ((hc x).mp hx).1)
      (fun x xd => (hc x).trans ⟨And.right,fun ha => ⟨xd,ha⟩⟩)
  · intro h
    refine ⟨fun A AU => (pow A).mpr (h.1.1 A AU),h.1.2.1,fun A AU =>
      (h.2.1 A AU).imp fun x hx => ⟨hx,id⟩,fun A AU B BP sub =>
      h.1.2.2.1 A B AU sub ((pow B).mp BP),fun A AU B BU => h.1.2.2.2 A B AU BU,?_⟩
    intro A AP B BP comp
    exact maximal_decides_d K pow h ((pow A).mp AP) (fun x => ⟨fun xb =>
      ⟨(pow B).mp BP x xb,(comp x ((pow B).mp BP x xb)).mp xb⟩,
      fun ⟨xd,xa⟩ => (comp x xd).mpr xa⟩)

private set_predicate KFineBounded / kFineBounded_m (Y U) in M satisfies kFineBounded_sat :=
  ⟪∀ b ∈ Y, ∃ D ∈ U, ∀ σ ∈ D, b ∈ σ⟫

private theorem kFineBounded_delta {n : Nat} (Y U : Term n) :
    Formula.IsDelta0 (kFineBounded_m Y U) :=
  .forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))

/-- A true powerset is preserved between limit-rank segments (all
subsets of the relevant set are already inside the segment). -/
private theorem full_power_image
    {ω α β V W c d R T j D D' P P' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (hw' : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W j)
    (de : Rd_entry_d D D' j) (pe : Rd_entry_d P P' j) (hp : M.IsPowerSetOf P D) :
    M.IsPowerSetOf P' D' := by
  have dv := map.1.1.input_mem_of_pairMember de
  have dw := map.1.1.output_mem_of_pairMember de
  have move := map.power_l z hw (v_transitive_l J hv) (v_transitive_l J hw') src dst de pe
    (fun A => (hp A).trans ⟨fun h => ⟨v_subset_mem_l J hv dv h,h⟩,And.right⟩)
  exact fun A => (move A).trans ⟨And.right,fun h => ⟨v_subset_mem_l J hw' dw h,h⟩⟩

private set_predicate KSmallPower / kSmallPower_m (δ σ) in M satisfies kSmallPower_sat :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,σ) ∧ ¬ ∃ g, co_inj0_sat_l(δ,P,g)⟫

private theorem kSmallPower_iff
    {α V : M.Domain} (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V})
    {n : Nat} (ρ : Env (rt_model_l V ne) n) (δ σ : Term n) :
    Formula.satisfies ρ (kSmallPower_m δ σ) ↔
      KSmallPower (M := M) (δ.eval ρ).val (σ.eval ρ).val := by
  let d := (δ.eval ρ).val
  let s := (σ.eval ρ).val
  let dv := (δ.eval ρ).property
  let sv := (σ.eval ρ).property
  have tv := v_transitive_l J hv
  let K := ZF.modelsKP z
  have full (P : (rt_model_l V ne).Domain) :
      (rt_model_l V ne).IsPowerSetOf P (σ.eval ρ) ↔ M.IsPowerSetOf P.val s := by
    constructor
    · intro p A
      constructor
      · intro AP
        exact fun x xa => (p ⟨A,tv P.val P.property A AP⟩).mp AP
          ⟨x,tv A (tv P.val P.property A AP) x xa⟩ xa
      · intro As
        exact (p ⟨A,v_subset_mem_l J hv sv As⟩).mpr fun t ht => As t.val ht
    · intro p A
      exact (p A.val).trans ⟨fun as' t ht => as' t.val ht,fun as' x hx =>
        as' ⟨x,tv A.val A.property x hx⟩ hx⟩
  have inj (P : (rt_model_l V ne).Domain) (g : (rt_model_l V ne).Domain) :
      Formula.satisfies ((ρ.push P).push g)
        (co_inj0_m δ.weaken.weaken (.bound 1) .newest) ↔
      M.IsSetInjectionFromTo J g.val d P.val := by
    have h := (rt_model_delta_l tv ne (co_inj0_delta_l δ.weaken.weaken (.bound 1) .newest)
      ((ρ.push P).push g)).trans ((co_inj0_sat_l z.1 ..).trans (co_inj0_iff_l K))
    cases δ <;> exact h
  have small (P : (rt_model_l V ne).Domain) :
      (¬ ∃ g : (rt_model_l V ne).Domain, M.IsSetInjectionFromTo J g.val d P.val) ↔
      ¬ M.CardinalLessOrEqual J d P.val := by
    constructor
    · rintro no ⟨g,gi⟩
      obtain ⟨B,Bv,dB,pB⟩ := v_joint_bound_l J hv dv P.property
      have gv := v_relation_mem_l J hv lv Bv (F := g) (fun x hx => by
        obtain ⟨y,t,pair⟩ := gi.1.1.1 x hx
        have yt : M.PairMember J y t g := ⟨x,pair,hx⟩
        exact ⟨y,dB y (gi.1.input_mem_of_pairMember yt),t,pB t (gi.1.output_mem_of_pairMember yt),pair⟩)
      exact no ⟨⟨g,gv⟩,gi⟩
    · rintro no ⟨g,gi⟩
      exact no ⟨g.val,gi⟩
  simp only [kSmallPower_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isPowerSet_iff,Formula.satisfies_neg_iff,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest,full,KSmallPower]
  constructor
  · rintro ⟨P,p,h⟩
    exact ⟨P.val,p,fun ⟨g,gi⟩ => (small P).mp (fun ⟨g',gi'⟩ =>
      h ⟨g',(inj P g').mpr gi'⟩) ⟨g,(co_inj0_iff_l K).mp gi⟩⟩
  · rintro ⟨P,p,h⟩
    let P' : (rt_model_l V ne).Domain := ⟨P,v_power_mem_l J hv lv sv p⟩
    exact ⟨P',p,fun ⟨g,gi⟩ => h ⟨g.val,(co_inj0_iff_l K).mpr ((inj P' g).mp gi)⟩⟩

private noncomputable def kGoodSet_m {n : Nat} (D C δ : Term n) : Formula 1 n :=
  Formula.forallMem D (.iff (.mem .newest C.weaken) (kSmallPower_m δ.weaken .newest))

private theorem kGoodSet_iff {α V : M.Domain} (hv : V_d J α V) (lv : M.IsLimitOrdinal α)
    (ne : Nonempty {x : M.Domain // M.mem x V}) {n : Nat}
    (ρ : Env (rt_model_l V ne) n) (D C δ : Term n) :
    Formula.satisfies ρ (kGoodSet_m D C δ) ↔
      ∀ σ, M.mem σ (D.eval ρ).val →
        (M.mem σ (C.eval ρ).val ↔ KSmallPower (M := M) (δ.eval ρ).val σ) := by
  have tr := v_transitive_l J hv
  simp only [kGoodSet_m,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,kSmallPower_iff z hv lv ne,Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]
  constructor
  · intro h σ σd
    exact h ⟨σ,tr _ (D.eval ρ).property σ σd⟩ σd
  · exact fun h σ σd => h σ.val σd

/-- Fine source for the normalization application of Goldberg 3.6.
Fix an almost-supercompact threshold θ. If ε does not inject into
P(Vθ), a small source embedding with δ, ε and ξ in the range yields a fine
ultrafilter on P(P(δ)), concentrating on sets with powerset Hartogs
bound at most ε. The same exact ultrafilter has internally well-founded
ordinal reduced product for functions valued in any one prescribed ξ. The proof uses
bounded-rank absoluteness instead of the unrestricted assertion of 3.7. -/
theorem fine_wellfounded_source_of_almostSupercompact_at_threshold
    {ω θ Z PZ δ ε ξ : M.Domain} (hw : M.IsOmega ω) (wθ : M.mem ω θ)
    (asc : AlmostSupercompactLimit z ω θ) (rankZ : V_d J θ Z)
    (pZ : M.IsPowerSetOf PZ Z) (no : ¬ M.CardinalLessOrEqual J ε PZ)
    (oξ : M.IsOrdinal ξ) :
    ∃ Y Space W C, M.IsPowerSetOf Y δ ∧ M.IsPowerSetOf Space Y ∧
      Maximal_d (ℳ := M) Space W ∧ ReducedWellFoundedOn z Space ξ W ∧
      M.mem C W ∧ (∀ σ, M.mem σ C →
        ∃ P, M.IsPowerSetOf P σ ∧ ¬ M.CardinalLessOrEqual J ε P) ∧
      (∀ B, M.mem B Y → ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) := by
  let K := ZF.modelsKP z
  obtain ⟨p₀,hp₀⟩ := (kp_pair_l K).total δ ξ
  obtain ⟨p,hp⟩ := (kp_pair_l K).total p₀ ε
  obtain ⟨β,V',rv',lv',pV',θV',_,_⟩ := limit_rank_for_parameters z
    (A := p) (ρ := θ) (lam := θ) (ζ := θ)
  have θβ := ZF.v_ordinal_height_l z rv' (v_ordinal_l J rankZ) θV'
  obtain ⟨α,V,c,d,R,T,j,q,αθ,rv,lv,src,dst,map,_,qe⟩ :=
    asc ω β V' p wθ θβ rv' lv' pV'
  have tv := v_transitive_l J rv
  have tw := v_transitive_l J rv'
  obtain ⟨q₀,ε₀,_,_,_,qe₀,εe⟩ := map.kpair_preimage_l z hw tv tw src dst qe hp
  obtain ⟨e,ξ₀,_,_,_,de,ξe⟩ := map.kpair_preimage_l z hw tv tw src dst qe₀ hp₀
  have εV' := map.1.1.output_mem_of_pairMember εe
  have ε₀V := map.1.1.input_mem_of_pairMember εe
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tv tw src dst map
  let ρ₁ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  have oξ₀ : M.IsOrdinal ξ₀ := by
    have tr := bd (KP.ord0_m (.bound 0)) (KP.ord0_delta_l ..) (by decide)
      (ρ₁ ξ₀) (ρ₁ ξ) (fun _ => ξe)
    rw [KP.ord0_sat_l K,KP.ord0_sat_l K] at tr
    exact tr.mpr oξ
  have ev := map.1.1.input_mem_of_pairMember de
  obtainₛ Y₀,hY₀ := ⟪𝒫(e)⟫
  have yv := v_power_mem_l J rv lv ev hY₀
  obtain ⟨Y,yv',ye⟩ := map.1.1.2.2 Y₀ yv
  have hY := full_power_image z hw rv rv' src dst map de ye hY₀
  obtainₛ Space₀,hSpace₀ := ⟪𝒫(Y₀)⟫
  have sv := v_power_mem_l J rv lv yv hSpace₀
  obtain ⟨Space,sv',se⟩ := map.1.1.2.2 Space₀ sv
  have hSpace := full_power_image z hw rv rv' src dst map ye se hSpace₀
  obtainₛ a,ha := ⟪y ∈ Y | ∃ x ∈ Y₀, rd_entry0_sat_l(x,y,j)⟫ using J
  have ay : M.MemberSubset a Y := fun y ya => ((ha y).mp ya).1
  have aSpace : M.mem a Space := (hSpace a).mpr ay
  obtainₛ P₀,hP₀ := ⟪𝒫(Space₀)⟫
  have pv := v_power_mem_l J rv lv sv hP₀
  obtain ⟨P,_,pe⟩ := map.1.1.2.2 P₀ pv
  have hP := full_power_image z hw rv rv' src dst map se pe hP₀
  obtainₛ e₀,he₀ := ⟪∅[M]⟫
  let emb := (show Spred_emb_d J ω V e₀ V' e₀ j from
    ⟨c,R,d,T,src.empty_pred_l J he₀,dst.empty_pred_l J he₀,map⟩)
  obtain ⟨U,trace,ultra⟩ := ed_ultrafilter_l J z hw emb tv tw hP₀ pv se aSpace
  have uv := v_subset_mem_l J rv pv (fun B BU => (hP₀ B).mpr (ultra.1.1 B BU))
  obtain ⟨W,wv',ue⟩ := map.1.1.2.2 U uv
  have utransfer := bd (kUltraBounded_m (.bound 0) (.bound 1) (.bound 2))
    (kUltraBounded_delta ..) (by decide) (triple M Space₀ P₀ U)
    (triple M Space P W) (Fin.cases se (Fin.cases pe (Fin.cases ue (fun i => Fin.elim0 i))))
  rw [kUltraBounded_sat,kUltraBounded_sat] at utransfer
  have ultW := (kUltraBounded_iff z hP).mp (utransfer.mp ((kUltraBounded_iff z hP₀).mpr ultra))
  have fine : KFineBounded (M := M) Y₀ U := by
    intro b by₀
    obtain ⟨b',_,be⟩ := map.1.1.2.2 b (tv Y₀ yv b by₀)
    have by' := (map.member_l J z hw src dst be ye).mp by₀
    have ba := (ha b').mpr ⟨by',b,by₀,be⟩
    obtainₛ H,hH := ⟪x ∈ Space₀ | b ∈ x⟫
    have hsub : M.MemberSubset H Space₀ := fun x hx => ((hH x).mp hx).1
    obtain ⟨H',_,hE⟩ := map.1.1.2.2 H (v_subset_mem_l J rv sv hsub)
    let φ : Formula 1 3 := Formula.forallMem (.bound 0)
      (.iff (.mem .newest (.bound 2)) (.mem (.bound 3) .newest))
    have move := bd φ (.forallMem _ (.iff (.mem ..) (.mem ..))) (by decide)
      (triple M Space₀ H b) (triple M Space H' b')
      (Fin.cases se (Fin.cases hE (Fin.cases be (fun i => Fin.elim0 i))))
    simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff] at move
    have haH := (move.mp (fun x xd => (hH x).trans ⟨And.right,fun h => ⟨xd,h⟩⟩) a aSpace).mpr ba
    exact ⟨H,(trace H).mpr ⟨hsub,H',hE,haH⟩,fun σ hs => ((hH σ).mp hs).2⟩
  let ρ₂ (x y : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have ftransfer := bd (kFineBounded_m (.bound 0) (.bound 1)) (kFineBounded_delta ..)
    (by decide) (ρ₂ Y₀ U) (ρ₂ Y W) (Fin.cases ye (Fin.cases ue (fun i => Fin.elim0 i)))
  rw [kFineBounded_sat,kFineBounded_sat] at ftransfer
  have wfW := derived_filter_image_reduced_wellfounded z hw rv lv rv' lv' src dst map
    se aSpace ξe oξ₀ ue trace
  have aSmall : KSmallPower (M := M) ε a := by
    obtainₛ Pa,hPa := ⟪𝒫(a)⟫
    obtainₛ f,ff,hf := ⟪y ∈ a ↦ x ∈ Z | x ∈ Y₀ ∧ rd_entry0_sat_l(x,y,j)⟫ using J
    · intro y _ x x' hx hx'
      exact map.1.2 x x' y hx.2 hx'.2
    · intro y x _ hx
      exact ZF.v_mono_l J z rv rankZ ((v_ordinal_l J rankZ).transitive α αθ) x (tv Y₀ yv x hx.1)
    have ff_inj : M.IsSetInjectionFromTo J f a Z := ⟨ff,fun y y' x yx y'x =>
      map.1.1.1.2 x y y' ((hf y x).mp yx).2.2 ((hf y' x).mp y'x).2.2⟩
    obtain ⟨F,Fi⟩ := ZF.power_injection_l J z hPa pZ ff_inj
    refine ⟨Pa,hPa,fun ⟨g,gi⟩ => no ?_⟩
    exact ZF.exists_compositionInjection z J ((co_inj0_iff_l K).mp gi) Fi
  obtainₛ C₀,hC₀ := ⟪σ ∈ Space₀ | KSmallPower(ε₀,σ)⟫
  have csub : M.MemberSubset C₀ Space₀ := fun σ hs => ((hC₀ σ).mp hs).1
  have cv := v_subset_mem_l J rv sv csub
  obtain ⟨C,cv',ce⟩ := map.1.1.2.2 C₀ cv
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ε₀,ε₀V⟩⟩
  let nw : Nonempty {x // M.mem x V'} := ⟨⟨ε,εV'⟩⟩
  let ρ : Env (rt_model_l V nv) 3 := triple (rt_model_l V nv) ⟨Space₀,sv⟩ ⟨C₀,cv⟩ ⟨ε₀,ε₀V⟩
  let τ : Env (rt_model_l V' nw) 3 := triple (rt_model_l V' nw) ⟨Space,sv'⟩ ⟨C,cv'⟩ ⟨ε,εV'⟩
  have stransfer := spred_source_l J z hw emb nv nw (kGoodSet_m (.bound 0) (.bound 1) (.bound 2))
    (by decide) ρ τ (Fin.cases se (Fin.cases ce (Fin.cases εe (fun i => Fin.elim0 i))))
  have good := (kGoodSet_iff z rv' lv' nw τ (.bound 0) (.bound 1) (.bound 2)).mp
    (stransfer.mp ((kGoodSet_iff z rv lv nv ρ (.bound 0) (.bound 1) (.bound 2)).mpr
      (fun σ ss => (hC₀ σ).trans ⟨And.right,fun h => ⟨ss,h⟩⟩)))
  have cU := (trace C₀).mpr ⟨csub,C,ce,(good a aSpace).mpr aSmall⟩
  have cW := (map.member_l J z hw src dst ce ue).mp cU
  refine ⟨Y,Space,W,C,hY,hSpace,ultW,wfW,cW,?_,ftransfer.mp fine⟩
  intro σ σC
  have σs := (map.subset_l z hw tv tw src dst ce se).mp csub σ σC
  obtain ⟨Q,hQ,nQ⟩ := (good σ σs).mp σC
  exact ⟨Q,hQ,fun ⟨g,gi⟩ => nQ ⟨g,(co_inj0_iff_l K).mpr gi⟩⟩

/-- Carrier-specific threshold version, used for normalization. -/
theorem fine_wellfounded_source_of_almostSupercompact_at
    {ω θ Z PZ δ ξ : M.Domain} (hw : M.IsOmega ω) (wθ : M.mem ω θ)
    (asc : AlmostSupercompactLimit z ω θ) (rankZ : V_d J θ Z)
    (pZ : M.IsPowerSetOf PZ Z) (no : ¬ M.CardinalLessOrEqual J δ PZ)
    (oξ : M.IsOrdinal ξ) :
    ∃ Y Space W C, M.IsPowerSetOf Y δ ∧ M.IsPowerSetOf Space Y ∧
      Maximal_d (ℳ := M) Space W ∧ ReducedWellFoundedOn z Space ξ W ∧
      M.mem C W ∧ (∀ σ, M.mem σ C →
        ∃ P, M.IsPowerSetOf P σ ∧ ¬ M.CardinalLessOrEqual J δ P) ∧
      (∀ B, M.mem B Y → ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :=
  fine_wellfounded_source_of_almostSupercompact_at_threshold z hw wθ asc rankZ pZ no oξ

/-- Specialize the fine-source construction to ordinal functions
valued in the underlying ordinal δ. -/
theorem fine_wellfounded_source_of_almostSupercompact
    {ω θ Z PZ δ : M.Domain} (hw : M.IsOmega ω) (wθ : M.mem ω θ)
    (asc : AlmostSupercompactLimit z ω θ) (rankZ : V_d J θ Z)
    (pZ : M.IsPowerSetOf PZ Z) (no : ¬ M.CardinalLessOrEqual J δ PZ)
    (od : M.IsOrdinal δ) :
    ∃ Y Space W C, M.IsPowerSetOf Y δ ∧ M.IsPowerSetOf Space Y ∧
      Maximal_d (ℳ := M) Space W ∧ ReducedWellFoundedOn z Space δ W ∧
      M.mem C W ∧ (∀ σ, M.mem σ C →
        ∃ P, M.IsPowerSetOf P σ ∧ ¬ M.CardinalLessOrEqual J δ P) ∧
      (∀ B, M.mem B Y → ∃ D, M.mem D W ∧ ∀ σ, M.mem σ D → M.mem B σ) :=
  fine_wellfounded_source_of_almostSupercompact_at z hw wθ asc rankZ pZ no od

/-- Well-foundedness in all ordinal ranges for all sufficiently high
δ-complete ordinal filters. Unlike a claim that their enlargements are
simultaneously chosen, the restriction conclusion is about the given
filter itself. A different fine source may be used for each range. -/
theorem eventual_full_filter_wellfounded_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ δ F, M.mem b δ → M.IsOrdinal δ → IsFilter_d (ℳ := M) δ F → Proper_d F →
        OrdComplete z δ F → ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z δ ξ F := by
  let K := ZF.modelsKP z
  obtain ⟨θ,lθ,oθ,asc⟩ := asc_unbounded_of_ordinary z hw rb rb.1
  have wθ := oθ.transitive lam lθ ω rb.2.1
  obtain ⟨Z,rz⟩ := ZF.v_exists_l J z oθ
  obtainₛ PZ,pZ := ⟪𝒫(Z)⟫
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber z J PZ
  obtainₛ H,hH := ⟪{κ,κ}⟫
  obtain ⟨b,ob,lb,upper⟩ := ordinal_member_bound z rb.1 H
  have kb := upper κ ((hH κ).mpr (.inl rfl)) hκ.1
  refine ⟨b,ob,lb,fun δ F bδ od fil proper compl ξ oξ => ?_⟩
  have no : ¬ M.CardinalLessOrEqual J δ PZ := by
    rintro ⟨f,fi⟩
    obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection z J (od.transitive κ (od.transitive b bδ κ kb))
    exact hκ.not_cardinalLessOrEqual K (ZF.exists_compositionInjection z J gi fi)
  obtain ⟨Y,Space,W,C,hY,hSpace,wult,wf,cW,small,fine⟩ :=
    fine_wellfounded_source_of_almostSupercompact_at z hw wθ asc rz pZ no oξ
  obtainₛ ν,hν := ⟪∅[M]⟫
  have vacuous : OrdComplete z ν W := fun γ _ γν _ => (hν γ γν).elim
  obtain ⟨U,sub,_,_,uwf⟩ := ordinal_filter_wellfounded_extension z od od fil proper compl
    wult vacuous wf cW small (fun B BF => fine B ((hY B).mpr (fil.1 B BF)))
  intro S sf nonemptyS
  obtain ⟨f,fs,min⟩ := uwf S sf nonemptyS
  exact ⟨f,fs,fun g gs ⟨A,AF,read⟩ => min g gs ⟨A,sub A AF,read⟩⟩

/-- Under rank Berkeley, every sufficiently high internally measurable
cardinal has an actual normal measure containing the ordinary club filter.
This does not assert that such a measurable cardinal exists above the
threshold, nor that a normal measure makes its cardinal weakly Mahlo. -/
theorem eventual_normal_measure_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ b, M.IsOrdinal b ∧ M.mem lam b ∧
      ∀ δ F, M.mem b δ → M.IsInfiniteCardinal J ω δ →
        Maximal_d (ℳ := M) δ F → OrdComplete z δ F → Nonprincipal δ F →
        M.IsRegularCardinal J δ ∧ ∃ U, Maximal_d (ℳ := M) δ U ∧
          OrdNormal z δ U ∧
          (∀ C, YesMetaZFC.SetTheory.Ideal.Oc_club_d δ C → M.mem C U) := by
  obtain ⟨b,ob,lb,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  refine ⟨b,ob,lb,fun δ F bδ inf ult compl free => ?_⟩
  exact wellfounded_measurable_normal_measure z hw inf ult compl free
    (full δ F bδ inf.1.1 ult.1 ult.2.1 compl δ inf.1.1)

end Goldberg.Internal
#print axioms Goldberg.Internal.ordinal_filter_small_family_intersection
#print axioms Goldberg.Internal.push_reduced_wellfounded
#print axioms Goldberg.Internal.push_ordinal_complete
#print axioms Goldberg.Internal.ordinal_filter_katetov
#print axioms Goldberg.Internal.ordinal_filter_wellfounded_extension
#print axioms Goldberg.Internal.normal_measure_of_measurable_and_fine_source
#print axioms Goldberg.Internal.derived_filter_reduced_wellfounded
#print axioms Goldberg.Internal.derived_filter_image_reduced_wellfounded
#print axioms Goldberg.Internal.fine_wellfounded_source_of_almostSupercompact
#print axioms Goldberg.Internal.eventual_normal_measure_of_rankBerkeley
#print axioms Goldberg.Internal.eventual_full_filter_wellfounded_of_rankBerkeley
#print axioms Goldberg.Internal.fine_wellfounded_source_of_almostSupercompact_at_threshold
