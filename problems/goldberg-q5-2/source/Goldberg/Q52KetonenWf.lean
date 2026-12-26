import Goldberg.Q52WellorderedUltrafilters
import YesMetaZFC.SetTheory.Collapse.RelationRank

/-! Internal rank certificates for Goldberg's well-founded filters.
All nonempty families and comparisons here are model-owned. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate KetReducedWf / ketReducedWf_m (D ξ W) in M :=
  ⟪∀ S, (∀ f ∈ S, fn0_sat_l(D,ξ,f)) → (∃ f ∈ S, ¬ ⊥) →
    ∃ f ∈ S, ∀ g ∈ S, ¬ BelowMod(W,g,f)⟫

include z in
theorem ketReducedWf_iff {D ξ W : M.Domain} :
    KetReducedWf (M := M) D ξ W ↔ ReducedWellFoundedOn z D ξ W := by
  let K := ZF.modelsKP z
  constructor
  · intro h S sf ne
    exact h S (fun f fs => fn0_of_function_l K (sf f fs)) (ne.imp fun _ fs => ⟨fs,id⟩)
  · intro h S sf ne
    exact h S (fun f fs => fn0_function_l K (sf f fs)) (ne.imp fun _ h => h.1)

set_predicate KetWfFilter / ketWfFilter_m (D W) in M :=
  ⟪IsFilter_d(D,W) ∧ Proper_d(W) ∧
    ∀ ξ, Formula.satisfies_isOrdinal_iff(ξ) → KetReducedWf(D,ξ,W)⟫

set_predicate TaggedValue / taggedValue_m (r i f a) in M :=
  ⟪∃ p, kpair0_sat_l(p,i,f) ∧ rd_entry0_sat_l(p,a,r)⟫

/-- A single disjoint union of internal well-founded relations admits one
ordinal-valued rank certificate. This avoids making an external choice
of each row's collapse/rank function. -/
theorem tagged_relation_rank {D P X R : M.Domain}
    (xsub : ∀ p, M.mem p X → ∃ i f, M.mem i D ∧ M.mem f P ∧ KPair_d M p i f)
    (same : ∀ p q, Rd_entry_d p q R → ∃ i f g, KPair_d M p i f ∧ KPair_d M q i g)
    (rowwf : ∀ i S, M.mem i D →
      (∀ f, M.mem f S → ∃ p, KPair_d M p i f ∧ M.mem p X) →
      (∃ f, M.mem f S) → ∃ f, M.mem f S ∧
        ∀ g p q, M.mem g S → KPair_d M p i g → KPair_d M q i f → ¬ Rd_entry_d p q R) :
    ∃ ξ r, M.IsOrdinal ξ ∧ M.IsSetFunctionFromTo J r X ξ ∧ Wr_d J X R r := by
  have wf : Wf_rel_d X R := by
    intro S sub ne
    obtain ⟨p,pS⟩ := ne
    obtain ⟨i,f,iD,fP,pif⟩ := xsub p (sub p pS)
    obtainₛ T,hT := ⟪g ∈ P | ∃ q ∈ S, kpair0_sat_l(q,i,g)⟫
    have rowdom : ∀ g, M.mem g T → ∃ q, KPair_d M q i g ∧ M.mem q X := by
      intro g gT
      obtain ⟨_,q,qS,qig⟩ := (hT g).mp gT
      exact ⟨q,qig,sub q qS⟩
    obtain ⟨g,gT,min⟩ := rowwf i T iD rowdom ⟨f,(hT f).mpr ⟨fP,p,pS,pif⟩⟩
    obtain ⟨_,q,qS,qig⟩ := (hT g).mp gT
    refine ⟨q,qS,fun t tS tr => ?_⟩
    obtain ⟨i',f',g',ti',qi'⟩ := same t q tr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qi' qig
    obtain ⟨j,h,_,hP,tjh⟩ := xsub t (sub t tS)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tjh ti'
    exact min h t q ((hT h).mpr ⟨hP,t,tS,ti'⟩) ti' qig tr
  obtain ⟨ξ,r,oξ,rf,_,wr⟩ := wr_exists_l J z wf
  exact ⟨ξ,r,oξ,rf,wr⟩

include z in
theorem tagged_rank_strict {X R r p q a b : M.Domain}
    (wr : Wr_d J X R r) (pX : M.mem p X) (pq : Rd_entry_d p q R)
    (pa : M.PairMember J p a r) (qb : M.PairMember J q b r) : M.mem a b :=
  ((wr.2.2 q b qb).2 a).mpr ⟨p,a,pX,pq,pa,Or.inl rfl⟩


set_predicate KetLimit / ketLimit_m (X Y W h U) in M :=
  ⟪∀ B, B ∈ U ↔ B ⊆ Y ∧
    ∃ A ∈ W, ∀ i ∈ A, ∃ V, rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫

set_predicate KetRankProfile / ketRankProfile_m (D e r f i a) in M :=
  ⟪(i ∈ D ∧ TaggedValue(r,i,f,a)) ∨ (i ∉ D ∧ a = e)⟫

/-- Goldberg 4.1 (limit part): the ordinal reduced product of a limit
filter is internally well-founded. The one rank function on the
tagged row relations simultaneously ranks every possible function in
the inner reduced product, without a choice of row rank functions. -/
theorem ketonen_limit_wellfounded {X Y W D h U : M.Domain}
    (outer : KetWfFilter (M := M) X W) (DW : M.mem D W)
    (rows : ∀ i, M.mem i D → ∃ V, M.PairMember J i V h ∧ KetWfFilter (M := M) Y V)
    (hfun : M.IsSetFunction J h)
    (lim : KetLimit (M := M) X Y W h U) :
    KetWfFilter (M := M) Y U := by
  let K := ZF.modelsKP z
  refine ⟨⟨fun B BU => ((lim B).mp BU).1,?_,?_,?_⟩,?_,?_⟩
  · exact (lim Y).mpr ⟨fun _ h => h,D,DW,fun i iD => by
      obtain ⟨V,iV,vwf⟩ := rows i iD
      exact ⟨V,iV,vwf.1.2.1⟩⟩
  · intro B C BU BC CY
    obtain ⟨_,A,AW,all⟩ := (lim B).mp BU
    obtain ⟨E,EW,eD,eA⟩ := outer.1.2.2.2 D A DW AW
    refine (lim C).mpr ⟨CY,E,EW,fun i iE => ?_⟩
    obtain ⟨V,iV,vwf⟩ := rows i (eD i iE)
    obtain ⟨T,iT,BT⟩ := all i (eA i iE)
    obtain rfl := hfun.2 i T V iT iV
    exact ⟨T,iT,vwf.1.2.2.1 B C BT BC CY⟩
  · intro B C BU CU
    obtain ⟨_,A,AW,a⟩ := (lim B).mp BU
    obtain ⟨_,E,EW,b⟩ := (lim C).mp CU
    obtain ⟨L,LW,lA,lE⟩ := outer.1.2.2.2 A E AW EW
    obtain ⟨G,GW,gD,gL⟩ := outer.1.2.2.2 D L DW LW
    obtainₛ T,hT := ⟪y ∈ B | y ∈ C⟫
    refine ⟨T,(lim T).mpr ⟨fun y yT => ((lim B).mp BU).1 y ((hT y).mp yT).1,
      G,GW,fun i iG => ?_⟩,
      fun y yT => ((hT y).mp yT).1,fun y yT => ((hT y).mp yT).2⟩
    obtain ⟨V,iV,vwf⟩ := rows i (gD i iG)
    obtain ⟨V',iV',BV'⟩ := a i (lA i (gL i iG))
    obtain ⟨V'',iV'',CV''⟩ := b i (lE i (gL i iG))
    have BV : M.mem B V := (hfun.2 i V' V iV' iV) ▸ BV'
    have CV : M.mem C V := (hfun.2 i V'' V iV'' iV) ▸ CV''
    exact ⟨V,iV,inter_mem_d vwf.1 BV CV hT⟩
  · intro B BU
    obtain ⟨_,A,AW,a⟩ := (lim B).mp BU
    obtain ⟨G,GW,gD,gA⟩ := outer.1.2.2.2 D A DW AW
    obtain ⟨i,iG⟩ := outer.2.1 G GW
    obtain ⟨V,iV,vwf⟩ := rows i (gD i iG)
    obtain ⟨V',iV',BV'⟩ := a i (gA i iG)
    obtain rfl := hfun.2 i V' V iV' iV
    exact vwf.2.1 B BV'
  · intro η oη
    apply (ketReducedWf_iff z).mpr
    intro S sfun ne
    obtainₛ T,hT := ⟪D × S⟫ using J
    obtainₛ R,rr,hR := ⟪a,b ∈ T | ∃ i f g V,
      kpair0_sat_l(a,i,f) ∧ kpair0_sat_l(b,i,g) ∧
      rd_entry0_sat_l(i,V,h) ∧ BelowMod(V,f,g)⟫ using J
    have prod p : M.mem p T ↔ ∃ i f, M.mem i D ∧ M.mem f S ∧ KPair_d M p i f :=
      (hT p).trans ⟨fun ⟨i,iD,f,fS,pair⟩ => ⟨i,f,iD,fS,pair⟩,fun ⟨i,f,iD,fS,pair⟩ => ⟨i,iD,f,fS,pair⟩⟩
    obtain ⟨ξ,r,oξ,rf,wr⟩ := tagged_relation_rank z (D:=D) (P:=S) (X:=T) (R:=R)
      (fun p => (prod p).mp) (fun p q pq => by
        obtain ⟨_,_,i,f,g,V,pif,qig,_,_⟩ := (hR p q).mp pq
        exact ⟨i,f,g,pif,qig⟩) (by
        intro i B iD bsub bne
        obtain ⟨V,iV,vwf⟩ := rows i iD
        have bfun : ∀ f, M.mem f B → M.IsSetFunctionFromTo J f Y η := by
          intro f fB
          obtain ⟨p,pif,pT⟩ := bsub f fB
          obtain ⟨i',f',_,f'S,pif'⟩ := (prod p).mp pT
          have eq := (kpair_injective_l M pif' pif).2
          exact eq ▸ sfun f' f'S
        obtain ⟨f,fB,min⟩ := (ketReducedWf_iff z).mp (vwf.2.2 η oη) B bfun bne
        refine ⟨f,fB,fun g p q gB pig qif pq => ?_⟩
        obtain ⟨_,_,i',g',f',V',pig',qif',iV',lt⟩ := (hR p q).mp pq
        obtain ⟨ei,eg⟩ := kpair_injective_l M pig' pig
        have ef := (kpair_injective_l M qif' qif).2
        have vEq := hfun.2 i V' V (ei ▸ iV') iV
        exact min g gB (vEq ▸ eg ▸ ef ▸ lt))
    obtainₛ e,he := ⟪∅[M]⟫
    obtainₛ ν,hν := ⟪succₛ(ξ)⟫
    have on := KP.successor_isOrdinal K oξ hν
    have ξν := (hν ξ).mpr (.inr fun _ => Iff.rfl)
    have eν : M.mem e ν := by
      obtain ⟨a,aν,min⟩ := on.least_eq_l z.1 (fun _ h => h) ⟨ξ,ξν⟩
      have ae : a = e := z.1.eq_of_same_members a e (fun b => by
        constructor
        · intro ba
          have bν := on.transitive a aν b ba
          rcases min b bν with eq | ab
          · exact (KP.mem_irrefl_d K a (eq ▸ ba)).elim
          · exact (KP.mem_irrefl_d K a ((on.mem aν).transitive b ba a ab)).elim
        · intro be
          exact (he b be).elim)
      exact ae ▸ aν
    have ranks (i f : M.Domain) (iD : M.mem i D) (fS : M.mem f S) :
        ∃ a, M.mem a ξ ∧ TaggedValue (M := M) r i f a := by
      obtain ⟨p,pif⟩ := (J).total i f
      have pT := (prod p).mpr ⟨i,f,iD,fS,pif⟩
      obtain ⟨a,aξ,pa⟩ := rf.2.2 p pT
      exact ⟨a,aξ,p,pif,pa⟩
    have ranksUnique (i f a b : M.Domain) (ha : TaggedValue (M := M) r i f a)
        (hb : TaggedValue (M := M) r i f b) : a = b := by
      obtain ⟨p,pif,pa⟩ := ha
      obtain ⟨q,qif,qb⟩ := hb
      obtain rfl := kpair_unique_l M z.1 pif qif
      exact rf.1.2 p a b pa qb
    have profiles (f : M.Domain) (fS : M.mem f S) :
        ∃ g, M.IsSetFunctionFromTo J g X ν ∧
          ∀ i a, M.PairMember J i a g → KetRankProfile (M := M) D e r f i a := by
      obtainₛ g,gf,hg := ⟪i ∈ X ↦ a ∈ ν | KetRankProfile(D,e,r,f,i,a)⟫ using J
      case total =>
        intro i iX
        by_cases iD : M.mem i D
        · obtain ⟨a,aξ,ha⟩ := ranks i f iD fS
          exact ⟨a,Or.inl ⟨iD,ha⟩⟩
        · exact ⟨e,Or.inr ⟨iD,fun _ => Iff.rfl⟩⟩
      case unique =>
        intro i _ a b ha hb
        rcases ha with ⟨iD,ha⟩ | ⟨ni,ha⟩
        · rcases hb with ⟨_,hb⟩ | ⟨ni,_⟩
          · exact ranksUnique i f a b ha hb
          · exact (ni iD).elim
        · rcases hb with ⟨iD,_⟩ | ⟨_,hb⟩
          · exact (ni iD).elim
          · exact (z.1.eq_of_same_members a e ha).trans (z.1.eq_of_same_members b e hb).symm
      case bound =>
        intro i a _ ha
        rcases ha with ⟨iD,pa⟩ | ⟨_,eq⟩
        · obtain ⟨u,uξ,pu⟩ := ranks i f iD fS
          exact (ranksUnique i f a u pa pu).symm ▸ (hν u).mpr (.inl uξ)
        · exact (z.1.eq_of_same_members a e eq).symm ▸ eν
      exact ⟨g,gf,fun i a ia => ((hg i a).mp ia).2⟩
    obtain ⟨Space,hSpace⟩ := ZF.exists_functionSpace z J X ν
    obtainₛ Profiles,hProfiles := ⟪g ∈ Space | ∃ f ∈ S, ∀ i a,
      rd_entry0_sat_l(i,a,g) → KetRankProfile(D,e,r,f,i,a)⟫ using J
    obtain ⟨f,fS⟩ := ne
    obtain ⟨g,gf,prof⟩ := profiles f fS
    obtain ⟨p,pP,min⟩ := (ketReducedWf_iff z).mp (outer.2.2 ν on) Profiles
      (fun g gP => hSpace g |>.mp ((hProfiles g).mp gP).1)
      ⟨g,(hProfiles g).mpr ⟨(hSpace g).mpr gf,f,fS,prof⟩⟩
    obtain ⟨pSpace,f,fS,pf⟩ := (hProfiles p).mp pP
    have pfun := (hSpace p).mp pSpace
    refine ⟨f,fS,fun g gS lt => ?_⟩
    obtain ⟨q,qfun,qprof⟩ := profiles g gS
    have qP := (hProfiles q).mpr ⟨(hSpace q).mpr qfun,g,gS,qprof⟩
    apply min q qP
    obtain ⟨B,BU,small⟩ := lt
    obtain ⟨_,A,AW,all⟩ := (lim B).mp BU
    obtain ⟨C,CW,cD,cA⟩ := outer.1.2.2.2 D A DW AW
    refine ⟨C,CW,fun i iC => ?_⟩
    have iD := cD i iC
    have iX := outer.1.1 D DW i iD
    obtain ⟨V,iV,BV⟩ := all i (cA i iC)
    obtain ⟨a,aν,ia⟩ := qfun.2.2 i iX
    obtain ⟨b,bν,ib⟩ := pfun.2.2 i iX
    obtain ⟨_,u,uig,ua⟩ := ((qprof i a ia).resolve_right fun h => h.1 iD)
    obtain ⟨_,v,vif,vb⟩ := ((pf i b ib).resolve_right fun h => h.1 iD)
    have uT := (prod u).mpr ⟨i,g,iD,gS,uig⟩
    have vT := (prod v).mpr ⟨i,f,iD,fS,vif⟩
    have uv := (hR u v).mpr ⟨uT,vT,i,g,f,V,uig,vif,iV,B,BV,small⟩
    exact ⟨a,b,ia,ib,tagged_rank_strict z wr uT uv ua vb⟩


theorem ketonen_limit_exists {X Y W D h : M.Domain}
    (outer : KetWfFilter (M := M) X W) (DW : M.mem D W)
    (rows : ∀ i, M.mem i D → ∃ V, M.PairMember J i V h ∧ KetWfFilter (M := M) Y V)
    (hfun : M.IsSetFunction J h) :
    ∃ U, KetLimit (M := M) X Y W h U ∧ KetWfFilter (M := M) Y U := by
  obtainₛ U,hU := ⟪B ∈ 𝒫(Y) | ∃ A ∈ W, ∀ i ∈ A, ∃ V,
    rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫ using J
  exact ⟨U,hU,ketonen_limit_wellfounded z outer DW rows hfun hU⟩

#print axioms ketReducedWf_iff
#print axioms tagged_relation_rank
#print axioms ketonen_limit_wellfounded
#print axioms ketonen_limit_exists

/-- Actual strict Ketonen witness. The table is a function on a
large support of the target filter; each row is supported strictly
below its index. The set K consists of all fully well-founded proper
filters on the common ordinal. -/
set_predicate KetWitness / ketWitness_m (K F G A h) in M :=
  ⟪A ∈ G ∧ fn0_sat_l(A,K,h) ∧
    (∀ i ∈ A, ∀ V ∈ K, rd_entry0_sat_l(i,V,h) → i ∈ V) ∧
    ∀ B ∈ F, ∃ C ∈ G, ∀ i ∈ C, ∃ V, rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫

set_predicate KetLt / ketLt_m (K F G) in M :=
  ⟪∃ A h, KetWitness(K,F,G,A,h)⟫

include z in
/-- Set of all well-founded proper filters on a fixed set. -/
theorem ketonen_filter_space (δ : M.Domain) :
    ∃ K, ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F := by
  obtainₛ P,hP := ⟪𝒫(δ)⟫
  obtainₛ Q,hQ := ⟪𝒫(P)⟫
  obtainₛ K,hK := ⟪F ∈ Q | KetWfFilter(δ,F)⟫ using J
  refine ⟨K,fun F => (hK F).trans ⟨And.right,fun wf => ?_⟩⟩
  exact ⟨(hQ F).mpr (fun B BF => (hP B).mpr (wf.1.1 B BF)),wf⟩

private set_predicate KetCompRow / ketCompRow_m (δ W h k i V) in M :=
  ⟪∃ T, rd_entry0_sat_l(i,T,h) ∧ KetLimit(δ,δ,T,k,V)⟫

/-- Compose two actual Ketonen witnesses, keeping the row-by-row
strict decrease. No choice of local limit filters is needed: each
is defined by Separation and unique by Extensionality. The
extra support Z can be any large set for the target filter. -/
theorem ketonen_compose_witness {δ K E F G A h B k Z : M.Domain}
    (od : M.IsOrdinal δ) (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V)
    (GK : M.mem G K) (ZW : M.mem Z G)
    (fg : KetWitness (M := M) K F G A h)
    (ef : KetWitness (M := M) K E F B k) :
    ∃ C l, KetWitness (M := M) K E G C l ∧ M.MemberSubset C Z ∧
      M.MemberSubset C A ∧ ∀ i V T, M.mem i C → M.PairMember J i V l →
        M.PairMember J i T h → KetLt (M := M) K V T := by
  let kp := ZF.modelsKP z
  obtain ⟨AG,hfn,hrow,hlim⟩ := fg
  obtain ⟨BF,kfn,krow,klim⟩ := ef
  have hf := fn0_function_l kp hfn
  have kf := fn0_function_l kp kfn
  have gwf := (allK G).mp GK
  obtain ⟨D,DG,Dread⟩ := hlim B BF
  obtainₛ C,hC := ⟪i ∈ A | i ∈ Z ∧ ∃ V, rd_entry0_sat_l(i,V,h) ∧ B ∈ V⟫ using J
  obtain ⟨H,HG,hA,hD⟩ := gwf.1.2.2.2 A D AG DG
  obtain ⟨J₀,JG,jH,jZ⟩ := gwf.1.2.2.2 H Z HG ZW
  have CG := gwf.1.2.2.1 J₀ C JG (fun i ij => by
    obtain ⟨V,iV,BV⟩ := Dread i (hD i (jH i ij))
    exact (hC i).mpr ⟨hA i (jH i ij),jZ i ij,V,iV,BV⟩)
    (fun i iC => gwf.1.1 A AG i ((hC i).mp iC).1)
  have localExists (i : M.Domain) (iC : M.mem i C) :
      ∃ V, M.mem V K ∧ KetCompRow (M := M) δ G h k i V := by
    obtain ⟨iA,_,T,iT,BT⟩ := (hC i).mp iC
    have TK := hf.output_mem_of_pairMember iT
    obtain ⟨V,lim,vwf⟩ := ketonen_limit_exists z ((allK T).mp TK) BT
      (fun j jB => by
        obtain ⟨W,WK,jW⟩ := kf.2.2 j jB
        exact ⟨W,jW,(allK W).mp WK⟩) kf.1
    exact ⟨V,(allK V).mpr vwf,T,iT,lim⟩
  obtainₛ l,lf,hl := ⟪i ∈ C ↦ V ∈ K | KetCompRow(δ,G,h,k,i,V) ∧ V ∈ K⟫ using J
  case total =>
    intro i iC
    obtain ⟨V,VK,comp⟩ := localExists i iC
    exact ⟨V,comp,VK⟩
  case unique =>
    intro i _ V V' hv hv'
    obtain ⟨⟨T,iT,lim⟩,_⟩ := hv
    obtain ⟨⟨T',iT',lim'⟩,_⟩ := hv'
    have eq := hf.1.2 i T T' iT iT'
    exact z.1.eq_of_same_members V V' (fun U => (lim U).trans ((eq.symm ▸ lim') U).symm)
  have low (i V : M.Domain) (iC : M.mem i C) (iV : M.PairMember J i V l) :
      ∃ T, M.PairMember J i T h ∧ KetLimit (M := M) δ δ T k V ∧ M.mem B T := by
    obtain ⟨⟨T,iT,lim⟩,_⟩ := ((hl i V).mp iV).2
    obtain ⟨_,_,W,iW,BW⟩ := (hC i).mp iC
    exact ⟨T,iT,lim,(hf.1.2 i W T iW iT) ▸ BW⟩
  refine ⟨C,l,⟨CG,fn0_of_function_l kp lf,?_,?_⟩,
    fun i iC => ((hC i).mp iC).2.1,fun i iC => ((hC i).mp iC).1,?_⟩
  · intro i iC V VK iV
    obtain ⟨T,iT,lim,BT⟩ := low i V iC iV
    have TK := hf.output_mem_of_pairMember iT
    have iTmem := hrow i ((hC i).mp iC).1 T TK iT
    have twf := (allK T).mp TK
    have iδ := gwf.1.1 C CG i iC
    obtain ⟨L,LT,lB,li⟩ := twf.1.2.2.2 B i BT iTmem
    refine (lim i).mpr ⟨od.transitive i iδ,L,LT,fun j jL => ?_⟩
    obtain ⟨U,UK,jU⟩ := kf.2.2 j (lB j jL)
    have ju := krow j (lB j jL) U UK jU
    exact ⟨U,jU,((allK U).mp UK).1.2.2.1 j i ju
      ((od.mem iδ).transitive j (li j jL)) (od.transitive i iδ)⟩
  · intro R RE
    obtain ⟨S,SF,sread⟩ := klim R RE
    obtain ⟨D',D'G,dread⟩ := hlim S SF
    obtain ⟨H',H'G,h'C,h'D⟩ := gwf.1.2.2.2 C D' CG D'G
    refine ⟨H',H'G,fun i iH => ?_⟩
    obtain ⟨V,VK,iV⟩ := lf.2.2 i (h'C i iH)
    obtain ⟨T,iT,lim,_⟩ := low i V (h'C i iH) iV
    obtain ⟨W,iW,SW⟩ := dread i (h'D i iH)
    have ST := (hf.1.2 i W T iW iT) ▸ SW
    have Rδ : M.MemberSubset R δ := by
      obtain ⟨j,jS⟩ := ((allK T).mp (hf.output_mem_of_pairMember iT)).2.1 S ST
      obtain ⟨W,jW,RW⟩ := sread j jS
      exact ((allK W).mp (kf.output_mem_of_pairMember jW)).1.1 R RW
    exact ⟨V,iV,(lim R).mpr ⟨Rδ,S,ST,sread⟩⟩
  · intro i V T iC iV iT
    obtain ⟨T',iT',lim,BT⟩ := low i V iC iV
    have eq := hf.1.2 i T' T iT' iT
    exact ⟨B,k,eq ▸ BT,kfn,krow,fun R RV => ((eq ▸ lim) R |>.mp RV).2⟩

#print axioms ketonen_filter_space
#print axioms ketonen_compose_witness

set_predicate KetSupportWf / ketSupportWf_m (K α) in M :=
  ⟪∀ S, (∀ F ∈ S, F ∈ K ∧ α ∈ F) → (∃ F ∈ S, ¬ ⊥) →
    ∃ F ∈ S, ∀ E ∈ S, ¬ KetLt(K,E,F)⟫

private set_predicate KetWitnessRank / ketWitnessRank_m (α A h r e i a) in M :=
  ⟪((i ∈ α ∧ i ∈ A) ∧ ∃ V, rd_entry0_sat_l(i,V,h) ∧ TaggedValue(r,i,V,a)) ∨
     (¬ (i ∈ α ∧ i ∈ A) ∧ a = e)⟫

include z in
/-- Induction step in Goldberg 4.2. One ordinal rank function on the
disjoint union of all lower support levels ranks every possible
witness table. The minimal profile is chosen in a genuinely internal
reduced product. Composing two witnesses strictly decreases the
profile on a large set. -/
theorem ketonen_support_wf_step {δ K α : M.Domain}
    (od : M.IsOrdinal δ) (allK : ∀ V, M.mem V K ↔ KetWfFilter (M := M) δ V)
    (ih : ∀ β, M.mem β α → KetSupportWf (M := M) K β) :
    KetSupportWf (M := M) K α := by
  let kp := ZF.modelsKP z
  intro S ss ne
  apply Classical.byContradiction
  intro no
  have smaller (G : M.Domain) (GS : M.mem G S) :
      ∃ F, M.mem F S ∧ KetLt (M := M) K F G := by
    apply Classical.byContradiction
    intro nf
    exact no ⟨G,GS,fun F FS lt => nf ⟨F,FS,lt⟩⟩
  obtain ⟨G,GS,_⟩ := ne
  have GK := (ss G GS).1
  have αG := (ss G GS).2
  have gwf := (allK G).mp GK
  obtainₛ P,hP := ⟪α × K⟫ using J
  obtainₛ T,hT := ⟪p ∈ P | ∃ i V, kpair0_sat_l(p,i,V) ∧ i ∈ V⟫ using J
  have prod p : M.mem p T ↔ ∃ i V, M.mem i α ∧ M.mem V K ∧ M.mem i V ∧ KPair_d M p i V := by
    change M.mem p T ↔ _
    refine (hT p).trans ⟨?_,?_⟩
    · rintro ⟨pP,i,V,piv,iV⟩
      obtain ⟨i',i'α,V',V'K,piv'⟩ := (hP p).mp pP
      obtain ⟨ei,ev⟩ := kpair_injective_l M piv' piv
      exact ⟨i,V,ei ▸ i'α,ev ▸ V'K,iV,piv⟩
    · rintro ⟨i,V,iα,VK,iV,piv⟩
      exact ⟨(hP p).mpr ⟨i,iα,V,VK,piv⟩,i,V,piv,iV⟩
  obtainₛ R,rr,hR := ⟪p,q ∈ T | ∃ i V W,
    kpair0_sat_l(p,i,V) ∧ kpair0_sat_l(q,i,W) ∧ KetLt(K,V,W)⟫ using J
  obtain ⟨ξ,r,oξ,rf,wr⟩ := tagged_relation_rank z (D:=α) (P:=K) (X:=T) (R:=R)
    (fun p pt => by
      obtain ⟨i,V,iα,VK,_,piv⟩ := (prod p).mp pt
      exact ⟨i,V,iα,VK,piv⟩) (fun p q pq => by
      obtain ⟨_,_,i,V,W,piv,qiw,_⟩ := (hR p q).mp pq
      exact ⟨i,V,W,piv,qiw⟩) (by
      intro i B iα bdom neB
      have bb : ∀ V, M.mem V B → M.mem V K ∧ M.mem i V := by
        intro V VB
        obtain ⟨p,piv,pT⟩ := bdom V VB
        obtain ⟨j,W,_,WK,jW,pjw⟩ := (prod p).mp pT
        obtain ⟨ei,ev⟩ := kpair_injective_l M pjw piv
        exact ⟨ev ▸ WK,ev ▸ ei ▸ jW⟩
      obtain ⟨V,VB,min⟩ := ih i iα B bb (neB.imp fun _ h => ⟨h,id⟩)
      refine ⟨V,VB,fun W p q WB piw qiv pq => ?_⟩
      obtain ⟨_,_,j,W',V',pjw,qjv,lt⟩ := (hR p q).mp pq
      exact min W WB (((kpair_injective_l M pjw piw).2) ▸
        ((kpair_injective_l M qjv qiv).2) ▸ lt))
  obtainₛ e,he := ⟪∅[M]⟫
  obtainₛ ν,hν := ⟪succₛ(ξ)⟫
  have on := KP.successor_isOrdinal kp oξ hν
  have ξν := (hν ξ).mpr (.inr fun _ => Iff.rfl)
  have eν := on.empty_mem_of_nonempty kp ⟨ξ,ξν⟩ he
  have rankRead (i V : M.Domain) (iα : M.mem i α) (VK : M.mem V K) (iV : M.mem i V) :
      ∃ a, M.mem a ξ ∧ TaggedValue (M := M) r i V a := by
    obtain ⟨p,piv⟩ := (J).total i V
    have pT := (prod p).mpr ⟨i,V,iα,VK,iV,piv⟩
    obtain ⟨a,aξ,pa⟩ := rf.2.2 p pT
    exact ⟨a,aξ,p,piv,pa⟩
  have uniqueRank {i V a b : M.Domain} (ra : TaggedValue (M := M) r i V a)
      (rb : TaggedValue (M := M) r i V b) : a = b := by
    obtain ⟨p,piv,pa⟩ := ra
    obtain ⟨q,qiv,qb⟩ := rb
    have eq := kpair_unique_l M z.1 qiv piv
    exact rf.1.2 p a b pa (eq ▸ qb)
  have profiles (F A h : M.Domain) (wit : KetWitness (M := M) K F G A h) :
      ∃ g, M.IsSetFunctionFromTo J g δ ν ∧
        ∀ i a, M.PairMember J i a g → KetWitnessRank (M := M) α A h r e i a := by
    have hf := fn0_function_l kp wit.2.1
    obtainₛ g,gf,hg := ⟪i ∈ δ ↦ a ∈ ν | KetWitnessRank(α,A,h,r,e,i,a)⟫ using J
    case total =>
      intro i iδ
      by_cases good : M.mem i α ∧ M.mem i A
      · obtain ⟨V,VK,iV⟩ := hf.2.2 i good.2
        obtain ⟨a,aξ,rank⟩ := rankRead i V good.1 VK (wit.2.2.1 i good.2 V VK iV)
        exact ⟨a,Or.inl ⟨good,V,iV,rank⟩⟩
      · exact ⟨e,Or.inr ⟨good,fun _ => Iff.rfl⟩⟩
    case unique =>
      intro i _ a b ha hb
      rcases ha with ⟨good,V,iV,ra⟩ | ⟨bad,ha⟩
      · rcases hb with ⟨_,W,iW,rb⟩ | ⟨bad,_⟩
        · exact uniqueRank ra ((hf.1.2 i W V iW iV) ▸ rb)
        · exact (bad good).elim
      · rcases hb with ⟨good,_,_,_⟩ | ⟨_,hb⟩
        · exact (bad good).elim
        · exact (z.1.eq_of_same_members a e ha).trans (z.1.eq_of_same_members b e hb).symm
    case bound =>
      intro i a _ ha
      rcases ha with ⟨good,V,iV,rank⟩ | ⟨_,eq⟩
      · have VK := hf.output_mem_of_pairMember iV
        obtain ⟨b,bξ,rb⟩ := rankRead i V good.1 VK (wit.2.2.1 i good.2 V VK iV)
        exact (uniqueRank rank rb).symm ▸ (hν b).mpr (.inl bξ)
      · exact (z.1.eq_of_same_members a e eq).symm ▸ eν
    exact ⟨g,gf,fun i a ia => ((hg i a).mp ia).2⟩
  obtain ⟨Space,hSpace⟩ := ZF.exists_functionSpace z J δ ν
  obtainₛ Profiles,hProfiles := ⟪g ∈ Space | ∃ F ∈ S, ∃ A h,
    KetWitness(K,F,G,A,h) ∧ ∀ i a, rd_entry0_sat_l(i,a,g) → KetWitnessRank(α,A,h,r,e,i,a)⟫ using J
  obtain ⟨F,FS,A,h,wit⟩ := smaller G GS
  obtain ⟨g,gf,gread⟩ := profiles F A h wit
  have gP := (hProfiles g).mpr ⟨(hSpace g).mpr gf,F,FS,A,h,wit,gread⟩
  obtain ⟨p,pP,min⟩ := (ketReducedWf_iff z).mp (gwf.2.2 ν on) Profiles
    (fun g gP' => (hSpace g).mp ((hProfiles g).mp gP').1) ⟨g,gP⟩
  obtain ⟨pSpace,F',F'S,A',h',fg,pread⟩ := (hProfiles p).mp pP
  have pfun := (hSpace p).mp pSpace
  obtain ⟨E,ES,B,k,ef⟩ := smaller F' F'S
  obtain ⟨C,l,comp,cα,cA,lower⟩ := ketonen_compose_witness z od allK GK αG fg ef
  obtain ⟨q,qfun,qread⟩ := profiles E C l comp
  have qP := (hProfiles q).mpr ⟨(hSpace q).mpr qfun,E,ES,C,l,comp,qread⟩
  apply min q qP
  refine ⟨C,comp.1,fun i iC => ?_⟩
  have iδ := gwf.1.1 C comp.1 i iC
  obtain ⟨a,aν,ia⟩ := qfun.2.2 i iδ
  obtain ⟨b,bν,ib⟩ := pfun.2.2 i iδ
  obtain ⟨_,V,iV,p,piv,pa⟩ := (qread i a ia).resolve_right (fun bad => bad.1 ⟨cα i iC,iC⟩)
  obtain ⟨_,W,iW,t,tiw,tb⟩ := (pread i b ib).resolve_right (fun bad => bad.1 ⟨cα i iC,cA i iC⟩)
  have lf := fn0_function_l kp comp.2.1
  have hf := fn0_function_l kp fg.2.1
  have VK := lf.output_mem_of_pairMember iV
  have WK := hf.output_mem_of_pairMember iW
  have pT := (prod p).mpr ⟨i,V,cα i iC,VK,comp.2.2.1 i iC V VK iV,piv⟩
  have tT := (prod t).mpr ⟨i,W,cα i iC,WK,fg.2.2.1 i (cA i iC) W WK iW,tiw⟩
  have pt := (hR p t).mpr ⟨pT,tT,i,V,W,piv,tiw,lower i V W iC iV iW⟩
  exact ⟨a,b,ia,ib,tagged_rank_strict z wr pT pt pa tb⟩

include z in
/-- Goldberg 4.2: the strict Ketonen order on all actual well-founded
proper filters on an ordinal is internally well-founded. Its support
induction is a least bad ordinal in the model, not an external
induction over model-dependent ordinals. -/
theorem ketonen_wellfounded {δ : M.Domain} (od : M.IsOrdinal δ) :
    ∃ K R, (∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F) ∧
      Wf_rel_d K R ∧
      ∀ F G, Rd_entry_d F G R ↔ M.mem F K ∧ M.mem G K ∧ KetLt (M := M) K F G := by
  obtain ⟨K,allK⟩ := ketonen_filter_space z δ
  obtainₛ ν,hν := ⟪succₛ(δ)⟫
  have on := KP.successor_isOrdinal (ZF.modelsKP z) od hν
  have δν : M.mem δ ν := (hν δ).mpr (.inr fun _ => Iff.rfl)
  obtainₛ Bad,hBad := ⟪α ∈ ν | ¬ KetSupportWf(K,α)⟫ using J
  have good : KetSupportWf (M := M) K δ := by
    apply Classical.byContradiction
    intro no
    obtain ⟨α,αB,min⟩ := on.least_eq_l z.1
      (fun a aB => ((hBad a).mp aB).1) ⟨δ,(hBad δ).mpr ⟨δν,no⟩⟩
    have αν := ((hBad α).mp αB).1
    apply ((hBad α).mp αB).2
    apply ketonen_support_wf_step z od allK
    intro β βα
    apply Classical.byContradiction
    intro bad
    have βB := (hBad β).mpr ⟨on.transitive α αν β βα,bad⟩
    rcases min β βB with eq | αβ
    · exact KP.mem_irrefl_d (ZF.modelsKP z) α (eq ▸ βα)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) α ((on.mem αν).transitive β βα α αβ)
  obtainₛ R,rr,hR := ⟪F,G ∈ K | KetLt(K,F,G)⟫ using J
  refine ⟨K,R,allK,?_,hR⟩
  intro S sub ne
  obtain ⟨F,FS,min⟩ := good S (fun V VS => ⟨sub V VS,((allK V).mp (sub V VS)).1.2.1⟩)
    (ne.imp fun _ h => ⟨h,id⟩)
  exact ⟨F,FS,fun E ES EF => min E ES ((hR E F).mp EF).2.2⟩

#print axioms ketonen_support_wf_step
#print axioms ketonen_wellfounded

/-- The complete strict Ketonen relation has an actual internal ordinal
rank graph with the usual predecessor-supremum characterization. -/
theorem ketonen_rank_graph {δ : M.Domain} (od : M.IsOrdinal δ) :
    ∃ K R η r, (∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F) ∧
      (∀ F G, Rd_entry_d F G R ↔ M.mem F K ∧ M.mem G K ∧ KetLt (M := M) K F G) ∧
      Wf_rel_d K R ∧ M.IsOrdinal η ∧ M.IsSetFunctionFromTo J r K η ∧
      M.IsSetSurjectiveOnto J r K η ∧ Wr_d J K R r := by
  obtain ⟨K,R,allK,wf,read⟩ := ketonen_wellfounded z od
  obtain ⟨η,r,oη,rf,onto,wr⟩ := wr_exists_l J z wf
  exact ⟨K,R,η,r,allK,read,wf,oη,rf,onto,wr⟩

include z in
theorem ketonen_minimal_in_set {δ K S : M.Domain}
    (od : M.IsOrdinal δ) (allK : ∀ F, M.mem F K ↔ KetWfFilter (M := M) δ F)
    (sub : M.MemberSubset S K) (ne : ∃ F, M.mem F S) :
    ∃ F, M.mem F S ∧ ∀ E, M.mem E S → ¬ KetLt (M := M) K E F := by
  obtain ⟨K',R,allK',wf,read⟩ := ketonen_wellfounded z od
  have eq := z.1.eq_of_same_members K' K (fun F => (allK' F).trans (allK F).symm)
  subst K'
  obtain ⟨F,FS,min⟩ := wf S sub ne
  exact ⟨F,FS,fun E ES lt => min E ES ((read E F).mpr ⟨sub E ES,sub F FS,lt⟩)⟩

#print axioms ketonen_rank_graph
#print axioms ketonen_minimal_in_set
end Goldberg.Internal
