import Goldberg.MahloEmbedding
import Goldberg.AscCover
import Goldberg.Q52Alternative
import Goldberg.MarkedRank
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Ord.CardinalTail

/-! The first ordinal moved above a fixed marker. Rank Berkeley supplies
the actual graph between two limit ranks; no hypothesis of a high critical
point, or of an a priori jump above the marker, is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Both the graph and the first ordinal it moves above the fixed marker b
are obtained from the rank Berkeley hypothesis. It is not claimed here that
this ordinal is regular. -/
theorem first_closure_jump_above_of_rankBerkeley {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ α β V W c d R T g μ μ', V_d J α V ∧ M.IsLimitOrdinal α ∧
      V_d J β W ∧ M.IsLimitOrdinal β ∧ Smem_d J c V R ∧ Smem_d J d W T ∧
      Smap_d J ω c d V W g ∧ Rd_entry_d b b g ∧ M.mem b μ ∧
      M.IsLimitOrdinal μ ∧ Rd_entry_d μ μ' g ∧ M.mem μ μ' ∧
      (∀ a, M.mem b a → M.mem a μ → Rd_entry_d a a g) ∧
      (∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u μ) := by
  classical
  obtain ⟨η,bη,oη,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  obtain ⟨β,W,hW,lW,ηW,_,_,_⟩ :=
    limit_rank_for_parameters z (A := η) (ρ := η) (lam := η) (ζ := η)
  have ηβ := ZF.v_ordinal_height_l z hW oη ηW
  obtain ⟨α,V,c,d,R,T,g,m,αη,hV,lV,src,dst,map,eb,em⟩ :=
    asc b β W η bη ηβ hW lW ηW
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have pre := bd (KP.ord0_m (.bound 0 : Term 1)) (KP.ord0_delta_l ..) (by decide)
    (⟨fun _ => m,fun _ => m⟩ : Env M 1) (⟨fun _ => η,fun _ => η⟩ : Env M 1) (fun _ => em)
  rw [KP.ord0_sat_l (ZF.modelsKP z),KP.ord0_sat_l (ZF.modelsKP z)] at pre
  have om : M.IsOrdinal m := pre.mpr oη
  have mV := map.1.1.input_mem_of_pairMember em
  have mη := oη.transitive α αη m (ZF.v_ordinal_height_l z hV om mV)
  have bm := (map.member_l J z hw src dst eb em).mpr bη
  have nonm : ¬ Rd_entry_d m m g := fun e => KP.mem_irrefl_d (ZF.modelsKP z) m
    ((map.1.1.1.2 m η m em e) ▸ mη)
  obtainₛ S,hS := ⟪succₛ(m)⟫
  have oS := KP.successor_isOrdinal (ZF.modelsKP z) om hS
  obtainₛ A,hA := ⟪a ∈ S | b ∈ a ∧ ¬ rd_entry0_sat_l(a,a,g)⟫
  obtain ⟨μ,μA,minimum⟩ := oS.least_eq_l z.1 (fun a ha => ((hA a).mp ha).1)
    ⟨m,(hA m).mpr ⟨hS.predecessor_mem,bm,nonm⟩⟩
  obtain ⟨μS,bμ,nonμ⟩ := (hA μ).mp μA
  have oμ := oS.mem μS
  have μV : M.mem μ V := ((hS μ).mp μS).elim (fun hm => tv m mV μ hm) (fun eq => (z.1.eq_of_same_members μ m eq).symm ▸ mV)
  obtain ⟨μ',_,eμ⟩ := map.1.1.2.2 μ μV
  have oμ' := map.ordinal_l z hw tv tw src dst eμ oμ
  have jump : M.mem μ μ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oμ oμ' with eq | lt | gt
    · exact (nonμ (eq.symm ▸ eμ)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ'
        (map.ordinal_le_l z hw tv tw src dst eμ oμ μ' gt)).elim
  have fix (a : M.Domain) (ba : M.mem b a) (aμ : M.mem a μ) : Rd_entry_d a a g := by
    apply Classical.byContradiction
    intro notfix
    have aA := (hA a).mpr ⟨oS.transitive μ μS a aμ,ba,notfix⟩
    rcases minimum a aA with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (eq.symm ▸ aμ)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (oμ.transitive a aμ μ lt)
  have closure (a u : M.Domain) (aμ : M.mem a μ) (eu : Rd_entry_d a u g) : M.mem u μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (oμ.mem aμ) ob with eq | lt | gt
    · subst a; exact (map.1.1.1.2 b u b eu eb).symm ▸ bμ
    · exact oμ.transitive b bμ u ((map.member_l J z hw src dst eu eb).mp lt)
    · exact (map.1.1.1.2 a u a eu (fix a gt aμ)).symm ▸ aμ
  refine ⟨α,β,V,W,c,d,R,T,g,μ,μ',hV,lV,hW,lW,src,dst,map,eb,bμ,?_,eμ,jump,fix,closure⟩
  refine ⟨oμ,⟨b,bμ⟩,fun a aμ => ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (oμ.mem aμ) ob with eq | ab | ba
  · subst a
    obtainₛ t,ht := ⟪succₛ(b)⟫
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z)
      (KP.successor_isOrdinal (ZF.modelsKP z) ob ht) oμ with eq | lt | gt
    · subst t
      have h := bd (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (KP.succ0_delta_l ..) (by decide)
        (⟨Fin.cases μ (fun _ => b),fun _ => b⟩ : Env M 2)
        (⟨Fin.cases μ' (fun _ => b),fun _ => b⟩ : Env M 2) (Fin.cases eμ (fun _ => eb))
      rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at h
      exact (nonμ ((Structure.SuccessorOf.eq z.1 (h.mp ht) ht) ▸ eμ)).elim
    · exact ⟨t,lt,ht.predecessor_mem⟩
    · rcases (ht μ).mp gt with mb | mb
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (oμ.transitive b bμ μ mb)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) b ((z.1.eq_of_same_members μ b mb) ▸ bμ)).elim
  · exact ⟨b,bμ,ab⟩
  · obtainₛ t,ht := ⟪succₛ(a)⟫
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z)
      (KP.successor_isOrdinal (ZF.modelsKP z) (oμ.mem aμ) ht) oμ with eq | lt | gt
    · subst t
      have h := bd (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (KP.succ0_delta_l ..) (by decide)
        (⟨Fin.cases μ (fun _ => a),fun _ => a⟩ : Env M 2)
        (⟨Fin.cases μ' (fun _ => a),fun _ => a⟩ : Env M 2) (Fin.cases eμ (fun _ => fix a ba aμ))
      rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at h
      exact (nonμ ((Structure.SuccessorOf.eq z.1 (h.mp ht) ht) ▸ eμ)).elim
    · exact ⟨t,lt,ht.predecessor_mem⟩
    · rcases (ht μ).mp gt with ma | ma
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) μ (oμ.transitive a aμ μ ma)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((z.1.eq_of_same_members μ a ma) ▸ aμ)).elim

#print axioms first_closure_jump_above_of_rankBerkeley

private set_predicate StrictImageCof / strictImageCof_m (a k f) in M satisfies strictImageCof_sat :=
  ⟪shortCofinalMap_sat(a,k,f) ∧ ∀ i ∈ k, ∀ j ∈ k, ∀ x ∈ a, ∀ y ∈ a,
    i ∈ j → rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → x ∈ y⟫

private theorem strictImageCof_delta {n : Nat} (a k f : Term n) :
    Formula.IsDelta0 (strictImageCof_m a k f) :=
  .conj (shortCofinalMap_delta ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..))))))))

/-- The cut need not equal the source limit: a gap over any ordinal bound on the earlier images forces discontinuity at the actual cofinality. -/
theorem bounded_image_gap_discontinuous_at_cofinality
    {ω μ ν α β V W c d R T g k cutpoint : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (lim : M.IsLimitOrdinal μ) (eμ : Rd_entry_d μ ν g) (ocut : M.IsOrdinal cutpoint) (jump : M.mem cutpoint ν)
    (closure : ∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u cutpoint)
    (cf : M.IsCofinality J k μ) (kμ : M.mem k μ) :
    ∃ k' i', Rd_entry_d k k' g ∧ M.mem k k' ∧ M.mem i' k' ∧
      ∀ i u, M.mem i k → Rd_entry_d i u g → M.mem u i' := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtain ⟨k',_,ek⟩ := map.1.1.2.2 k (tv μ μV k kμ)
  obtain ⟨f,co⟩ := cf.hasCofinalSequence
  have fn := co.isSetFunctionFromTo
  obtain ⟨B,ran,un⟩ := co.isLimit.2.2
  have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun p hp => by
    obtain ⟨i,x,pr⟩ := fn.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,pr,hp⟩
    exact ⟨i,lim.1.transitive k kμ i (fn.input_mem_of_pairMember ix),x,fn.output_mem_of_pairMember ix,pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have sc : StrictImageCof (M := M) μ k f := by
    refine ⟨⟨kμ,fn0_of_function_l (ZF.modelsKP z) fn,?_⟩,?_⟩
    · intro b bμ
      obtain ⟨x,hx,bx⟩ := (un b).mp bμ
      obtain ⟨i,ix⟩ := (ran x).mp hx
      exact ⟨i,fn.input_mem_of_pairMember ix,x,fn.output_mem_of_pairMember ix,ix,bx⟩
    · exact fun i hi j hj x _ y _ ij ix jy => co.isIncreasing.2 i hi j hj ij x y ix jy
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have law := bd (strictImageCof_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (strictImageCof_delta ..) (by decide)
    (triple M μ k f) (triple M ν k' f') (Fin.cases eμ (Fin.cases ek (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [strictImageCof_sat z.1,strictImageCof_sat z.1] at law
  obtain ⟨fco,inc⟩ := law.mp sc
  have fn' := fn0_function_l (ZF.modelsKP z) fco.2.1
  obtain ⟨i',hik,v,hv,iv,μv⟩ := fco.2.2 cutpoint jump
  have ok' := map.ordinal_l z hw tv tw src dst ek cf.1.1
  have cut (i u : M.Domain) (hi : M.mem i k) (ei : Rd_entry_d i u g) : M.mem u i' := by
    have hu := (map.member_l J z hw src dst ei ek).mp hi
    obtain ⟨x,hx,ix⟩ := fn.2.2 i hi
    obtain ⟨y,_,ey⟩ := map.1.1.2.2 x (tv μ μV x hx)
    have uy := (map.entry_l z hw tv tw src dst ei ey ef).mp ix
    have hy := fn'.output_mem_of_pairMember uy
    have yμ := closure x y hx ey
    rcases ok'.compare_eq_l z.1 hu hik with eq | lt | gt
    · subst u
      have eq' := fn'.1.2 i' y v uy iv
      exact (KP.mem_irrefl_d (ZF.modelsKP z) cutpoint (ocut.transitive y yμ cutpoint (eq'.symm ▸ μv))).elim
    · exact lt
    · have vy := inc i' hik u hu v hv y hy gt iv uy
      exact (KP.mem_irrefl_d (ZF.modelsKP z) cutpoint
        (ocut.transitive y yμ cutpoint ((ocut.mem yμ).transitive v vy cutpoint μv))).elim
  have kk' : M.mem k k' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cf.1.1 ok' with eq | lt | gt
    · have h : M.mem i' k := eq.symm ▸ hik
      obtain ⟨u,_,eu⟩ := map.1.1.2.2 i' (tv μ μV i' (lim.1.transitive k kμ i' h))
      exact (KP.mem_irrefl_d (ZF.modelsKP z) u
        (map.ordinal_le_l z hw tv tw src dst eu (cf.1.1.mem h) u (cut i' u h eu))).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) k'
        (map.ordinal_le_l z hw tv tw src dst ek cf.1.1 k' gt)).elim
  exact ⟨k',i',ek,kk',hik,cut⟩

/-- A closed jump at a singular limit forces a literal discontinuity
at its *internal cofinality*: one ordinal below the image of the cofinality
strictly bounds every image of an ordinal below that cofinality.
There is no assumption on the critical point. -/
theorem singular_closure_jump_discontinuous_at_cofinality
    {ω μ ν α β V W c d R T g k : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (lim : M.IsLimitOrdinal μ) (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν)
    (closure : ∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u μ)
    (cf : M.IsCofinality J k μ) (kμ : M.mem k μ) :
    ∃ k' i', Rd_entry_d k k' g ∧ M.mem k k' ∧ M.mem i' k' ∧
      ∀ i u, M.mem i k → Rd_entry_d i u g → M.mem u i' :=
  bounded_image_gap_discontinuous_at_cofinality z hw hV lV hW src dst map lim eμ lim.1 jump closure cf kμ

/-- An unconditional rank-Berkeley dichotomy. If the first newly moved
limit above λ is not weakly Mahlo, its cofinality is a moved regular
strictly below λ, and the same graph has a strict cofinal-image bound there.
The existence of this singular alternative is not ruled out. -/
theorem question52_or_first_jump_of_moved_small_cofinality
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    Question52 z ω lam ∨
      ∃ α β V W c d R T g μ μ' k k' i',
        V_d J α V ∧ M.IsLimitOrdinal α ∧ V_d J β W ∧ M.IsLimitOrdinal β ∧
        Smem_d J c V R ∧ Smem_d J d W T ∧ Smap_d J ω c d V W g ∧
        Rd_entry_d lam lam g ∧ M.mem lam μ ∧ M.IsLimitOrdinal μ ∧
        Rd_entry_d μ μ' g ∧ M.mem μ μ' ∧
        (∀ a, M.mem lam a → M.mem a μ → Rd_entry_d a a g) ∧
        (∀ a u, M.mem a μ → Rd_entry_d a u g → M.mem u μ) ∧
        M.IsCofinality J k μ ∧ M.IsRegularCardinal J k ∧ M.mem k lam ∧
        Rd_entry_d k k' g ∧ M.mem k k' ∧ M.mem i' k' ∧
        ∀ i u, M.mem i k → Rd_entry_d i u g → M.mem u i' := by
  obtain ⟨α,β,V,W,c,d,R,T,g,μ,μ',hV,lV,hW,lW,src,dst,map,el,lμ,lim,eμ,jump,fix,closure⟩ :=
    first_closure_jump_above_of_rankBerkeley z hw rb rb.1
  obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z lim
  rcases cf.minimal (lim.hasCofinalOrdinalSequence_self z J) with eq | kμ
  · exact .inl ⟨μ,lμ,weaklyMahlo_of_regular_closure_jump z hw
      (lim.1.transitive lam lμ ω rb.2.1) (eq ▸ cf) hV lV hW lW src dst map eμ jump closure⟩
  · obtain ⟨k',i',ek,kk',hik,cut⟩ :=
      singular_closure_jump_discontinuous_at_cofinality z hw hV lV hW src dst map lim eμ jump closure cf kμ
    have notfixed (e : Rd_entry_d k k g) : False :=
      KP.mem_irrefl_d (ZF.modelsKP z) k ((map.1.1.1.2 k k' k ek e) ▸ kk')
    have kl : M.mem k lam := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) cf.1.1 rb.1 with eq | lt | gt
      · exact (notfixed (eq.symm ▸ el)).elim
      · exact lt
      · exact (notfixed (fix k gt kμ)).elim
    exact .inr ⟨α,β,V,W,c,d,R,T,g,μ,μ',k,k',i',hV,lV,hW,lW,src,dst,map,el,lμ,lim,
      eμ,jump,fix,closure,cf,cf.isRegularCardinal z J,kl,ek,kk',hik,cut⟩

#print axioms singular_closure_jump_discontinuous_at_cofinality
#print axioms question52_or_first_jump_of_moved_small_cofinality


/-- No first jump over a fixed ordinal can be regular if the same graph
has a critical point below that jump. A genuinely high regular closure
jump with a low critical point therefore requires some *earlier* movement
above the marker. The argument uses the actual internal increasing
enumeration of the regular ordinal with the bounded initial segment removed. -/
theorem regular_jump_not_first_above_fixed_marker_of_lower_crit
    {ω μ ν b k k' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (reg : M.IsRegularCardinal J μ) (eμ : Rd_entry_d μ ν g)
    (bμ : M.mem b μ) (eb : Rd_entry_d b b g)
    (kμ : M.mem k μ) (ek : Rd_entry_d k k' g) (kk' : M.mem k k')
    (fix : ∀ i, M.mem i k → Rd_entry_d i i g) :
    ∃ x, M.mem b x ∧ M.mem x μ ∧ ¬ Rd_entry_d x x g := by
  apply Classical.byContradiction
  intro nope
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have oμ := reg.1.1
  have ob := oμ.mem bμ
  have oν := map.ordinal_l z hw tv tw src dst eμ oμ
  have imgμ := map.ordinal_le_l z hw tv tw src dst eμ oμ
  have fx (x : M.Domain) (bx : b = x ∨ M.mem b x) (xμ : M.mem x μ) : Rd_entry_d x x g := by
    rcases bx with eq | lt
    · exact eq ▸ eb
    · exact Classical.byContradiction (fun nf => nope ⟨x,lt,xμ,nf⟩)
  obtainₛ S,hS := ⟪succₛ(μ)⟫
  have oS := KP.successor_isOrdinal (ZF.modelsKP z) oμ hS
  have sub := oS.transitive μ hS.predecessor_mem
  obtain ⟨e,h,edgeμ⟩ := ot_cardinal_tail_l J z reg bμ hS
  obtainₛ f,hf := ⟪e ↾ μ⟫ using J
  have fn₀ := hf.isSetFunctionFromTo h.inject.1 sub
  have fn : M.IsSetFunctionFromTo J f μ μ := ⟨fn₀.1,fn₀.2.1,fun i hi => by
    obtain ⟨x,_,ix⟩ := fn₀.2.2 i hi
    exact ⟨x,(h.order i μ x μ ((hf.2 i x).mp ix).2 edgeμ).mp hi,ix⟩⟩
  have μV := map.1.1.input_mem_of_pairMember eμ
  have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun p hp => by
    obtain ⟨i,x,pr⟩ := fn.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,pr,hp⟩
    exact ⟨i,fn.input_mem_of_pairMember ix,x,fn.output_mem_of_pairMember ix,pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have room : TailRoom (M := M) b μ μ f := by
    refine ⟨(KP.ord0_iff_l (ZF.modelsKP z)).mpr oμ,fn0_of_function_l (ZF.modelsKP z) fn,?_,?_⟩
    · intro i _ x hx ix
      rcases ((h.range x).mp ⟨i,((hf.2 i x).mp ix).2⟩).2 with eq | lt
      · exact eq ▸ fun _ p => p
      · exact (oμ.mem hx).transitive b lt
    · exact fun i _ j _ x _ y _ ij ix jy =>
        (h.order i j x y ((hf.2 i x).mp ix).2 ((hf.2 j y).mp jy).2).mp ij
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  let ρ (a t : M.Domain) : Env M 4 :=
    ⟨Fin.cases b (Fin.cases a (Fin.cases a (fun _ => t))),fun _ => b⟩
  have transfer := bd (tailRoom_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3))
    (tailRoom_bdd ..) (by decide) (ρ μ f) (ρ ν f')
    (Fin.cases eb (Fin.cases eμ (Fin.cases eμ (Fin.cases ef (fun i => Fin.elim0 i)))))
  rw [tailRoom_sat z.1,tailRoom_sat z.1] at transfer
  have room' := transfer.mp room
  have fn' := fn0_function_l (ZF.modelsKP z) room'.2.1
  obtain ⟨x,xμ,kx⟩ := fn.2.2 k kμ
  have ex := fx x ((h.range x).mp ⟨k,((hf.2 k x).mp kx).2⟩).2 xμ
  have k'x := (map.entry_l z hw tv tw src dst ek ex ef).mp kx
  have kν := imgμ k kμ
  have k'ν := (map.member_l J z hw src dst ek eμ).mp kμ
  obtain ⟨y,yν,ky⟩ := fn'.2.2 k kν
  have yx := room'.2.2.2 k kν k' k'ν y yν x (imgμ x xμ) kk' ky k'x
  have yμ := oμ.transitive x xμ y yx
  have by' : b = y ∨ M.mem b y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ob (oν.mem yν) with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) y (room'.2.2.1 k kν y yν ky y gt)).elim
  obtain ⟨i,iy⟩ := (h.range y).mpr ⟨sub y yμ,by'⟩
  have ik := (h.order i k y x iy ((hf.2 k x).mp kx).2).mpr yx
  have iμ := oμ.transitive k kμ i ik
  have iy' := (map.entry_l z hw tv tw src dst (fix i ik) (fx y by' yμ) ef).mp
    ((hf.2 i y).mpr ⟨iμ,iy⟩)
  exact KP.mem_irrefl_d (ZF.modelsKP z) y
    (room'.2.2.2 i (imgμ i iμ) k kν y yν y yν ik iy' ky)

#print axioms regular_jump_not_first_above_fixed_marker_of_lower_crit


theorem reg_iff_of_limit_rank_map {ω μ ν α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (eμ : Rd_entry_d μ ν g) : M.IsRegularCardinal J μ ↔ M.IsRegularCardinal J ν := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have νW := map.1.1.output_mem_of_pairMember eμ
  have μV := map.1.1.input_mem_of_pairMember eμ
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨μ,μV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨ν,νW⟩⟩
  let ρ : Env (rt_model_l V vn) 1 := ⟨fun _ => ⟨μ,μV⟩,fun _ => ⟨μ,μV⟩⟩
  let τ : Env (rt_model_l W wn) 1 := ⟨fun _ => ⟨ν,νW⟩,fun _ => ⟨ν,νW⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (altRegular_m (.bound 0)) (by decide) ρ τ (fun _ => eμ)
  rw [altRegular_sat_l (rt_model_ext_l z.1 tv vn),altRegular_sat_l (rt_model_ext_l z.1 tw wn)] at transfer
  exact (altRegular_limitRank_iff z hV lV vn ⟨μ,μV⟩).symm.trans
    (transfer.trans (altRegular_limitRank_iff z hW lW wn ⟨ν,νW⟩))

/-- Ordinary rank Berkeley gives one uniform small source-height bound
for *all* high regular target ordinals, including a prescribed target
inside a prescribed limit rank. This is not a closure assertion. -/
theorem rankBerkeley_uniform_small_sources_of_prescribed_regular
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ η, M.mem b η ∧ M.IsOrdinal η ∧ ∀ ν β W, M.MemberSubset η ν →
      M.IsRegularCardinal J ν → V_d J β W → M.IsLimitOrdinal β → M.mem ν W →
      ∃ α V c d R T g μ, M.mem α η ∧ V_d J α V ∧ M.IsLimitOrdinal α ∧
        Smem_d J c V R ∧ Smem_d J d W T ∧ Smap_d J ω c d V W g ∧
        Rd_entry_d b b g ∧ M.mem b μ ∧ M.mem μ α ∧ M.IsRegularCardinal J μ ∧
        Rd_entry_d μ ν g := by
  obtain ⟨η,bη,oη,asc⟩ := asc_unbounded_of_ordinary z hw rb ob
  refine ⟨η,bη,oη,fun ν β W hsub rν hW lW νW => ?_⟩
  have νβ := ZF.v_ordinal_height_l z hW rν.1.1 νW
  have ηβ := ordinal_down_l (ZF.modelsKP z) oη lW.1 hsub νβ
  obtain ⟨α,V,c,d,R,T,g,μ,αη,hV,lV,src,dst,map,eb,eμ⟩ :=
    asc b β W ν bη ηβ hW lW νW
  have μV := map.1.1.input_mem_of_pairMember eμ
  have rμ := (reg_iff_of_limit_rank_map z hw hV lV hW lW src dst map eμ).mpr rν
  exact ⟨α,V,c,d,R,T,g,μ,αη,hV,lV,src,dst,map,eb,
    (map.member_l J z hw src dst eb eμ).mpr (hsub b bη),
    ZF.v_ordinal_height_l z hV rμ.1.1 μV,rμ,eμ⟩

/-- At a moved regular μ above a fixed marker, either μ is weakly Mahlo
or there is a *single* strict bound below μ on the images before the
least earlier crossing. The crossing itself is a limit above the marker.
The displayed bound uses the model-internal restriction of the actual graph,
not a choice of ordinal values outside the model. -/
theorem moved_regular_or_first_bounded_image_gap
    {ω μ ν b α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (wμ : M.mem ω μ) (reg : M.IsRegularCardinal J μ)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν) (bμ : M.mem b μ) (eb : Rd_entry_d b b g) :
    WeaklyMahlo z ω μ ∨
      ∃ a a' v, M.mem b a ∧ M.mem a μ ∧ M.IsLimitOrdinal a ∧ Rd_entry_d a a' g ∧
        (μ = a' ∨ M.mem μ a') ∧ M.mem v μ ∧
        ∀ p u, M.mem p a → Rd_entry_d p u g → M.mem u v := by
  classical
  have oμ := reg.1.1
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtainₛ A,hA := ⟪a ∈ μ | ∃ u, rd_entry0_sat_l(a,u,g) ∧ ¬ u ∈ μ⟫
  by_cases ne : ∃ a, M.mem a A
  · obtain ⟨a,aA,least⟩ := oμ.least_eq_l z.1 (fun p hp => ((hA p).mp hp).1) ne
    obtain ⟨aμ,a',ea,high⟩ := (hA a).mp aA
    have oa := oμ.mem aμ
    have oa' := map.ordinal_l z hw tv tw src dst ea oa
    have ba : M.mem b a := by
      rcases oμ.compare_eq_l z.1 bμ aμ with eq | lt | gt
      · subst a
        exact (high ((map.1.1.1.2 b a' b ea eb).symm ▸ bμ)).elim
      · exact lt
      · exact (high (oμ.transitive b bμ a' ((map.member_l J z hw src dst ea eb).mp gt))).elim
    have upper (p u : M.Domain) (pa : M.mem p a) (eu : Rd_entry_d p u g) : M.mem u μ := by
      apply Classical.byContradiction
      intro big
      have pA := (hA p).mpr ⟨oμ.transitive a aμ p pa,u,eu,big⟩
      rcases least p pA with eq | gt
      · exact KP.mem_irrefl_d (ZF.modelsKP z) a (eq.symm ▸ pa)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) a (oa.transitive p pa a gt)
    obtainₛ f,hf := ⟪g ↾ a⟫ using J
    have aV := tv μ μV a aμ
    have fn₀ := hf.isSetFunctionFromTo map.1.1 (tv a aV)
    have fn : M.IsSetFunctionFromTo J f a μ := ⟨fn₀.1,fn₀.2.1,fun p pa => by
      obtain ⟨u,_,pu⟩ := fn₀.2.2 p pa
      exact ⟨u,upper p u pa ((hf.2 p u).mp pu).2,pu⟩⟩
    obtain ⟨v,vμ,bounded⟩ := ZF.ord_range_bound_l J z reg aμ
      (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
    have ge : μ = a' ∨ M.mem μ a' := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oμ oa' with eq | lt | gt
      · exact .inl eq
      · exact .inr lt
      · exact (high gt).elim
    refine .inr ⟨a,a',v,ba,aμ,⟨oa,⟨b,ba⟩,?_⟩,ea,ge,vμ,fun p u pa eu =>
      bounded.output_mem_of_pairMember ((hf.2 p u).mpr ⟨pa,eu⟩)⟩
    intro p pa
    obtainₛ s,hs := ⟪succₛ(p)⟫
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (KP.successor_isOrdinal (ZF.modelsKP z) (oa.mem pa) hs) oa
      with eq | lt | gt
    · subst s
      obtain ⟨u,_,ep⟩ := map.1.1.2.2 p (tv a aV p pa)
      have uμ := upper p u pa ep
      have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
      have move := bd (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (KP.succ0_delta_l ..) (by decide)
        (⟨Fin.cases a (fun _ => p),fun _ => p⟩ : Env M 2)
        (⟨Fin.cases a' (fun _ => u),fun _ => u⟩ : Env M 2) (Fin.cases ea (fun _ => ep))
      rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at move
      have succ := move.mp hs
      obtain ⟨t,tμ,ut⟩ := reg.isLimitOrdinal.2.2 u uμ
      have ta' : M.mem t a' := ge.elim (fun eq => eq ▸ tμ) (fun gt => oa'.transitive μ gt t tμ)
      rcases (succ t).mp ta' with tu | tu
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) t ((oμ.mem tμ).transitive u ut t tu)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) u ((z.1.eq_of_same_members t u tu) ▸ ut)).elim
    · exact ⟨s,lt,hs.predecessor_mem⟩
    · rcases (hs a).mp gt with ap | ap
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) a (oa.transitive p pa a ap)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP z) p ((z.1.eq_of_same_members a p ap) ▸ pa)).elim
  · exact .inl (weaklyMahlo_of_regular_closure_jump z hw wμ reg hV lV hW lW src dst map eμ jump
      (fun a u aμ eu => Classical.byContradiction (fun big => ne ⟨a,(hA a).mpr ⟨aμ,u,eu,big⟩⟩)))

#print axioms rankBerkeley_uniform_small_sources_of_prescribed_regular
#print axioms moved_regular_or_first_bounded_image_gap


open YesMetaZFC.SetTheory.Ideal

/-- The canonical seed θ = sup(j″μ) is an internal limit ordinal in jμ,
of cofinality *exactly* μ, and lies in every image club on μ. Thus declaring
this seed regular would be equivalent to the missing closure, not a way to
remove that hypothesis. -/
theorem regular_image_supremum_seed
    {ω μ ν α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (rν : M.IsRegularCardinal J ν)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν) :
    ∃ θ, M.mem θ ν ∧ M.IsCofinality J μ θ ∧
      (∀ x, M.mem x θ ↔ ∃ i u, M.mem i μ ∧ Rd_entry_d i u g ∧ M.mem x u) ∧
      (∀ C C', Oc_club_d μ C → Rd_entry_d C C' g → M.mem θ C') ∧
      (M.IsRegularCardinal J θ ↔ θ = μ) ∧
      (θ = μ ↔ ∀ i u, M.mem i μ → Rd_entry_d i u g → M.mem u μ) := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  obtainₛ f,hf := ⟪g ↾ μ⟫ using J
  have fn₀ := hf.isSetFunctionFromTo map.1.1 (tv μ μV)
  have fn : M.IsSetFunctionFromTo J f μ ν := ⟨fn₀.1,fn₀.2.1,fun i hi => by
    obtain ⟨u,_,iu⟩ := fn₀.2.2 i hi
    exact ⟨u,(map.member_l J z hw src dst ((hf.2 i u).mp iu).2 eμ).mp hi,iu⟩⟩
  obtainₛ B,hB := ⟪ranₛ(f)⟫ using J
  obtainₛ θ,hθ := ⟪⋃B⟫
  have oθ := Structure.IsOrdinal.of_union (ZF.modelsKP z) hθ (fun u hu => by
    obtain ⟨i,iu⟩ := (hB u).mp hu
    exact rν.1.1.mem (fn.output_mem_of_pairMember iu))
  have cut (x : M.Domain) : M.mem x θ ↔ ∃ i u, M.mem i μ ∧ Rd_entry_d i u g ∧ M.mem x u := by
    constructor
    · intro hx
      obtain ⟨u,hu,xu⟩ := (hθ x).mp hx
      obtain ⟨i,iu⟩ := (hB u).mp hu
      exact ⟨i,u,fn.input_mem_of_pairMember iu,((hf.2 i u).mp iu).2,xu⟩
    · rintro ⟨i,u,hi,eu,xu⟩
      exact (hθ x).mpr ⟨u,(hB u).mpr ⟨i,(hf.2 i u).mpr ⟨hi,eu⟩⟩,xu⟩
  have below (i u : M.Domain) (hi : M.mem i μ) (eu : Rd_entry_d i u g) : M.mem u θ := by
    obtain ⟨k,hk,ik⟩ := rμ.isLimitOrdinal.2.2 i hi
    obtain ⟨v,_,ev⟩ := map.1.1.2.2 k (tv μ μV k hk)
    exact (cut u).mpr ⟨k,v,hk,ev,(map.member_l J z hw src dst eu ev).mp ik⟩
  obtain ⟨v,vν,bnd⟩ := ZF.ord_range_bound_l J z rν jump
    (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
  have θν := ordinal_down_l (ZF.modelsKP z) oθ rν.1.1 (fun x hx => by
    obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
    exact (rν.1.1.mem vν).transitive u
      (bnd.output_mem_of_pairMember ((hf.2 i u).mpr ⟨hi,eu⟩)) x xu) vν
  have μθ (i : M.Domain) (hi : M.mem i μ) : M.mem i θ := by
    obtain ⟨k,hk,ik⟩ := rμ.isLimitOrdinal.2.2 i hi
    obtain ⟨u,_,eu⟩ := map.1.1.2.2 k (tv μ μV k hk)
    exact (cut i).mpr ⟨k,u,hk,eu,map.ordinal_le_l z hw tv tw src dst eu (rμ.1.1.mem hk) i ik⟩
  have lθ : M.IsLimitOrdinal θ := ⟨oθ,rμ.isLimitOrdinal.2.1.imp (fun i hi => μθ i hi),
    fun x hx => by
      obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
      exact ⟨u,below i u hi eu,xu⟩⟩
  have val : M.IsOrdinalValuedSequence J f μ := ⟨⟨rμ.1.1,fn.1,fn.2.1⟩,fun _ _ u iu =>
    rν.1.1.mem (fn.output_mem_of_pairMember iu)⟩
  have inc : M.IsCofinalNondecreasingOrdinalSequence J f μ θ :=
    ⟨lθ,⟨val,fun i _ k _ ik u v iu kv => .inr
      ((map.member_l J z hw src dst ((hf.2 i u).mp iu).2 ((hf.2 k v).mp kv).2).mp ik)⟩,
      ⟨oθ,val,B,hB,hθ⟩,fun i hi u iu => below i u hi ((hf.2 i u).mp iu).2⟩
  obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z lθ
  have cfθ : M.IsCofinality J μ θ := (inc.cofinality_eq_lengthCofinality z J rμ cf).symm ▸ cf
  refine ⟨θ,θν,cfθ,cut,?_,?_,?_⟩
  · intro C C' club eC
    have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
    have t := bd (oc_club_m (.bound 0 : Term 2) (.bound 1)) (oc_club_delta_l ..) (by decide)
      (⟨Fin.cases μ (fun _ => C),fun _ => μ⟩ : Env M 2)
      (⟨Fin.cases ν (fun _ => C'),fun _ => ν⟩ : Env M 2) (Fin.cases eμ (fun _ => eC))
    rw [oc_club_sat_l,oc_club_sat_l] at t
    apply (t.mp club).mem_of_limit_subset_l lθ θν
    intro x hx
    obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
    obtain ⟨k,kC,ik⟩ := club.2 i hi
    have hk := club.1.1 k kC
    obtain ⟨v,_,ev⟩ := map.1.1.2.2 k (tv μ μV k hk)
    have vt := below k v hk ev
    exact ⟨v,vt,(oθ.mem vt).transitive u ((map.member_l J z hw src dst eu ev).mp ik) x xu,
      (map.member_l J z hw src dst ev eC).mp kC⟩
  · refine ⟨fun reg => ?_,fun eq => eq.symm ▸ rμ⟩
    exact (inc.cofinality_eq_lengthCofinality z J rμ reg).symm
  · refine ⟨fun eq i u hi eu => eq ▸ below i u hi eu,fun closed => ?_⟩
    apply z.1.eq_of_same_members
    intro x
    refine ⟨fun hx => ?_,μθ x⟩
    obtain ⟨i,u,hi,eu,xu⟩ := (cut x).mp hx
    exact rμ.1.1.transitive u (closed i u hi eu) x xu

#print axioms regular_image_supremum_seed


open YesMetaZFC.SetTheory.FilterZF

private set_predicate SeedMeet / seedMeet_m (m a b c) in M :=
  ⟪∀ x ∈ m, (x ∈ a ∧ x ∈ b) → x ∈ c⟫
private set_predicate SeedComplement / seedComplement_m (m a c) in M :=
  ⟪∀ x ∈ m, ¬ x ∈ a → x ∈ c⟫
private set_predicate SeedInhabited / seedInhabited_m (a) in M :=
  ⟪∃ x ∈ a, ¬ ⊥⟫
private set_predicate SeedRegressive / seedRegressive_m (s f) in M :=
  ⟪∀ x ∈ s, ∃ y ∈ x, rd_entry0_sat_l(x,y,f)⟫
private set_predicate SeedBoundSet / seedBoundSet_m (s f b h) in M :=
  ⟪∀ x ∈ s, (∃ y ∈ b, rd_entry0_sat_l(x,y,f)) → x ∈ h⟫

/-- Weak normality asks for a single bound on one large subset,
not a constant value or arbitrary intersections of fewer than μ large sets. -/
def SeedWeakNormal (μ U : M.Domain) : Prop :=
  ∀ S f, M.mem S U → M.IsSetFunctionFromTo J f S μ →
    (∀ x y, M.mem x S → M.PairMember J x y f → M.mem y x) →
    ∃ b H, M.mem b μ ∧ M.mem H U ∧ M.MemberSubset H S ∧
      ∀ x y, M.mem x H → M.PairMember J x y f → M.mem y b

/-- Derive the actual seed ultrafilter from the regular image supremum. Its
normality conclusion is only *weak* normality. The source is not required
to have critical point μ and no μ-completeness is asserted. -/
theorem regular_image_weakly_normal_seed
    {ω μ ν α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (rν : M.IsRegularCardinal J ν)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν) :
    ∃ θ U, M.mem θ ν ∧ M.IsCofinality J μ θ ∧
      (∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) ∧
      Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧ SeedWeakNormal z μ U := by
  obtain ⟨θ,θν,cfθ,cut,clubs,_,_⟩ := regular_image_supremum_seed z hw hV hW src dst map rμ rν eμ jump
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  have img (X : M.Domain) (h : M.MemberSubset X μ) :=
    map.1.1.2.2 X (v_subset_mem_l J hV μV h)
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  obtainₛ U,hU := ⟪X ∈ 𝒫(μ) | ∃ t, rd_entry0_sat_l(X,t,g) ∧ θ ∈ t⟫
  have memU (X : M.Domain) : M.mem X U ↔ M.MemberSubset X μ ∧ ∃ t, Rd_entry_d X t g ∧ M.mem θ t := hU X
  let four (a b c d : M.Domain) : Env M 4 :=
    ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d))),fun _ => a⟩
  refine ⟨θ,U,θν,cfθ,memU,?_,?_,?_⟩
  · apply maximal_of_decides_d (ZF.modelsKP z)
    · refine ⟨fun A hA => ((memU A).mp hA).1,(memU μ).mpr ⟨fun _ h => h,ν,eμ,θν⟩,?_,?_⟩
      · intro A B hA sub hB
        obtain ⟨B',_,eB⟩ := img B hB
        obtain ⟨_,A',eA,hit⟩ := (memU A).mp hA
        exact (memU B).mpr ⟨hB,B',eB,(map.subset_l z hw tv tw src dst eA eB).mp sub θ hit⟩
      · intro A B hA hB
        obtain ⟨sA,A',eA,hitA⟩ := (memU A).mp hA
        obtain ⟨sB,B',eB,hitB⟩ := (memU B).mp hB
        obtainₛ C,hC := ⟪x ∈ A | x ∈ B⟫
        have sC : M.MemberSubset C μ := fun x hx => sA x ((hC x).mp hx).1
        obtain ⟨C',_,eC⟩ := img C sC
        have t := bd (seedMeet_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3))
          (.forallMem _ (.imp (.conj (.mem ..) (.mem ..)) (.mem ..))) (by decide)
          (four μ A B C) (four ν A' B' C')
          (Fin.cases eμ (Fin.cases eA (Fin.cases eB (Fin.cases eC (fun i => Fin.elim0 i)))))
        rw [seedMeet_sat_l,seedMeet_sat_l] at t
        have srcmeet : SeedMeet (M := M) μ A B C := fun x _ h => (hC x).mpr h
        exact ⟨C,(memU C).mpr ⟨sC,C',eC,t.mp srcmeet θ θν ⟨hitA,hitB⟩⟩,
          fun x hx => ((hC x).mp hx).1,fun x hx => ((hC x).mp hx).2⟩
    · intro A hA
      obtain ⟨_,A',eA,hit⟩ := (memU A).mp hA
      have t := bd (seedInhabited_m (.bound 0 : Term 1)) (.existsMem _ (.neg .falsum)) (by decide)
        (⟨fun _ => A,fun _ => A⟩ : Env M 1) (⟨fun _ => A',fun _ => A'⟩ : Env M 1) (fun _ => eA)
      rw [seedInhabited_sat_l,seedInhabited_sat_l] at t
      obtain ⟨x,xA,_⟩ := t.mpr ⟨θ,hit,fun h => h⟩
      exact ⟨x,xA⟩
    · intro A C sA hC
      have sC : M.MemberSubset C μ := fun x hx => ((hC x).mp hx).1
      obtain ⟨A',_,eA⟩ := img A sA
      obtain ⟨C',_,eC⟩ := img C sC
      rcases Classical.em (M.mem θ A') with hit | miss
      · exact .inl ((memU A).mpr ⟨sA,A',eA,hit⟩)
      · have t := bd (seedComplement_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
          (.forallMem _ (.imp (.neg (.mem ..)) (.mem ..))) (by decide)
          (triple M μ A C) (triple M ν A' C') (Fin.cases eμ (Fin.cases eA (Fin.cases eC (fun i => Fin.elim0 i))))
        rw [seedComplement_sat_l,seedComplement_sat_l] at t
        have srcdiff : SeedComplement (M := M) μ A C := fun x h n => (hC x).mpr ⟨h,n⟩
        exact .inr ((memU C).mpr ⟨sC,C',eC,t.mp srcdiff θ θν miss⟩)
  · intro C club
    obtain ⟨C',_,eC⟩ := img C club.1.1
    exact (memU C).mpr ⟨club.1.1,C',eC,clubs C C' club eC⟩
  · intro S f large fn regressive
    obtain ⟨sS,S',eS,hit⟩ := (memU S).mp large
    have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun p hp => by
      obtain ⟨i,x,pr⟩ := fn.1.1 p hp
      have ix : M.PairMember J i x f := ⟨p,pr,hp⟩
      exact ⟨i,sS i (fn.input_mem_of_pairMember ix),x,fn.output_mem_of_pairMember ix,pr⟩)
    obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
    have tr := bd (seedRegressive_m (.bound 0 : Term 2) (.bound 1))
      (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (by decide)
      (⟨Fin.cases S (fun _ => f),fun _ => S⟩ : Env M 2)
      (⟨Fin.cases S' (fun _ => f'),fun _ => S'⟩ : Env M 2) (Fin.cases eS (fun _ => ef))
    rw [seedRegressive_sat_l z.1,seedRegressive_sat_l z.1] at tr
    have srcreg : SeedRegressive (M := M) S f := fun x hx => by
      obtain ⟨y,_,xy⟩ := fn.2.2 x hx
      exact ⟨y,regressive x y hx xy,xy⟩
    obtain ⟨a,aθ,θa⟩ := tr.mp srcreg θ hit
    obtain ⟨b,b',bμ,eb,ab'⟩ := (cut a).mp aθ
    obtainₛ H,hH := ⟪x ∈ S | ∃ y ∈ b, rd_entry0_sat_l(x,y,f)⟫
    have hs : M.MemberSubset H S := fun x hx => ((hH x).mp hx).1
    have hm : M.MemberSubset H μ := fun x hx => sS x (hs x hx)
    obtain ⟨H',_,eH⟩ := img H hm
    have t := bd (seedBoundSet_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3))
      (.forallMem _ (.imp (.existsMem _ (rd_entry0_delta_l ..)) (.mem ..))) (by decide)
      (four S f b H) (four S' f' b' H')
      (Fin.cases eS (Fin.cases ef (Fin.cases eb (Fin.cases eH (fun i => Fin.elim0 i)))))
    rw [seedBoundSet_sat_l z.1,seedBoundSet_sat_l z.1] at t
    have srcset : SeedBoundSet (M := M) S f b H := fun x sx p => (hH x).mpr ⟨sx,p⟩
    refine ⟨b,H,bμ,(memU H).mpr ⟨hm,H',eH,t.mp srcset θ hit ⟨a,ab',θa⟩⟩,hs,fun x y hx xy => ?_⟩
    obtain ⟨v,vb,xv⟩ := ((hH x).mp hx).2
    exact (fn.1.2 x v y xv xy) ▸ vb

theorem regular_image_weakly_normal_ultrafilter
    {ω μ ν α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (rν : M.IsRegularCardinal J ν)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν) :
    ∃ U, Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧ SeedWeakNormal z μ U := by
  obtain ⟨_,U,_,_,_,ul,cl,wn⟩ := regular_image_weakly_normal_seed z hw hV lV hW src dst map rμ rν eμ jump
  exact ⟨U,ul,cl,wn⟩

/-- No external assumption about ultrafilter existence: above every ordinal
b the raw rank-Berkeley hypothesis supplies a regular carrying an actual
model-internal, weakly normal ultrafilter containing all ordinary clubs. -/
theorem rankBerkeley_unbounded_regulars_with_weakly_normal_club_ultrafilters
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∀ b, M.IsOrdinal b → ∃ μ U, M.mem b μ ∧ M.IsRegularCardinal J μ ∧
      Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧ SeedWeakNormal z μ U := by
  intro b ob
  obtain ⟨η,bη,oη,up⟩ := rankBerkeley_uniform_small_sources_of_prescribed_regular z hw rb ob
  obtain ⟨ν,ην,rν⟩ := unbounded_regulars_of_rankBerkeley z hw rb η oη
  obtain ⟨β,W,hW,lW,νW,_,_,_⟩ :=
    limit_rank_for_parameters z (A := ν) (ρ := ν) (lam := b) (ζ := η)
  obtain ⟨α,V,c,d,R,T,g,μ,αη,hV,lV,src,dst,map,_,bμ,μα,rμ,eμ⟩ :=
    up ν β W (rν.1.1.transitive η ην) rν hW lW νW
  have μν := rν.1.1.transitive η ην μ (oη.transitive α αη μ μα)
  obtain ⟨U,ul,cl,norm⟩ := regular_image_weakly_normal_ultrafilter z hw hV lV hW src dst map rμ rν eμ μν
  exact ⟨μ,U,bμ,rμ,ul,cl,norm⟩

#print axioms regular_image_weakly_normal_ultrafilter
#print axioms rankBerkeley_unbounded_regulars_with_weakly_normal_club_ultrafilters


/-- The first ordinal whose image crosses a cardinal is itself a cardinal,
provided all earlier images remain below the cardinal. This uses an actual
inverse bijection/ordinal injection and not a choice of representatives. -/
theorem first_crossing_of_cardinal_is_cardinal
    {ω a a' μ α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α) (hW : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (oa : M.IsOrdinal a) (cm : M.IsCardinal J μ) (ea : Rd_entry_d a a' g)
    (above : μ = a' ∨ M.mem μ a') (lower : ∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u μ) :
    M.IsCardinal J a := by
  refine ⟨oa,fun i ia eq => ?_⟩
  obtain ⟨f,fb⟩ := eq.symm z J
  have ff := fb.1.1
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have aV := map.1.1.input_mem_of_pairMember ea
  have oa' := map.ordinal_l z hw tv tw src dst ea oa
  obtain ⟨u,_,ei⟩ := map.1.1.2.2 i (tv a aV i ia)
  have fV : M.mem f V := v_relation_mem_l J hV lV aV (fun p hp => by
    obtain ⟨k,x,pr⟩ := ff.1.1 p hp
    have ix : M.PairMember J k x f := ⟨p,pr,hp⟩
    exact ⟨k,ff.input_mem_of_pairMember ix,x,oa.transitive i ia x (ff.output_mem_of_pairMember ix),pr⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fV
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have t := bd (co_inj0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) (by decide)
    (triple M a i f) (triple M a' u f') (Fin.cases ea (Fin.cases ei (Fin.cases ef (fun j => Fin.elim0 j))))
  rw [co_inj0_sat_l z.1,co_inj0_sat_l z.1] at t
  have finj := (co_inj0_iff_l (ZF.modelsKP z)).mp (t.mp ((co_inj0_iff_l (ZF.modelsKP z)).mpr fb.1))
  have sub : M.MemberSubset μ a' := above.elim (fun eq => eq ▸ fun _ p => p) (oa'.transitive μ)
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection z J sub
  exact ZF.cardinal_not_le_member_l J z cm (lower i u ia ei) (ZF.exists_compositionInjection z J hi finj)

/-- Obstruction for a single actual graph. If it moves any regular above
the fixed marker b, take its first such regular μ. Either μ is weakly
Mahlo, or there is a singular **initial ordinal** a strictly between b
and μ, with no regular between a and μ. Its image jumps strictly over μ,
even though j″a is bounded strictly below μ. Its cofinality is a moved
regular strictly below b. These conclusions concern the *same* graph. -/
theorem first_moved_regular_or_singular_cardinal_gap
    {ω m m' b α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (wb : M.mem ω b) (bm : M.mem b m) (eb : Rd_entry_d b b g)
    (rm : M.IsRegularCardinal J m) (em : Rd_entry_d m m' g) (up : M.mem m m') :
    ∃ μ ν, (μ = m ∨ M.mem μ m) ∧ M.mem b μ ∧ M.IsRegularCardinal J μ ∧
      Rd_entry_d μ ν g ∧ M.mem μ ν ∧
      (∀ r, M.mem b r → M.mem r μ → M.IsRegularCardinal J r → Rd_entry_d r r g) ∧
      (WeaklyMahlo z ω μ ∨ ∃ a a' k k' v, M.mem b a ∧ M.mem a μ ∧ M.IsCardinal J a ∧
        M.IsLimitOrdinal a ∧ M.IsCofinality J k a ∧ M.IsRegularCardinal J k ∧
        M.mem k b ∧ Rd_entry_d k k' g ∧ M.mem k k' ∧ Rd_entry_d a a' g ∧ M.mem μ a' ∧
        M.mem v μ ∧ (∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u v) ∧
        ∀ r, M.mem a r → M.mem r μ → ¬ M.IsRegularCardinal J r) := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have mV := map.1.1.input_mem_of_pairMember em
  obtainₛ S,hS := ⟪succₛ(m)⟫
  have oS := KP.successor_isOrdinal (ZF.modelsKP z) rm.1.1 hS
  obtainₛ A,hA := ⟪r ∈ S | b ∈ r ∧ Formula.satisfies_isRegularCardinal_iff(r) ∧ ¬ rd_entry0_sat_l(r,r,g)⟫ using J
  have mA := (hA m).mpr ⟨hS.predecessor_mem,bm,rm,fun e =>
    KP.mem_irrefl_d (ZF.modelsKP z) m ((map.1.1.1.2 m m' m em e) ▸ up)⟩
  obtain ⟨μ,μA,least⟩ := oS.least_eq_l z.1 (fun r hr => ((hA r).mp hr).1) ⟨m,mA⟩
  obtain ⟨μS,bμ,rμ,nf⟩ := (hA μ).mp μA
  have μm : μ = m ∨ M.mem μ m := ((hS μ).mp μS).elim Or.inr
    (fun same => .inl (z.1.eq_of_same_members μ m same))
  have μV := μm.elim (fun e => e.symm ▸ mV) (tv m mV μ)
  obtain ⟨ν,_,eμ⟩ := map.1.1.2.2 μ μV
  have oν := map.ordinal_l z hw tv tw src dst eμ rμ.1.1
  have μν : M.mem μ ν := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rμ.1.1 oν with eq | lt | gt
    · exact (nf (eq.symm ▸ eμ)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) ν (map.ordinal_le_l z hw tv tw src dst eμ rμ.1.1 ν gt)).elim
  have fix (r : M.Domain) (br : M.mem b r) (rμ' : M.mem r μ) (rr : M.IsRegularCardinal J r) :
      Rd_entry_d r r g := by
    apply Classical.byContradiction
    intro bad
    have rA := (hA r).mpr ⟨oS.transitive μ μS r rμ',br,rr,bad⟩
    rcases least r rA with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (eq.symm ▸ rμ')
    · exact KP.mem_irrefl_d (ZF.modelsKP z) μ (rμ.1.1.transitive r rμ' μ lt)
  refine ⟨μ,ν,μm,bμ,rμ,eμ,μν,fix,?_⟩
  rcases moved_regular_or_first_bounded_image_gap z hw hV lV hW lW src dst map
    (rμ.1.1.transitive b bμ ω wb) rμ eμ μν bμ eb
    with good | ⟨a,a',v,ba,aμ,la,ea,ge,vμ,bound⟩
  · exact .inl good
  · have oa' := map.ordinal_l z hw tv tw src dst ea la.1
    have lower (i u : M.Domain) (ia : M.mem i a) (eu : Rd_entry_d i u g) : M.mem u μ :=
      rμ.1.1.transitive v vμ u (bound i u ia eu)
    have ca := first_crossing_of_cardinal_is_cardinal z hw hV lV hW src dst map la.1 rμ.isCardinal ea ge lower
    have nra (ra : M.IsRegularCardinal J a) : False := by
      have eq := map.1.1.1.2 a a' a ea (fix a ba aμ ra)
      exact ge.elim (fun me => KP.mem_irrefl_d (ZF.modelsKP z) μ ((me.trans eq).symm ▸ aμ))
        (fun gt => KP.mem_irrefl_d (ZF.modelsKP z) μ (rμ.1.1.transitive a aμ μ (eq ▸ gt)))
    have μa' : M.mem μ a' := ge.elim
      (fun eq => (nra ((reg_iff_of_limit_rank_map z hw hV lV hW lW src dst map ea).mpr (eq ▸ rμ))).elim) id
    obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z la
    have ka : M.mem k a := (cf.minimal (la.hasCofinalOrdinalSequence_self z J)).elim
      (fun eq => (nra (eq ▸ cf)).elim) id
    have rk := cf.isRegularCardinal z J
    have va' := oa'.transitive μ μa' v vμ
    obtain ⟨k',i',ek,kk',_,_⟩ :=
      bounded_image_gap_discontinuous_at_cofinality z hw hV lV hW src dst map la ea
        (rμ.1.1.mem vμ) va' bound cf ka
    have nk (e : Rd_entry_d k k g) : False :=
      KP.mem_irrefl_d (ZF.modelsKP z) k ((map.1.1.1.2 k k' k ek e) ▸ kk')
    have kb : M.mem k b := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rk.1.1 (rμ.1.1.mem bμ) with eq | lt | gt
      · exact (nk (eq.symm ▸ eb)).elim
      · exact lt
      · exact (nk (fix k gt (rμ.1.1.transitive a aμ k ka) rk)).elim
    refine .inr ⟨a,a',k,k',v,ba,aμ,ca,la,cf,rk,kb,ek,kk',ea,μa',vμ,bound,?_⟩
    intro r ar rμ' rr
    have br := (rμ.1.1.mem rμ').transitive a ar b ba
    have up' := (map.member_l J z hw src dst ea (fix r br rμ' rr)).mp ar
    exact KP.mem_irrefl_d (ZF.modelsKP z) μ
      (rμ.1.1.transitive r rμ' μ ((rμ.1.1.mem rμ').transitive a' up' μ μa'))

#print axioms first_crossing_of_cardinal_is_cardinal
#print axioms first_moved_regular_or_singular_cardinal_gap

/-- At an ASC marker the regular cardinals of the ambient ZF model
are cofinal below the marker. The regular to be pulled back is furnished
by rank Berkeley; regularity is absolute in both limit ranks. -/
theorem regulars_unbounded_below_asc_marker {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) (asc : AlmostSupercompactLimit z ω b) :
    ∀ t, M.mem t b → ∃ r, M.mem t r ∧ M.mem r b ∧ M.IsRegularCardinal J r := by
  obtain ⟨ν,bν,rν⟩ := unbounded_regulars_of_rankBerkeley z hw rb b ob
  obtain ⟨β,W,hW,lW,νW,_,_,_⟩ :=
    limit_rank_for_parameters z (A := ν) (ρ := ν) (lam := b) (ζ := b)
  have νβ := ZF.v_ordinal_height_l z hW rν.1.1 νW
  intro t tb
  obtain ⟨α,V,c,d,R,T,g,r,αb,hV,lV,src,dst,map,et,er⟩ :=
    asc t β W ν tb (lW.1.transitive ν νβ b bν) hW lW νW
  have rr := (reg_iff_of_limit_rank_map z hw hV lV hW lW src dst map er).mpr rν
  have rα := ZF.v_ordinal_height_l z hV rr.1.1 (map.1.1.input_mem_of_pairMember er)
  exact ⟨r,(map.member_l J z hw src dst et er).mpr (rν.1.1.transitive b bν t tb),
    ob.transitive α αb r rα,rr⟩

/-- A cardinal a above the marker with cofinality below it is an actual
limit cardinal (not just a limit ordinal). For small predecessors use the
cofinal regulars below the marker; for other predecessors use Goldberg 2.18. -/
theorem small_cofinality_cardinal_above_asc_is_limit
    {ω lam b a k : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) (asc : AlmostSupercompactLimit z ω b) (wb : M.mem ω b)
    (ba : M.mem b a) (ca : M.IsCardinal J a) (cf : M.IsCofinality J k a)
    (kb : M.mem k b) : M.IsLimitCardinal J a := by
  refine ⟨ca,fun x xa => ?_⟩
  obtain ⟨γ,h,γa,cγ,bj⟩ := ZF.small_enumeration_l J z ca xa
    (ZF.exists_inclusionInjection z J (fun _ => id))
  obtain ⟨s,sc,_⟩ := ZF.cardinalSuccessor_existsUnique z J cγ.1
  obtain ⟨f,fi⟩ := ZF.exists_inverseBijection z J bj
  have xs := ZF.cardinal_succ_mem_l J z sc (ca.1.mem xa) ⟨f,fi.1⟩
  rcases sc.2.2 a ca γa with e | sa
  · subst s
    exfalso
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ob cγ.1 with eq | bγ | γb
    · subst γ
      have finf : M.IsInfiniteCardinal J ω b :=
        ⟨cγ,ZF.exists_inclusionInjection z J (ob.transitive ω wb)⟩
      have bound := asc_successor_cofinality_bound z hw ob asc finf (fun _ => id) sc cf
      exact KP.mem_irrefl_d (ZF.modelsKP z) k (bound k kb)
    · have wg := cγ.1.transitive b bγ ω wb
      have inf : M.IsInfiniteCardinal J ω γ :=
        ⟨cγ,ZF.exists_inclusionInjection z J (cγ.1.transitive ω wg)⟩
      have bound := asc_successor_cofinality_bound z hw ob asc inf (cγ.1.transitive b bγ) sc cf
      exact KP.mem_irrefl_d (ZF.modelsKP z) k (bound k kb)
    · obtain ⟨r,gr,rb',rr⟩ := regulars_unbounded_below_asc_marker z hw rb ob asc γ γb
      have ra := ca.1.transitive b ba r rb'
      rcases sc.2.2 r rr.1 gr with e | ar
      · exact KP.mem_irrefl_d (ZF.modelsKP z) a (e ▸ ra)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) a (ca.1.transitive r ra a ar)
  · exact ⟨s,sa,sc.1,xs⟩

/-- Under a negative answer to 5.2, above every ordinal there must be a
*moved singular limit cardinal* whose cofinality is moved below an ASC
marker, and immediately followed in the regulars by the least moved
regular mu. The internal map strictly bounds its entire initial image
below mu, yet sends the limit cardinal itself strictly above mu. -/
theorem question52_or_unbounded_singular_limit_gaps {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    Question52 z ω lam ∨ ∀ t, M.IsOrdinal t →
      ∃ b α β V W c d R T g μ ν a a' k k' v,
        M.mem t b ∧ AlmostSupercompactLimit z ω b ∧
        V_d J α V ∧ M.IsLimitOrdinal α ∧ V_d J β W ∧ M.IsLimitOrdinal β ∧
        Smem_d J c V R ∧ Smem_d J d W T ∧ Smap_d J ω c d V W g ∧
        Rd_entry_d b b g ∧ M.mem b a ∧ M.mem a μ ∧ M.IsRegularCardinal J μ ∧
        Rd_entry_d μ ν g ∧ M.mem μ ν ∧ M.IsLimitCardinal J a ∧ M.IsSingularCardinal J a ∧
        M.IsCofinality J k a ∧ M.mem k b ∧ Rd_entry_d k k' g ∧ M.mem k k' ∧
        Rd_entry_d a a' g ∧ M.mem μ a' ∧ M.mem v μ ∧
        (∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u v) ∧
        (∀ r, M.mem b r → M.mem r μ → M.IsRegularCardinal J r → Rd_entry_d r r g) ∧
        (∀ r, M.mem a r → M.mem r μ → ¬ M.IsRegularCardinal J r) := by
  classical
  by_cases yes : Question52 z ω lam
  · exact Or.inl yes
  refine Or.inr (fun t ot => ?_)
  obtainₛ p,hp := ⟪{ω,lam}⟫
  obtain ⟨l,ol,tl,bound⟩ := ordinal_member_bound z ot p
  have wl := bound ω ((hp ω).mpr (.inl rfl)) (hw.isOrdinal (ZF.modelsKP z))
  have ll := bound lam ((hp lam).mpr (.inr rfl)) rb.1
  obtain ⟨b,lb,ob,asc⟩ := asc_unbounded_of_ordinary z hw rb ol
  have wb := ob.transitive l lb ω wl
  obtain ⟨η,bη,oη,unif⟩ := rankBerkeley_uniform_small_sources_of_prescribed_regular z hw rb ob
  obtain ⟨m',ην,rm'⟩ := unbounded_regulars_of_rankBerkeley z hw rb η oη
  obtain ⟨β,W,hW,lW,m'W,_,_,_⟩ :=
    limit_rank_for_parameters z (A := m') (ρ := m') (lam := b) (ζ := η)
  obtain ⟨α,V,c,d,R,T,g,m,αη,hV,lV,src,dst,map,eb,bm,mα,rm,em⟩ :=
    unif m' β W (rm'.1.1.transitive η ην) rm' hW lW m'W
  have mm' := rm'.1.1.transitive η ην m (oη.transitive α αη m mα)
  obtain ⟨μ,ν,_,bμ,rμ,eμ,μν,fix,mh | gap⟩ :=
    first_moved_regular_or_singular_cardinal_gap z hw hV lV hW lW src dst map wb bm eb rm em mm'
  · exact (yes ⟨μ,rμ.1.1.transitive b bμ lam (ob.transitive l lb lam ll),mh⟩).elim
  obtain ⟨a,a',k,k',v,ba,aμ,ca,_,cf,_,kb,ek,kk',ea,μa',vμ,cut,noreg⟩ := gap
  have lima := small_cofinality_cardinal_above_asc_is_limit z hw rb ob asc wb ba ca cf kb
  exact ⟨b,α,β,V,W,c,d,R,T,g,μ,ν,a,a',k,k',v,ob.transitive l lb t tl,asc,hV,lV,
    hW,lW,src,dst,map,eb,ba,aμ,rμ,eμ,μν,lima,⟨ca,k,ca.1.transitive b ba k kb,cf⟩,
    cf,kb,ek,kk',ea,μa',vμ,cut,fix,noreg⟩

#print axioms regulars_unbounded_below_asc_marker
#print axioms small_cofinality_cardinal_above_asc_is_limit
#print axioms question52_or_unbounded_singular_limit_gaps

private set_predicate RegularInInterval / regularInInterval_m (lo hi) in M :=
  ⟪∃ r ∈ hi, lo ∈ r ∧ AltRegular(r)⟫

/-- If the target has a *genuine* regular strictly between two ordinal
images, so does the source between the original ordinals. Both absolute
regularity checks are in the actual limit ranks and require no choice. -/
theorem regular_in_interval_of_rank_image
    {ω d₀ d₁ a₀ a₁ r α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (elo : Rd_entry_d d₀ d₁ g) (ehi : Rd_entry_d a₀ a₁ g)
    (lt : M.mem d₁ r) (up : M.mem r a₁) (rr : M.IsRegularCardinal J r) :
    ∃ t, M.mem d₀ t ∧ M.mem t a₀ ∧ M.IsRegularCardinal J t := by
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have ln := map.1.1.input_mem_of_pairMember elo
  have hn := map.1.1.input_mem_of_pairMember ehi
  have lt' := map.1.1.output_mem_of_pairMember elo
  have ht := map.1.1.output_mem_of_pairMember ehi
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨a₀,hn⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨a₁,ht⟩⟩
  let ρ : Env (rt_model_l V vn) 2 := ⟨Fin.cases ⟨d₀,ln⟩ (fun _ => ⟨a₀,hn⟩),fun _ => ⟨a₀,hn⟩⟩
  let τ : Env (rt_model_l W wn) 2 := ⟨Fin.cases ⟨d₁,lt'⟩ (fun _ => ⟨a₁,ht⟩),fun _ => ⟨a₁,ht⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (regularInInterval_m (.bound 0) (.bound 1)) (by decide) ρ τ
    (Fin.cases elo (fun _ => ehi))
  rw [regularInInterval_sat_l (rt_model_ext_l z.1 tv vn),
    regularInInterval_sat_l (rt_model_ext_l z.1 tw wn)] at transfer
  let r' : (rt_model_l W wn).Domain := ⟨r,tw a₁ ht r up⟩
  obtain ⟨q,qa,dq,rq⟩ := transfer.mpr ⟨r',up,lt,(altRegular_limitRank_iff z hW lW wn r').mpr rr⟩
  exact ⟨q.val,dq,qa,(altRegular_limitRank_iff z hV lV vn q).mp rq⟩

/-- In the first-crossing alternative, the actual cut is precisely a,
not just some unknown bound below mu. In particular a is a limit of
fixed *regulars*, which is stronger than being a limit of cardinals.
This uses no ASC marker; true regular mu lies strictly below j(a). -/
theorem singular_crossing_is_sup_of_fixed_regulars
    {ω μ a a' b v α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (ba : M.mem b a) (aμ : M.mem a μ)
    (ea : Rd_entry_d a a' g) (μa' : M.mem μ a') (vμ : M.mem v μ)
    (cut : ∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u v)
    (fix : ∀ r, M.mem b r → M.mem r μ → M.IsRegularCardinal J r → Rd_entry_d r r g) :
    (∀ i, M.mem i a → ∃ r, M.mem i r ∧ M.mem b r ∧ M.mem r a ∧
      M.IsRegularCardinal J r ∧ Rd_entry_d r r g) ∧
    (∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u a) ∧
    (∀ d, M.mem d a ↔ ∃ i u, M.mem i a ∧ Rd_entry_d i u g ∧ M.mem d u) := by
  have oa := rμ.1.1.mem aμ
  have aV := map.1.1.input_mem_of_pairMember ea
  have regstep (i) (ia : M.mem i a) : ∃ r, M.mem i r ∧ M.mem r a ∧ M.IsRegularCardinal J r := by
    have iV := (v_transitive_l J hV) a aV i ia
    obtain ⟨i',_,ei⟩ := map.1.1.2.2 i iV
    exact regular_in_interval_of_rank_image z hw hV lV hW lW src dst map ei ea
      (rμ.1.1.transitive v vμ i' (cut i i' ia ei)) μa' rμ
  have co (i) (ia : M.mem i a) : ∃ r, M.mem i r ∧ M.mem b r ∧ M.mem r a ∧
      M.IsRegularCardinal J r ∧ Rd_entry_d r r g := by
    rcases oa.compare_eq_l z.1 ia ba with eq | ib | bi
    · obtain ⟨r,ir,ra,rr⟩ := regstep i ia
      exact ⟨r,ir,eq ▸ ir,ra,rr,fix r (eq ▸ ir) (rμ.1.1.transitive a aμ r ra) rr⟩
    · obtain ⟨r,br,ra,rr⟩ := regstep b ba
      exact ⟨r,(oa.mem ra).transitive b br i ib,br,ra,rr,fix r br (rμ.1.1.transitive a aμ r ra) rr⟩
    · obtain ⟨r,ir,ra,rr⟩ := regstep i ia
      have br := (oa.mem ra).transitive i ir b bi
      exact ⟨r,ir,br,ra,rr,fix r br (rμ.1.1.transitive a aμ r ra) rr⟩
  have closed (i u) (ia : M.mem i a) (ei : Rd_entry_d i u g) : M.mem u a := by
    obtain ⟨r,ir,_,ra,_,er⟩ := co i ia
    exact oa.transitive r ra u ((map.member_l J z hw src dst ei er).mp ir)
  refine ⟨co,closed,fun d => ⟨fun da => ?_,?_⟩⟩
  · obtain ⟨r,dr,_,ra,_,er⟩ := co d da
    exact ⟨r,r,ra,er,dr⟩
  · rintro ⟨i,u,ia,ei,du⟩
    exact oa.transitive u (closed i u ia ei) d du

#print axioms regular_in_interval_of_rank_image
#print axioms singular_crossing_is_sup_of_fixed_regulars

private set_predicate RangeInRegInterval / rangeInRegInterval_m (k b r f) in M :=
  ⟪∀ i ∈ k, ∃ y ∈ r, b ∈ y ∧ AltRegular(y) ∧ rd_entry0_sat_l(i,y,f)⟫

private set_predicate OutputHasPreimage / outputHasPreimage_m (k y f) in M :=
  ⟪∃ i ∈ k, rd_entry0_sat_l(i,y,f)⟫

/-- A regular limit of regular cardinals cannot be the *first* moved
regular above a fixed b when the graph has a smaller critical point.
No enumeration of the proper class of regulars is needed: bound a
k-sized injection into the cofinal regulars, then reflect the extra
value of its image function at the missing index k. -/
theorem regular_limit_has_prior_moved_regular_of_lower_crit
    {ω μ ν b k k' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (eμ : Rd_entry_d μ ν g)
    (bμ : M.mem b μ) (eb : Rd_entry_d b b g)
    (kμ : M.mem k μ) (ek : Rd_entry_d k k' g) (kk' : M.mem k k')
    (crit : ∀ i, M.mem i k → Rd_entry_d i i g)
    (cof : ∀ x, M.mem x μ → ∃ r, M.mem x r ∧ M.mem r μ ∧ M.IsRegularCardinal J r) :
    ∃ r, M.mem b r ∧ M.mem r μ ∧ M.IsRegularCardinal J r ∧ ¬Rd_entry_d r r g := by
  classical
  apply Classical.byContradiction
  intro no
  have fix (r) (br : M.mem b r) (rm : M.mem r μ) (rr : M.IsRegularCardinal J r) :
      Rd_entry_d r r g := Classical.byContradiction (fun nf => no ⟨r,br,rm,rr,nf⟩)
  have kp := ZF.modelsKP z
  have om := rμ.1.1
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  have μV := map.1.1.input_mem_of_pairMember eμ
  have tail (x) (xm : M.mem x μ) : ∃ r, M.mem x r ∧ M.mem b r ∧ M.mem r μ ∧ M.IsRegularCardinal J r := by
    rcases om.compare_eq_l z.1 xm bμ with eq | xb | bx
    · obtain ⟨r,xr,rm,rr⟩ := cof x xm
      exact ⟨r,xr,eq ▸ xr,rm,rr⟩
    · obtain ⟨r,br,rm,rr⟩ := cof b bμ
      exact ⟨r,(om.mem rm).transitive b br x xb,br,rm,rr⟩
    · obtain ⟨r,xr,rm,rr⟩ := cof x xm
      exact ⟨r,xr,(om.mem rm).transitive x xr b bx,rm,rr⟩
  obtainₛ S,hS := ⟪r ∈ μ | b ∈ r ∧ Formula.satisfies_isRegularCardinal_iff(r)⟫ using J
  have sub : M.MemberSubset S μ := fun r hr => ((hS r).mp hr).1
  obtain ⟨p,F,cp,bj⟩ := ZF.bounded_cardinal_l J z om (ZF.exists_inclusionInjection z J sub)
  have fst := bj.1.1
  have fμ : M.IsSetFunctionFromTo J F p μ := ⟨fst.1,fst.2.1,fun i hi => by
    obtain ⟨y,ys,iy⟩ := fst.2.2 i hi
    exact ⟨y,sub y ys,iy⟩⟩
  have ksub : M.MemberSubset k p := by
    rcases KP.ordinal_trichotomy_l kp (om.mem kμ) cp.1 with e | h | h
    · exact e ▸ fun _ => id
    · exact cp.1.transitive k h
    · obtain ⟨t,tm,fb⟩ := ZF.ord_range_bound_l J z rμ (om.transitive k kμ p h)
        (ZF.exists_inclusionInjection z J (fun _ => id)) fμ
      obtain ⟨r,tr,br,rm,rr⟩ := tail t tm
      obtain ⟨i,_,ir⟩ := bj.2 r ((hS r).mpr ⟨rm,br,rr⟩)
      exact (KP.mem_irrefl_d kp t ((om.mem tm).transitive r (fb.output_mem_of_pairMember ir) t tr)).elim
  obtainₛ f,hf := ⟪F ↾ k⟫ using J
  have fn := hf.isSetFunctionFromTo fμ ksub
  have finj : M.IsSetInjectionFromTo J f k μ := ⟨fn,fun i j y iy jy =>
    bj.1.2 i j y ((hf.2 i y).mp iy).2 ((hf.2 j y).mp jy).2⟩
  obtain ⟨u,um,bound⟩ := ZF.ord_range_bound_l J z rμ kμ (ZF.exists_inclusionInjection z J (fun _ => id)) fn
  obtain ⟨r,ur,br,rm,rr⟩ := tail u um
  have er := fix r br rm rr
  have fV : M.mem f V := v_relation_mem_l J hV lV μV (fun q hq => by
    obtain ⟨i,y,pr⟩ := fn.1.1 q hq
    have iy : M.PairMember J i y f := ⟨q,pr,hq⟩
    exact ⟨i,om.transitive k kμ i (fn.input_mem_of_pairMember iy),y,fn.output_mem_of_pairMember iy,pr⟩)
  obtain ⟨f',f'W,ef⟩ := map.1.1.2.2 f fV
  have inj := bd (co_inj0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)) (co_inj0_delta_l ..) (by decide)
    (triple M k μ f) (triple M k' ν f') (Fin.cases ek (Fin.cases eμ (Fin.cases ef (fun j => Fin.elim0 j))))
  rw [co_inj0_sat_l z.1,co_inj0_sat_l z.1] at inj
  have inj' := (co_inj0_iff_l kp).mp (inj.mp ((co_inj0_iff_l kp).mpr finj))
  have kV := map.1.1.input_mem_of_pairMember ek
  have k'W := map.1.1.output_mem_of_pairMember ek
  have bV := map.1.1.input_mem_of_pairMember eb
  have bW := map.1.1.output_mem_of_pairMember eb
  have rV := map.1.1.input_mem_of_pairMember er
  have rW := map.1.1.output_mem_of_pairMember er
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨k,kV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨k',k'W⟩⟩
  let ρ : Env (rt_model_l V vn) 4 :=
    ⟨Fin.cases ⟨k,kV⟩ (Fin.cases ⟨b,bV⟩ (Fin.cases ⟨r,rV⟩ (fun _ => ⟨f,fV⟩))),fun _ => ⟨k,kV⟩⟩
  let τ : Env (rt_model_l W wn) 4 :=
    ⟨Fin.cases ⟨k',k'W⟩ (Fin.cases ⟨b,bW⟩ (Fin.cases ⟨r,rW⟩ (fun _ => ⟨f',f'W⟩))),fun _ => ⟨k',k'W⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have tr := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (rangeInRegInterval_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide) ρ τ
    (Fin.cases ek (Fin.cases eb (Fin.cases er (fun _ => ef))))
  rw [rangeInRegInterval_sat_l (rt_model_ext_l z.1 tv vn),rangeInRegInterval_sat_l (rt_model_ext_l z.1 tw wn)] at tr
  have arv : RangeInRegInterval (M := rt_model_l V vn) ⟨k,kV⟩ ⟨b,bV⟩ ⟨r,rV⟩ ⟨f,fV⟩ := by
    intro i ik
    obtain ⟨y,_,iy⟩ := fn.2.2 i.val ik
    have yS := fst.output_mem_of_pairMember ((hf.2 i.val y).mp iy).2
    obtain ⟨_,by',ry⟩ := (hS y).mp yS
    have yr := rr.1.1.transitive u ur y (bound.output_mem_of_pairMember iy)
    let yv : (rt_model_l V vn).Domain := ⟨y,tv r rV y yr⟩
    have ent := rt_model_delta_l tv vn (rd_entry0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2))
      (triple (rt_model_l V vn) i yv ⟨f,fV⟩)
    rw [rd_entry0_sat_l (rt_model_ext_l z.1 tv vn),rd_entry0_sat_l z.1] at ent
    exact ⟨yv,yr,by',(altRegular_limitRank_iff z hV lV vn yv).mpr ry,ent.mpr iy⟩
  let kw : (rt_model_l W wn).Domain := ⟨k,tw k' k'W k kk'⟩
  obtain ⟨y,yr,by',ry,kyw⟩ := tr.mp arv kw kk'
  have yr' : M.mem y.val r := yr
  have ey := fix y.val by' (om.transitive r rm y.val yr') ((altRegular_limitRank_iff z hW lW wn y).mp ry)
  have ent := rt_model_delta_l tw wn (rd_entry0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (triple (rt_model_l W wn) kw y ⟨f',f'W⟩)
  rw [rd_entry0_sat_l (rt_model_ext_l z.1 tw wn),rd_entry0_sat_l z.1] at ent
  have ky : Rd_entry_d k y.val f' := ent.mp kyw
  have t := bd (outputHasPreimage_m (.bound 0 : Term 3) (.bound 1) (.bound 2))
    (.existsMem _ (rd_entry0_delta_l ..)) (by decide)
    (triple M k y.val f) (triple M k' y.val f') (Fin.cases ek (Fin.cases ey (Fin.cases ef (fun i => Fin.elim0 i))))
  rw [outputHasPreimage_sat_l z.1,outputHasPreimage_sat_l z.1] at t
  obtain ⟨i,ik,iy⟩ := t.mpr ⟨k,kk',ky⟩
  have iy' := (map.entry_l z hw tv tw src dst (crit i ik) ey ef).mp iy
  exact KP.mem_irrefl_d kp k ((inj'.2 i k y.val iy' ky) ▸ ik)

/-- In particular the first moved regular above b is never the desired
weak Mahlo when the same graph has a critical point below it. -/
theorem least_moved_regular_not_weaklyMahlo_of_lower_crit
    {ω μ ν b k k' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (eμ : Rd_entry_d μ ν g) (bμ : M.mem b μ) (eb : Rd_entry_d b b g)
    (kμ : M.mem k μ) (ek : Rd_entry_d k k' g) (kk' : M.mem k k')
    (crit : ∀ i, M.mem i k → Rd_entry_d i i g)
    (fixedBelow : ∀ r, M.mem b r → M.mem r μ → M.IsRegularCardinal J r → Rd_entry_d r r g) :
    ¬ WeaklyMahlo z ω μ := by
  intro mh
  have co (x) (xm : M.mem x μ) : ∃ r, M.mem x r ∧ M.mem r μ ∧ M.IsRegularCardinal J r := by
    obtain ⟨C,cc,tail⟩ := oc_tail_club_l (ZF.modelsKP z) mh.2.1.isLimitOrdinal xm
    obtain ⟨r,rc,rr⟩ := mh.2.2 C cc
    exact ⟨r,((tail r).mp rc).2,((tail r).mp rc).1,rr⟩
  obtain ⟨r,br,rm,rr,notfixed⟩ := regular_limit_has_prior_moved_regular_of_lower_crit z hw hV lV
    hW lW src dst map mh.2.1 eμ bμ eb kμ ek kk' crit co
  exact notfixed (fixedBelow r br rm rr)

#print axioms regular_limit_has_prior_moved_regular_of_lower_crit
#print axioms least_moved_regular_not_weaklyMahlo_of_lower_crit

/-- A rank-absolute form of the ordinary cofinality tail (separating out
the case when x itself is regular). This definition uses only internal
functions, never an externally postulated family of cofinal sequences. -/
set_predicate JumpCofTail / jumpCofTail_m (b x) in M :=
  ⟪b ∈ x ∧ Formula.satisfies_isLimitOrdinal_iff(x) ∧
    ¬ ∃ i f, i ⊆ b ∧ ShortCofinalMap(x,i,f)⟫

private theorem jump_short_of_cf {x k : M.Domain} (cf : M.IsCofinality J k x) (kx : M.mem k x) :
    ∃ f, ShortCofinalMap (M := M) x k f := by
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have fn := hf.isSetFunctionFromTo
  obtain ⟨R,ran,un⟩ := hf.isLimit.2.2
  refine ⟨f,kx,fn0_of_function_l (ZF.modelsKP z) fn,fun i ix => ?_⟩
  obtain ⟨v,vr,iv⟩ := (un i).mp ix
  obtain ⟨j,jv⟩ := (ran v).mp vr
  exact ⟨j,fn.input_mem_of_pairMember jv,v,fn.output_mem_of_pairMember jv,jv,iv⟩

theorem jumpCofTail_iff {b x : M.Domain} (ob : M.IsOrdinal b) :
    JumpCofTail (M := M) b x ↔ ∃ k, M.mem b k ∧ M.IsCofinality J k x := by
  constructor
  · intro ⟨bx,lx,no⟩
    obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z lx
    refine ⟨k,?_,cf⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ob cf.1.1 with eq | bk | kb
    · subst k
      obtain ⟨f,sc⟩ := jump_short_of_cf z cf bx
      exact (no ⟨b,f,(fun _ => id),sc⟩).elim
    · exact bk
    · obtain ⟨f,sc⟩ := jump_short_of_cf z cf (lx.1.transitive b bx k kb)
      exact (no ⟨k,f,ob.transitive k kb,sc⟩).elim
  · rintro ⟨k,bk,cf⟩
    obtain ⟨f,hf⟩ := cf.hasCofinalSequence
    have lx := hf.isLimitOrdinal
    have bx := (cf.minimal (lx.hasCofinalOrdinalSequence_self z J)).elim
      (fun same => same ▸ bk) (fun kx => lx.1.transitive k kx b bk)
    refine ⟨bx,lx,?_⟩
    rintro ⟨i,h,ib,sc⟩
    have ik : M.mem i k := ordinal_down_l (ZF.modelsKP z) (lx.1.mem sc.1) cf.1.1 ib bk
    have fn := fn0_function_l (ZF.modelsKP z) sc.2.1
    obtainₛ R,ran := ⟪ranₛ(h)⟫ using J
    obtain ⟨u,ux,bnd⟩ := (cf.range_bounded_of_domain_mem z J ik fn ran).exists_bound
    obtain ⟨j,_,v,_,jv,uv⟩ := sc.2.2 u ux
    rcases bnd v ((ran v).mpr ⟨j,jv⟩) with eq | vu
    · exact KP.mem_irrefl_d (ZF.modelsKP z) u (eq ▸ uv)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) u ((lx.1.mem ux).transitive v vu u uv)

theorem jumpCofTail_abs {α V : M.Domain} (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (nv : Nonempty {x : M.Domain // M.mem x V}) (b x : (rt_model_l V nv).Domain) :
    JumpCofTail (M := rt_model_l V nv) b x ↔ JumpCofTail (M := M) b.val x.val := by
  have tv := v_transitive_l J hV
  have sc (i f : (rt_model_l V nv).Domain) :
      ShortCofinalMap (M := rt_model_l V nv) x i f ↔ ShortCofinalMap (M := M) x.val i.val f.val := by
    have h := rt_model_delta_l tv nv (shortCofinalMap_delta (.bound 0) (.bound 1) (.bound 2))
      (triple (rt_model_l V nv) x i f)
    rw [shortCofinalMap_sat (rt_model_ext_l z.1 tv nv),shortCofinalMap_sat z.1] at h
    exact h
  constructor
  · rintro ⟨bx,lx,no⟩
    refine ⟨bx,(rt_limit_l tv nv (ZF.modelsKP z) x).mp lx,?_⟩
    rintro ⟨i,f,ib,sh⟩
    have ix := sh.1
    have iv := tv x.val x.property i ix
    have fn := fn0_function_l (ZF.modelsKP z) sh.2.1
    have ox := ((rt_limit_l tv nv (ZF.modelsKP z) x).mp lx).1
    have fv := v_relation_mem_l J hV lV x.property (fun p hp => by
      obtain ⟨j,y,pr⟩ := fn.1.1 p hp
      have jy : M.PairMember J j y f := ⟨p,pr,hp⟩
      exact ⟨j,ox.transitive i ix j (fn.input_mem_of_pairMember jy),y,fn.output_mem_of_pairMember jy,pr⟩)
    let i' : (rt_model_l V nv).Domain := ⟨i,iv⟩
    exact no ⟨i',⟨f,fv⟩,(fun j hj => ib j.val hj),(sc i' ⟨f,fv⟩).mpr sh⟩
  · rintro ⟨bx,lx,no⟩
    refine ⟨bx,(rt_limit_l tv nv (ZF.modelsKP z) x).mpr lx,?_⟩
    rintro ⟨i,f,ib,sh⟩
    exact no ⟨i.val,f.val,(fun j hj => ib ⟨j,tv i.val i.property j hj⟩ hj),(sc i f).mp sh⟩

private set_predicate JumpTailSet / jumpTailSet_m (m b X) in M :=
  ⟪∀ x ∈ m, JumpCofTail(b,x) → x ∈ X⟫

/-- Exact cutoff: if cf(theta)=mu and j(d)<mu then the seed ultrafilter
contains the ordinary set of ordinals of cofinality greater than d. -/
theorem seed_contains_trace_tail_of_image_below
    {ω μ ν θ U b b' α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (eμ : Rd_entry_d μ ν g) (eb : Rd_entry_d b b' g) (θν : M.mem θ ν)
    (cfθ : M.IsCofinality J μ θ) (b'μ : M.mem b' μ)
    (memU : ∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) :
    ∃ X, M.mem X U ∧ ∀ x, M.mem x X ↔ M.mem x μ ∧ JumpCofTail (M := M) b x := by
  obtainₛ X,hX := ⟪x ∈ μ | JumpCofTail(b,x)⟫
  have sX : M.MemberSubset X μ := fun x hx => ((hX x).mp hx).1
  have tv := v_transitive_l J hV
  have tw := v_transitive_l J hW
  have μV := map.1.1.input_mem_of_pairMember eμ
  have νW := map.1.1.output_mem_of_pairMember eμ
  have bV := map.1.1.input_mem_of_pairMember eb
  have b'W := map.1.1.output_mem_of_pairMember eb
  have XV := v_subset_mem_l J hV μV sX
  obtain ⟨Y,YW,eX⟩ := map.1.1.2.2 X XV
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨μ,μV⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨ν,νW⟩⟩
  let ρ := triple (rt_model_l V vn) ⟨μ,μV⟩ ⟨b,bV⟩ ⟨X,XV⟩
  let τ := triple (rt_model_l W wn) ⟨ν,νW⟩ ⟨b',b'W⟩ ⟨Y,YW⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have tr := spred_source_l J z hw
    ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (jumpTailSet_m (.bound 0) (.bound 1) (.bound 2)) (by decide) ρ τ
    (Fin.cases eμ (Fin.cases eb (Fin.cases eX (fun i => Fin.elim0 i))))
  rw [jumpTailSet_sat_l (rt_model_ext_l z.1 tv vn),jumpTailSet_sat_l (rt_model_ext_l z.1 tw wn)] at tr
  have sx : JumpTailSet (M := rt_model_l V vn) ⟨μ,μV⟩ ⟨b,bV⟩ ⟨X,XV⟩ := fun x xm ht =>
    (hX x.val).mpr ⟨xm,(jumpCofTail_abs z hV lV vn _ x).mp ht⟩
  let t : (rt_model_l W wn).Domain := ⟨θ,tw ν νW θ θν⟩
  have ht := (jumpCofTail_iff z (cfθ.1.1.mem b'μ)).mpr ⟨μ,b'μ,cfθ⟩
  exact ⟨X,(memU X).mpr ⟨sX,Y,eX,tr.mp sx t θν ((jumpCofTail_abs z hW lW wn _ t).mpr ht)⟩,hX⟩

#print axioms regular_image_weakly_normal_seed
#print axioms jumpCofTail_iff
#print axioms seed_contains_trace_tail_of_image_below

private set_predicate JumpTailRow / jumpTailRow_m (μ f i X) in M :=
  ⟪∃ d, rd_entry0_sat_l(i,d,f) ∧ ∀ x, x ∈ X ↔ x ∈ μ ∧ JumpCofTail(d,x)⟫

/-- The seed actually omits completeness at the small cofinality: exhibit
one internal k-indexed sequence of seed-large ordinary cofinality tails
with empty intersection. This is not an external choice of k-many sets.
In particular a b-complete club atom cannot be a member of the specified
seed ultrafilter when cf(a)=k<b. -/
theorem singular_gap_seed_has_empty_internal_tail_meet
    {ω μ ν a a' b k v α β V W c d R T g : M.Domain}
    (hw : M.IsOmega ω) (hV : V_d J α V) (lV : M.IsLimitOrdinal α)
    (hW : V_d J β W) (lW : M.IsLimitOrdinal β)
    (src : Smem_d J c V R) (dst : Smem_d J d W T) (map : Smap_d J ω c d V W g)
    (rμ : M.IsRegularCardinal J μ) (rν : M.IsRegularCardinal J ν)
    (eμ : Rd_entry_d μ ν g) (jump : M.mem μ ν)
    (ba : M.mem b a) (aμ : M.mem a μ) (kb : M.mem k b) (cf : M.IsCofinality J k a)
    (ea : Rd_entry_d a a' g) (μa' : M.mem μ a') (vμ : M.mem v μ)
    (cut : ∀ i u, M.mem i a → Rd_entry_d i u g → M.mem u v)
    (fixedBelow : ∀ r, M.mem b r → M.mem r μ → M.IsRegularCardinal J r → Rd_entry_d r r g)
    (noReg : ∀ r, M.mem a r → M.mem r μ → ¬ M.IsRegularCardinal J r) :
    ∃ θ U h, M.mem θ ν ∧ M.IsCofinality J μ θ ∧
      (∀ X, M.mem X U ↔ M.MemberSubset X μ ∧ ∃ Y, Rd_entry_d X Y g ∧ M.mem θ Y) ∧
      Maximal_d (ℳ := M) μ U ∧ (∀ C, Oc_club_d μ C → M.mem C U) ∧ SeedWeakNormal z μ U ∧
      M.IsSetFunctionFromTo J h k U ∧
      (∀ x, M.mem x μ → ∃ i X, M.mem i k ∧ M.PairMember J i X h ∧ ¬M.mem x X) ∧
      ¬ OrdComplete z b U := by
  obtain ⟨θ,U,θν,cfθ,memU,ul,cl,wn⟩ := regular_image_weakly_normal_seed z hw hV lV hW
    src dst map rμ rν eμ jump
  obtain ⟨_,closed,_⟩ := singular_crossing_is_sup_of_fixed_regulars z hw hV lV hW lW src dst map
    rμ ba aμ ea μa' vμ cut fixedBelow
  obtain ⟨f,hf⟩ := cf.hasCofinalSequence
  have fn := hf.isSetFunctionFromTo
  obtain ⟨B,ran,un⟩ := hf.isLimit.2.2
  have aV := map.1.1.input_mem_of_pairMember ea
  have aord := rμ.1.1.mem aμ
  have ka := aord.transitive b ba k kb
  have notReg : ¬ M.IsRegularCardinal J a := fun rr =>
    KP.mem_irrefl_d (ZF.modelsKP z) a ((cf.eq rr) ▸ ka)
  obtainₛ (point) h,hh,hr := ⟪i ∈ k ↦ X ∈ U | JumpTailRow(μ,f,i,X)⟫ using J
  case value =>
    intro i ik
    obtain ⟨t,ta,it⟩ := fn.2.2 i ik
    obtain ⟨t',_,et⟩ := map.1.1.2.2 t ((v_transitive_l J hV) a aV t ta)
    obtain ⟨X,xU,read⟩ := seed_contains_trace_tail_of_image_below z hw hV lV hW lW src dst
      map eμ et θν cfθ (rμ.1.1.transitive a aμ t' (closed t t' ta et)) memU
    refine ⟨X,xU,⟨t,it,read⟩,?_⟩
    intro Y hy
    obtain ⟨s,is,readY⟩ := hy
    obtain rfl := fn.1.2 i t s it is
    exact z.1.eq_of_same_members X Y (fun x => (read x).trans (readY x).symm)
  have nonempty : ∃ i, M.mem i k := (cf.isRegularCardinal z J).isLimitOrdinal.2.1
  have miss (x) (xm : M.mem x μ) : ∃ i X, M.mem i k ∧ M.PairMember J i X h ∧ ¬ M.mem x X := by
    by_cases lx : M.IsLimitOrdinal x
    · obtain ⟨j,cx⟩ := ZF.cofinality_exists_l J z lx
      have jμ := (cx.minimal (lx.hasCofinalOrdinalSequence_self z J)).elim
        (fun eq => eq ▸ xm) (fun jx => rμ.1.1.transitive x xm j jx)
      have ja : M.mem j a := by
        rcases rμ.1.1.compare_eq_l z.1 jμ aμ with eq | h | h
        · exact (notReg (eq ▸ cx.isRegularCardinal z J)).elim
        · exact h
        · exact (noReg j h jμ (cx.isRegularCardinal z J)).elim
      obtain ⟨t,tB,jt⟩ := (un j).mp ja
      obtain ⟨i,it⟩ := (ran t).mp tB
      have ik := fn.input_mem_of_pairMember it
      obtain ⟨X,_,iX⟩ := hh.2.2 i ik
      obtain ⟨s,is,read⟩ := ((hr i X).mp iX).2
      obtain rfl := fn.1.2 i t s it is
      refine ⟨i,X,ik,iX,fun xX => ?_⟩
      obtain ⟨l,tl,cf'⟩ := (jumpCofTail_iff z (aord.mem (fn.output_mem_of_pairMember it))).mp ((read x).mp xX).2
      exact KP.mem_irrefl_d (ZF.modelsKP z) j
        (cx.1.1.transitive t ((cx.eq cf').symm ▸ tl) j jt)
    · obtain ⟨i,ik⟩ := nonempty
      obtain ⟨X,_,iX⟩ := hh.2.2 i ik
      obtain ⟨_,_,read⟩ := ((hr i X).mp iX).2
      exact ⟨i,X,ik,iX,fun p => lx (((read x).mp p).2.2.1)⟩
  refine ⟨θ,U,h,θν,cfθ,memU,ul,cl,wn,hh,miss,fun complete => ?_⟩
  obtain ⟨X,XU,lb⟩ := complete k h kb hh
  obtain ⟨x,xx⟩ := ul.2.1 X XU
  obtain ⟨i,Y,ik,iY,missY⟩ := miss x (((memU X).mp XU).1 x xx)
  exact missY (lb i Y ik iY x xx)

#print axioms singular_gap_seed_has_empty_internal_tail_meet

end Goldberg.Internal
