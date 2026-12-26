import Goldberg.MarkedFixedQuotient
import Goldberg.Q52WellorderedUltrafilters
import Goldberg.AscCover
import Goldberg.BerkeleyQuotient
import Goldberg.Q52AtomicReflection

/-! Fixed-point basis on a prescribed cofinality stratum. This uses
ordinary closure points of the ordinal graph, not the assumption that
the entire fixed-point set is an ordinary club. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate CofinalRead / cofinalRead_m (θ a f) in M :=
  ⟪∀ b ∈ a, ∃ i ∈ θ, ∃ t ∈ a, rd_entry0_sat_l(i,t,f) ∧ b ∈ t⟫

theorem cofinalRead_bdd {n : Nat} (θ a f : Term n) :
    Formula.IsDelta0 (cofinalRead_m θ a f) :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

set_predicate IncreasingRead / increasingRead_m (θ a f) in M :=
  ⟪∀ i ∈ θ, ∀ k ∈ θ, i ∈ k → ∀ t ∈ a, ∀ y ∈ a,
    rd_entry0_sat_l(i,t,f) → rd_entry0_sat_l(k,y,f) → t ∈ y⟫

theorem increasingRead_bdd {n : Nat} (θ a f : Term n) :
    Formula.IsDelta0 (increasingRead_m θ a f) :=
 .forallMem _ (.forallMem _ (.imp (.mem ..) (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))

/-- If an actual elementary rank graph fixes θ, it is continuous at
any ordinary closure point a of cofinality θ. No surjectivity on θ is
assumed: j″θ is cofinal because j is nondecreasing on ordinals. -/
theorem smap_fixes_closure_point_of_fixed_cofinality
    {ω δ θ a ρ V c R j : M.Domain}
    (hw : M.IsOmega ω)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j)
    (aδ : M.mem a δ) (cf : M.IsCofinality J θ a)
    (closed : ∀ b y, M.mem b a → Rd_entry_d b y j → M.mem y a) :
    Rd_entry_d a a j := by
  let K := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have dV := map.1.1.input_mem_of_pairMember ed
  have aV := tr δ dV a aδ
  have tV := map.1.1.input_mem_of_pairMember et
  obtain ⟨a',_,ea⟩ := map.1.1.2.2 a aV
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have oa := fc.isLimitOrdinal.1
  have ot := cf.isCardinal.1
  have tl := (cf.isRegularCardinal z J).isLimitOrdinal
  have ff := fc.isSetFunctionFromTo
  obtain ⟨T,TV,aT,tT⟩ := v_joint_bound_l J rk aV tV
  have fV := v_relation_mem_l J rk lim TV (F := f) (fun q hq => by
    obtain ⟨i,t,pair⟩ := ff.1.1 q hq
    have it : M.PairMember J i t f := ⟨q,pair,hq⟩
    exact ⟨i,tT i (ff.input_mem_of_pairMember it),t,aT t (ff.output_mem_of_pairMember it),pair⟩)
  obtain ⟨g,_,eg⟩ := map.1.1.2.2 f fV
  have gg := fn0_function_l K ((map.function_l z hw tr tr src src et ea eg).mp (fn0_of_function_l K ff))
  obtainₛ S,sr := ⟪ranₛ(f)⟫ via ff
  have co : CofinalRead (M := M) θ a f := by
    intro b ba
    obtain ⟨t,ts,bt⟩ := ((fc.range_isCofinalSubset z.1 sr).2.2 b).mp ba
    obtain ⟨i,it⟩ := (sr t).mp ts
    exact ⟨i,ff.input_mem_of_pairMember it,t,ff.output_mem_of_pairMember it,it,bt⟩
  have inc : IncreasingRead (M := M) θ a f :=
    fun i hi k hk ik t _ y _ it ky => fc.isIncreasing.2 i hi k hk ik t y it ky
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have moveC := bd _ (cofinalRead_bdd (.bound 0) (.bound 1) (.bound 2)) (by decide)
    (triple M θ a f) (triple M θ a' g) (Fin.cases et (Fin.cases ea (Fin.cases eg (fun i => Fin.elim0 i))))
  have moveI := bd _ (increasingRead_bdd (.bound 0) (.bound 1) (.bound 2)) (by decide)
    (triple M θ a f) (triple M θ a' g) (Fin.cases et (Fin.cases ea (Fin.cases eg (fun i => Fin.elim0 i))))
  rw [cofinalRead_sat_l z.1,cofinalRead_sat_l z.1] at moveC
  rw [increasingRead_sat_l z.1,increasingRead_sat_l z.1] at moveI
  have gc := moveC.mp co
  have gi := moveI.mp inc
  have o' := map.ordinal_l z hw tr tr src src ea oa
  have eq : a' = a := by
    apply z.1.eq_of_same_members a' a
    intro y
    refine ⟨fun ya' => ?_,fun ya => map.ordinal_le_l z hw tr tr src src ea oa y ya⟩
    obtain ⟨i,it,t,ta',it',yt⟩ := gc y ya'
    obtain ⟨k,kt,ik⟩ := tl.2.2 i it
    obtain ⟨k',_,ek⟩ := map.1.1.2.2 k (tr θ tV k kt)
    have kt' := (map.member_l J z hw src src ek et).mp kt
    have ik' := map.ordinal_le_l z hw tr tr src src ek (ot.mem kt) i ik
    obtain ⟨b,ba,kb⟩ := ff.2.2 k kt
    obtain ⟨b',_,eb⟩ := map.1.1.2.2 b (tr a aV b ba)
    have b'a := closed b b' ba eb
    have kb' := (map.entry_l z hw tr tr src src ek eb eg).mp kb
    have b'a' := gg.output_mem_of_pairMember kb'
    have tb' := gi i it k' kt' ik' t ta' b' b'a' it' kb'
    exact oa.transitive b' b'a y ((o'.mem b'a').transitive t tb' y yt)
  exact eq ▸ ea

/-- The pointwise fixed portion of Eθ contains a *single ordinary club*
trace, for every genuine rank self-map fixing both θ and δ. -/
theorem smap_fixed_stratum_on_ordinary_club
    {ω δ θ ρ V c R j : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j) :
    ∃ C, Oc_club_d δ C ∧ ∀ a, M.mem a C → M.IsCofinality J θ a → Rd_entry_d a a j := by
  let K := ZF.modelsKP z
  let tr := v_transitive_l J rk
  have dV := map.1.1.input_mem_of_pairMember ed
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  obtain ⟨r,_,fr,rd⟩ := graph_restriction_mem_rank z rk lim dV dV (tr δ dV)
    (fn0_of_function_l K map.1.1) (graph_maps_members bd ed)
  obtain ⟨C,cl,cr⟩ := oc_fn_club_l J z hw wδ reg fr
  refine ⟨C,cl,fun a ac cf => ?_⟩
  have aδ := cl.1.1 a ac
  apply smap_fixes_closure_point_of_fixed_cofinality z hw rk lim src map ed et aδ cf
  intro b y ba edge
  exact ((cr a).mp ac).2.2 b y ba ((rd b y).mpr ⟨reg.isCardinal.1.transitive a aδ b ba,edge⟩)


/-- The reusable portion of Q5.1's fixed-point quotient argument. The
event space need not consist of countable subsets: it suffices that one
actual filter member consists of points individually fixed by the graph. -/
theorem quotient_members_fixed_of_filter_large_fixed_points
    {ω X F P Q ρ V c R j K₀ : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (fil : IsFilter_d (ℳ := M) X F)
    (quot : FilterQuotient (M := M) P F Q)
    (pe : Rd_entry_d P P j) (fe : Rd_entry_d F F j) (qe : Rd_entry_d Q Q j)
    (KF : M.mem K₀ F) (fixed : ∀ a, M.mem a K₀ → Rd_entry_d a a j) :
    ∀ q, M.mem q Q → Rd_entry_d q q j := by
  let tr := v_transitive_l J rk
  have bounded : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  intro q hq
  obtain ⟨A,hA,cls⟩ := (quot q).mp hq
  obtain ⟨A',_,ae⟩ := map.1.1.2.2 A (tr P (map.1.1.input_mem_of_pairMember pe) A hA)
  obtain ⟨q',_,qedge⟩ := map.1.1.2.2 q (tr Q (map.1.1.input_mem_of_pairMember qe) q hq)
  have cl := bounded (boundedClass_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (boundedClass_bdd ..) (by decide) (quadruple M P F A q) (quadruple M P F A' q')
    (Fin.cases pe (Fin.cases fe (Fin.cases ae (Fin.cases qedge (fun i => Fin.elim0 i)))))
  rw [boundedClass_sat,boundedClass_sat] at cl
  have cls' := boundedClass_iff.mp (cl.mp (boundedClass_iff.mpr cls))
  have equiv : Same M F A A' := ⟨K₀,KF,fun x hx =>
    map.member_l J z hw src src (fixed x hx) ae⟩
  have eq := z.1.eq_of_same_members q q' (fun B => (cls B).trans ((and_congr_right fun _ =>
    ⟨fun h => compose fil (turn equiv) h,fun h => compose fil equiv h⟩).trans (cls' B).symm))
  exact eq.symm ▸ qedge

/-- Any ordinary-club trace filter on Eθ has pointwise fixed quotient
members when the graph fixes the defining parameters. Parameter fixation
is stated here as an input, not silently inferred from arbitrary rank
Berkeley self-maps. -/
theorem cofinality_slice_quotient_fixed
    {ω δ θ X F P Q ρ V c R j : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j)
    (fil : IsFilter_d (ℳ := M) X F)
    (stratum : ∀ a, M.mem a X ↔ M.mem a δ ∧ M.IsCofinality J θ a)
    (base : ∀ C K, Oc_club_d δ C →
      (∀ a, M.mem a K ↔ M.mem a X ∧ M.mem a C) → M.mem K F)
    (quot : FilterQuotient (M := M) P F Q)
    (pe : Rd_entry_d P P j) (fe : Rd_entry_d F F j) (qe : Rd_entry_d Q Q j) :
    ∀ q, M.mem q Q → Rd_entry_d q q j := by
  obtain ⟨C,cl,fix⟩ := smap_fixed_stratum_on_ordinary_club z hw wδ reg rk lim src map ed et
  obtainₛ K₀,kr := ⟪a ∈ X | a ∈ C⟫
  exact quotient_members_fixed_of_filter_large_fixed_points z hw rk src map fil quot pe fe qe
    (base C K₀ cl kr) (fun a ak => fix a ((kr a).mp ak).2 ((stratum a).mp ((kr a).mp ak).1).2)


set_predicate StratumSequence / stratumSequence_m (k a f) in M :=
  ⟪(∃ x ∈ a, ¬ ⊥) ∧ AscendingCover(k,a,f)⟫
theorem stratumSequence_bdd {n : Nat} (k a f : Term n) :
    Formula.IsDelta0 (stratumSequence_m k a f) :=
  .conj (.existsMem _ (.neg .falsum)) (ascendingCover_bdd ..)

theorem stratumSequence_iff {k a f : M.Domain} (ok : M.IsOrdinal k) (oa : M.IsOrdinal a) :
    StratumSequence (M := M) k a f ↔ M.IsCofinalOrdinalSequence J f k a := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨ne,ff,cov,inc⟩
    have fn := fn0_function_l kp ff
    have lim : M.IsLimitOrdinal a := ⟨oa,ne.imp (fun _ h => h.1),fun t ta => by
      obtain ⟨_,_,y,ya,_,ty⟩ := cov t ta
      exact ⟨y,ya,ty⟩⟩
    have seq : M.IsIncreasingOrdinalSequence J f k :=
      ⟨⟨⟨ok,fn.1,fn.2.1⟩,fun _ _ _ p => oa.mem (fn.output_mem_of_pairMember p)⟩,
        fun i iw j jw ij u v iu jv => inc i iw j jw u (fn.output_mem_of_pairMember iu)
          v (fn.output_mem_of_pairMember jv) ij iu jv⟩
    obtainₛ A,rr := ⟪ranₛ(f)⟫ using J
    refine ⟨lim,seq,⟨oa,seq.1,A,rr,?_⟩,fun _ _ _ p => fn.output_mem_of_pairMember p⟩
    intro t
    constructor
    · intro ta
      obtain ⟨n,_,y,_,ny,ty⟩ := cov t ta
      exact ⟨y,(rr y).mpr ⟨n,ny⟩,ty⟩
    · rintro ⟨y,ya,ty⟩
      obtain ⟨_,ny⟩ := (rr y).mp ya
      exact oa.transitive y (fn.output_mem_of_pairMember ny) t ty
  · rintro cf
    have fn := cf.isSetFunctionFromTo
    refine ⟨cf.isLimitOrdinal.2.1.imp (fun _ h => ⟨h,id⟩),fn0_of_function_l kp fn,?_,fun i iw j jw x _ y _ ij =>
      cf.isIncreasing.2 i iw j jw ij x y⟩
    obtain ⟨A,rr,bu⟩ := cf.isLimit.2.2
    intro t ta
    obtain ⟨v,va,tv⟩ := (bu t).mp ta
    obtain ⟨n,nv⟩ := (rr v).mp va
    exact ⟨n,fn.input_mem_of_pairMember nv,v,fn.output_mem_of_pairMember nv,nv,tv⟩

set_predicate FixedStratumCode / fixedStratumCode_m (θ δ H X) in M :=
  ⟪X ⊆ δ ∧ ∀ a ∈ δ, a ∈ X ↔ (∃ f ∈ H, StratumSequence(θ,a,f)) ∧
    ∀ i ∈ θ, ¬ ∃ f ∈ H, StratumSequence(i,a,f)⟫
theorem fixedStratumCode_bdd {n : Nat} (θ δ H X : Term n) :
    Formula.IsDelta0 (fixedStratumCode_m θ δ H X) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..)
    (.conj (.existsMem _ (stratumSequence_bdd ..))
      (.forallMem _ (.neg (.existsMem _ (stratumSequence_bdd ..)))))))

theorem fixedStratumCode_iff {θ δ H X : M.Domain}
    (card : M.IsCardinal J θ) (θδ : M.mem θ δ) (od : M.IsOrdinal δ)
    (pool : GraphPool z δ H) :
    FixedStratumCode (M := M) θ δ H X ↔
      ∀ a, M.mem a X ↔ M.mem a δ ∧ M.IsCofinality J θ a := by
  have read {a k : M.Domain} (aδ : M.mem a δ) (kδ : M.mem k δ) :
      (∃ f, M.mem f H ∧ StratumSequence (M := M) k a f) ↔
        M.HasCofinalOrdinalSequence J k a := by
    refine ⟨fun ⟨f,_,h⟩ => ⟨f,(stratumSequence_iff z (od.mem kδ) (od.mem aδ)).mp h⟩,?_⟩
    intro ⟨f,h⟩
    exact ⟨f,pool k a f (od.transitive k kδ) (od.transitive a aδ) h.isSetFunctionFromTo,
      (stratumSequence_iff z (od.mem kδ) (od.mem aδ)).mpr h⟩
  have test (a : M.Domain) (aδ : M.mem a δ) :
      ((∃ f, M.mem f H ∧ StratumSequence (M := M) θ a f) ∧
        ∀ i, M.mem i θ → ¬ ∃ f, M.mem f H ∧ StratumSequence (M := M) i a f) ↔
      M.IsCofinality J θ a := by
    refine ⟨fun ⟨yes,no⟩ => ⟨card,(read aδ θδ).mp yes,?_⟩,?_⟩
    · intro μ h
      obtain ⟨g,gc⟩ := h
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) card.1 gc.isIncreasing.1.1.1 with eq | lt | gt
      · exact .inl eq
      · exact .inr lt
      · exact (no μ gt ((read aδ (od.transitive θ θδ μ gt)).mpr ⟨g,gc⟩)).elim
    · intro cf
      refine ⟨(read aδ θδ).mpr cf.hasCofinalSequence,fun i it h => ?_⟩
      rcases cf.minimal ((read aδ (od.transitive θ θδ i it)).mp h) with eq | ti
      · exact KP.mem_irrefl_d (ZF.modelsKP z) i (eq ▸ it)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) i ((card.1.mem it).transitive θ ti i it)
  constructor
  · rintro ⟨sub,tab⟩ a
    exact ⟨fun h => ⟨sub a h,(test a (sub a h)).mp ((tab a (sub a h)).mp h)⟩,
      fun h => (tab a h.1).mpr ((test a h.1).mpr h.2)⟩
  · intro table
    exact ⟨fun a h => ((table a).mp h).1,fun a ad =>
      ⟨fun h => (test a ad).mpr ((table a).mp h).2,fun h => (table a).mpr ⟨ad,(test a ad).mp h⟩⟩⟩

/-- No extra parameter-fixation assumption for the genuine stratum:
the two fixed ordinals determine it by a bounded table of actual graphs. -/
theorem smap_fixes_stratum_set {ω δ θ X ρ V c R j : M.Domain}
    (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (card : M.IsCardinal J θ) (θδ : M.mem θ δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j)
    (stratum : ∀ a, M.mem a X ↔ M.mem a δ ∧ M.IsCofinality J θ a) :
    Rd_entry_d X X j := by
  let tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  obtainₛ P,pp := ⟪𝒫(δ)⟫
  obtainₛ T,pt := ⟪𝒫(P)⟫
  obtainₛ H,ph := ⟪𝒫(T)⟫
  have ep := smap_fixed_power z hw rk lim src map ed pp
  have eT := smap_fixed_power z hw rk lim src map ep pt
  have eh := smap_fixed_power z hw rk lim src map eT ph
  have pool := graphPool_of_power z pp pt ph
  have code := (fixedStratumCode_iff z card θδ od pool).mpr stratum
  obtain ⟨X',_,ex⟩ := map.1.1.2.2 X (v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember ed) code.1)
  have move := bd _ (fixedStratumCode_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
    (quadruple M θ δ H X) (quadruple M θ δ H X')
    (Fin.cases et (Fin.cases ed (Fin.cases eh (Fin.cases ex (fun i => Fin.elim0 i)))))
  rw [fixedStratumCode_sat_l z.1,fixedStratumCode_sat_l z.1] at move
  have read := (fixedStratumCode_iff z card θδ od pool).mp (move.mp code)
  exact (z.1.eq_of_same_members X' X (fun a => (read a).trans (stratum a).symm)) ▸ ex

set_predicate OrdinaryClubTable / ordinaryClubTable_m (δ P D) in M :=
  ⟪D ⊆ P ∧ ∀ C ∈ P, C ∈ D ↔ Oc_club_d(δ,C)⟫
theorem ordinaryClubTable_bdd {n : Nat} (δ P D : Term n) :
    Formula.IsDelta0 (ordinaryClubTable_m δ P D) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (oc_club_delta_l ..)))

/-- The named family of all ordinary clubs is fixed as a set. -/
theorem smap_fixes_ordinary_club_table {ω δ ρ V c R j P D : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (pow : M.IsPowerSetOf P δ)
    (clubs : ∀ C, M.mem C D ↔ Oc_club_d δ C) :
    Rd_entry_d D D j := by
  let tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have ep := smap_fixed_power z hw rk lim src map ed pow
  have tab : OrdinaryClubTable (M := M) δ P D :=
    ⟨fun C cd => (pow C).mpr ((clubs C).mp cd).1.1,fun C _ => clubs C⟩
  obtain ⟨D',_,eD⟩ := map.1.1.2.2 D (v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember ep) tab.1)
  have move := bd _ (ordinaryClubTable_bdd (.bound 0) (.bound 1) (.bound 2)) (by decide)
    (triple M δ P D) (triple M δ P D')
    (Fin.cases ed (Fin.cases ep (Fin.cases eD (fun i => Fin.elim0 i))))
  rw [ordinaryClubTable_sat_l,ordinaryClubTable_sat_l] at move
  have read := move.mp tab
  have eq := z.1.eq_of_same_members D' D (fun C =>
    ⟨fun cD' => (clubs C).mpr ((read.2 C (read.1 C cD')).mp cD'),
      fun cd => (read.2 C (tab.1 C cd)).mpr ((clubs C).mp cd)⟩)
  exact eq ▸ eD


set_predicate ExtendsStratum / extendsStratum_m (δ P D X U) in M :=
  ⟪U ⊆ P ∧ D ⊆ U ∧ X ∈ U ∧ δ ∈ U ∧
    (∀ A ∈ U, ∃ x ∈ A, ¬ ⊥) ∧
    (∀ A ∈ U, ∀ B ∈ P, A ⊆ B → B ∈ U) ∧
    ∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, C ⊆ A ∧ C ⊆ B⟫

theorem extendsStratum_bdd {n : Nat} (δ P D X U : Term n) :
    Formula.IsDelta0 (extendsStratum_m δ P D X U) :=
  .conj (.atom ..) (.conj (.atom ..) (.conj (.mem ..) (.conj (.mem ..)
    (.conj (.forallMem _ (.existsMem _ (.neg .falsum)))
      (.conj (.forallMem _ (.forallMem _ (.imp (.atom ..) (.mem ..))))
        (.forallMem _ (.forallMem _ (.existsMem _ (.conj (.atom ..) (.atom ..))))))))))

theorem extendsStratum_of_proper_filter {δ P D X U : M.Domain}
    (pow : M.IsPowerSetOf P δ) (fil : IsFilter_d (ℳ := M) δ U)
    (proper : Proper_d U) (sub : M.MemberSubset D U) (XU : M.mem X U) :
    ExtendsStratum δ P D X U := by
  exact ⟨fun A AU => (pow A).mpr (fil.1 A AU),sub,XU,fil.2.1,
    fun A AU => (proper A AU).imp fun _ h => ⟨h,id⟩,
    fun A AU B BP ab => fil.2.2.1 A B AU ab ((pow B).mp BP),
    fun A AU B BU => fil.2.2.2 A B AU BU⟩

theorem extendsStratum_filter {δ P D X U : M.Domain}
    (pow : M.IsPowerSetOf P δ) (h : ExtendsStratum δ P D X U) :
    IsFilter_d (ℳ := M) δ U := by
  obtain ⟨sub,_,_,top,_,up,meet⟩ := h
  exact ⟨fun A AU => (pow A).mp (sub A AU),top,
    fun A B AU ab Bδ => up A AU B ((pow B).mpr Bδ) ab,fun A B AU BU => meet A AU B BU⟩

/-- Every proper club extension concentrating on the fixed cofinality
stratum is fixed as an entire filter, even if some of its members move.
The ordinary-club trace which consists of fixed points is large for BOTH
the original filter and its image. -/
theorem smap_fixes_stratum_filter
    {ω δ X P D U ρ V c R j C : M.Domain}
    (hw : M.IsOmega ω) (rk : V_d J ρ V)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (ex : Rd_entry_d X X j)
    (ep : Rd_entry_d P P j) (eD : Rd_entry_d D D j)
    (pow : M.IsPowerSetOf P δ) (h : ExtendsStratum δ P D X U)
    (uv : M.mem U V)
    (CD : M.mem C D)
    (fixed : ∀ a, M.mem a X → M.mem a C → Rd_entry_d a a j) :
    Rd_entry_d U U j := by
  let tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  obtain ⟨U',_,eu⟩ := map.1.1.2.2 U uv
  have mv := bd _ (extendsStratum_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) (by decide)
    ((quadruple M P D X U).push δ) ((quadruple M P D X U').push δ)
    (Fin.cases ed (Fin.cases ep (Fin.cases eD (Fin.cases ex (Fin.cases eu (fun i => Fin.elim0 i))))))
  rw [extendsStratum_sat_l,extendsStratum_sat_l] at mv
  have h' := mv.mp h
  have fu := extendsStratum_filter pow h
  have fu' := extendsStratum_filter pow h'
  obtainₛ K,kr := ⟪a ∈ X | a ∈ C⟫
  have KU' := inter_mem_d fu' h'.2.2.1 (h'.2.1 C CD) kr
  have test (A : M.Domain) (aδ : M.MemberSubset A δ) : M.mem A U ↔ M.mem A U' := by
    have av := v_subset_mem_l J rk (map.1.1.input_mem_of_pairMember ed) aδ
    obtain ⟨A',_,ea⟩ := map.1.1.2.2 A av
    have transfer := map.member_l J z hw src src ea eu
    have eqv : ∀ a, M.mem a K → (M.mem a A ↔ M.mem a A') := fun a ak =>
      map.member_l J z hw src src (fixed a ((kr a).mp ak).1 ((kr a).mp ak).2) ea
    have A'δ : M.MemberSubset A' δ := (map.subset_l z hw tr tr src src ea ed).mp aδ
    have equiv : M.mem A' U' ↔ M.mem A U' := by
      constructor
      · intro au
        obtain ⟨Y,YU,ya,yk⟩ := fu'.2.2.2 A' K au KU'
        exact fu'.2.2.1 Y A YU (fun a ay => (eqv a (yk a ay)).mpr (ya a ay)) aδ
      · intro au
        obtain ⟨Y,YU,ya,yk⟩ := fu'.2.2.2 A K au KU'
        exact fu'.2.2.1 Y A' YU (fun a ay => (eqv a (yk a ay)).mp (ya a ay)) A'δ
    exact transfer.trans equiv
  exact (z.1.eq_of_same_members U' U (fun A =>
    ⟨fun AU => (test A (fu'.1 A AU)).mpr AU,fun AU => (test A (fu.1 A AU)).mp AU⟩)) ▸ eu

/-- Fixed-stratum filter families are bounded by the critical point.
They need not originally be fixed or belong to the image of the graph:
every member of their image is itself fixed, so is its own preimage.
This replaces the incomparable-ultrafilters step of Goldberg 4.11
for the particular fixed-cofinality strata. -/
theorem no_critical_injection_into_stratum_filter_family
    {ω δ θ X P D S ρ V c R j k k' f : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (card : M.IsCardinal J θ) (θδ : M.mem θ δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V j)
    (ed : Rd_entry_d δ δ j) (et : Rd_entry_d θ θ j)
    (crit : Rd_entry_d k k' j) (moved : M.mem k k') (ok : M.IsOrdinal k)
    (nonzero : ∃ x, M.mem x k) (fix : ∀ x, M.mem x k → Rd_entry_d x x j)
    (stratum : ∀ a, M.mem a X ↔ M.mem a δ ∧ M.IsCofinality J θ a)
    (pow : M.IsPowerSetOf P δ) (clubs : ∀ C, M.mem C D ↔ Oc_club_d δ C)
    (sv : M.mem S V)
    (family : ∀ U, M.mem U S → ExtendsStratum δ P D X U)
    (inj : M.IsSetInjectionFromTo J f k S) : False := by
  let tr := v_transitive_l J rk
  have bd : GraphDelta0 j := graphDelta0_of_smap z hw tr tr src src map
  have ex := smap_fixes_stratum_set z hw reg.isCardinal.1 card θδ rk lim src map ed et stratum
  have ep := smap_fixed_power z hw rk lim src map ed pow
  have eD := smap_fixes_ordinary_club_table z hw rk lim src map ed pow clubs
  obtain ⟨C,cc,fixC⟩ := smap_fixed_stratum_on_ordinary_club z hw wδ reg rk lim src map ed et
  have fixU {U : M.Domain} (uv : M.mem U V) (hu : ExtendsStratum δ P D X U) : Rd_entry_d U U j :=
    smap_fixes_stratum_filter z hw rk src map ed ex ep eD pow hu uv
      ((clubs C).mpr cc) (fun a aX aC => fixC a aC ((stratum a).mp aX).2)
  obtain ⟨S',s'v,es⟩ := map.1.1.2.2 S sv
  let φ : Formula 1 5 := Formula.forallMem (.bound 4)
    (extendsStratum_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)
  have move := bd φ (.forallMem _ (extendsStratum_bdd ..)) (by decide)
    ((quadruple M P D X S).push δ) ((quadruple M P D X S').push δ)
    (Fin.cases ed (Fin.cases ep (Fin.cases eD (Fin.cases ex (Fin.cases es (fun i => Fin.elim0 i))))))
  simp only [φ,Formula.satisfies_forallMem_iff,extendsStratum_sat_l] at move
  change (∀ U, M.mem U S → ExtendsStratum δ P D X U) ↔
    (∀ U, M.mem U S' → ExtendsStratum δ P D X U) at move
  have fam' : ∀ U, M.mem U S' → ExtendsStratum δ P D X U := move.mp family
  have full : GraphFull (M := M) S S' j := by
    intro U us'
    have uedge := fixU (tr S' s'v U us') (fam' U us')
    exact ⟨U,(map.member_l J z hw src src uedge es).mpr us',uedge⟩
  exact no_critical_injection_of_full z rk lim map bd es crit moved ok fix Classical.em nonzero full inj


section LeastStratumCounterexample
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate StratumRichBad / stratumRichBad_m[𝒞] (ω lam δ θ) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ ω ∈ δ ∧ Formula.satisfies_isRegularCardinal_iff(δ) ∧
    θ ∈ δ ∧ Formula.satisfies_isRegularCardinal_iff(θ) ∧
    ∃ X P D S f, (∀ a, a ∈ X ↔ a ∈ δ ∧ isCof(θ,a)) ∧
      Formula.satisfies_isPowerSet_iff(P,δ) ∧ OrdinaryClubTable(δ,P,D) ∧
      (∀ U ∈ S, ExtendsStratum(δ,P,D,X,U)) ∧ co_inj0_sat_l(lam,S,f)⟫
set_predicate LeastStratumRichBad / leastStratumRichBad_m[𝒞] (ω lam δ θ) in M using I :=
  ⟪StratumRichBad(ω,lam,δ,θ) ∧
    (∀ l ∈ lam, ¬ ∃ d t, StratumRichBad(ω,l,d,t)) ∧
    (∀ d ∈ δ, ¬ ∃ t, StratumRichBad(ω,lam,d,t)) ∧
    ∀ t ∈ θ, ¬ StratumRichBad(ω,lam,δ,t)⟫
end LeastStratumCounterexample

include z in
private theorem leastStratumOrdinal {p : M.Domain → Prop} {a : M.Domain}
    (oa : M.IsOrdinal a) (pa : p a)
    (sep : ∀ u, ∃ S, ∀ x, M.mem x S ↔ M.mem x u ∧ p x) :
    ∃ b, p b ∧ ∀ x, M.mem x b → ¬ p x := by
  obtainₛ u,hu := ⟪succₛ(a)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) oa hu
  obtain ⟨S,hS⟩ := sep u
  obtain ⟨b,hb,min⟩ := ou.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨a,(hS a).mpr ⟨hu.predecessor_mem,pa⟩⟩
  obtain ⟨bu,pb⟩ := (hS b).mp hb
  refine ⟨b,pb,fun x xb px => ?_⟩
  rcases min x ((hS x).mpr ⟨ou.transitive b bu x xb,px⟩) with eq | bx
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ xb)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((ou.mem bu).transitive x xb b bx)

private theorem leastStratumRichBad_exists {ω : M.Domain} (h : ∃ l d t, StratumRichBad J ω l d t) :
    ∃ l d t, LeastStratumRichBad J ω l d t := by
  obtain ⟨l₀,d₀,t₀,h₀⟩ := h
  obtain ⟨l,⟨d₁,t₁,h₁⟩,ml⟩ := leastStratumOrdinal z h₀.1.1
    (show ∃ d t, StratumRichBad J ω l₀ d t from ⟨d₀,t₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ d t, StratumRichBad(ω,l,d,t)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,⟨t₂,h₂⟩,md⟩ := leastStratumOrdinal z h₁.2.2.1.isCardinal.1
    (show ∃ t, StratumRichBad J ω l d₁ t from ⟨t₁,h₁⟩) (fun u => by
      obtainₛ S,hS := ⟪d ∈ u | ∃ t, StratumRichBad(ω,l,d,t)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨t,h,mt⟩ := leastStratumOrdinal z h₂.2.2.2.2.1.isCardinal.1 h₂ (fun u => by
    obtainₛ S,hS := ⟪t ∈ u | StratumRichBad(ω,l,d,t)⟫ using J
    exact ⟨S,hS⟩)
  exact ⟨l,d,t,h,ml,md,mt⟩

include z in
private theorem leastStratumOrdinal_unique {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e | ab | ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

private theorem leastStratumRichBad_unique {ω l d t L D T : M.Domain}
    (h : LeastStratumRichBad J ω l d t) (h' : LeastStratumRichBad J ω L D T) :
    l = L ∧ d = D ∧ t = T := by
  obtain ⟨h,ml,md,mt⟩ := h
  obtain ⟨h',mL,mD,mT⟩ := h'
  obtain rfl := leastStratumOrdinal_unique z h.1.1 h'.1.1 ⟨d,t,h⟩ ⟨D,T,h'⟩ ml mL
  obtain rfl := leastStratumOrdinal_unique z h.2.2.1.isCardinal.1 h'.2.2.1.isCardinal.1 ⟨t,h⟩ ⟨T,h'⟩ md mD
  exact ⟨rfl,rfl,leastStratumOrdinal_unique z h.2.2.2.2.1.isCardinal.1 h'.2.2.2.2.1.isCardinal.1 h h' mt mT⟩

include z in
private theorem packStratumParameters (w : M.Domain) (xs : List M.Domain) :
    ∃ p, ∀ V, M.TransitiveSet V → M.mem p V → ∀ x ∈ xs, M.mem x V := by
  induction xs with
  | nil => exact ⟨w,fun _ _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨p,hp⟩ := ih
    obtainₛ t,ht := ⟪{x,p}⟫
    refine ⟨t,fun V tr tV y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact tr t tV y ((ht y).mpr (.inl rfl))
    · exact hp V tr (tr t tV p ((ht p).mpr (.inr rfl))) y h

/-- A direct fixed-cofinality-stratum bound from ordinary rank Berkeley.
No parameter-fixing map is assumed: minimize the actual counterexample
and reflect its one defining formula before taking the Berkeley graph.
In particular any wellorderable family of club-ultrafilter extensions
concentrating on the same Eθ has cardinality strictly below lam. -/
theorem stratum_filter_family_no_rankBerkeley_injection {ω lam δ θ X P D S : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (θδ : M.mem θ δ) (rt : M.IsRegularCardinal J θ)
    (stratum : ∀ a, M.mem a X ↔ M.mem a δ ∧ M.IsCofinality J θ a)
    (pow : M.IsPowerSetOf P δ) (clubs : ∀ C, M.mem C D ↔ Oc_club_d δ C)
    (family : ∀ U, M.mem U S → ExtendsStratum δ P D X U) :
    ¬ M.CardinalLessOrEqual J lam S := by
  intro ⟨f,inj⟩
  have failure : ∃ l d t, StratumRichBad J ω l d t :=
    ⟨lam,δ,θ,rb,wδ,reg,θδ,rt,X,P,D,S,f,stratum,pow,
      ⟨fun C cd => (pow C).mpr ((clubs C).mp cd).1.1,fun C _ => clubs C⟩,
      family,(co_inj0_iff_l (ZF.modelsKP z)).mpr inj⟩
  obtain ⟨l,d,t,least⟩ := leastStratumRichBad_exists z failure
  obtain ⟨rb',wd,rd,td,rt',X',P',D',S',f',str,pp,table,all,inj'⟩ := least.1
  let ps : List M.Domain := [l,d,t,X',P',D',S',f']
  obtain ⟨p,hp⟩ := packStratumParameters z ω ps
  let φ : Formula 1 4 := leastStratumRichBad_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed :=
    leastStratumRichBad_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)
      rfl rfl rfl rfl
  let code : Lr_formula := ⟨4,φ,closed⟩
  obtain ⟨ρ,V,rk,lim,pV,reflect⟩ := ZF.lr_finite_l J z [code] p
  let tr := v_transitive_l J rk
  have lv := hp V tr pV l (by simp [ps])
  have dv := hp V tr pV d (by simp [ps])
  have tv := hp V tr pV t (by simp [ps])
  have lρ := ZF.v_ordinal_height_l z rk rb'.1 lv
  obtain ⟨c,R,j,k,k',src,map,wk,kl,crit,moved,ok,fix⟩ := rb'.2.2 ω rb'.2.1 ρ V lρ rk
  obtain ⟨l',_,el⟩ := map.1.1.2.2 l lv
  obtain ⟨d',_,ed⟩ := map.1.1.2.2 d dv
  obtain ⟨t',_,et⟩ := map.1.1.2.2 t tv
  have move := graph_reflected_transfer z hw tr src map φ closed (reflect code (by simp))
    (quadruple M ω l d t) (quadruple M ω l' d' t')
    (Fin.cases (fix ω wk) (Fin.cases el (Fin.cases ed (Fin.cases et (fun i => Fin.elim0 i)))))
  rw [show φ = leastStratumRichBad_m (𝒞 := kpair_convention_l)
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) from rfl,
    leastStratumRichBad_sat_l J z.1,leastStratumRichBad_sat_l J z.1] at move
  obtain ⟨_,de,te⟩ := leastStratumRichBad_unique z least (move.mp least)
  have de' : Rd_entry_d d d j := de.symm ▸ ed
  have te' : Rd_entry_d t t j := te.symm ▸ et
  have cl : ∀ C, M.mem C D' ↔ Oc_club_d d C := fun C =>
    ⟨fun h => (table.2 C (table.1 C h)).mp h,
      fun h => (table.2 C ((pp C).mpr h.1.1)).mpr h⟩
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection z J (rb'.1.transitive k kl)
  obtain ⟨g,gi⟩ := ZF.exists_compositionInjection z J ii ((co_inj0_iff_l (ZF.modelsKP z)).mp inj')
  exact no_critical_injection_into_stratum_filter_family z hw wd rd rt'.isCardinal td
    rk lim src map de' te' crit moved ok ⟨ω,wk⟩ fix str pp cl
    (hp V tr pV S' (by simp [ps])) all gi


/-- Every ordinal below rank Berkeley is an eligible closed parameter:
choose the critical point strictly above that ordinal and the requested
lower bound. -/
theorem ordinal_tailClosed_below_ordinary {ω lam τ : M.Domain}
    (rb : OrdinaryRankBerkeley J ω lam) (τl : M.mem τ lam) :
    TailClosedRankBerkeley J ω lam τ := by
  have ot := rb.1.mem τl
  refine ⟨τ,ot,fun γ gl α V _ la al rv _ => ?_⟩
  obtain ⟨i,il,ti,gi⟩ : ∃ i, M.mem i lam ∧ (τ = i ∨ M.mem τ i) ∧ (γ = i ∨ M.mem γ i) := by
    rcases rb.1.compare_eq_l z.1 τl gl with eq | tg | gt
    · exact ⟨γ,gl,.inl eq,.inl rfl⟩
    · exact ⟨γ,gl,.inr tg,.inl rfl⟩
    · exact ⟨τ,τl,.inl rfl,.inr gt⟩
  obtain ⟨c,R,j,k,k',src,map,ik,kl,crit,moved,ok,fix⟩ := rb.2.2 i il α V la rv
  have tk := ti.elim (fun eq => eq.symm ▸ ik) (fun h => ok.transitive i ik τ h)
  have gk := gi.elim (fun eq => eq.symm ▸ ik) (fun h => ok.transitive i ik γ h)
  exact ⟨c,R,j,τ,k,k',src,map,fix τ tk,
    fun x hx => ⟨x,hx,fix x (ok.transitive τ tk x hx)⟩,gk,kl,crit,moved,ok,fix⟩

set_predicate DistinguishingImage / distinguishingImage_m (g V S P) in M :=
  ⟪∀ U ∈ S, ∀ T ∈ S,
      (∃ B ∈ P, ¬ (B ∈ U ↔ B ∈ T)) →
      ∃ B ∈ P, ¬ (B ∈ U ↔ B ∈ T) ∧ ∃ b ∈ V, rd_entry0_sat_l(b,B,g)⟫
theorem distinguishingImage_bdd {n : Nat} (g V S P : Term n) :
    Formula.IsDelta0 (distinguishingImage_m g V S P) :=
  .forallMem _ (.forallMem _ (.imp (.existsMem _ (.neg (.iff (.mem ..) (.mem ..))))
    (.existsMem _ (.conj (.neg (.iff (.mem ..) (.mem ..))) (.existsMem _ (rd_entry0_delta_l ..))))))

noncomputable def distinguishingMatrix : Formula 1 10 :=
  distinguishingImage_m (.bound 0) (.bound 1) (.bound 5) (.bound 7)

/-- Direct separation-pool version of the rank-crossing argument.
No choice of one separator for each pair is needed. The actual family
of filters has a genuine small ordinal enumeration, and the common
Scott threshold supplies a map full on that enumeration. -/
theorem small_distinguishing_image_of_common_scott
    {ω lam η S P τ t : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (lamη : M.mem lam η) (common : CommonScottTheta J ω lam η)
    (τl : M.mem τ lam) (enum : M.IsSetFunctionFromTo J t τ S)
    (onto : M.IsSetSurjectiveOnto J t τ S)
    (family : ∀ U, M.mem U S → M.MemberSubset U P) :
    ∃ β V W g R, M.mem β η ∧ M.IsLimitOrdinal β ∧ V_d J β V ∧
      Fn0_d V W g ∧
      (∀ B, M.mem B R ↔ M.mem B P ∧ ∃ b, M.mem b V ∧ Rd_entry_d b B g) ∧
      ∀ U T, M.mem U S → M.mem T S → U ≠ T →
        ∃ B, M.mem B R ∧ ¬ (M.mem B U ↔ M.mem B T) := by
  let K := ZF.modelsKP z
  obtain ⟨p,hp⟩ := packStratumParameters z ω [S,P,τ,t]
  obtain ⟨α,W,rW,lW,pW,ηW,_,_⟩ := limit_rank_for_parameters z (A := p) (ρ := η) (lam := lam) (ζ := η)
  have trW := v_transitive_l J rW
  have sW := hp W trW pW S (by simp)
  have ppW := hp W trW pW P (by simp)
  have τW := hp W trW pW τ (by simp)
  have tW := hp W trW pW t (by simp)
  obtain ⟨ν,lν,αν⟩ := kp_ordinal_limit_above_l K (ZF.separates_l z) hw lW.1
  obtain ⟨L,rL⟩ := ZF.v_exists_l J z lν.1
  have WL := ZF.v_mem_l J z rW rL αν
  have ην := lν.1.transitive α αν η (ZF.v_ordinal_height_l z rW common.1 ηW)
  have τL := v_transitive_l J rL W WL τ τW
  have τη := common.1.transitive lam lamη τ τl
  obtain ⟨⟨μ,H,c,d,R₀,T₀,h,η',τ',rH,src,dst,map,_,eη,rise,eτ,full⟩,_⟩ :=
    common.2 τ (ordinal_tailClosed_below_ordinary z rb τl) τ τη ν L ην lν rL τL
  have lH := limit_height_of_smap z hw rL lν rH src dst map
  let trL := v_transitive_l J rL
  let trH := v_transitive_l J rH
  have bd : GraphDelta0 h := graphDelta0_of_smap z hw trL trH src dst map
  obtain ⟨W',_,eW⟩ := map.1.1.2.2 W WL
  obtain ⟨S',_,eS⟩ := map.1.1.2.2 S (trL W WL S sW)
  obtain ⟨P',_,eP⟩ := map.1.1.2.2 P (trL W WL P ppW)
  obtain ⟨t',_,eT⟩ := map.1.1.2.2 t (trL W WL t tW)
  have fs := graphFull_of_smap_surjection z trL map bd eτ eS eT
    (fn0_of_function_l K enum) onto full
  have hi (r : M.Domain) (hr : ∀ a b, Rd_entry_d a b r ↔ M.mem a W ∧ Rd_entry_d a b h) :
      Formula.satisfies (rankMatrixEnv M r W α η' W' S' P' P' P' P') distinguishingMatrix := by
    rw [distinguishingMatrix,distinguishingImage_sat_l z.1]
    change DistinguishingImage (M := M) r W S' P'
    intro U' us V' vs diff
    obtain ⟨U,uS,eu⟩ := fs U' us
    obtain ⟨V,vS,ev⟩ := fs V' vs
    have ne : U ≠ V := fun eq => by
      have eq' := map.1.1.1.2 U U' V' eu (eq.symm ▸ ev)
      obtain ⟨B,_,hb⟩ := diff
      exact hb (eq' ▸ Iff.rfl)
    have hb : ∃ B, M.mem B P ∧ ¬ (M.mem B U ↔ M.mem B V) := by
      apply Classical.byContradiction
      intro no
      apply ne
      apply z.1.eq_of_same_members U V
      intro B
      by_cases bp : M.mem B P
      · exact Classical.byContradiction (fun hn => no ⟨B,bp,hn⟩)
      · exact ⟨fun bu => (bp (family U uS B bu)).elim,fun bv => (bp (family V vS B bv)).elim⟩
    obtain ⟨B,BP,duv⟩ := hb
    have BW := trW P ppW B BP
    obtain ⟨B',_,eB⟩ := map.1.1.2.2 B (trL W WL B BW)
    refine ⟨B',(map.member_l J z hw src dst eB eP).mp BP,fun yes => duv ?_,B,BW,(hr B B').mpr ⟨BW,eB⟩⟩
    exact (map.member_l J z hw src dst eB eu).trans (yes.trans (map.member_l J z hw src dst eB ev).symm)
  obtain ⟨β,V,g,bη,lb,rV,_,_,fn,_,dpool⟩ := reflect_ranked_from_smap z hw rL lν rH lH src dst map rW lW
    ((map.ordinal_l z hw trL trH src dst eη common.1).transitive ν rise α αν) eη eW eS eP eP eP eP
    (extra := distinguishingMatrix) (by decide) (distinguishingImage_bdd ..) hi
  rw [distinguishingMatrix,distinguishingImage_sat_l z.1] at dpool
  change DistinguishingImage (M := M) g V S P at dpool
  obtainₛ R,rr := ⟪B ∈ P | ∃ b ∈ V, rd_entry0_sat_l(b,B,g)⟫
  refine ⟨β,V,W,g,R,bη,lb,rV,fn,rr,fun U T us ts ne => ?_⟩
  have diff : ∃ B, M.mem B P ∧ ¬ (M.mem B U ↔ M.mem B T) := by
    apply Classical.byContradiction
    intro no
    apply ne
    apply z.1.eq_of_same_members U T
    intro B
    by_cases bp : M.mem B P
    · exact Classical.byContradiction (fun hn => no ⟨B,bp,hn⟩)
    · exact ⟨fun bu => (bp (family U us B bu)).elim,fun bt => (bp (family T ts B bt)).elim⟩
  obtain ⟨B,BP,neq,pre⟩ := dpool U us T ts diff
  exact ⟨B,(rr B).mpr ⟨BP,pre⟩,neq⟩


/-- Power-set preimages are injective for a surjective actual graph;
the preimage graph is definable without selecting any inverse. -/
theorem power_preimage_injection_of_onto
    {A B P Q f : M.Domain}
    (ff : M.IsSetFunctionFromTo J f A B) (onto : M.IsSetSurjectiveOnto J f A B)
    (pp : M.IsPowerSetOf P B) (pq : M.IsPowerSetOf Q A) :
    M.CardinalLessOrEqual J P Q := by
  obtainₛ (point) g,gf,gr := ⟪C ∈ P ↦ D ∈ Q |
    ∀ x, x ∈ D ↔ x ∈ A ∧ ∃ y ∈ C, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫ using J
  case value =>
    intro C _
    obtainₛ D,dr := ⟪x ∈ A | ∃ y ∈ C, Formula.satisfies_orderedPairMem_iff(x,y,f)⟫ using J
    exact ⟨D,(pq D).mpr (fun x hx => ((dr x).mp hx).1),dr,
      fun T tr => z.1.eq_of_same_members D T (fun x => (dr x).trans (tr x).symm)⟩
  refine ⟨g,gf,fun C T D cd td => ?_⟩
  have cr := ((gr C D).mp cd).2
  have tr := ((gr T D).mp td).2
  have move {B₀ B₁ : M.Domain} (B₀P : M.mem B₀ P)
      (h₀ : ∀ x, M.mem x D ↔ M.mem x A ∧ ∃ y, M.mem y B₀ ∧ M.PairMember J x y f)
      (h₁ : ∀ x, M.mem x D ↔ M.mem x A ∧ ∃ y, M.mem y B₁ ∧ M.PairMember J x y f)
      {y : M.Domain} (hy : M.mem y B₀) : M.mem y B₁ := by
    obtain ⟨x,xA,xy⟩ := onto y ((pp B₀).mp B₀P y hy)
    obtain ⟨_,v,vB₁,xv⟩ := (h₁ x).mp ((h₀ x).mpr ⟨xA,y,hy,xy⟩)
    exact (ff.1.2 x y v xy xv).symm ▸ vB₁
  exact z.1.eq_of_same_members C T (fun y =>
    ⟨move (gf.input_mem_of_pairMember cd) cr tr,move (gf.input_mem_of_pairMember td) tr cr⟩)

section AtomPoolSyntax
set_predicate PatternCode / patternCode_m (R x p) in M :=
  ⟪∀ B, B ∈ p ↔ B ∈ R ∧ x ∈ B⟫
set_predicate PatternFiber / patternFiber_m (Z R p A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ Z ∧ PatternCode(R,x,p)⟫
set_predicate BadFiberComplement / badFiberComplement_m (δ Z R p C) in M :=
  ⟪∃ A, PatternFiber(Z,R,p,A) ∧
    ∀ x, x ∈ C ↔ x ∈ δ ∧ (Oc_stationary_d(δ,A) ∨ x ∉ A)⟫
end AtomPoolSyntax

/-- Given actual small-powerset closure for the distinguishing pool,
split an arbitrary subset Z into its stationary pattern fibres.
The family of all nonstationary-fibre complements is itself produced
by a unique-value internal graph. Thus we never choose one club for
each null fibre. -/
theorem stationary_atom_cover_from_small_distinguishing_pool
    {δ ε F S P Z R PR PPR : M.Domain}
    (od : M.IsOrdinal δ) (oe : M.IsOrdinal ε)
    (fil : IsFilter_d (ℳ := M) δ F) (complete : OrdComplete z ε F)
    (fread : ∀ A, M.mem A F ↔ M.MemberSubset A δ ∧ ∃ C, Oc_club_d δ C ∧ M.MemberSubset C A)
    (pow : M.IsPowerSetOf P δ)
    (zδ : M.MemberSubset Z δ)
    (members : ∀ U, M.mem U S → Maximal_d (ℳ := M) δ U)
    (hits : ∀ B, M.MemberSubset B Z → Oc_stationary_d δ B → ∃ U, M.mem U S ∧ M.mem B U)
    (separate : ∀ U V, M.mem U S → M.mem V S → U ≠ V →
      ∃ B, M.mem B R ∧ ¬ (M.mem B U ↔ M.mem B V))
    (rp : M.MemberSubset R P) (pr : M.IsPowerSetOf PR R) (ppr : M.IsPowerSetOf PPR PR)
    (small : ¬ M.CardinalLessOrEqual J ε PPR) :
    ∃ Atoms C, Oc_club_d δ C ∧
      (∀ x, M.mem x Z → M.mem x C → ∃ B, M.mem B Atoms ∧ M.mem x B) ∧
      (∀ B, M.mem B Atoms → M.MemberSubset B Z ∧ Oc_stationary_d δ B ∧
        ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ B T) ∧
      (∀ B D x, M.mem B Atoms → M.mem D Atoms → M.mem x B → M.mem x D → B = D) ∧
      M.CardinalLessOrEqual J Atoms S := by
  classical
  have pat_exists (p : M.Domain) : ∃ A, PatternFiber (M := M) Z R p A := by
    obtainₛ A,ar := ⟪x ∈ Z | PatternCode(R,x,p)⟫
    exact ⟨A,ar⟩
  have patEq {p q x : M.Domain} (hp : PatternCode (M := M) R x p) (hq : PatternCode (M := M) R x q) :
      p = q := z.1.eq_of_same_members p q (fun B => (hp B).trans (hq B).symm)
  have comp_exists (p : M.Domain) : ∃ C, M.mem C F ∧ BadFiberComplement (M := M) δ Z R p C := by
    obtain ⟨A,ar⟩ := pat_exists p
    by_cases st : Oc_stationary_d δ A
    · exact ⟨δ,fil.2.1,A,ar,fun x => ⟨fun xd => ⟨xd,.inl st⟩,And.left⟩⟩
    · obtainₛ C,cr := ⟪x ∈ δ | x ∉ A⟫
      have ex : ∃ D, Oc_club_d δ D ∧ M.MemberSubset D C := by
        apply Classical.byContradiction
        intro no
        apply st
        refine ⟨fun x xa => zδ x ((ar x).mp xa).1,fun D dc => ?_⟩
        apply Classical.byContradiction
        intro bad
        exact no ⟨D,dc,fun x xd => (cr x).mpr ⟨dc.1.1 x xd,fun xa => bad ⟨x,xa,xd⟩⟩⟩
      obtain ⟨D,dc,sub⟩ := ex
      exact ⟨C,(fread C).mpr ⟨fun x xc => ((cr x).mp xc).1,D,dc,sub⟩,
        A,ar,fun x => (cr x).trans
          ⟨fun h => ⟨h.1,.inr h.2⟩,fun h => ⟨h.1,h.2.resolve_left st⟩⟩⟩
  have comp_unique {p C D : M.Domain}
      (h : BadFiberComplement (M := M) δ Z R p C)
      (h' : BadFiberComplement (M := M) δ Z R p D) : C = D := by
    obtain ⟨A,ar,cr⟩ := h
    obtain ⟨B,br,dr⟩ := h'
    obtain rfl := z.1.eq_of_same_members A B (fun x => (ar x).trans (br x).symm)
    exact z.1.eq_of_same_members C D (fun x => (cr x).trans (dr x).symm)
  obtainₛ (point) f,ff,fr := ⟪p ∈ PR ↦ C ∈ F | BadFiberComplement(δ,Z,R,p,C)⟫ using J
  case bound =>
    intro p C _ h
    obtain ⟨D,DF,h'⟩ := comp_exists p
    exact (comp_unique h h').symm ▸ DF
  obtainₛ H,hr := ⟪ranₛ(f)⟫ via ff
  have hF : M.MemberSubset H F := fun C ch => ((hr C).mp ch).elim fun p pc => ff.output_mem_of_pairMember pc
  have fH : M.IsSetFunctionFromTo J f PR H := ⟨ff.1,ff.2.1,fun p hp => by
    obtain ⟨C,_,pC⟩ := ff.2.2 p hp
    exact ⟨C,(hr C).mpr ⟨p,pC⟩,pC⟩⟩
  have ontoH : M.IsSetSurjectiveOnto J f PR H := fun C ch =>
    ((hr C).mp ch).imp fun p pc => ⟨ff.input_mem_of_pairMember pc,pc⟩
  obtainₛ PH,hPH := ⟪𝒫(H)⟫
  have noH : ¬ M.CardinalLessOrEqual J ε PH := by
    intro ⟨j,ji⟩
    obtain ⟨k,ki⟩ := power_preimage_injection_of_onto z fH ontoH hPH ppr
    exact small (ZF.exists_compositionInjection z J ji ki)
  obtain ⟨A,AF,sub⟩ := ordinal_filter_small_family_intersection z od oe fil complete hF hPH noH
  obtain ⟨_,C,cl,ca⟩ := (fread A).mp AF
  obtainₛ Atoms,aread := ⟪B ∈ P | (∃ p ∈ PR, PatternFiber(Z,R,p,B)) ∧ Oc_stationary_d(δ,B)⟫
  have coverage x (xz : M.mem x Z) (xc : M.mem x C) : ∃ B, M.mem B Atoms ∧ M.mem x B := by
    obtainₛ p,pc := ⟪B ∈ R | x ∈ B⟫
    have pPR := (pr p).mpr fun B BP => ((pc B).mp BP).1
    obtain ⟨T,_,pT⟩ := ff.2.2 p pPR
    obtain ⟨B,br,tr⟩ := ((fr p T).mp pT).2
    have xB := (br x).mpr ⟨xz,pc⟩
    have xT := sub T ((hr T).mpr ⟨p,pT⟩) x (ca x xc)
    have bstat := ((tr x).mp xT).2.resolve_right (fun no => no xB)
    exact ⟨B,(aread B).mpr ⟨(pow B).mpr bstat.1,⟨p,pPR,br⟩,bstat⟩,xB⟩
  have sameMembership {B U V : M.Domain} (ba : M.mem B Atoms) (us : M.mem U S) (vs : M.mem V S)
      (bU : M.mem B U) (bV : M.mem B V) : U = V := by
    obtain ⟨_,⟨p,_,br⟩,bs⟩ := (aread B).mp ba
    apply Classical.byContradiction
    intro no
    obtain ⟨T,tr,diff⟩ := separate U V us vs no
    have value (x : M.Domain) (xb : M.mem x B) : M.mem T p ↔ M.mem x T :=
      ((((br x).mp xb).2 T)).trans ⟨And.right,fun xt => ⟨tr,xt⟩⟩
    have both {W : M.Domain} (ws : M.mem W S) (bw : M.mem B W) : M.mem T p ↔ M.mem T W := by
      refine ⟨fun hp => (members W ws).1.2.2.1 B T bw
        (fun x xb => (value x xb).mp hp) ((pow T).mp (rp T tr)),?_⟩
      intro TW
      obtain ⟨E,EW,eb,et⟩ := (members W ws).1.2.2.2 B T bw TW
      obtain ⟨x,xE⟩ := (members W ws).2.1 E EW
      exact (value x (eb x xE)).mpr (et x xE)
    exact diff ((both us bU).symm.trans (both vs bV))
  have info (B : M.Domain) (ba : M.mem B Atoms) :
      M.MemberSubset B Z ∧ Oc_stationary_d δ B ∧ ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ B T := by
    obtain ⟨_,⟨p,_,br⟩,bs⟩ := (aread B).mp ba
    have subBZ : M.MemberSubset B Z := fun x xb => ((br x).mp xb).1
    refine ⟨subBZ,bs,fun T tδ split => ?_⟩
    obtainₛ Y,yr := ⟪x ∈ B | x ∈ T⟫
    obtainₛ W,wr := ⟪x ∈ B | x ∉ T⟫
    have sy : M.MemberSubset Y Z := fun x xy => subBZ x ((yr x).mp xy).1
    have sw : M.MemberSubset W Z := fun x xw => subBZ x ((wr x).mp xw).1
    have ys : Oc_stationary_d δ Y := ⟨fun x xy => zδ x (sy x xy),fun H hh => by
      obtain ⟨x,xb,xh,xt⟩ := (split.2 H hh).1
      exact ⟨x,(yr x).mpr ⟨xb,xt⟩,xh⟩⟩
    have ws : Oc_stationary_d δ W := ⟨fun x xw => zδ x (sw x xw),fun H hh => by
      obtain ⟨x,xb,xh,nt⟩ := (split.2 H hh).2
      exact ⟨x,(wr x).mpr ⟨xb,nt⟩,xh⟩⟩
    obtain ⟨U,us,YU⟩ := hits Y sy ys
    obtain ⟨V,vs,WV⟩ := hits W sw ws
    have bU := (members U us).1.2.2.1 Y B YU (fun x xy => ((yr x).mp xy).1) bs.1
    have bV := (members V vs).1.2.2.1 W B WV (fun x xw => ((wr x).mp xw).1) bs.1
    obtain rfl := sameMembership ba us vs bU bV
    obtain ⟨I,IU,iy,iw⟩ := (members U us).1.2.2.2 Y W YU WV
    obtain ⟨x,xi⟩ := (members U us).2.1 I IU
    exact ((wr x).mp (iw x xi)).2 ((yr x).mp (iy x xi)).2
  have disjoint (B D x : M.Domain) (ba : M.mem B Atoms) (da : M.mem D Atoms)
      (xb : M.mem x B) (xd : M.mem x D) : B = D := by
    obtain ⟨_,⟨p,_,br⟩,_⟩ := (aread B).mp ba
    obtain ⟨_,⟨q,_,dr⟩,_⟩ := (aread D).mp da
    obtain rfl := patEq ((br x).mp xb).2 ((dr x).mp xd).2
    exact z.1.eq_of_same_members B D (fun x => (br x).trans (dr x).symm)
  obtainₛ (point) e,ef,er := ⟪B ∈ Atoms ↦ U ∈ S | B ∈ U ∧ U ∈ S⟫
  case total =>
    intro B ba
    obtain ⟨U,us,bU⟩ := hits B (info B ba).1 (info B ba).2.1
    exact ⟨U,bU,us⟩
  case unique =>
    intro B ba U V ⟨bU,us⟩ ⟨bV,vs⟩
    exact sameMembership ba us vs bU bV
  refine ⟨Atoms,C,cl,coverage,info,disjoint,⟨e,ef,?_⟩⟩
  intro B D U bu du
  have ba := ef.input_mem_of_pairMember bu
  have da := ef.input_mem_of_pairMember du
  have us := ef.output_mem_of_pairMember bu
  obtain ⟨I,IU,ib,id⟩ := (members U us).1.2.2.2 B D
    ((er B U).mp bu).2.1 ((er D U).mp du).2.1
  obtain ⟨x,xi⟩ := (members U us).2.1 I IU
  exact disjoint B D x ba da (ib x xi) (id x xi)


/-- Fixed-cofinality form of Goldberg's ordinary-club atom theorem.
The proof uses a common Scott threshold to uniformly bound the separating
powerset, without assuming any Ketonen bound or a Mahlo cardinal. -/
theorem fixed_stratum_atomic_cover_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ, M.IsRegularCardinal J δ → M.mem bound δ →
      ∀ θ, M.IsRegularCardinal J θ → M.mem θ δ →
      ∀ Z, (∀ a, M.mem a Z → M.mem a δ ∧ M.IsCofinality J θ a) →
        ∃ Atoms C τ, M.mem τ lam ∧ M.CardinalLessOrEqual J Atoms τ ∧
          Oc_club_d δ C ∧
          (∀ x, M.mem x Z → M.mem x C → ∃ A, M.mem A Atoms ∧ M.mem x A) ∧
          (∀ A, M.mem A Atoms → M.MemberSubset A Z ∧ Oc_stationary_d δ A ∧
            ∀ T, M.MemberSubset T δ → ¬ Oc_splits_d δ A T) ∧
          (∀ A B x, M.mem A Atoms → M.mem B Atoms →
            M.mem x A → M.mem x B → A = B) := by
  let K := ZF.modelsKP z
  obtain ⟨b,ob,lb,full⟩ := wellordered_stationary_measures_of_rankBerkeley z hw rb
  obtain ⟨η,bη,common⟩ := common_scott_theta_unbounded z hw rb.1 rb.2.1 ob
  have lη := common.1.transitive b bη lam lb
  obtain ⟨Vη,rη⟩ := ZF.v_exists_l J z common.1
  obtainₛ Pη,pη := ⟪𝒫(Vη)⟫
  obtainₛ PPη,ppη := ⟪𝒫(Pη)⟫
  obtain ⟨h,hh⟩ := ZF.exists_hartogsNumber z J PPη
  obtainₛ p,hp := ⟪{h,h}⟫
  obtain ⟨d,od,bd,upper⟩ := ordinal_member_bound z ob p
  have hd := upper h ((hp h).mpr (.inl rfl)) hh.1
  obtain ⟨ε,dε,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb od
  have bε := oe.transitive d dε b bd
  have hε := oe.transitive d dε h hd
  have lε := oe.transitive b bε lam lb
  have wε := oe.transitive lam lε ω rb.2.1
  refine ⟨ε,oe,lε,fun δ reg εδ θ rt θδ Z str => ?_⟩
  have oδ := reg.1.1
  have wδ := oδ.transitive ε εδ ω wε
  obtain ⟨L,r,_,ν,ordL,_,_,_,members,hitL⟩ := full δ reg (oδ.transitive ε εδ b bε)
  obtain ⟨F,fil,_,fread,complete⟩ := ordinaryClubFilter_exists_and_complete z hw oe wε asc reg
    (oδ.transitive ε εδ)
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtainₛ X,xr := ⟪a ∈ δ | Formula.satisfies_isCofinality_iff(θ,a)⟫ using J
  obtainₛ D,dr := ⟪C ∈ P | oc_club_sat_l(δ,C)⟫
  have clubs C : M.mem C D ↔ Oc_club_d δ C := by
    rw [dr C,pow C]
    exact ⟨And.right,fun h => ⟨h.1.1,h⟩⟩
  obtainₛ S,sr := ⟪U ∈ L | X ∈ U⟫
  have sL : M.MemberSubset S L := fun U US => ((sr U).mp US).1
  have ultra U (US : M.mem U S) := (members U (sL U US)).1
  have fam U (US : M.mem U S) : ExtendsStratum δ P D X U :=
    extendsStratum_of_proper_filter pow (ultra U US).1 (ultra U US).2.1
      (fun C CD => (members U (sL U US)).2.2.2 C ((clubs C).mp CD)) ((sr U).mp US).2
  have no := stratum_filter_family_no_rankBerkeley_injection z hw rb wδ reg θδ rt xr pow clubs fam
  obtainₛ rS,rr,hr := ⟪U,V ∈ S | rd_entry0_sat_l(U,V,r)⟫ using J
  have ordS : M.IsSetCodedWellOrder J rS S := by
    refine ⟨⟨rr.1,⟨fun U US e => ordL.irrefl (sL U US) ((hr U U).mp e).2.2,?_⟩,?_⟩,?_⟩
    · intro A AS B BS C CS ab bc
      exact (hr A C).mpr ⟨AS,CS,ordL.trans (sL A AS) (sL B BS) (sL C CS)
        ((hr A B).mp ab).2.2 ((hr B C).mp bc).2.2⟩
    · intro A AS B BS
      rcases ordL.compare (sL A AS) (sL B BS) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((hr A B).mpr ⟨AS,BS,lt⟩))
      · exact .inr (.inr ((hr B A).mpr ⟨BS,AS,gt⟩))
    · intro T tS ne
      obtain ⟨U,UT,min⟩ := ordL.least T (fun x hx => sL x (tS x hx)) ne
      exact ⟨U,UT,fun V VT => (min V VT).elim Or.inl
        (fun r => .inr ((hr U V).mpr ⟨tS U UT,tS V VT,r⟩))⟩
  obtain ⟨τ,typ,_⟩ := ZF.wellOrderType_existsUnique z J ordS
  have oτ := typ.isOrdinal z J ordS
  obtain ⟨t,tbij⟩ := Structure.Equinumerous.symm z J (typ.equinumerous z J ordS)
  obtain ⟨i,ii⟩ := typ.equinumerous z J ordS
  have τl : M.mem τ lam := by
    rcases KP.ordinal_trichotomy_l K oτ rb.1 with e | lt | gt
    · exact (no ⟨t,e ▸ tbij.1⟩).elim
    · exact lt
    · obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection z J (oτ.transitive lam gt)
      exact (no (ZF.exists_compositionInjection z J ki tbij.1)).elim
  obtain ⟨β,V,W,g,R,bη,_,rV,fn,read,sep⟩ := small_distinguishing_image_of_common_scott z hw rb lη common τl
    tbij.1.1 tbij.2 (fun U US => (fam U US).1)
  obtainₛ A,ar := ⟪a ∈ V | ∃ B ∈ R, rd_entry0_sat_l(a,B,g)⟫ using J
  obtainₛ (point) k,kf,kr := ⟪a ∈ A ↦ B ∈ R | rd_entry0_sat_l(a,B,g) ∧ B ∈ R⟫ using J
  case total =>
    intro a aA
    exact ((ar a).mp aA).2.imp fun B h => ⟨h.2,h.1⟩
  case unique =>
    intro a aA B T h h'
    exact (fn0_function_l K fn).1.2 a B T h.1 h'.1
  have ontoR : M.IsSetSurjectiveOnto J k A R := by
    intro B BR
    obtain ⟨_,a,av,ab⟩ := (read B).mp BR
    have aa := (ar a).mpr ⟨av,B,BR,ab⟩
    exact ⟨a,aa,(kr a B).mpr ⟨aa,ab,BR⟩⟩
  obtainₛ PA,pa := ⟪𝒫(A)⟫
  obtainₛ PPA,ppa := ⟪𝒫(PA)⟫
  obtainₛ PR,pr := ⟪𝒫(R)⟫
  obtainₛ PPR,ppr := ⟪𝒫(PR)⟫
  obtain ⟨j₀,j₀i⟩ := power_preimage_injection_of_onto z kf ontoR pr pa
  obtain ⟨j₁,j₁i⟩ := ZF.power_injection_l J z ppr ppa j₀i
  obtain ⟨j₂,j₂i⟩ := ZF.exists_inclusionInjection z J
    (fun a aa => ZF.v_mono_l J z rV rη (common.1.transitive β bη) a ((ar a).mp aa).1)
  obtain ⟨j₃,j₃i⟩ := ZF.power_injection_l J z pa pη j₂i
  obtain ⟨j₄,j₄i⟩ := ZF.power_injection_l J z ppa ppη j₃i
  have small : ¬ M.CardinalLessOrEqual J ε PPR := by
    intro ⟨j,ji⟩
    obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection z J (oe.transitive h hε)
    obtain ⟨v,vi⟩ := ZF.exists_compositionInjection z J ui ji
    obtain ⟨q,qi⟩ := ZF.exists_compositionInjection z J vi j₁i
    exact hh.not_cardinalLessOrEqual K (ZF.exists_compositionInjection z J qi j₄i)
  have hits B (bz : M.MemberSubset B Z) (st : Oc_stationary_d δ B) :
      ∃ U, M.mem U S ∧ M.mem B U := by
    obtain ⟨U,UL,BU⟩ := hitL B st
    have XU := (members U UL).1.1.2.2.1 B X BU (fun a ab => (xr a).mpr (str a (bz a ab)))
      (fun a ax => ((xr a).mp ax).1)
    exact ⟨U,(sr U).mpr ⟨UL,XU⟩,BU⟩
  obtain ⟨Atoms,C,cl,coverage,info,disjoint,⟨m,mi⟩⟩ :=
    stationary_atom_cover_from_small_distinguishing_pool z oδ oe fil complete fread pow
      (fun a az => (str a az).1) ultra hits sep (fun B BR => ((read B).mp BR).1) pr ppr small
  exact ⟨Atoms,C,τ,τl,ZF.exists_compositionInjection z J mi ii.1,cl,coverage,info,disjoint⟩


/-- A δ-complete ultrafilter chooses an actual row of any club-large
cover by a family injecting into τ<δ. Fill unused indices with the
whole carrier, rather than choosing representatives of missing rows. -/
theorem ultra_selects_small_actual_cover
    {δ U Z C A τ : M.Domain}
    (ultra : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z δ U)
    (small : M.mem τ δ) (zs : M.mem Z U) (cs : M.mem C U)
    (sub : ∀ B, M.mem B A → M.MemberSubset B δ)
    (index : M.CardinalLessOrEqual J A τ)
    (cover : ∀ x, M.mem x Z → M.mem x C → ∃ B, M.mem B A ∧ M.mem x B) :
    ∃ B, M.mem B A ∧ M.mem B U := by
  classical
  apply Classical.byContradiction
  intro none
  obtain ⟨i,ij⟩ := index
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtainₛ (point) f,ff,fr := ⟪t ∈ τ ↦ D ∈ U |
    (∃ B ∈ A, Formula.satisfies_orderedPairMem_iff(B,t,i) ∧
      ∀ x, x ∈ D ↔ x ∈ δ ∧ x ∉ B) ∨
    ((¬ ∃ B ∈ A, Formula.satisfies_orderedPairMem_iff(B,t,i)) ∧ D = δ)⟫ using J
  case value =>
    intro t tt
    by_cases yes : ∃ B, M.mem B A ∧ M.PairMember J B t i
    · obtain ⟨B,ba,bt⟩ := yes
      obtainₛ D,dr := ⟪x ∈ δ | x ∉ B⟫
      have du := (maximal_decides_d (ZF.modelsKP z) pow ultra (sub B ba) dr).elim
        (fun bU => (none ⟨B,ba,bU⟩).elim) id
      refine ⟨D,du,.inl ⟨B,ba,bt,dr⟩,?_⟩
      intro E e
      rcases e with ⟨T,ta,ti,tr⟩ | ⟨no,_⟩
      · obtain rfl := ij.2 B T t bt ti
        exact z.1.eq_of_same_members D E (fun x => (dr x).trans (tr x).symm)
      · exact (no ⟨B,ba,bt⟩).elim
    · exact ⟨δ,ultra.1.2.1,.inr ⟨yes,rfl⟩,fun E e => e.elim
        (fun ⟨B,ba,bt,_⟩ => (yes ⟨B,ba,bt⟩).elim) (fun h => h.2.symm)⟩
  obtain ⟨V,VU,vr⟩ := complete τ f small ff
  obtain ⟨I,IU,iz,ic⟩ := ultra.1.2.2.2 Z C zs cs
  obtain ⟨T,TU,ti,tv⟩ := ultra.1.2.2.2 I V IU VU
  obtain ⟨x,xt⟩ := ultra.2.1 T TU
  obtain ⟨B,ba,xb⟩ := cover x (iz x (ti x xt)) (ic x (ti x xt))
  obtain ⟨t,tτ,bt⟩ := ij.1.2.2 B ba
  obtain ⟨D,_,td⟩ := ff.2.2 t tτ
  rcases ((fr t D).mp td).2 with ⟨E,ea,et,dr⟩ | ⟨no,_⟩
  · obtain rfl := ij.2 B E t bt et
    exact ((dr x).mp (vr t D tτ td x (tv x xt))).2 xb
  · exact no ⟨B,ba,bt⟩

/-- Consequently, beyond one rank-Berkeley bound, any proper normal
ordinary-club ultrafilter either witnesses a weakly Mahlo carrier or is
itself induced by one actual ordinary-club atom of a fixed cf stratum. -/
theorem normal_measures_atomic_or_weaklyMahlo_of_rankBerkeley
    {ω lam : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ bound, M.IsOrdinal bound ∧ M.mem lam bound ∧
      ∀ δ U, M.IsRegularCardinal J δ → M.mem bound δ →
      Maximal_d (ℳ := M) δ U → OrdNormal z δ U →
      (∀ C, Oc_club_d δ C → M.mem C U) →
      WeaklyMahlo z ω δ ∨ ∃ A θ, M.mem θ δ ∧ M.IsRegularCardinal J θ ∧ M.mem A U ∧
        Oc_slice_d δ A U ∧ (∀ a, M.mem a A → M.IsCofinality J θ a) ∧
        (∀ X, M.MemberSubset X δ → ¬ Oc_splits_d δ A X) := by
  obtain ⟨bound,ob,lb,decomp⟩ := fixed_stratum_atomic_cover_of_rankBerkeley z hw rb
  refine ⟨bound,ob,lb,fun δ U reg bd ultra normal contains => ?_⟩
  have oδ := reg.1.1
  have wδ := oδ.transitive bound bd ω (ob.transitive lam lb ω rb.2.1)
  classical
  by_cases good : WeaklyMahlo z ω δ
  · exact .inl good
  right
  have bad : ∃ C, Oc_club_d δ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a := by
    apply Classical.byContradiction
    intro no
    apply good
    refine ⟨wδ,reg,fun C c => ?_⟩
    apply Classical.byContradiction
    intro none
    exact no ⟨C,c,fun a aC ra => none ⟨a,aC,ra⟩⟩
  obtain ⟨C,c,no⟩ := bad
  obtain ⟨θ,S,θδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal contains c no
  obtain ⟨a,aS⟩ := ultra.2.1 S SU
  have rθ := ((cf a aS).2).isRegularCardinal z J
  have str : ∀ a, M.mem a S → M.mem a δ ∧ M.IsCofinality J θ a := fun a as' =>
    ⟨ultra.1.1 S SU a as',(cf a as').2⟩
  obtain ⟨Atoms,D,τ,τl,index,dc,cover,info,_⟩ := decomp δ reg bd θ rθ θδ S str
  have τδ := oδ.transitive bound bd τ (ob.transitive lam lb τ τl)
  obtain ⟨A,aa,au⟩ := ultra_selects_small_actual_cover z ultra
    (normal_ultra_complete z reg ultra normal contains) τδ SU (contains D dc)
    (fun A aa => (info A aa).2.1.1) index cover
  refine ⟨A,θ,θδ,rθ,au,ordinary_club_extension_equals_atom ultra.1 ultra.2.1 contains au
    (info A aa).2.2,fun a aA => (str a ((info A aa).1 a aA)).2,(info A aa).2.2⟩

#print axioms ultra_selects_small_actual_cover
#print axioms normal_measures_atomic_or_weaklyMahlo_of_rankBerkeley

#print axioms fixed_stratum_atomic_cover_of_rankBerkeley

#print axioms power_preimage_injection_of_onto
#print axioms stationary_atom_cover_from_small_distinguishing_pool

#print axioms small_distinguishing_image_of_common_scott

#print axioms stratum_filter_family_no_rankBerkeley_injection

#print axioms smap_fixes_stratum_filter
#print axioms no_critical_injection_into_stratum_filter_family

#print axioms smap_fixes_stratum_set
#print axioms smap_fixes_ordinary_club_table

#print axioms quotient_members_fixed_of_filter_large_fixed_points
#print axioms cofinality_slice_quotient_fixed

#print axioms smap_fixes_closure_point_of_fixed_cofinality
#print axioms smap_fixed_stratum_on_ordinary_club
end Goldberg.Internal
