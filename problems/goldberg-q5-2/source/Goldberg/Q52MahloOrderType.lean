import Goldberg.Q52Alternative
import Goldberg.MarkedRank
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! Every rank Berkeley is the order type, not just the supremum, of
its smaller weakly Mahlo cardinals. No forcing is needed for this
strengthening of the checked local cofinality theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

theorem altRegular_ambient_iff (a : M.Domain) :
    AltRegular (M := M) a ↔ M.IsRegularCardinal J a := by
  constructor
  · rintro ⟨lim,no⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨i,f,sc⟩ := shortMap_of_nonregular z lim h
    exact no ⟨i,f,sc⟩
  · intro reg
    exact ⟨reg.isLimitOrdinal,fun ⟨_,_,sc⟩ => shortMap_not_regular z reg sc⟩

theorem altMahlo_ambient_iff (ω a : M.Domain) :
    AltMahlo (M := M) ω a ↔ WeaklyMahlo z ω a := by
  constructor
  · rintro ⟨wa,reg,stationary⟩
    refine ⟨wa,(altRegular_ambient_iff z a).mp reg,?_⟩
    intro C cc
    obtain ⟨x,xC,xr⟩ := stationary C cc
    exact ⟨x,xC,(altRegular_ambient_iff z x).mp xr⟩
  · rintro ⟨wa,reg,stationary⟩
    refine ⟨wa,(altRegular_ambient_iff z a).mpr reg,?_⟩
    intro C cc
    obtain ⟨x,xC,xr⟩ := stationary C cc
    exact ⟨x,xC,(altRegular_ambient_iff z x).mpr xr⟩

set_predicate MahloSegment / mahloSegment_m (ω l S) in M :=
  ⟪S ⊆ l ∧ ∀ x ∈ l, x ∈ S ↔ AltMahlo(ω,x)⟫

private theorem mahloSegment_limitRank_iff {α V : M.Domain}
    (rank : V_d J α V) (lim : M.IsLimitOrdinal α)
    (nv : Nonempty {x : M.Domain // M.mem x V})
    (ω l S : (rt_model_l V nv).Domain) :
    MahloSegment (M := rt_model_l V nv) ω l S ↔
      ∀ x, M.mem x S.val ↔ M.mem x l.val ∧ WeaklyMahlo z ω.val x := by
  have tr := v_transitive_l J rank
  constructor
  · rintro ⟨sub,spec⟩ x
    refine ⟨?_,?_⟩
    · intro xS
      let t : (rt_model_l V nv).Domain := ⟨x,tr S.val S.property x xS⟩
      have xl := sub t xS
      exact ⟨xl,(weaklyMahlo_limitRank_iff z rank lim nv ω t).mp ((spec t xl).mp xS)⟩
    · rintro ⟨xl,hm⟩
      let t : (rt_model_l V nv).Domain := ⟨x,tr l.val l.property x xl⟩
      exact (spec t xl).mpr ((weaklyMahlo_limitRank_iff z rank lim nv ω t).mpr hm)
  · intro spec
    refine ⟨fun t ts => ((spec t.val).mp ts).1,?_⟩
    intro t tl
    exact ⟨fun ts => (weaklyMahlo_limitRank_iff z rank lim nv ω t).mpr ((spec t.val).mp ts).2,
      fun hm => (spec t.val).mpr ⟨tl,(weaklyMahlo_limitRank_iff z rank lim nv ω t).mp hm⟩⟩

/-- Every true self-map of a limit rank fixing λ fixes the actual set
of weakly Mahlos below λ. Uses only the already verified absoluteness,
not absoluteness of the entire rank-Berkeley predicate. -/
theorem smap_fixed_mahloSegment {ω lam S α V c R g : M.Domain}
    (hw : M.IsOmega ω) (wl : M.mem ω lam)
    (rank : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fix : Rd_entry_d lam lam g)
    (spec : ∀ x, M.mem x S ↔ M.mem x lam ∧ WeaklyMahlo z ω x) :
    Rd_entry_d S S g := by
  have tr := v_transitive_l J rank
  have lV := map.1.1.input_mem_of_pairMember fix
  have wV := tr lam lV ω wl
  have ew := map.omega_l J z hw tr tr src src wV
  have sV := v_subset_mem_l J rank lV (fun x hx => ((spec x).mp hx).1)
  obtain ⟨S',s'V,es⟩ := map.1.1.2.2 S sV
  let nv : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨lam,lV⟩⟩
  let ρ : Env (rt_model_l V nv) 3 :=
    ⟨Fin.cases ⟨ω,wV⟩ (Fin.cases ⟨lam,lV⟩ (fun _ => ⟨S,sV⟩)),fun _ => ⟨ω,wV⟩⟩
  let η : Env (rt_model_l V nv) 3 :=
    ⟨Fin.cases ⟨ω,wV⟩ (Fin.cases ⟨lam,lV⟩ (fun _ => ⟨S',s'V⟩)),fun _ => ⟨ω,wV⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have move := spred_source_l J z hw
    ⟨c,R,c,R,src.empty_pred_l J he,src.empty_pred_l J he,map⟩ nv nv
    (mahloSegment_m (.bound 0) (.bound 1) (.bound 2)) (by decide) ρ η
    (Fin.cases ew (Fin.cases fix (fun _ => es)))
  rw [mahloSegment_sat_l (rt_model_ext_l z.1 tr nv),mahloSegment_sat_l (rt_model_ext_l z.1 tr nv)] at move
  have source := (mahloSegment_limitRank_iff z rank lim nv ⟨ω,wV⟩ ⟨lam,lV⟩ ⟨S,sV⟩).mpr spec
  have dest := (mahloSegment_limitRank_iff z rank lim nv ⟨ω,wV⟩ ⟨lam,lV⟩ ⟨S',s'V⟩).mp (move.mp source)
  have eq := z.1.eq_of_same_members S' S (fun x => (dest x).trans (spec x).symm)
  exact eq ▸ es

/-- No smaller ordinal surjects onto the set of weakly Mahlo ordinals
below a rank Berkeley ordinal. The critical point itself is weakly Mahlo,
but cannot belong to the image of a graph which moves that point. -/
theorem no_short_onto_mahloSegment {ω lam τ S : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (τl : M.mem τ lam)
    (spec : ∀ x, M.mem x S ↔ M.mem x lam ∧ WeaklyMahlo z ω x) :
    ¬ ModelOnto z τ S := by
  let kp := ZF.modelsKP z
  rintro ⟨f,ff,onto⟩
  have ol := rb.1
  have ll : M.IsLimitOrdinal lam :=
    ⟨ol,⟨ω,rb.2.1⟩,fun b bl => by
      obtain ⟨k,bk,kl,_⟩ := weaklyMahlo_cofinal_below_rankBerkeley z hw rb b bl
      exact ⟨k,kl,bk⟩⟩
  obtain ⟨ν,ln,lν⟩ := kp_ordinal_limit_above_l kp (ZF.separates_l z) hw ol
  obtain ⟨α,sum,_⟩ := ZF.ordinalAddition_existsUnique z J ν ol
  obtain ⟨να,lim⟩ := marker_limit z ln.1 ll sum
  have lα := lim.1.transitive ν να lam lν
  obtain ⟨V,rank⟩ := ZF.v_exists_l J z lim.1
  have upper : ∃ γ, M.mem γ lam ∧ M.MemberSubset τ γ ∧ M.MemberSubset ω γ := by
    rcases KP.ordinal_trichotomy_l kp (ol.mem τl) (hw.isOrdinal kp) with eq | tw | wt
    · subst τ
      exact ⟨ω,rb.2.1,fun _ h => h,fun _ h => h⟩
    · exact ⟨ω,rb.2.1,(hw.isOrdinal kp).transitive τ tw,fun _ h => h⟩
    · exact ⟨τ,τl,fun _ h => h,(ol.mem τl).transitive ω wt⟩
  obtain ⟨γ,hγ,τγ,ωγ⟩ := upper
  obtain ⟨c,R,g,k,k',src,map,γk,kl,ke,jump,ok,fixed⟩ := rb.2.2 γ hγ α V lα rank
  have τk := ordinal_down_l kp (ol.mem τl) ok τγ γk
  have wk := ordinal_down_l kp (hw.isOrdinal kp) ok ωγ γk
  have reg := critical_regular z hw rank lim src map ok ⟨γ,γk⟩ ke jump fixed
  have km : WeaklyMahlo z ω k := weaklyMahlo_of_regular_closure_jump z hw wk reg rank lim rank lim src src map ke jump
    (fun a a' ak ae => (map.1.1.1.2 a a' a ae (fixed a ak)).symm ▸ ak)
  have kS := (spec k).mpr ⟨kl,km⟩
  have fl := smap_fixed_marker z hw ln.1 ll lν sum rank src map
  have sfix := smap_fixed_mahloSegment z hw rb.2.1 rank lim src map fl spec
  have tr := v_transitive_l J rank
  have lV := map.1.1.input_mem_of_pairMember fl
  have fV := v_relation_mem_l J rank lim lV (F := f) (fun p hp => by
    obtain ⟨a,b,pair⟩ := ff.1.1 p hp
    have ab : M.PairMember J a b f := ⟨p,pair,hp⟩
    exact ⟨a,ol.transitive τ τl a (ff.input_mem_of_pairMember ab),b,
      ((spec b).mp (ff.output_mem_of_pairMember ab)).1,pair⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fV
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tr tr src src map
  have full := graphFull_of_smap_surjection z tr map bd (fixed τ τk) sfix fe
    (fn0_of_function_l kp ff) onto
    (fun i hi => ⟨i,hi,fixed i (ok.transitive τ τk i hi)⟩)
  obtain ⟨a,aS,ae⟩ := full k kS
  have oa := ol.mem ((spec a).mp aS).1
  rcases KP.ordinal_trichotomy_l kp oa ok with eq | ak | ka
  · subst a
    have eq := map.1.1.1.2 k k' k ke ae
    exact KP.mem_irrefl_d kp k (eq ▸ jump)
  · have eq := map.1.1.1.2 a k a ae (fixed a ak)
    exact KP.mem_irrefl_d kp a (eq ▸ ak)
  · exact KP.mem_irrefl_d kp k (map.ordinal_le_l z hw tr tr src src ae oa k ka)

/-- The exact increasing order type of the smaller weak Mahlos is λ. -/
theorem rankBerkeley_weaklyMahlo_orderType {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ S r, (∀ x, M.mem x S ↔ M.mem x lam ∧ WeaklyMahlo z ω x) ∧
      Or_subset_rank_d J S lam r := by
  obtainₛ S,hS := ⟪x ∈ lam | AltMahlo(ω,x)⟫
  have spec x : M.mem x S ↔ M.mem x lam ∧ WeaklyMahlo z ω x :=
    (hS x).trans ⟨fun h => ⟨h.1,(altMahlo_ambient_iff z ω x).mp h.2⟩,
      fun h => ⟨h.1,(altMahlo_ambient_iff z ω x).mpr h.2⟩⟩
  have sub : M.MemberSubset S lam := fun x h => ((spec x).mp h).1
  obtain ⟨τ,r,rank⟩ := or_subset_rank_l J z rb.1 sub
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) rank.1 rb.1 with eq | τl | lτ
  · exact ⟨S,r,spec,eq ▸ rank⟩
  · obtain ⟨f,bj,_⟩ := ZF.exists_inverseBijectionWithPairs z J rank.2.1
    exact (no_short_onto_mahloSegment z hw rb τl spec ⟨f,bj.1.1,bj.2⟩).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) lam ((or_subset_rank_below_l J z rb.1 sub rank).2 lam lτ)).elim

#print axioms no_short_onto_mahloSegment
#print axioms rankBerkeley_weaklyMahlo_orderType
end Goldberg.Internal
