import Goldberg.DirectAtomic
import Goldberg.ScottLemma211

/-! # The fixed-point club and its countable samples

All sequences and restrictions below are graphs of the object model.
The orbit argument uses the union of the range, and works even when an
orbit is eventually constant. No countable choice or external standard
naturals are required. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate UnionCover / unionCover_m (ω δ b f) in M satisfies unionCover_sat :=
  ⟪∀ t ∈ b, ∃ n ∈ ω, ∃ x ∈ δ, rd_entry0_sat_l(n,x,f) ∧ t ∈ x⟫

theorem unionCover_bdd {n : Nat} (ω δ b f : Term n) :
    Formula.IsDelta0 (unionCover_m ω δ b f) :=
  .forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

/-- Continuity on an internal countable union: if the image of each
term is contained in the union, the ordinal union is fixed. -/
theorem smap_fixes_countable_union {ω δ ρ V c R g f A b : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (ord : M.IsOrdinal δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fixδ : Rd_entry_d δ δ g) (bd : M.mem b δ)
    (fn : M.IsSetFunctionFromTo J f ω δ) (rr : M.IsRangeOf J A f)
    (bu : M.IsUnionOf b A)
    (upper : ∀ x y, M.mem x A → Rd_entry_d x y g → M.MemberSubset y b) :
    Rd_entry_d b b g := by
  have tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember fixδ
  have wv := tr δ dv ω wd
  have fw := map.omega_l J z hw tr tr src src wv
  have fv := v_relation_mem_l J rk lim dv (F := f) (fun p pf => by
    obtain ⟨x,y,pair⟩ := fn.1.1 p pf
    have xy : M.PairMember J x y f := ⟨p,pair,pf⟩
    exact ⟨x,ord.transitive ω wd x (fn.input_mem_of_pairMember xy),
      y,fn.output_mem_of_pairMember xy,pair⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fv
  obtain ⟨b',_,eb⟩ := map.1.1.2.2 b (tr δ dv b bd)
  have fn' := fn0_function_l (ZF.modelsKP z) ((map.function_l z hw tr tr src src fw fixδ ef).mp
    (fn0_of_function_l (ZF.modelsKP z) fn))
  have cov : UnionCover (M := M) ω δ b f := by
    intro t tb
    obtain ⟨x,xa,tx⟩ := (bu t).mp tb
    obtain ⟨n,nx⟩ := (rr x).mp xa
    exact ⟨n,fn.input_mem_of_pairMember nx,x,fn.output_mem_of_pairMember nx,nx,tx⟩
  have move := graphDelta0_of_smap z hw tr tr src src map _
    (unionCover_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3)) (by decide)
    (quadruple M ω δ b f) (quadruple M ω δ b' f')
    (Fin.cases fw (Fin.cases fixδ (Fin.cases eb (Fin.cases ef (fun i => Fin.elim0 i)))))
  rw [unionCover_sat z.1,unionCover_sat z.1] at move
  have eq : b' = b := z.1.eq_of_same_members b' b (fun t => by
    refine ⟨?_,map.ordinal_le_l z hw tr tr src src eb (ord.mem bd) t⟩
    intro tb
    obtain ⟨n,nw,y,_,ny,ty⟩ := move.mp cov t tb
    obtain ⟨x,xd,nx⟩ := fn.2.2 n nw
    obtain ⟨v,_,xv⟩ := map.1.1.2.2 x (tr δ dv x xd)
    have en := map.natural_l z hw tr tr src src wv n nw
    have nv := (map.entry_l z hw tr tr src src en xv ef).mp nx
    have e := fn'.1.2 n y v ny nv
    exact upper x v ((rr x).mpr ⟨n,nx⟩) xv t (e ▸ ty))
  exact eq ▸ eb

/-- For fixed regular δ above ω, the graph's fixed ordinals below δ
form an actual ω-club of the model. -/
theorem smap_fixed_club {ω δ ρ V c R g : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fixδ : Rd_entry_d δ δ g) :
    ∃ K, OmegaClub J ω δ K ∧ ∀ x, M.mem x K ↔ M.mem x δ ∧ Rd_entry_d x x g := by
  let kp := ZF.modelsKP z
  have tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember fixδ
  have ord := reg.isCardinal.1
  obtainₛ K,hK := ⟪x ∈ δ | rd_entry0_sat_l(x,x,g)⟫
  refine ⟨K,⟨fun x hx => ((hK x).mp hx).1,?_,?_⟩,hK⟩
  · intro a ad
    obtain ⟨a₀,a₀d,aa₀⟩ := reg.isLimitOrdinal.2.2 a ad
    have bd : GraphDelta0 g := graphDelta0_of_smap z hw tr tr src src map
    obtain ⟨r,_,fr,rd⟩ := graph_restriction_mem_rank z rk lim dv dv (tr δ dv)
      (fn0_of_function_l kp map.1.1) (graph_maps_members bd fixδ)
    obtain ⟨f,fn,start,step⟩ := ZFC.iterate_l J z hw (fn0_function_l kp fr) a₀d
    obtainₛ A,rr := ⟪ranₛ(f)⟫ using J
    obtainₛ b,bu := ⟪⋃A⟫
    obtain ⟨u,ud,upper⟩ := (reg.range_bounded_of_domain_mem z J wd fn rr).exists_bound
    have ro t (ta : M.mem t A) : M.mem t δ :=
      ((rr t).mp ta).elim fun _ ft => fn.output_mem_of_pairMember ft
    have bo := Structure.IsOrdinal.of_union kp bu (fun t ta => ord.mem (ro t ta))
    have bδ := ordinal_down_l kp bo ord (fun t ht => by
      obtain ⟨v,va,tv⟩ := (bu t).mp ht
      exact (upper v va).elim (fun eq => eq ▸ tv) (fun vu => (ord.mem ud).transitive v vu t tv)) ud
    obtain ⟨e,ee,_⟩ := hw.1.1
    have ab : M.mem a b := (bu a).mpr ⟨a₀,(rr a₀).mpr ⟨e,start e ee⟩,aa₀⟩
    refine ⟨b,(hK b).mpr ⟨bδ,smap_fixes_countable_union z hw wd ord rk lim src map
      fixδ bδ fn rr bu ?_⟩,ab⟩
    intro x y xa xy t ty
    obtain ⟨n,nx⟩ := (rr x).mp xa
    obtain ⟨m,mn,mw⟩ := hw.1.2 n (fn.input_mem_of_pairMember nx)
    obtain ⟨v,_,mv⟩ := fn.2.2 m mw
    have xv := ((rd x v).mp (step n m x v mn nx mv)).2
    have eq := map.1.1.1.2 x y v xy xv
    exact (bu t).mpr ⟨v,(rr v).mpr ⟨m,mv⟩,eq ▸ ty⟩
  · intro b bδ cof acc
    obtain ⟨f,_,inc,⟨_,_,A,rr,bu⟩,into⟩ := cof
    have fn : M.IsSetFunctionFromTo J f ω δ := by
      refine ⟨inc.1.1.2.1,inc.1.1.2.2,?_⟩
      intro n nw
      obtain ⟨x,nx⟩ := (inc.1.1.2.2 n).mp nw
      exact ⟨x,ord.transitive b bδ x (into n nw x nx),nx⟩
    refine (hK b).mpr ⟨bδ,smap_fixes_countable_union z hw wd ord rk lim src map fixδ
      bδ fn rr bu ?_⟩
    intro x y xa xy t ty
    obtain ⟨n,nx⟩ := (rr x).mp xa
    obtain ⟨v,vb,xv,vk⟩ := acc x (into n (fn.input_mem_of_pairMember nx) x nx)
    have yv := (map.member_l J z hw src src xy ((hK v).mp vk).2).mp xv
    exact (ord.mem bδ).transitive v vb t ((ord.mem (ord.transitive b bδ v vb)).transitive y yv t ty)

/-- A countable subset of fixed ordinals is fixed as a set, including
in nonstandard models.  Use the actual surjection from internal ω. -/
theorem smap_fixed_sample {ω δ ρ V c R g x : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (ord : M.IsOrdinal δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fixδ : Rd_entry_d δ δ g) (sub : M.MemberSubset x δ) (eqn : M.Equinumerous J x ω)
    (pts : ∀ t, M.mem t x → Rd_entry_d t t g) : Rd_entry_d x x g := by
  have tr := v_transitive_l J rk
  have dv := map.1.1.input_mem_of_pairMember fixδ
  have wv := tr δ dv ω wd
  have fw := map.omega_l J z hw tr tr src src wv
  obtain ⟨f,⟨fn,_⟩,onto⟩ := eqn.symm z J
  have fv := v_relation_mem_l J rk lim dv (F := f) (fun p pf => by
    obtain ⟨n,y,pair⟩ := fn.1.1 p pf
    have ny : M.PairMember J n y f := ⟨p,pair,pf⟩
    exact ⟨n,ord.transitive ω wd n (fn.input_mem_of_pairMember ny),
      y,sub y (fn.output_mem_of_pairMember ny),pair⟩)
  obtain ⟨f',_,ef⟩ := map.1.1.2.2 f fv
  obtain ⟨x',_,ex⟩ := map.1.1.2.2 x (v_subset_mem_l J rk dv sub)
  have full := graphFull_of_smap_surjection z tr map
    (graphDelta0_of_smap z hw tr tr src src map) fw ex ef
    (fn0_of_function_l (ZF.modelsKP z) fn) onto
    (fun n nw => ⟨n,nw,map.natural_l z hw tr tr src src wv n nw⟩)
  have eq : x' = x := z.1.eq_of_same_members x' x (fun t => by
    constructor
    · intro tx'
      obtain ⟨a,ax,at'⟩ := full t tx'
      exact (map.1.1.1.2 a a t (pts a ax) at') ▸ ax
    · intro tx
      exact (map.member_l J z hw src src (pts t tx) ex).mp tx)
  exact eq ▸ ex

/-- One filter member, independent of the event, consists entirely of
fixed samples. Thus every event agrees with its image modulo the filter. -/
theorem smap_fixed_samples {ω δ ρ V c R g X S F : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (rk : V_d J ρ V) (lim : M.IsLimitOrdinal ρ)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (fixδ : Rd_entry_d δ δ g) (p : Presentation J ω δ X S F) :
    ∃ B, M.mem B F ∧ (∀ x, M.mem x B → Rd_entry_d x x g) ∧
      ∀ A A', Rd_entry_d A A' g → ∀ x, M.mem x B → (M.mem x A ↔ M.mem x A') := by
  obtain ⟨K,club,spec⟩ := smap_fixed_club z hw wd reg rk lim src map fixδ
  obtainₛ B,hB := ⟪x ∈ X | x ⊆ K⟫
  have pts x (xb : M.mem x B) : Rd_entry_d x x g := by
    obtain ⟨xx,xk⟩ := (hB x).mp xb
    obtain ⟨sub,eqn⟩ := (p.space x).mp xx
    exact smap_fixed_sample z hw wd reg.isCardinal.1 rk lim src map fixδ sub eqn
      (fun t tx => ((spec t).mp (xk t tx)).2)
  exact ⟨B,p.contains B ((p.base B).mpr ⟨K,club,hB⟩),pts,
    fun _ _ e x xb => map.member_l J z hw src src (pts x xb) e⟩

end Goldberg.Internal
