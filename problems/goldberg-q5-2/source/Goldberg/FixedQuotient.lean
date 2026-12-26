import Goldberg.ScottTypeFixed
import Goldberg.InternalClubs

/-! Pointwise fixation of the quotient by its actual filter on countable
sets. All maps, enumerating functions and samples are sets in M. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- A countable set is fully covered by the image of its members, even for
nonstandard omega. The enumeration is constructed and bounded in the rank. -/
theorem omega_surjective_full {ω α V c R e x x' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (xe : Rd_entry_d x x' e) {f : M.Domain} (fn : M.IsSetFunctionFromTo J f ω x)
    (onto : M.IsSetSurjectiveOnto J f ω x) :
    GraphFull (M := M) x x' e := by
  have tr := v_transitive_l J hv
  obtain ⟨K,hK,wK,xK⟩ := v_joint_bound_l J hv (map.1.1.input_mem_of_pairMember w)
    (map.1.1.input_mem_of_pairMember xe)
  have hf : M.mem f V := v_relation_mem_l J hv lim hK (fun p hp => by
    obtain ⟨n,y,np⟩ := fn.1.1 p hp
    have ny : M.PairMember J n y f := ⟨p,np,hp⟩
    exact ⟨n,wK n (fn.input_mem_of_pairMember ny),y,xK y (fn.output_mem_of_pairMember ny),np⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f hf
  exact graphFull_of_smap_surjection z tr map (graphDelta0_of_smap z hw tr tr src src map)
    w xe fe (fn0_of_function_l (ZF.modelsKP z) fn) onto (fun n hn => ⟨n,hn,fixed n hn⟩)

theorem countable_full {ω α V c R e x x' : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (xe : Rd_entry_d x x' e) (count : M.Equinumerous J x ω) :
    GraphFull (M := M) x x' e := by
  obtain ⟨f,bij⟩ := count.symm z J
  exact omega_surjective_full z hw hv lim src map w fixed xe bij.1.1 bij.2

theorem countable_subset_fixed {ω α V c R e x : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (hx : M.mem x V) (count : M.Equinumerous J x ω)
    (xf : ∀ t, M.mem t x → Rd_entry_d t t e) : Rd_entry_d x x e := by
  obtain ⟨x',_,xe⟩ := map.1.1.2.2 x hx
  have full := countable_full z hw hv lim src map w fixed xe count
  have eq := z.1.eq_of_same_members x x' (fun y => by
    refine ⟨fun hy => (map.member_l J z hw src src (xf y hy) xe).mp hy,fun hy => ?_⟩
    obtain ⟨t,ht,te⟩ := full y hy
    exact (map.1.1.1.2 t t y (xf t ht) te) ▸ ht)
  exact eq.symm ▸ xe

/-- At an embedding fixing the event space, filter and quotient,
a club of literally fixed ordinals forces all equivalence classes to
be literally fixed, without fixing all representatives. -/
theorem quotient_members_fixed_of_club
    {ω δ X S F P Q α V c R e C : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (pres : Presentation J ω δ X S F) (pow : M.IsPowerSetOf P X)
    (quot : FilterQuotient (M := M) P F Q)
    (pe : Rd_entry_d P P e) (fe : Rd_entry_d F F e) (qe : Rd_entry_d Q Q e)
    (club : OmegaClub J ω δ C) (cfixed : ∀ t, M.mem t C → Rd_entry_d t t e) :
    ∀ q, M.mem q Q → Rd_entry_d q q e := by
  have tr := v_transitive_l J hv
  have bounded : GraphDelta0 e := graphDelta0_of_smap z hw tr tr src src map
  obtainₛ K,hK := ⟪x ∈ X | x ⊆ C⟫
  have kF := pres.contains K ((pres.base K).mpr ⟨C,club,hK⟩)
  intro q hq
  obtain ⟨A,hA,cls⟩ := (quot q).mp hq
  obtain ⟨A',_,ae⟩ := map.1.1.2.2 A (tr P (map.1.1.input_mem_of_pairMember pe) A hA)
  obtain ⟨q',_,qedge⟩ := map.1.1.2.2 q (tr Q (map.1.1.input_mem_of_pairMember qe) q hq)
  have cl := bounded (boundedClass_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (boundedClass_bdd ..) (by decide) (quadruple M P F A q) (quadruple M P F A' q')
    (Fin.cases pe (Fin.cases fe (Fin.cases ae (Fin.cases qedge (fun i => Fin.elim0 i)))))
  rw [boundedClass_sat,boundedClass_sat] at cl
  have cls' := boundedClass_iff.mp (cl.mp (boundedClass_iff.mpr cls))
  have xV : M.MemberSubset X V := fun x hx => by
    have xx : M.mem X P := (pow X).mpr fun _ h => h
    exact tr X (tr P (map.1.1.input_mem_of_pairMember pe) X xx) x hx
  have equiv : Same M F A A' := ⟨K,kF,fun x hx => by
    obtain ⟨xx,xc⟩ := (hK x).mp hx
    have ex := countable_subset_fixed z hw hv lim src map w fixed (xV x xx) ((pres.space x).mp xx).2
      (fun t ht => cfixed t (xc t ht))
    exact map.member_l J z hw src src ex ae⟩
  have eq := z.1.eq_of_same_members q q' (fun B => (cls B).trans ((and_congr_right fun _ =>
    ⟨fun h => compose pres.filter (turn equiv) h,fun h => compose pres.filter equiv h⟩).trans (cls' B).symm))
  exact eq.symm ▸ qedge

end Goldberg.Internal