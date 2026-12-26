import Goldberg.FiniteFrame

set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem finite_fn_absolute (z : M.Models ZF) {L : M.Domain}
    (tr : M.TransitiveSet L) (ne : Nonempty {x : M.Domain // M.mem x L})
    (A B r : (rt_model_l L ne).Domain) :
    Fn0_d A B r ↔ Fn0_d A.val B.val r.val := by
  have h := rt_model_delta_l tr ne (fn0_delta_l (.bound 0) (.bound 1) (.bound 2))
    (triple (rt_model_l L ne) A B r)
  rw [fn0_sat_l (rt_model_ext_l z.1 tr ne),fn0_sat_l z.1] at h
  exact h

/-- Actual witnesses in a transitive rank segment suffice to establish
local truth of the finite reflection assertion. No assumption that the
segment models ZF, and no full truth predicate for the restriction. -/
theorem finiteWitness_true_in_segment (z : M.Models ZF) {L : M.Domain}
    (tr : M.TransitiveSet L) (ne : Nonempty {x : M.Domain // M.mem x L})
    (ω θ W B γ p α V g : (rt_model_l L ne).Domain)
    (aθ : M.mem α.val θ.val)
    (fn : Fn0_d V.val W.val g.val)
    (tests : GraphFrameTests (M := M) V.val W.val g.val)
    (fixed : Rd_entry_d γ.val γ.val g.val)
    (hasP : ∃ a, M.mem a V.val ∧ Rd_entry_d a p.val g.val)
    (closes : GraphCloses (M := M) V.val W.val B.val g.val) :
    Formula.satisfies (witnessEnv (rt_model_l L ne) ω θ W B γ p) finiteWitnessFormula := by
  have ex := rt_model_ext_l z.1 tr ne
  simp only [finiteWitnessFormula,witnessFormula,Formula.satisfies_existsMem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
  refine ⟨α,aθ,V,g,⟨?_,?_⟩,?_,?_,?_⟩
  · rw [fn0_sat_l ex]
    exact (finite_fn_absolute z tr ne V W g).mpr fn
  · rw [graphFrameTests_sat ex]
    exact (graphFrameTests_absolute z tr ne V W g).mpr tests
  · rw [rd_entry0_sat_l ex]
    exact (graphEntry_absolute z tr ne γ γ g).mpr fixed
  · obtain ⟨a,ha,edge⟩ := hasP
    let a₀ : (rt_model_l L ne).Domain := ⟨a,tr V.val V.property a ha⟩
    refine ⟨a₀,ha,?_⟩
    rw [rd_entry0_sat_l ex]
    exact (graphEntry_absolute z tr ne a₀ p g).mpr edge
  · rw [graphCloses_sat ex]
    exact (graphCloses_absolute z tr ne V W B g).mpr closes

/-- Restrict the large graph and produce the upper witness, including
actual set residence inside the upper limit rank segment. This replaces
the old need to provide a fully elementary restricted graph. -/
theorem finite_upper_of_large_graph (z : M.Models ZF) {ρ L S T big : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP z)) ρ L)
    (lim : M.IsLimitOrdinal ρ) (ne : Nonempty {x : M.Domain // M.mem x L})
    (ω θ W B γ p α V : (rt_model_l L ne).Domain)
    (aθ : M.mem α.val θ.val)
    (sub : M.MemberSubset V.val S) (vtr : M.TransitiveSet V.val)
    (fn : Fn0_d S T big)
    (bounded : GraphDelta0 big)
    (vw : Rd_entry_d V.val W.val big)
    (fixedIn : M.mem γ.val V.val) (fixed : Rd_entry_d γ.val γ.val big)
    (hasP : ∃ a, M.mem a V.val ∧ Rd_entry_d a p.val big)
    (closes : GraphCloses (M := M) S T B.val big) :
    Formula.satisfies (witnessEnv (rt_model_l L ne) ω θ W B γ p) finiteWitnessFormula := by
  obtain ⟨r,hr,rfn,rc,read⟩ := closed_restriction_mem_rank z rank lim V.property W.property
    sub vtr fn bounded vw closes
  let r₀ : (rt_model_l L ne).Domain := ⟨r,hr⟩
  exact finiteWitness_true_in_segment z (v_transitive_l _ rank) ne ω θ W B γ p α V r₀ aθ rfn
    (graphFrameTests_restrict bounded fun a d h => ((read a d).mp h).2)
    ((read γ.val γ.val).mpr ⟨fixedIn,fixed⟩)
    (hasP.imp fun _ h => ⟨h.1,(read _ _).mpr h⟩) rc

/-- Rename the six parameters along the given elementary map. -/
theorem image_witnessEnv {N : Structure.{u}} (j : M.Domain → N.Domain)
    (ω θ W B γ p : M.Domain) :
    image_env_l j (witnessEnv M ω θ W B γ p) =
      witnessEnv N (j ω) (j θ) (j W) (j B) (j γ) (j p) := by
  unfold witnessEnv quadruple triple
  simp only [image_env_push_l]
  congr 6
  rw [Env.mk.injEq]
  exact ⟨funext (fun i => Fin.elim0 i),rfl⟩

/-- End-to-end upper-witness construction and reflection, starting with
the actual larger bounded-elementary graph and its pointwise-closed
base. The small graph is not an input. -/
theorem reflect_finite_from_large_graph (z : M.Models ZF)
    {L H ρ S T big c d baseImage : M.Domain}
    {nl : Nonempty {x : M.Domain // M.mem x L}}
    {nh : Nonempty {x : M.Domain // M.mem x H}}
    (trL : M.TransitiveSet L) (trS : M.TransitiveSet S)
    (rankH : V_d (kp_pair_l (ZF.modelsKP z)) ρ H) (limH : M.IsLimitOrdinal ρ)
    (j : M.Domain → M.Domain) (maps : ∀ a, M.mem a L → M.mem (j a) H)
    (elem : SegmentElementary (s := nl) (t := nh) j maps)
    (ω θ W B γ p : (rt_model_l L nl).Domain) (α V : (rt_model_l H nh).Domain)
    (hα : M.mem α.val (j θ.val))
    (sub : M.MemberSubset V.val S) (trV : M.TransitiveSet V.val)
    (bigMap : YesMetaZFC.SetTheory.Internal.Smap_d (kp_pair_l (ZF.modelsKP z))
      (j ω.val) c d S T big)
    (bd : GraphDelta0 big) (vw : Rd_entry_d V.val (j W.val) big)
    (base : Rd_entry_d (j B.val) baseImage big)
    (full : GraphFull (M := M) (j B.val) baseImage big)
    (γV : M.mem (j γ.val) V.val) (fix : Rd_entry_d (j γ.val) (j γ.val) big)
    (pre : ∃ a, M.mem a V.val ∧ Rd_entry_d a (j p.val) big) :
    ∃ β V₀ g : M.Domain, M.mem β θ.val ∧ M.mem V₀ L ∧ M.mem g L ∧
      Rd_entry_d γ.val γ.val g ∧ (∃ a, M.mem a V₀ ∧ Rd_entry_d a p.val g) ∧
      Fn0_d V₀ W.val g ∧ GraphCloses (M := M) V₀ W.val B.val g ∧
      GraphFrameTests (M := M) V₀ W.val g := by
  let e := segmentMap (s := nl) (t := nh) j maps
  have cl := graphCloses_of_full_base z trS bigMap bd base full
  have hi := finite_upper_of_large_graph z rankH limH nh (e ω) (e θ) (e W)
    (e B) (e γ) (e p) α V hα sub trV (fn0_of_function_l (ZF.modelsKP z) bigMap.1.1)
    bd vw γV fix pre cl
  apply reflect_finite_witness z trL j maps elem ω θ W B γ p
  rw [image_witnessEnv]
  exact hi

open YesMetaZFC.SetTheory.Internal in
/-- The small restriction of the large embedding belongs to its own
source, so it can be moved once more. This supplies the pointwise-closed
base j(A) used to construct the upper witness. -/
theorem large_graph_double_base (z : M.Models ZF)
    {ω c d η L H big A A' : M.Domain}
    (rankL : V_d (kp_pair_l (ZF.modelsKP z)) η L) (limL : M.IsLimitOrdinal η)
    (aL : M.mem A L) (a'L : M.mem A' L)
    (map : Smap_d (kp_pair_l (ZF.modelsKP z)) ω c d L H big)
    (bdd : GraphDelta0 big) (a : Rd_entry_d A A' big)
    (full : GraphFull (M := M) A A' big) :
    ∃ B, Rd_entry_d A' B big ∧ GraphFull (M := M) A' B big := by
  have tr := v_transitive_l (kp_pair_l (ZF.modelsKP z)) rankL
  obtain ⟨f,hf,fn,read⟩ := graph_restriction_mem_rank z rankL limL aL a'L
    (tr A aL) (fn0_of_function_l (ZF.modelsKP z) map.1.1) (graph_maps_members bdd a)
  obtain ⟨f',_,e⟩ := map.1.1.2.2 f hf
  obtain ⟨B,_,b⟩ := map.1.1.2.2 A' a'L
  exact ⟨B,b,graphFull_double z tr map bdd a b e fn
    (fun x y hx xy => (read x y).mpr ⟨hx,xy⟩) full⟩

end Goldberg.Internal
