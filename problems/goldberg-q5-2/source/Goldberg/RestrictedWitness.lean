import Goldberg.ClosureReflection

set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

/-- An actual restriction graph, provably resident in an ambient limit
rank segment. The graph is formed by model-internal Separation. -/
theorem graph_restriction_mem_rank (z : M.Models ZF)
    {α L X Y V W g : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP z)) α L)
    (limit : M.IsLimitOrdinal α) (vL : M.mem V L) (wL : M.mem W L)
    (sub : M.MemberSubset V X) (fn : Fn0_d X Y g)
    (range : ∀ x y, M.mem x V → Rd_entry_d x y g → M.mem y W) :
    ∃ r, M.mem r L ∧ Fn0_d V W r ∧
      ∀ x y, Rd_entry_d x y r ↔ M.mem x V ∧ Rd_entry_d x y g := by
  let J := kp_pair_l (ZF.modelsKP z)
  have ff := fn0_function_l (ZF.modelsKP z) fn
  obtainₛ r, rf, spec := ⟪x ∈ V ↦ y ∈ W | rd_entry0_sat_l(x,y,g)⟫ using J
  case total =>
    intro x hx
    obtain ⟨y,_,xy⟩ := ff.2.2 x (sub x hx)
    exact ⟨y,xy⟩
  case unique => exact fun x _ y y' e e' => ff.1.2 x y y' e e'
  obtain ⟨U,hU,vU,wU⟩ := v_joint_bound_l J rank vL wL
  refine ⟨r,v_relation_mem_l J rank limit hU ?_,fn0_of_function_l (ZF.modelsKP z) rf,spec⟩
  intro p hp
  obtain ⟨x,y,hxy⟩ := rf.1.1 p hp
  have e : Rd_entry_d x y r := ⟨p,hxy,hp⟩
  exact ⟨x,vU x (rf.input_mem_of_pairMember e),y,wU y (rf.output_mem_of_pairMember e),hxy⟩

/-- When graph g maps the set parameter V to W, each of its values on
a member of V belongs to W. This uses one concrete atomic formula. -/
theorem graph_maps_members {V W g : M.Domain}
    (h : GraphDelta0 g)
    (vw : Rd_entry_d V W g) :
    ∀ x y, M.mem x V → Rd_entry_d x y g → M.mem y W := by
  intro x y hx xy
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => V),fun _ => x⟩
  let η : Env M 2 := ⟨Fin.cases y (fun _ => W),fun _ => y⟩
  have hh := h (.mem (.bound 0) (.bound 1)) (.mem ..) (by decide) ρ η
    (Fin.cases xy (Fin.cases vw (fun i => Fin.elim0 i)))
  rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff] at hh
  exact hh.mp hx

/-- Construct the low-rank actual graph and its closure part of the
upward witness. Full elementarity of the restricted graph is a distinct
requirement; it is not replaced by bounded truth preservation. -/
theorem closed_restriction_mem_rank (z : M.Models ZF)
    {α L X Y V W B g : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP z)) α L)
    (limit : M.IsLimitOrdinal α) (vL : M.mem V L) (wL : M.mem W L)
    (sub : M.MemberSubset V X) (tr : M.TransitiveSet V)
    (fn : Fn0_d X Y g) (h : GraphDelta0 g) (vw : Rd_entry_d V W g)
    (closure : GraphCloses (M := M) X Y B g) :
    ∃ r, M.mem r L ∧ Fn0_d V W r ∧ GraphCloses (M := M) V W B r ∧
      ∀ x y, Rd_entry_d x y r ↔ M.mem x V ∧ Rd_entry_d x y g := by
  obtain ⟨r,hr,rf,read⟩ := graph_restriction_mem_rank z rank limit vL wL sub fn
    (graph_maps_members h vw)
  exact ⟨r,hr,rf,graphCloses_restrict z sub tr read fn rf closure,read⟩

/-- The closure certificate computed in a transitive segment is exactly
the ambient certificate with the same set parameters. -/
theorem graphCloses_absolute (z : M.Models ZF) {L : M.Domain}
    (tr : M.TransitiveSet L) (ne : Nonempty {x : M.Domain // M.mem x L})
    (V W B g : (rt_model_l L ne).Domain) :
    GraphCloses (M := rt_model_l L ne) V W B g ↔
      GraphCloses (M := M) V.val W.val B.val g.val := by
  have h := rt_model_delta_l tr ne (graphCloses_bdd (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (quadruple (rt_model_l L ne) V W B g)
  rw [graphCloses_sat (rt_model_ext_l z.1 tr ne),graphCloses_sat z.1] at h
  exact h

/-- The actual graph entries of the candidate, including that it fixes
the marked ordinal and that the parameter has a preimage, are absolute. -/
theorem graphEntry_absolute (z : M.Models ZF) {L : M.Domain}
    (tr : M.TransitiveSet L) (ne : Nonempty {x : M.Domain // M.mem x L})
    (a b g : (rt_model_l L ne).Domain) :
    Rd_entry_d a b g ↔ Rd_entry_d a.val b.val g.val := by
  have h := rt_model_delta_l tr ne (rd_entry0_delta_l (.bound 0) (.bound 1) (.bound 2))
    (triple (rt_model_l L ne) a b g)
  rw [rd_entry0_sat_l (rt_model_ext_l z.1 tr ne),rd_entry0_sat_l z.1] at h
  exact h

/-- Six parameters of the object-language downward witness. -/
def witnessEnv (N : Structure.{u}) (ω θ W B γ p : N.Domain) : Env N 6 :=
  ((quadruple N W B γ p).push θ).push ω

/-- Separate the check of the rank and full elementarity certificate
from the absolute part of the witness. The check sees, in order, the
graph, source, height, and the original six parameters. -/
noncomputable def witnessFormula (check : Formula 1 9) : Formula 1 6 :=
  Formula.existsMem (.bound 1) (.existsE (.existsE (.conj check
    (.conj (rd_entry0_m (.bound 7) (.bound 7) (.bound 0))
      (.conj (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 0) (.bound 9) (.bound 1)))
        (graphCloses_m (.bound 1) (.bound 5) (.bound 6) (.bound 0)))))))

/-- Decode the absolute, set-sized part of a witness that was found by
elementarity inside a transitive segment. This does not assume that the
segment itself satisfies ZF. -/
theorem decode_local_witness (z : M.Models ZF) {L : M.Domain}
    (tr : M.TransitiveSet L) (ne : Nonempty {x : M.Domain // M.mem x L})
    (ω θ W B γ p : (rt_model_l L ne).Domain) (check : Formula 1 9)
    (h : Formula.satisfies (witnessEnv (rt_model_l L ne) ω θ W B γ p) (witnessFormula check)) :
    ∃ α V g : M.Domain, M.mem α θ.val ∧ M.mem V L ∧ M.mem g L ∧
      Rd_entry_d γ.val γ.val g ∧ (∃ a, M.mem a V ∧ Rd_entry_d a p.val g) ∧
      GraphCloses (M := M) V W.val B.val g := by
  have ex := rt_model_ext_l z.1 tr ne
  simp only [witnessFormula,Formula.satisfies_existsMem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff] at h
  obtain ⟨α,ha,V,g,_,fixed,hasP,closed⟩ := h
  rw [rd_entry0_sat_l ex] at fixed
  rw [graphCloses_sat ex] at closed
  obtain ⟨a,haV,ap⟩ := hasP
  rw [rd_entry0_sat_l ex] at ap
  exact ⟨α.val,V.val,g.val,ha,V.property,g.property,
    (graphEntry_absolute z tr ne γ γ g).mp fixed,
    ⟨a.val,haV,(graphEntry_absolute z tr ne a p g).mp ap⟩,
    (graphCloses_absolute z tr ne V W B g).mp closed⟩

/-- Reflect the complete formula as a single assertion, then recover the
closure witness and the marked parameters as actual ambient set objects. -/
theorem reflect_local_witness (z : M.Models ZF) {L H : M.Domain}
    {nl : Nonempty {x : M.Domain // M.mem x L}}
    {nh : Nonempty {x : M.Domain // M.mem x H}}
    (tr : M.TransitiveSet L) (j : M.Domain → M.Domain)
    (maps : ∀ a, M.mem a L → M.mem (j a) H)
    (elem : SegmentElementary (s := nl) (t := nh) j maps)
    (ω θ W B γ p : (rt_model_l L nl).Domain) (check : Formula 1 9)
    (upper : Formula.satisfies
      (image_env_l (segmentMap (s := nl) (t := nh) j maps)
        (witnessEnv (rt_model_l L nl) ω θ W B γ p)) (witnessFormula check)) :
    ∃ α V g : M.Domain, M.mem α θ.val ∧ M.mem V L ∧ M.mem g L ∧
      Rd_entry_d γ.val γ.val g ∧ (∃ a, M.mem a V ∧ Rd_entry_d a p.val g) ∧
      GraphCloses (M := M) V W.val B.val g :=
  decode_local_witness z tr nl ω θ W B γ p check ((elem (witnessFormula check) _).mpr upper)

end Goldberg.Internal
