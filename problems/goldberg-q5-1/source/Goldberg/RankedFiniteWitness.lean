import Goldberg.FiniteUpperWitness
import YesMetaZFC.Model.SetTheory.Reflection.RankAbsolute
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # A finite reflected witness with a genuine small source rank

The level number and its carrier are tied by the actual cumulative-history
formula.  Its relative history is read in a limit rank, not assumed to be
a model of KP, and recovered as a true ambient history.  The supplementary
bounded test is reflected on the *same* graph. -/

set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

def rankEnv (N : Structure.{u}) (θ W X F P U D : N.Domain) : Env N 7 :=
  (witnessEnv N W X F P U D).push θ

def rankMatrixEnv (N : Structure.{u}) (g V β θ W X F P U D : N.Domain) : Env N 10 :=
  (((rankEnv N θ W X F P U D).push β).push V).push g

/-- In the supplementary matrix the bound variables are, in order,
g, V, β, θ, W, X, F, P, U, D. -/
noncomputable def rankedWitnessFormula (extra : Formula 1 10) : Formula 1 7 :=
  Formula.existsMem (.bound 0) (.existsE (.existsE
    (.conj (Formula.isLimitOrdinal (.bound 2))
    (.conj (v_sigma_m (.bound 2) (.bound 1))
    (.conj (fn0_m (.bound 1) (.bound 4) (.bound 0))
    (.conj (graphFrameTests_m (.bound 1) (.bound 4) (.bound 0)) extra))))))

theorem rankedWitness_closed {extra : Formula 1 10} (hc : extra.FreeClosed) :
    (rankedWitnessFormula extra).FreeClosed := by
  apply (Formula.existsMem_freeClosed _ _).mpr
  exact ⟨rfl,by decide,by decide,by decide,by decide,hc⟩

theorem rankMatrixEnv_image {N : Structure.{u}} (f : M.Domain → N.Domain)
    (g V β θ W X F P U D : M.Domain) :
    image_env_l f (rankMatrixEnv M g V β θ W X F P U D) =
      rankMatrixEnv N (f g) (f V) (f β) (f θ) (f W) (f X) (f F) (f P) (f U) (f D) := by
  unfold rankMatrixEnv rankEnv
  simp only [image_env_push_l, image_witnessEnv]

/-- The matrix qualified by the numerical level assertion and the true
rank equation, with no external well-foundedness requirement. -/
def RankedEvidence (extra : Formula 1 10) (L θ W X F P U D : M.Domain) : Prop :=
  ∃ β V g : M.Domain, M.mem β θ ∧ M.IsLimitOrdinal β ∧ V_d J β V ∧
    M.mem V L ∧ M.mem g L ∧ Fn0_d V W g ∧ GraphFrameTests (M := M) V W g ∧
    Formula.satisfies (rankMatrixEnv M g V β θ W X F P U D) extra

theorem rankedWitness_iff {ρ L : M.Domain}
    (rank : V_d J ρ L) (lim : M.IsLimitOrdinal ρ)
    (ne : Nonempty {x : M.Domain // M.mem x L})
    (θ W X F P U D : (rt_model_l L ne).Domain)
    {extra : Formula 1 10} (hd : extra.IsDelta0) :
    Formula.satisfies (rankEnv (rt_model_l L ne) θ W X F P U D) (rankedWitnessFormula extra) ↔
      RankedEvidence z extra L θ.val W.val X.val F.val P.val U.val D.val := by
  have tr := v_transitive_l J rank
  have ex := rt_model_ext_l z.1 tr ne
  have fnAbs (V g : (rt_model_l L ne).Domain) :
      Fn0_d V W g ↔ Fn0_d V.val W.val g.val := by
    have h := rt_model_delta_l tr ne (fn0_delta_l (.bound 0) (.bound 1) (.bound 2))
      (triple (rt_model_l L ne) V W g)
    rw [fn0_sat_l ex,fn0_sat_l z.1] at h
    exact h
  have extraAbs (g V β : (rt_model_l L ne).Domain) :=
    (rt_model_delta_l tr ne hd (rankMatrixEnv (rt_model_l L ne) g V β θ W X F P U D)).trans
      (iff_of_eq (congrArg (fun ρ : Env M 10 => Formula.satisfies ρ extra)
        (rankMatrixEnv_image (M := rt_model_l L ne) (N := M) (fun a => a.val)
          g V β θ W X F P U D)))

  simp only [rankedWitnessFormula,Formula.satisfies_existsMem_iff,
    Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_isLimitOrdinal_iff,vr_sat_l (ZF.modelsKP z) tr ne,
    fn0_sat_l ex,graphFrameTests_sat ex]
  constructor
  · rintro ⟨β,bθ,V,g,lb,r,fn,tests,more⟩
    have cert : Vr_d L β.val V.val := r
    exact ⟨β.val,V.val,g.val,bθ,(rt_limit_l tr ne (ZF.modelsKP z) β).mp lb,
      cert.absolute_l (ZF.modelsKP z) tr V.property
        (fun A B ha sub => v_subset_mem_l J rank ha sub),
      V.property,g.property,(fnAbs V g).mp fn,
      (graphFrameTests_absolute z tr ne V W g).mp tests,(extraAbs g V β).mp more⟩
  · rintro ⟨β,V,g,bθ,lb,r,vl,gl,fn,tests,more⟩
    have bl := tr θ.val θ.property β bθ
    have br := ZF.v_ordinal_height_l z rank lb.1 bl
    obtain ⟨B,f,hB,hf,cert,_⟩ := vr_source_l z rank lim br r
    exact ⟨⟨β,bl⟩,bθ,⟨V,vl⟩,⟨g,gl⟩,(rt_limit_l tr ne (ZF.modelsKP z) ⟨β,bl⟩).mpr lb,
      ⟨B,f,hB,hf,fun t _ => cert t⟩,(fnAbs ⟨V,vl⟩ ⟨g,gl⟩).mpr fn,
      (graphFrameTests_absolute z tr ne ⟨V,vl⟩ W ⟨g,gl⟩).mpr tests,
      (extraAbs ⟨g,gl⟩ ⟨V,vl⟩ ⟨β,bl⟩).mpr more⟩

/-- Take the actual restriction of one large elementary graph on the upper
side, then use that very same elementary graph to reflect the assertion.
No second embedding, external elementary function or externally well-founded
ambient model enters this step. -/
theorem reflect_ranked_from_smap
    {ω c d R S h ν ρ L H α W θ X F P U D θ' W' X' F' P' U' D' : M.Domain}
    (hw : M.IsOmega ω)
    (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (rankH : V_d J ρ H) (limH : M.IsLimitOrdinal ρ)
    (src : Smem_d J c L R) (dst : Smem_d J d H S) (map : Smap_d J ω c d L H h)
    (rankW : V_d J α W) (limW : M.IsLimitOrdinal α)
    (above : M.mem α θ')
    (eθ : Rd_entry_d θ θ' h) (eW : Rd_entry_d W W' h)
    (eX : Rd_entry_d X X' h) (eF : Rd_entry_d F F' h)
    (eP : Rd_entry_d P P' h) (eU : Rd_entry_d U U' h) (eD : Rd_entry_d D D' h)
    {extra : Formula 1 10} (hc : extra.FreeClosed) (hd : extra.IsDelta0)
    (hi : ∀ r, (∀ a b, Rd_entry_d a b r ↔ M.mem a W ∧ Rd_entry_d a b h) →
      Formula.satisfies (rankMatrixEnv M r W α θ' W' X' F' P' U' D') extra) :
    RankedEvidence z extra L θ W X F P U D := by
  have tl := v_transitive_l J rankL
  have th := v_transitive_l J rankH
  have bd : GraphDelta0 h := fun φ bounded closed =>
    smap_delta_l J z hw tl th src dst map φ closed bounded
  have left {a b : M.Domain} (e : Rd_entry_d a b h) := map.1.1.input_mem_of_pairMember e
  have right {a b : M.Domain} (e : Rd_entry_d a b h) := map.1.1.output_mem_of_pairMember e
  let nl : Nonempty {x : M.Domain // M.mem x L} := ⟨⟨W,left eW⟩⟩
  let nh : Nonempty {x : M.Domain // M.mem x H} := ⟨⟨W',right eW⟩⟩
  have below := ZF.v_ordinal_height_l z rankH limW.1 (th θ' (right eθ) α above)
  have wh := ZF.v_mem_l J z rankW rankH below
  obtain ⟨r,rH,fn,read⟩ := graph_restriction_mem_rank z rankH limH wh (right eW)
    (tl W (left eW)) (fn0_of_function_l (ZF.modelsKP z) map.1.1) (graph_maps_members bd eW)
  have upper := (rankedWitness_iff z rankH limH nh ⟨θ',right eθ⟩ ⟨W',right eW⟩
    ⟨X',right eX⟩ ⟨F',right eF⟩ ⟨P',right eP⟩ ⟨U',right eU⟩ ⟨D',right eD⟩ hd).mpr
    ⟨α,W,r,above,limW,rankW,wh,rH,fn,
      graphFrameTests_restrict bd (fun a b ab => ((read a b).mp ab).2),hi r read⟩
  apply (rankedWitness_iff z rankL limL nl ⟨θ,left eθ⟩ ⟨W,left eW⟩ ⟨X,left eX⟩
    ⟨F,left eF⟩ ⟨P,left eP⟩ ⟨U,left eU⟩ ⟨D,left eD⟩ hd).mp
  obtainₛ e,he := ⟪∅[M]⟫
  refine (spred_source_l J z hw ⟨c,R,d,S,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩
    nl nh (rankedWitnessFormula extra) (rankedWitness_closed hc) _ _ ?_).mpr upper
  exact Fin.cases eθ (Fin.cases eW (Fin.cases eX (Fin.cases eF
    (Fin.cases eP (Fin.cases eU (Fin.cases eD (fun i => Fin.elim0 i)))))))

/-- In particular the carrier cannot be an arbitrary set paired with an
unrelated small ordinal: it is exactly V_β for a limit β < θ. -/
theorem small_finite_graph_of_smap
    {ω c d R S h ν ρ L H α W θ θ' W' : M.Domain}
    (hw : M.IsOmega ω)
    (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (rankH : V_d J ρ H) (limH : M.IsLimitOrdinal ρ)
    (src : Smem_d J c L R) (dst : Smem_d J d H S) (map : Smap_d J ω c d L H h)
    (rankW : V_d J α W) (limW : M.IsLimitOrdinal α)
    (above : M.mem α θ') (eθ : Rd_entry_d θ θ' h) (eW : Rd_entry_d W W' h) :
    ∃ β V g : M.Domain, M.mem β θ ∧ M.IsLimitOrdinal β ∧ V_d J β V ∧
      M.mem V L ∧ M.mem g L ∧ Fn0_d V W g ∧ GraphFrameTests (M := M) V W g := by
  obtain ⟨β,V,g,bθ,lb,hv,vl,gl,fn,tests,_⟩ := reflect_ranked_from_smap z hw rankL limL
    rankH limH src dst map rankW limW above eθ eW eW eW eW eW eW
    (extra := .truth) trivial .truth (fun _ _ => Formula.satisfies_truth_iff _ |>.mpr trivial)
  exact ⟨β,V,g,bθ,lb,hv,vl,gl,fn,tests⟩

end Goldberg.Internal

