import Goldberg.ScottTransfer
import YesMetaZFC.Model.SetTheory.Reflection.RankAbsolute
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! Absoluteness of the least Scott rank in every limit rank segment.
The formula uses the checked relative cumulative history and the bounded
injection formula, so the source need not be a model of KP or ZF. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable def localScottBound_m {n : Nat} (A α : Term n) : Formula 1 n :=
  .existsE (.conj (v_sigma_m α.weaken .newest)
    (.existsE (co_inj0_m A.weaken.weaken (.bound 1) .newest)))

noncomputable def localScottRank_m {n : Nat} (A α : Term n) : Formula 1 n :=
  .conj (localScottBound_m A α) (Formula.forallMem α (.neg (localScottBound_m A.weaken .newest)))

/-- Read the two witnesses (a layer and an injection) of the relative
rank formula as actual sets of the ambient ZF model. -/
theorem localScottBound_iff {δ X : M.Domain}
    (hx : V_d J δ X) (lim : M.IsLimitOrdinal δ)
    (nx : Nonempty {x : M.Domain // M.mem x X})
    {n : Nat} (ρ : Env (rt_model_l X nx) n) (A α : Term n) :
    Formula.satisfies ρ (localScottBound_m A α) ↔ ScottBound J (A.eval ρ).val (α.eval ρ).val := by
  have tx := v_transitive_l J hx
  have read (η : Env (rt_model_l X nx) (n+2)) :
      Formula.satisfies η (co_inj0_m A.weaken.weaken (.bound 1) .newest) ↔
        M.IsSetInjectionFromTo J (η.bound 0).val (A.weaken.weaken.eval η).val (η.bound 1).val := by
    have h := (rt_model_delta_l tx nx (co_inj0_delta_l A.weaken.weaken (.bound 1) .newest) η).trans
      ((co_inj0_sat_l z.1 ..).trans (co_inj0_iff_l (ZF.modelsKP z)))
    cases A <;> exact h
  simp only [localScottBound_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    vr_sat_l (ZF.modelsKP z) tx nx,read,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  constructor
  · rintro ⟨U,rank,f,inj⟩
    exact ⟨U.val,rank.absolute_l (ZF.modelsKP z) tx U.property
      (fun B C hB sub => v_subset_mem_l J hx hB sub),f.val,inj⟩
  · rintro ⟨U,rank,f,inj⟩
    have ar := ZF.v_ordinal_height_l z hx (v_ordinal_l J rank) (α.eval ρ).property
    have uX := ZF.v_mem_l J z rank hx ar
    obtain ⟨B,F,hB,hF,cert,_⟩ := vr_source_l z hx lim ar rank
    obtain ⟨R,hR,aR,uR⟩ := v_joint_bound_l J hx (A.eval ρ).property uX
    have fX : M.mem f X := v_relation_mem_l J hx lim hR (fun t ht => by
      obtain ⟨x,y,xy⟩ := inj.1.1.1 t ht
      have e : M.PairMember J x y f := ⟨t,xy,ht⟩
      exact ⟨x,aR x (inj.1.input_mem_of_pairMember e),
        y,uR y (inj.1.output_mem_of_pairMember e),xy⟩)
    exact ⟨⟨U,uX⟩,⟨B,F,hB,hF,fun t _ => cert t⟩,⟨f,fX⟩,inj⟩

/-- Leastness is also absolute: transitivity includes every ordinal
predecessor, and the bound formula was just shown absolute on each. -/
theorem localScottRank_iff {δ X : M.Domain}
    (hx : V_d J δ X) (lim : M.IsLimitOrdinal δ)
    (nx : Nonempty {x : M.Domain // M.mem x X})
    {n : Nat} (ρ : Env (rt_model_l X nx) n) (A α : Term n) :
    Formula.satisfies ρ (localScottRank_m A α) ↔ ScottRank J (A.eval ρ).val (α.eval ρ).val := by
  simp only [localScottRank_m,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_neg_iff,localScottBound_iff z hx lim nx,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  constructor
  · rintro ⟨bound,least⟩
    exact ⟨bound,fun β hβ => least ⟨β,v_transitive_l J hx _ (α.eval ρ).property β hβ⟩ hβ⟩
  · rintro ⟨bound,least⟩
    exact ⟨bound,fun β hβ => least β.val hβ⟩

/-- The comparison of actual Scott ranks under arbitrary elementary
limit-rank embeddings, with no assumed preservation of Scott ranks. -/
theorem scottRank_map
    {ω c d α δ V W R T g A A' ν ν' : M.Domain}
    (hω : M.IsOmega ω) (hv : V_d J α V) (hw : V_d J δ W)
    (lv : M.IsLimitOrdinal α) (lw : M.IsLimitOrdinal δ)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W g)
    (a : Rd_entry_d A A' g) (r : Rd_entry_d ν ν' g) :
    ScottRank J A ν ↔ ScottRank J A' ν' := by
  let vn : Nonempty {x : M.Domain // M.mem x V} := ⟨⟨A,map.1.1.input_mem_of_pairMember a⟩⟩
  let wn : Nonempty {x : M.Domain // M.mem x W} := ⟨⟨A',map.1.1.output_mem_of_pairMember a⟩⟩
  let ρ : Env (rt_model_l V vn) 2 :=
    ⟨Fin.cases ⟨A,map.1.1.input_mem_of_pairMember a⟩
      (fun _ => ⟨ν,map.1.1.input_mem_of_pairMember r⟩),fun _ => ⟨A,map.1.1.input_mem_of_pairMember a⟩⟩
  let η : Env (rt_model_l W wn) 2 :=
    ⟨Fin.cases ⟨A',map.1.1.output_mem_of_pairMember a⟩
      (fun _ => ⟨ν',map.1.1.output_mem_of_pairMember r⟩),fun _ => ⟨A',map.1.1.output_mem_of_pairMember a⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have transfer := spred_source_l J z hω ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩ vn wn
    (localScottRank_m (.bound 0) (.bound 1))
    (by decide) ρ η
    (Fin.cases a (fun _ => r))
  exact (localScottRank_iff z hv lv vn ρ (.bound 0) (.bound 1)).symm.trans
    (transfer.trans (localScottRank_iff z hw lw wn η (.bound 0) (.bound 1)))

end Goldberg.Internal

