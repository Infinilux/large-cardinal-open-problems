import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.Model.SetTheory.Reflection.RankLargest

/-! Critical index facts for native predicate-preserving embeddings of
V_(lam+1). These are necessary because a successor-indexed chain is trivially
compact and would not suffice for the reverse argument. -/
namespace UltraNative
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem critical_moves_up (Z : M.Models ZF) {ω X B j μ k : M.Domain}
    (emb : Spred_emb_d I ω X B X B j)
    (hc : Wd_crit_d I X j μ k) : M.mem μ k := by
  obtain ⟨c,R,d,S,hX,hY,hj⟩ := emb
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hc.ordinal hc.ordinal_image with he|h|h
  · exact (hc.moved he).elim
  · exact h
  · exact (hc.moved (hj.1.2 μ k k hc.image (hc.fixed k h))).elim

theorem critical_limit (Z : M.Models ZF) {ω X B j μ k : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (emb : Spred_emb_d I ω X B X B j)
    (hc : Wd_crit_d I X j μ k) : M.IsLimitOrdinal μ := by
  classical
  have hw := ed_critical_omega_l I Z hω emb hX hX hc
  refine ⟨hc.ordinal,⟨ω,hw⟩,?_⟩
  intro a ha
  apply Classical.byContradiction
  intro hno
  have hs : M.SuccessorOf μ a := by
    intro x
    refine ⟨?_,?_⟩
    · intro hx
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hc.ordinal.mem hx) (hc.ordinal.mem ha) with he|h|h
      · exact Or.inr (he ▸ fun _ => Iff.rfl)
      · exact Or.inl h
      · exact (hno ⟨x,hx,h⟩).elim
    · rintro (h|h)
      · exact hc.ordinal.transitive a ha x h
      · exact (Z.1.eq_of_same_members x a h).symm ▸ ha
  have tr := spred_delta_l I Z hω emb hX hX (n := 2)
    (KP.succ0_m (.bound 1) (.bound 0)) (KP.succ0_m_freeClosed _ _ rfl rfl)
    (KP.succ0_delta_l ..)
    ⟨Fin.cases a (fun _ => μ),fun _ => a⟩ ⟨Fin.cases a (fun _ => k),fun _ => a⟩
    (Fin.cases (hc.fixed a ha) (fun _ => hc.image))
  simp only [KP.succ0_sat_l Z.1] at tr
  exact hc.moved (Structure.SuccessorOf.eq Z.1 hs (tr.mp hs))

/-- The largest ordinal of the rank is fixed under every such embedding,
even when the extra predicate is not the membership relation. -/
theorem top_ordinal_fixed (Z : M.Models ZF) {ω lam ν X B j : M.Domain}
    (hω : M.IsOmega ω) (hlam : M.IsOrdinal lam)
    (hν : M.SuccessorOf ν lam) (hV : V_d I ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d I ω X B X B j) : M.PairMember I lam lam j := by
  obtain ⟨c,R,d,S,hX,hY,hj⟩ := emb
  let I₀ := kp_pair_l (ZF.modelsKP Z)
  have hV₀ : V_d I₀ ν X := (v_pairing_l I I₀ Z).mp hV
  obtain ⟨U,hU⟩ := ZF.v_exists_l I₀ Z hlam
  have hlamX := ZF.v_ordinal_mem_l I Z hV hν.predecessor_mem
  obtain ⟨k,hkX,hk⟩ := hj.1.1.2.2 lam hlamX
  let nc : Nonempty {a : M.Domain // M.mem a X} := ⟨⟨ω,hωX⟩⟩
  let l : (rt_model_l X nc).Domain := ⟨lam,hlamX⟩
  let r : (rt_model_l X nc).Domain := ⟨k,hkX⟩
  have h := spred_source_l I Z hω ⟨c,R,d,S,hX,hY,hj⟩ nc nc
    (sv_max_m (.bound 0 : Term 1)) (sv_max_m_freeClosed _ rfl)
    ⟨fun _ => l,fun _ => l⟩ ⟨fun _ => r,fun _ => r⟩ (fun _ => hk)
  simp only [sv_max_sat_l] at h
  have hmax : Sv_max_d l := (sv_max_rank_l I₀ Z hU hV₀ hν hωX l).mpr rfl
  have ek := (sv_max_rank_l I₀ Z hU hV₀ hν hωX r).mp (h.mp hmax)
  exact ek ▸ hk

theorem critical_index_data (Z : M.Models ZF) {ω lam ν X B j μ k : M.Domain}
    (hω : M.IsOmega ω) (hlam : M.IsOrdinal lam) (hν : M.SuccessorOf ν lam)
    (hV : V_d I ν X) (hωX : M.mem ω X)
    (emb : Spred_emb_d I ω X B X B j)
    (hc : Wd_crit_d I X j μ k) (hμ : M.mem μ lam) :
    M.mem ω μ ∧ M.IsLimitOrdinal μ ∧ M.mem μ k ∧ M.mem k lam := by
  have ht := v_transitive_l I hV
  have jl := top_ordinal_fixed I Z hω hlam hν hV hωX emb
  exact ⟨ed_critical_omega_l I Z hω emb ht ht hc,critical_limit I Z hω ht emb hc,
    critical_moves_up I Z emb hc,(ed_member_l I Z hω emb ht ht hc.image jl).mp hμ⟩

#print axioms critical_index_data
end UltraNative
