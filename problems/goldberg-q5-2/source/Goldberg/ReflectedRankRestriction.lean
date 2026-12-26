import Goldberg.NativeRestriction
import YesMetaZFC.SetTheory.CumulativeOmega

/-! Assemble rank restriction under a finite bundle of reflected formulas.
The source and target membership codes and target rank are constructed. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

noncomputable abbrev satFormula : Formula 1 4 :=
  satisfies_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
noncomputable abbrev smemFormula : Formula 1 3 :=
  smem_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2)
noncomputable abbrev rankFormula : Formula 1 2 :=
  v_m kpair_convention_l (.bound 0) (.bound 1)

/-- The internal membership structure of an inner nonempty set can
be constructed entirely inside any containing limit rank. -/
theorem smem_inside_limit {α V X : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (hX : M.mem X V) (hne : ∃ x, M.mem x X) :
    ∃ c R, M.mem c V ∧ M.mem R V ∧ Smem_d J c X R := by
  obtain ⟨c,R,mdl,rel⟩ := smdl_membership_l J z hne
  have hr : M.mem R V := v_relation_mem_l J hv lim hX (fun p hp => by
    obtain ⟨a,b,pair⟩ := mdl.2.2.1 p hp
    have h := (rel a b).mp ⟨p,pair,hp⟩
    exact ⟨a,h.1,b,h.2.1,pair⟩)
  exact ⟨c,R,ZF.v_kpair_mem_l z lim hv hX hr mdl.1,hr,mdl,rel⟩

/-- The finite three-formula bundle (rank, membership structure,
satisfaction) can be realized at an arbitrarily high limit rank. -/
theorem reflected_rank_for_restriction (A : M.Domain) :
    ∃ α V, V_d J α V ∧ M.IsLimitOrdinal α ∧ M.mem A V ∧
      Lr_reflect_d (satFormula : Formula 1 4) V ∧
      Lr_reflect_d (smemFormula : Formula 1 3) V ∧
      Lr_reflect_d (rankFormula : Formula 1 2) V := by
  let qs : Lr_formula := ⟨4, satFormula, by decide⟩
  let qm : Lr_formula := ⟨3, smemFormula, by decide⟩
  let qr : Lr_formula := ⟨2, rankFormula, by decide⟩
  obtain ⟨α,V,hV,lim,hA,ref⟩ := ZF.lr_finite_l J z [qs,qm,qr] A
  exact ⟨α,V,hV,lim,hA,ref qs (by simp),ref qm (by simp),ref qr (by simp)⟩

/-- Restrict a high reflecting rank self-embedding to an actual inner
rank Vν. The target is its true cumulative image V_(eν), rather
than an assumed external target. -/
theorem restrict_rank_of_reflected_satisfaction
    {ω α V c R g k k' ν X ν' Y : M.Domain}
    (hw : M.IsOmega ω) (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V g)
    (crit : Rd_entry_d k k' g) (klim : M.IsLimitOrdinal k)
    (ωk : M.mem ω k) (fixed : ∀ x, M.mem x k → Rd_entry_d x x g)
    (rank : V_d J ν X) (xne : ∃ x, M.mem x X)
    (nedge : Rd_entry_d ν ν' g) (xedge : Rd_entry_d X Y g)
    (rs : Lr_reflect_d (satFormula : Formula 1 4) V)
    (rm : Lr_reflect_d (smemFormula : Formula 1 3) V)
    (rr : Lr_reflect_d (rankFormula : Formula 1 2) V) :
    ∃ c₀ d₀ R₀ T₀ j, V_d J ν' Y ∧
      Smem_d J c₀ X R₀ ∧ Smem_d J d₀ Y T₀ ∧ Smap_d J ω c₀ d₀ X Y j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Rd_entry_d x y g := by
  have tr := v_transitive_l J hv
  obtain ⟨C,codes,codefix⟩ := formula_codes_fixed z hw hv lim src map crit klim ωk fixed
  obtain ⟨c₀,R₀,hc₀,hR₀,m₀⟩ := smem_inside_limit z hv lim (map.1.1.input_mem_of_pairMember xedge) xne
  obtain ⟨d₀,_,c0d0⟩ := map.1.1.2.2 c₀ hc₀
  obtain ⟨T₀,_,R0T0⟩ := map.1.1.2.2 R₀ hR₀
  have transfer := graph_reflected_transfer z hw tr src map smemFormula (by decide) rm
    (triple M c₀ X R₀) (triple M d₀ Y T₀) (Fin.cases c0d0 (Fin.cases xedge (Fin.cases R0T0 (fun i => Fin.elim0 i))))
  rw [smem_sat_l J,smem_sat_l J] at transfer
  have m₁ := transfer.mp m₀
  let ρ : Env M 2 := ⟨Fin.cases ν (fun _ => X),fun _ => ν⟩
  let η : Env M 2 := ⟨Fin.cases ν' (fun _ => Y),fun _ => ν'⟩
  have vr := graph_reflected_transfer z hw tr src map rankFormula (by decide) rr ρ η
    (Fin.cases nedge (fun _ => xedge))
  rw [v_sat_l J z.1,v_sat_l J z.1] at vr
  obtain ⟨j,jmap,read⟩ := restrict_of_reflected_satisfaction z hw hv lim src map
    (fixed ω ωk) xedge c0d0 codes codefix rs
  exact ⟨c₀,d₀,R₀,T₀,j,vr.mp rank,m₀,m₁,jmap,read⟩

/-- A least moved ordinal above zero is a limit ordinal: successor
would be fixed from its fixed predecessor by bounded elementarity. -/
theorem critical_limit
    {ω c V R g k k' : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet V) (src : Smem_d J c V R)
    (map : Smap_d J ω c c V V g) (ok : M.IsOrdinal k)
    (ne : ∃ x, M.mem x k) (crit : Rd_entry_d k k' g) (moved : M.mem k k')
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g) : M.IsLimitOrdinal k := by
  refine ⟨ok,ne,fun b hb => ?_⟩
  obtainₛ s,hs := ⟪succₛ(b)⟫
  have os := KP.successor_isOrdinal (ZF.modelsKP z) (ok.mem hb) hs
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) os ok with eq | lt | gt
  · subst s
    have transfer := smap_delta_l J z hw tr tr src src map
      (KP.succ0_m (.bound 0 : Term 2) (.bound 1)) (by decide) (KP.succ0_delta_l ..)
      ⟨Fin.cases k (fun _ => b),fun _ => b⟩
      ⟨Fin.cases k' (fun _ => b),fun _ => b⟩ (Fin.cases crit (fun _ => fixed b hb))
    rw [KP.succ0_sat_l z.1,KP.succ0_sat_l z.1] at transfer
    have e := Structure.SuccessorOf.eq z.1 (transfer.mp hs) hs
    exact (ok.wellOrder.linear.irrefl k (e ▸ moved) (e ▸ moved)).elim
  · exact ⟨s,lt,hs.predecessor_mem⟩
  · rcases (hs k).mp gt with kb | ke
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) k (ok.transitive b hb k kb)).elim
    · have eq := z.1.eq_of_same_members k b ke
      exact (KP.mem_irrefl_d (ZF.modelsKP z) k (eq.symm ▸ hb)).elim

end Goldberg.Internal

