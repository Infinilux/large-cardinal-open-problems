import Goldberg.FixedOrdinals

/-! The unique actual filter quotient is first-order definable from
ω and δ. A high self-map fixing those two parameters fixes the quotient
pointwise, not just its isomorphism type. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Presented / presented_m[𝒞] (ω δ X S F) in M using I :=
  ⟪(∀ x, x ∈ X ↔ x ⊆ δ ∧ Formula.satisfies_equinumerous_iff(x,ω)) ∧
    (∀ B, B ∈ S ↔ ∃ C, OmegaClub(ω,δ,C) ∧ ∀ x, x ∈ B ↔ x ∈ X ∧ x ⊆ C) ∧
    IsFilter_d(X,F) ∧ S ⊆ F ∧ ∀ G, IsFilter_d(X,G) → S ⊆ G → F ⊆ G⟫

set_predicate ExactQuotient / exactQuotient_m[𝒞] (ω δ P F Q) in M using I :=
  ⟪∃ X S, Presented(ω,δ,X,S,F) ∧ (∀ A, A ∈ P ↔ A ⊆ X) ∧ FilterQuotient(P,F,Q)⟫

theorem presented_iff {ω δ X S F : M.Domain} :
    Presented I ω δ X S F ↔ Presentation I ω δ X S F :=
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun p => ⟨p.space,p.base,p.filter,p.contains,p.least⟩⟩

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

include z in
theorem exactQuotient_unique {ω δ P F Q P' F' Q' : M.Domain}
    (h : ExactQuotient I ω δ P F Q) (h' : ExactQuotient I ω δ P' F' Q') :
    P = P' ∧ F = F' ∧ Q = Q' := by
  obtain ⟨X,S,h,p,q⟩ := h
  obtain ⟨X',S',h',p',q'⟩ := h'
  have a := (presented_iff I).mp h
  have b := (presented_iff I).mp h'
  obtain rfl := z.1.eq_of_same_members X' X (fun t => (b.space t).trans (a.space t).symm)
  obtain rfl := z.1.eq_of_same_members S' S (fun t => (b.base t).trans (a.base t).symm)
  obtain rfl := z.1.eq_of_same_members P' P (fun t => (p' t).trans (p t).symm)
  obtain rfl := z.1.eq_of_same_members F' F (fun t => ⟨b.least F a.filter a.contains t,a.least F' b.filter b.contains t⟩)
  exact ⟨rfl,rfl,filterQuotient_unique z q q'⟩

include z in
theorem exactQuotient_exists (ω δ : M.Domain) : ∃ P F Q, ExactQuotient I ω δ P F Q := by
  obtain ⟨X,S,F,p⟩ := present I z ω δ
  obtainₛ P,hP := ⟪𝒫(X)⟫
  obtain ⟨Q,hQ⟩ := filterQuotient_exists z P F
  exact ⟨P,F,Q,X,S,(presented_iff I).mpr p,hP,hQ⟩

noncomputable abbrev exactQuotientFormula : Formula 1 5 :=
  exactQuotient_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

theorem exactQuotientFormula_closed : exactQuotientFormula.FreeClosed :=
  exactQuotient_m_freeClosed kpair_convention_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    rfl rfl rfl rfl rfl

/-- At a height reflecting one specified formula, fixing ω, its indices
and δ suffices. No map invariance for P, F, Q or a club is assumed. -/
theorem exactQuotient_pointwise_fixed {ω δ P F Q α V c R e : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V R) (map : Smap_d J ω c c V V e)
    (w : Rd_entry_d ω ω e) (fixed : ∀ n, M.mem n ω → Rd_entry_d n n e)
    (de : Rd_entry_d δ δ e) (h : ExactQuotient J ω δ P F Q)
    (pV : M.mem P V) (fV : M.mem F V) (qV : M.mem Q V)
    (ref : Lr_reflect_d (exactQuotientFormula : Formula 1 5) V) :
    Rd_entry_d Q Q e ∧ ∀ q, M.mem q Q → Rd_entry_d q q e := by
  obtain ⟨P',_,pe⟩ := map.1.1.2.2 P pV
  obtain ⟨F',_,fe⟩ := map.1.1.2.2 F fV
  obtain ⟨Q',_,qe⟩ := map.1.1.2.2 Q qV
  let ρ (p f q : M.Domain) : Env M 5 :=
    ⟨Fin.cases ω (Fin.cases δ (Fin.cases p (Fin.cases f (fun _ => q)))),fun _ => ω⟩
  have move := graph_reflected_transfer z hw (v_transitive_l J hv) src map exactQuotientFormula
    exactQuotientFormula_closed ref (ρ P F Q) (ρ P' F' Q')
    (Fin.cases w (Fin.cases de (Fin.cases pe (Fin.cases fe (fun _ => qe)))))
  rw [exactQuotient_sat_l J z.1,exactQuotient_sat_l J z.1] at move
  obtain ⟨rfl,rfl,rfl⟩ := exactQuotient_unique J z h (move.mp h)
  obtain ⟨X,S,p,pow,quot⟩ := h
  obtain ⟨C,club,cf⟩ := fixedOrdinals_omegaClub z hw wd reg hv lim src map w fixed de
  exact ⟨qe,quotient_members_fixed_of_club z hw hv lim src map w fixed ((presented_iff J).mp p)
    pow quot pe fe qe club (fun t ht => ((cf t).mp ht).2)⟩

end Goldberg.Internal