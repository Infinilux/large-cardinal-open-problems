import Goldberg.ExactQuotient

/-! The ordinary rank Berkeley hypothesis, and least bad parameters
for simultaneous closure of the quotient and its Scott representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Just the ordinary rank-Berkeley self-embeddings, on full rank
segments at every ordinal above λ; no parameters are required fixed. -/
set_predicate OrdinaryRankBerkeley / ordinaryRankBerkeley_m[𝒞] (ω lam) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(lam) ∧ ω ∈ lam ∧
    ∀ γ ∈ lam, ∀ α V, lam ∈ α → v_sat_l(α,V) →
    ∃ c R e k k', smem_sat_l(c,V,R) ∧ smap_sat_l(ω,c,c,V,V,e) ∧
      γ ∈ k ∧ k ∈ lam ∧ rd_entry0_sat_l(k,k',e) ∧ k ∈ k' ∧
      Formula.satisfies_isOrdinal_iff(k) ∧ ∀ t ∈ k, rd_entry0_sat_l(t,t,e)⟫

set_predicate QuotientScottAt / quotientScottAt_m[𝒞] (ω lam γ V Q T) in M using I :=
  ⟪∃ c R e k k', smem_sat_l(c,V,R) ∧ smap_sat_l(ω,c,c,V,V,e) ∧
    γ ∈ k ∧ k ∈ lam ∧ rd_entry0_sat_l(k,k',e) ∧ k ∈ k' ∧
    Formula.satisfies_isOrdinal_iff(k) ∧ (∀ t ∈ k, rd_entry0_sat_l(t,t,e)) ∧
    rd_entry0_sat_l(Q,Q,e) ∧ (∀ q ∈ Q, rd_entry0_sat_l(q,q,e)) ∧ rd_entry0_sat_l(T,T,e) ∧
    ∀ Y ∈ T, ∃ Y', rd_entry0_sat_l(Y,Y',e) ∧ GraphFull(Y,Y',e)⟫

set_predicate QuotientBad / quotientBad_m[𝒞] (ω lam δ α γ) in M using I :=
  ⟪OrdinaryRankBerkeley(ω,lam) ∧ ω ∈ δ ∧ Formula.satisfies_isRegularCardinal_iff(δ) ∧
    Formula.satisfies_isLimitOrdinal_iff(α) ∧ lam ∈ α ∧ γ ∈ lam ∧
    ∃ P F Q ρ T V, ExactQuotient(ω,δ,P,F,Q) ∧ ScottType(Q,ρ,T) ∧
      v_sat_l(α,V) ∧ Q ∈ V ∧ T ∈ V ∧ ¬ QuotientScottAt(ω,lam,γ,V,Q,T)⟫

set_predicate LeastQuotientBad / leastQuotientBad_m[𝒞] (ω lam δ α γ) in M using I :=
  ⟪QuotientBad(ω,lam,δ,α,γ) ∧
    (∀ l ∈ lam, ¬ ∃ d a g, QuotientBad(ω,l,d,a,g)) ∧
    (∀ d ∈ δ, ¬ ∃ a g, QuotientBad(ω,lam,d,a,g)) ∧
    (∀ a ∈ α, ¬ ∃ g, QuotientBad(ω,lam,δ,a,g)) ∧
    ∀ g ∈ γ, ¬ QuotientBad(ω,lam,δ,α,g)⟫

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

include z in
private theorem least_bounded {p : M.Domain → Prop} {a : M.Domain}
    (oa : M.IsOrdinal a) (pa : p a)
    (sep : ∀ u, ∃ S, ∀ x, M.mem x S ↔ M.mem x u ∧ p x) :
    ∃ b, p b ∧ ∀ x, M.mem x b → ¬ p x := by
  obtainₛ u,hu := ⟪succₛ(a)⟫
  have ou := KP.successor_isOrdinal (ZF.modelsKP z) oa hu
  obtain ⟨S,hS⟩ := sep u
  obtain ⟨b,hb,min⟩ := ou.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
    ⟨a,(hS a).mpr ⟨hu.predecessor_mem,pa⟩⟩
  obtain ⟨bu,pb⟩ := (hS b).mp hb
  refine ⟨b,pb,fun x xb px => ?_⟩
  rcases min x ((hS x).mpr ⟨ou.transitive b bu x xb,px⟩) with eq | bx
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b (eq.symm ▸ xb)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) b ((ou.mem bu).transitive x xb b bx)

theorem leastQuotientBad_exists {ω : M.Domain} (h : ∃ l d a g, QuotientBad J ω l d a g) :
    ∃ l d a g, LeastQuotientBad J ω l d a g := by
  obtain ⟨l₀,d₀,a₀,g₀,h₀⟩ := h
  obtain ⟨l,⟨d₁,a₁,g₁,h₁⟩,ml⟩ := least_bounded z h₀.1.1
    (show ∃ d a g, QuotientBad J ω l₀ d a g from ⟨d₀,a₀,g₀,h₀⟩) (fun u => by
      obtainₛ S,hS := ⟪l ∈ u | ∃ d a g, QuotientBad(ω,l,d,a,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨d,⟨a₂,g₂,h₂⟩,md⟩ := least_bounded z h₁.2.2.1.isCardinal.1
    (show ∃ a g, QuotientBad J ω l d₁ a g from ⟨a₁,g₁,h₁⟩) (fun u => by
      obtainₛ S,hS := ⟪d ∈ u | ∃ a g, QuotientBad(ω,l,d,a,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨a,⟨g₃,h₃⟩,ma⟩ := least_bounded z h₂.2.2.2.1.1
    (show ∃ g, QuotientBad J ω l d a₂ g from ⟨g₂,h₂⟩) (fun u => by
      obtainₛ S,hS := ⟪a ∈ u | ∃ g, QuotientBad(ω,l,d,a,g)⟫ using J
      exact ⟨S,hS⟩)
  obtain ⟨g,hg,mg⟩ := least_bounded z (h₃.1.1.mem h₃.2.2.2.2.2.1) h₃ (fun u => by
    obtainₛ S,hS := ⟪g ∈ u | QuotientBad(ω,l,d,a,g)⟫ using J
    exact ⟨S,hS⟩)
  exact ⟨l,d,a,g,hg,ml,md,ma,mg⟩

include z in
private theorem minima_equal {p : M.Domain → Prop} {a b : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (pa : p a) (pb : p b)
    (ma : ∀ x, M.mem x a → ¬ p x) (mb : ∀ x, M.mem x b → ¬ p x) : a = b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oa ob with e | ab | ba
  · exact e
  · exact (mb a ab pa).elim
  · exact (ma b ba pb).elim

theorem leastQuotientBad_unique {ω l d a g L D A G : M.Domain}
    (h : LeastQuotientBad J ω l d a g) (t : LeastQuotientBad J ω L D A G) :
    l = L ∧ d = D ∧ a = A ∧ g = G := by
  obtain ⟨b,ml,md,ma,mg⟩ := h
  obtain ⟨B,mL,mD,mA,mG⟩ := t
  obtain rfl := minima_equal z b.1.1 B.1.1 ⟨d,a,g,b⟩ ⟨D,A,G,B⟩ ml mL
  obtain rfl := minima_equal z b.2.2.1.isCardinal.1 B.2.2.1.isCardinal.1 ⟨a,g,b⟩ ⟨A,G,B⟩ md mD
  obtain rfl := minima_equal z b.2.2.2.1.1 B.2.2.2.1.1 ⟨g,b⟩ ⟨G,B⟩ ma mA
  exact ⟨rfl,rfl,rfl,minima_equal z (b.1.1.mem b.2.2.2.2.2.1)
    (B.1.1.mem B.2.2.2.2.2.1) b B mg mG⟩

end Goldberg.Internal