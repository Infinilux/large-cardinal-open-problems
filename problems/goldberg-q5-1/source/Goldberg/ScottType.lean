import Goldberg.ScottBound
import YesMetaZFC.SetTheory.CumulativeRank

/-! Actual least Scott ranks and spectra in an arbitrary internal ZF
model. The least rank is the first α admitting an injection into Vα,
as in Goldberg §2.1. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate ScottBound / scottBound_m[𝒞] (A α) in M using I :=
  ⟪∃ V, v_sat_l(α,V) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,V)⟫

set_predicate ScottRank / scottRank_m[𝒞] (A α) in M using I :=
  ⟪ScottBound(A,α) ∧ ∀ β ∈ α, ¬ ScottBound(A,β)⟫

/-- The least Scott rank exists and is unique below any given witness. -/
theorem scottRank_exists_below (z : M.Models ZF) {A α : M.Domain}
    (input : ScottBound I A α) :
    ∃ ρ, ScottRank I A ρ ∧ (ρ = α ∨ M.mem ρ α) := by
  obtain ⟨V,hV,hI⟩ := input
  have input : ScottBound I A α := ⟨V,hV,hI⟩
  have ord := v_ordinal_l I hV
  obtainₛ a,ha := ⟪succₛ(α)⟫
  have oa := KP.successor_isOrdinal (ZF.modelsKP z) ord ha
  obtainₛ D,hD := ⟪β ∈ a | ScottBound(A,β)⟫ using I
  have αa : M.mem α a := ha.predecessor_mem
  obtain ⟨ρ,hρ,least⟩ := oa.least_eq_l z.1
    (fun x hx => ((hD x).mp hx).1) ⟨α,(hD α).mpr ⟨αa,input⟩⟩
  have ρa := ((hD ρ).mp hρ).1
  refine ⟨ρ,⟨((hD ρ).mp hρ).2,?_⟩,(least α ((hD α).mpr ⟨αa,input⟩))⟩
  intro β hβ hbound
  have βa := oa.transitive ρ ρa β hβ
  rcases least β ((hD β).mpr ⟨βa,hbound⟩) with he | hlt
  · exact KP.mem_irrefl_d (ZF.modelsKP z) ρ (he.symm ▸ hβ)
  · exact KP.mem_irrefl_d (ZF.modelsKP z) ρ ((oa.mem ρa).transitive β hβ ρ hlt)

/-- Every set admits a least Scott rank; foundational rank cover supplies
a concrete upper bound. -/
theorem scottRank_exists (z : M.Models ZF) (A : M.Domain) :
    ∃ ρ, ScottRank I A ρ := by
  obtain ⟨α,V,hV,hA⟩ := ZF.v_cover_l I z A
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection z I (v_transitive_l I hV A hA)
  obtain ⟨ρ,hρ,_⟩ := scottRank_exists_below I z ⟨V,hV,f,hf⟩
  exact ⟨ρ,hρ⟩

theorem scottRank_unique (z : M.Models ZF) {A ρ σ : M.Domain}
    (r : ScottRank I A ρ) (s : ScottRank I A σ) : ρ = σ := by
  have oρ : M.IsOrdinal ρ := by obtain ⟨_,h,_⟩ := r.1; exact v_ordinal_l I h
  have oσ : M.IsOrdinal σ := by obtain ⟨_,h,_⟩ := s.1; exact v_ordinal_l I h
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oρ oσ with eq | lt | gt
  · exact eq
  · exact (s.2 ρ lt r.1).elim
  · exact (r.2 σ gt s.1).elim

/-- The actual image of an internal injection is equinumerous to its
domain; this supplies a Scott representative without a choice function. -/
theorem low_equinumerous_of_scottBound (z : M.Models ZF) {A α V : M.Domain}
    (hV : V_d I α V) (h : ScottBound I A α) :
    ∃ Y, M.MemberSubset Y V ∧ M.Equinumerous I Y A := by
  obtain ⟨W,hW,f,hf⟩ := h
  have eq := ZF.v_unique_l I z hW hV
  subst W
  obtainₛ Y,hY := ⟪ranₛ(f)⟫ using I
  have sub : M.MemberSubset Y V := fun y hy =>
    let ⟨a,ay⟩ := (hY y).mp hy
    hf.1.output_mem_of_pairMember ay
  have fn : M.IsSetFunctionFromTo I f A Y := ⟨hf.1.1,hf.1.2.1,fun a ha => by
    obtain ⟨y,hy,ay⟩ := hf.1.2.2 a ha
    exact ⟨y,(hY y).mpr ⟨a,ay⟩,ay⟩⟩
  have bij : M.IsSetBijectionFromTo I f A Y :=
    ⟨⟨fn,hf.2⟩,fun y hy => by
      obtain ⟨a,ay⟩ := (hY y).mp hy
      exact ⟨a,hf.1.input_mem_of_pairMember ay,ay⟩⟩
  exact ⟨Y,sub,Structure.Equinumerous.symm z I ⟨f,bij⟩⟩

/-- A Scott bound below κ gives a representative in Vκ, not merely a
surjection from a low set. -/
theorem scott_small_representative (z : M.Models ZF) {A ρ κ W : M.Domain}
    (hκ : V_d I κ W) (hρ : M.mem ρ κ) (bound : ScottBound I A ρ) :
    ∃ Y, M.mem Y W ∧ M.Equinumerous I Y A := by
  obtain ⟨V,hV,hI⟩ := bound
  have bound : ScottBound I A ρ := ⟨V,hV,hI⟩
  obtain ⟨Y,sub,eq⟩ := low_equinumerous_of_scottBound I z hV bound
  exact ⟨Y,(ZF.v_unfold_l I z hκ Y).mpr ⟨ρ,V,hρ,hV,sub⟩,eq⟩

/-- The actual Scott-type family, containing exactly the equinumerous
subsets of the least possible cumulative layer. -/
set_predicate ScottType / scottType_m[𝒞] (A α T) in M using I :=
  ⟪ScottRank(A,α) ∧ ∃ V, v_sat_l(α,V) ∧
     ∀ Y, Y ∈ T ↔ Y ⊆ V ∧ Formula.satisfies_equinumerous_iff(Y,A)⟫

theorem scottType_exists (z : M.Models ZF) (A : M.Domain) :
    ∃ α T, ScottType I A α T ∧ ∃ Y, M.mem Y T := by
  obtain ⟨α,hα⟩ := scottRank_exists I z A
  obtain ⟨V,hV,_⟩ := hα.1
  obtainₛ T,hT := ⟪Y ∈ 𝒫(V) | Formula.satisfies_equinumerous_iff(Y,A)⟫ using I
  obtain ⟨Y,sub,eq⟩ := low_equinumerous_of_scottBound I z hV hα.1
  exact ⟨α,T,⟨hα,V,hV,hT⟩,Y,(hT Y).mpr ⟨sub,eq⟩⟩

/-- The rank spectrum of subsets of A exists as an internal set. Its
witnesses are the actual subsets, and all ranks are computed with the
same least-rank predicate. -/
set_predicate ScottSpectrum / scottSpectrum_m[𝒞] (A S) in M using I :=
  ⟪∀ ν, ν ∈ S ↔ ∃ B, B ⊆ A ∧ ScottRank(B,ν)⟫

theorem scottSpectrum_exists (z : M.Models ZF) (A : M.Domain) :
    ∃ S, ScottSpectrum I A S := by
  obtain ⟨α,V,hV,hA⟩ := ZF.v_cover_l I z A
  obtainₛ a,ha := ⟪succₛ(α)⟫
  obtainₛ S,hS := ⟪ν ∈ a | ∃ B, B ⊆ A ∧ ScottRank(B,ν)⟫ using I
  refine ⟨S,fun ν => ⟨fun h => ((hS ν).mp h).2,?_⟩⟩
  rintro ⟨B,sub,r⟩
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection z I
    (fun x hx => v_transitive_l I hV A hA x (sub x hx))
  obtain ⟨ρ,hρ,bound⟩ := scottRank_exists_below I z ⟨V,hV,f,hf⟩
  have eq := scottRank_unique I z r hρ
  have νa : M.mem ν a := (ha ν).mpr (bound.elim
    (fun e => .inr (fun _ => (eq.trans e) ▸ Iff.rfl))
    (fun lt => .inl (eq.symm ▸ lt)))
  exact (hS ν).mpr ⟨νa,B,sub,r⟩

/-- Scott ranks of subsets are the exact values of a single internal
surjection P(A) → S. The map is definable; no choices of representatives. -/
theorem scottSpectrum_surjection (z : M.Models ZF) {A P S : M.Domain}
    (power : M.IsPowerSetOf P A) (spec : ScottSpectrum I A S) :
    ∃ f, M.IsSetFunctionFromTo I f P S ∧ M.IsSetSurjectiveOnto I f P S ∧
      ∀ B ν, M.PairMember I B ν f ↔ M.mem B P ∧ ScottRank I B ν := by
  obtainₛ f,fn,hf := ⟪B ∈ P ↦ ν ∈ S | ScottRank(B,ν)⟫ using I
  · intro B hB
    obtain ⟨ν,r⟩ := scottRank_exists I z B
    exact ⟨ν,r⟩
  · intro B _ a b ra rb
    exact scottRank_unique I z ra rb
  · intro B ν hB r
    exact (spec ν).mpr ⟨B,(power B).mp hB,r⟩
  · refine ⟨f,fn,?_,hf⟩
    intro ν hν
    obtain ⟨B,sub,r⟩ := (spec ν).mp hν
    exact ⟨B,(power B).mpr sub,(hf B ν).mpr ⟨(power B).mpr sub,r⟩⟩

end Goldberg.Internal

