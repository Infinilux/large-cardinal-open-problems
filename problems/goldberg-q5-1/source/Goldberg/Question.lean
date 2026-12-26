import YesMetaZFC.SetTheory.Ord.Natural
import Goldberg.RankMap
import YesMetaZFC.SetTheory.Card.Properties.Basic

/- The precise generating family, in the language of a YesMetaZFC structure.
The countable sets used here are countably infinite. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate OmegaClub / omegaClub_m[𝒞] (ω δ C) in M using I :=
  ⟪C ⊆ δ ∧ (∀ a ∈ δ, ∃ b ∈ C, a ∈ b) ∧
    ∀ a ∈ δ, Formula.satisfies_hasCofinalOrdinalSequence_iff(ω, a) →
      (∀ b ∈ a, ∃ c ∈ a, b ∈ c ∧ c ∈ C) → a ∈ C⟫

def Samples (M : Structure.{u}) (X C B : M.Domain) :=
  ∀ x, M.mem x B ↔ M.mem x X ∧ M.MemberSubset x C

structure Presentation (ω δ X S F : M.Domain) : Prop where
  space : ∀ x, M.mem x X ↔ M.MemberSubset x δ ∧ M.Equinumerous I x ω
  base : ∀ B, M.mem B S ↔ ∃ C, OmegaClub I ω δ C ∧ Samples M X C B
  filter : IsFilter_d (ℳ := M) X F
  contains : M.MemberSubset S F
  least : ∀ G, IsFilter_d (ℳ := M) X G → M.MemberSubset S G → M.MemberSubset F G

/-- Separation builds the space and family. The library constructs the least
internal filter containing this family, without a choice of representatives. -/
theorem present (z : M.Models ZF) (ω δ : M.Domain) :
    ∃ X S F, Presentation I ω δ X S F := by
  obtainₛ X, hx := ⟪x ∈ 𝒫(δ) | Formula.satisfies_equinumerous_iff(x, ω)⟫ using I
  obtainₛ S, hs := ⟪B ∈ 𝒫(X) | ∃ C, OmegaClub(ω, δ, C) ∧
    ∀ x, x ∈ B ↔ x ∈ X ∧ x ⊆ C⟫ using I
  obtain ⟨F,hf,sub,least⟩ := generated_exists_d z X S (fun B hb => ((hs B).mp hb).1)
  refine ⟨X,S,F,hx,?_,hf,sub,least⟩
  intro B
  refine ⟨fun h => ((hs B).mp h).2,?_⟩
  rintro ⟨C,hc,e⟩
  exact (hs B).mpr ⟨fun x h => ((e x).mp h).1,C,hc,e⟩

/-- Outstanding input from §§1–3. Properness is explicit so that the
positivity statement cannot hold vacuously for an improper filter. -/
def ReflectionAt (ω δ : M.Domain) :=
  ∀ X S F, Presentation I ω δ X S F →
    Proper_d (ℳ := M) F ∧ ∃ Y E C K, OmegaClub I ω δ C ∧ Samples M X C K ∧
      Nonempty (RankMap M Y E X F K)

def AnswerAt (ω δ : M.Domain) :=
  ∃ X S F, Presentation I ω δ X S F ∧ Proper_d (ℳ := M) F ∧ Atomic M X F

theorem answer_at (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P) {ω δ : M.Domain}
    (input : ReflectionAt I ω δ) : AnswerAt I ω δ := by
  obtain ⟨X,S,F,d⟩ := present I z ω δ
  obtain ⟨proper,Y,E,C,K,hc,k,⟨p⟩⟩ := input X S F d
  have hk := d.contains K ((d.base K).mpr ⟨C,hc,k⟩)
  exact ⟨X,S,F,d,proper,p.atomic z d.filter hk em⟩

/-- A conditional form of Question 5.1. In particular, the existence of
reflection data for one regular cardinal is a hypothesis here. -/
theorem question_of_reflection (z : M.Models ZF) (em : ∀ P : Prop, P ∨ ¬P)
    (input : ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧
      ReflectionAt I ω δ) :
    ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal I δ ∧ AnswerAt I ω δ := by
  obtain ⟨ω,δ,hw,lt,reg,h⟩ := input
  exact ⟨ω,δ,hw,lt,reg,answer_at I z em h⟩

end Goldberg.Internal
