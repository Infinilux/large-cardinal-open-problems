import KYSyntacticSuccessorSmallness
import KYOriginal33LiftCut
import KYPortableCheckOmega

/-! Recover the uncountable initial ordinal of the original symmetric
model without presuming preservation of cardinals by forcing. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel ZFSyntax
open PriorEastonStages (bijAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)

theorem codedOrdinal_of_exact_members (S : B → B → Prop) (c : A → B)
    (cover : ∀ a x, S x (c a) ↔ ∃ b, R b a ∧ x=c b)
    {K : A} (hK : CodedOrdinal R K) : CodedOrdinal S (c K) := by
  constructor
  · intro x y hxy hy
    obtain ⟨b,hb,rfl⟩ := (cover K y).1 hy
    obtain ⟨a,ha,rfl⟩ := (cover b x).1 hxy
    exact (cover K _).2 ⟨a,hK.1 a b ha hb,rfl⟩
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := (cover K x).1 hx
    obtain ⟨b,hb,rfl⟩ := (cover K y).1 hy
    rcases hK.2 a b ha hb with eq|hab|hba
    · exact .inl (congrArg c eq)
    · exact .inr (.inl ((cover b _).2 ⟨a,hab,rfl⟩))
    · exact .inr (.inr ((cover a _).2 ⟨b,hba,rfl⟩))

theorem initial_of_owned_critical_cut
    (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension S R) (j : A → B)
    (elem : Elementary R S j) {κ : A} (hκ : CodedOrdinal R κ) {σ : B} (inside : S σ (j κ))
    (cut : ∀ y, S y σ ↔ ∃ x, R x κ ∧ y=j x)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a)) :
    CodedInitial R M κ := by
  obtain ⟨fix,hσ,_⟩ := owned_lift_fixes_literal_cut R M S N E j elem hκ inside cut images
  refine ⟨hκ,?_⟩
  intro β hβ
  rintro ⟨F,hF⟩
  let ρ : Fin 3 → A := ![F,β,κ]
  have hJ : CodedBijection S N (j β) (j κ) (j F) :=
    (realize_bijAt_internal S N 0 1 2 (j ∘ ρ)).1
      ((elem (bijAt (0 : Fin 3) 1 2) ρ).2 ((realize_bijAt_internal R M 0 1 2 ρ).2 hF))
  obtain ⟨y,hy,hyσ⟩ := hJ.onto σ inside
  have hyβ : R (E.map y) β := (fix β hβ) ▸ (E.mem_iff y (j β)).2 hy
  have hyκ : R (E.map y) κ := hκ.1 _ _ hyβ hβ
  have ey : j (E.map y)=y := E.map.injective (fix _ hyκ)
  obtain ⟨z,hz,hFz⟩ := hF.total (E.map y) hyβ
  have hJz : ordEdge S N (j F) y (j z) :=
    ey ▸ (edge_map R M S N j elem F (E.map y) z).2 hFz
  have e := hJ.single y σ (j z) hyσ hJz
  have ez : z=κ := (fix z hz).symm.trans ((congrArg E.map e).symm.trans hσ)
  exact InternalOmega.not_self R M κ (ez ▸ hz)

theorem checked_index_ordinal_omega
    {W : Type u} (V : W → W → Prop) (N : WModelOfZF V) (c : A → W)
    (cover : ∀ a x, V x (c a) ↔ ∃ b, R b a ∧ x=c b)
    {K : A} (hK : CodedOrdinal R K) (hω : R (InternalOmega.omega R M) K) :
    CodedOrdinal V (c K) ∧ V (InternalOmega.omega V N) (c K) := by
  have e := InternalAtomic.PortableCheck.omega_agrees_of_exact_members R M V N c cover
  exact ⟨codedOrdinal_of_exact_members R V c cover hK,
    e ▸ (cover K _).2 ⟨InternalOmega.omega R M,hω,rfl⟩⟩

#print axioms initial_of_owned_critical_cut
#print axioms checked_index_ordinal_omega
end
end KaragilaYuan.SyntacticForcingModel.InternalZF

