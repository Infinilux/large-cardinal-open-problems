import KYQ42Composition

/-! Finite proof support and an exact finite-fragment formulation of the
separate first-order completeness input. This is a compactness reduction,
not a proof of the required finite satisfiability assertions. -/
namespace KYGroundModel.Q42Finite

open FirstOrder
open KaragilaYuan.InternalLos
open KYFinalRank (memLanguage)
open Q42Theory Q42Deduction Q42Composition
open scoped FirstOrder Classical

set_option maxHeartbeats 950000
set_option Elab.async false

theorem derivation_mono {T V : StandardTheory} (h : T ⊆ V) {n Γ} {φ : Formula n}
    (d : Derives T Γ φ) : Derives V Γ φ := by
  induction d with
  | theory φ hφ => exact .theory φ (h hφ)
  | assume φ hφ => exact .assume φ hφ
  | eqIntro i => exact .eqIntro i
  | existsRefl => exact .existsRefl
  | eqElim φ _ _ ih₁ ih₂ => exact .eqElim φ ih₁ ih₂
  | notIntro _ ih => exact .notIntro ih
  | notElim _ _ ih₁ ih₂ => exact .notElim ih₁ ih₂
  | classical _ ih => exact .classical ih
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih
  | exIntro i _ ih => exact .exIntro i ih
  | exElim _ _ ih₁ ih₂ => exact .exElim ih₁ ih₂

theorem syntacticCon_mono {T V : StandardTheory} (h : T ⊆ V)
    (hc : SyntacticallyConsistent V) : SyntacticallyConsistent T :=
  fun d => hc (derivation_mono h d)

private theorem merge_support {T : StandardTheory} {n m Γ Δ} {φ : Formula n} {ψ : Formula m}
    (h₁ : ∃ t : Finset (Formula 0), (↑t : StandardTheory) ⊆ T ∧ Derives (↑t) Γ φ)
    (h₂ : ∃ t : Finset (Formula 0), (↑t : StandardTheory) ⊆ T ∧ Derives (↑t) Δ ψ) :
    ∃ t : Finset (Formula 0), (↑t : StandardTheory) ⊆ T ∧
      Derives (↑t) Γ φ ∧ Derives (↑t) Δ ψ := by
  classical
  obtain ⟨s,hs,ds⟩ := h₁
  obtain ⟨t,ht,dt⟩ := h₂
  exact ⟨s ∪ t,fun _ hx => (Finset.mem_union.mp hx).elim (fun hx => hs hx) (fun hx => ht hx),
    derivation_mono (fun _ hx => Finset.mem_union.mpr (.inl hx)) ds,
    derivation_mono (fun _ hx => Finset.mem_union.mpr (.inr hx)) dt⟩

/-- A finite proof uses only finitely many actual theory sentences. -/
theorem derivation_finite_support {T : StandardTheory} {n Γ} {φ : Formula n} (d : Derives T Γ φ) :
    ∃ Δ : Finset (Formula 0), (↑Δ : StandardTheory) ⊆ T ∧ Derives (↑Δ) Γ φ := by
  classical
  induction d with
  | theory φ hφ =>
    exact ⟨{φ},fun _ hx => (Finset.mem_singleton.mp hx).symm ▸ hφ,.theory φ (Finset.mem_singleton_self φ)⟩
  | assume φ hφ => exact ⟨∅,by simpa only [Finset.coe_empty] using Set.empty_subset T,.assume φ hφ⟩
  | eqIntro i => exact ⟨∅,by simpa only [Finset.coe_empty] using Set.empty_subset T,.eqIntro i⟩
  | existsRefl => exact ⟨∅,by simpa only [Finset.coe_empty] using Set.empty_subset T,.existsRefl⟩
  | eqElim φ _ _ ih₁ ih₂ =>
    obtain ⟨t,ht,d₁,d₂⟩ := merge_support ih₁ ih₂
    exact ⟨t,ht,.eqElim φ d₁ d₂⟩
  | notIntro _ ih => exact ih.imp fun _ h => ⟨h.1,.notIntro h.2⟩
  | notElim _ _ ih₁ ih₂ =>
    obtain ⟨t,ht,d₁,d₂⟩ := merge_support ih₁ ih₂
    exact ⟨t,ht,.notElim d₁ d₂⟩
  | classical _ ih => exact ih.imp fun _ h => ⟨h.1,.classical h.2⟩
  | andIntro _ _ ih₁ ih₂ =>
    obtain ⟨t,ht,d₁,d₂⟩ := merge_support ih₁ ih₂
    exact ⟨t,ht,.andIntro d₁ d₂⟩
  | andLeft _ ih => exact ih.imp fun _ h => ⟨h.1,.andLeft h.2⟩
  | andRight _ ih => exact ih.imp fun _ h => ⟨h.1,.andRight h.2⟩
  | exIntro i _ ih => exact ih.imp fun _ h => ⟨h.1,.exIntro i h.2⟩
  | exElim _ _ ih₁ ih₂ =>
    obtain ⟨t,ht,d₁,d₂⟩ := merge_support ih₁ ih₂
    exact ⟨t,ht,.exElim d₁ d₂⟩

theorem syntacticCon_iff_finite (T : StandardTheory) :
    SyntacticallyConsistent T ↔
      ∀ F : Finset (Formula 0), (↑F : StandardTheory) ⊆ T → SyntacticallyConsistent ↑F := by
  refine ⟨fun h _ hs => syntacticCon_mono hs h,?_⟩
  intro h d
  obtain ⟨F,hF,dF⟩ := derivation_finite_support d
  exact h F hF dF

private theorem repr_of_finite_image (T : StandardTheory) (F : Finset memLanguage.Sentence)
    (hF : (↑F : memLanguage.Theory) ⊆ mathlibTheory T) :
    ∃ D : Finset (Formula 0), (↑D : StandardTheory) ⊆ T ∧
      (↑F : memLanguage.Theory) ⊆ mathlibTheory ↑D := by
  classical
  have ex (f : F) : ∃ φ ∈ T, compileSentence φ = f.val := hF f.property
  choose a ha ea using ex
  let D : Finset (Formula 0) := F.attach.image a
  exact ⟨D,fun _ hx => by
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha f,fun f hf => ⟨a ⟨f,hf⟩,Finset.mem_image.mpr
      ⟨⟨f,hf⟩,Finset.mem_attach _ _,rfl⟩,ea ⟨f,hf⟩⟩⟩

/-- A verified semantic finite-fragment proof is enough to supply
the separate proof-theoretic-to-semantic source input. -/
theorem sourceCompleteness_of_finite
    (finite : ∀ D : Finset (Formula 0), (↑D : StandardTheory) ⊆ sourceTheory →
      SyntacticallyConsistent ↑D → (mathlibTheory ↑D).IsSatisfiable) :
    SourceCompleteness := by
  intro hc
  apply Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro F hF
  obtain ⟨D,hD,hcD⟩ := repr_of_finite_image sourceTheory F hF
  exact (finite D hD (syntacticCon_mono hD hc)).mono hcD

#print axioms derivation_finite_support
#print axioms syntacticCon_iff_finite
#print axioms sourceCompleteness_of_finite

end KYGroundModel.Q42Finite
