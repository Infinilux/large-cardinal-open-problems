import KYPortableGroundUltraIdentityValue
import KYSyntacticSeedMeasure
import KYSyntacticSourceOrdinal

/-! Normality of the actually derived measure and the literal critical
point of its internal collapsed ultrapower. No transitivity or
well-foundedness of the outside model is assumed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalSeed

open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown Graph edge)
open UltrapowerSentence (regressiveOnAt normalMeasureAt)
open GlobalUltrapowerSentence (measureAt criticalAt diagonalAt)
open CriticalSentenceParts (ordinalAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (j : A → B)

theorem realize_regressive_any {n} (s f : Fin n) (ρ : Fin n → A) :
    realize R (regressiveOnAt s f) ρ ↔
      ∀ i, R i (ρ s) → ∀ y, Edge R M (ρ f) i y → R y i := by
  simp only [regressiveOnAt,realize_boundedAll_any,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt_any R M,realize,Edge]
  rfl

include N in
theorem seed_pressesDown (he : Elementary R S j) (K U : A)
    (σ : B) (inside : S σ (j K))
    (covered : ∀ y, S y σ → ∃ b, R b K ∧ y=j b)
    (eqU : ∀ a, R a U ↔ sub R a K ∧ S σ (j a)) : PressesDown R M K U := by
  intro f hf s hs reg
  have reg' := (he (regressiveOnAt 0 1) (![s,f] : Fin 2 → A)).2
    ((realize_regressive_any R M 0 1 ![s,f]).2 reg)
  have rd := (realize_regressive_any S N 0 1 (j ∘ (![s,f] : Fin 2 → A))).1 reg'
  have hfun : FunctionCode S N (j f) (j K) (j K) :=
    (function_map R M S N j he f K K).2 ⟨hf.total,hf.entries,hf.single⟩
  obtain ⟨y,_,hy⟩ := hfun.total σ inside
  have hσ := rd σ ((eqU s).1 hs).2 y hy
  obtain ⟨b,hb,rfl⟩ := covered y hσ
  let φ : Formula 3 := pairMemAt 1 0 2
  let ρ : Fin 2 → A := ![f,b]
  have hw : realize S φ (extend σ (j ∘ ρ)) :=
    (realize_pairMemAt_any S N 1 0 2 (extend σ (j ∘ ρ))).2 hy
  obtain ⟨t,ht,read⟩ := seed_trace R M S j he K U σ inside eqU φ ρ hw
  exact ⟨b,hb,t,ht,fun i => (read i).trans
    (Iff.rfl.and (realize_pairMemAt_any R M 1 0 2 (extend i ρ)))⟩

include M N in
/-- Exact cut at the seed suffices for every small lifted ordinal,
once the seed sits in the lifted ordinal itself. -/
theorem smallImage_of_exact_seed_cut (he : Elementary R S j) {K : A} (hK : CodedOrdinal R K)
    {σ : B} (inside : S σ (j K))
    (cut : ∀ y, S y σ ↔ ∃ b, R b K ∧ y=j b) :
    (∀ a, R a K → σ≠j a) ∧
      (∀ a, R a K → ∀ x, S x (j a) → ∃ b, R b a ∧ x=j b) := by
  have ordJ : CodedOrdinal S (j K) := by
    have hR := (realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => K)).2 hK
    exact (realize_ordinalAt_internal S N 0 (j ∘ (fun _ : Fin 1 => K))).1
      ((he (ordinalAt 0) (fun _ : Fin 1 => K)).2 hR)
  have seedOrd := CodedOrdinal.member S N ordJ inside
  refine ⟨?_,?_⟩
  · intro a ha eq
    have hm := (cut (j a)).2 ⟨a,ha,rfl⟩
    exact InternalOmega.not_self S N σ (eq.symm ▸ hm)
  · intro a ha x hx
    have ha' : S (j a) σ := (cut (j a)).2 ⟨a,ha,rfl⟩
    obtain ⟨b,_,rfl⟩ := (cut x).1 (seedOrd.1 x (j a) hx ha')
    exact ⟨b,(mem_map R S j he b a).1 hx,rfl⟩

include N in
/-- The actual seed test graph gives the actual same-model measure,
with both completeness and pressing down on all owned functions. -/
theorem exists_normal_measure_of_exact_seed_cut (he : Elementary R S j)
    {K : A} (hK : CodedOrdinal R K) {σ : B} (inside : S σ (j K))
    (cut : ∀ y, S y σ ↔ ∃ b, R b K ∧ y=j b)
    (owned : OwnedSeedTest R M S j K σ) :
    ∃ U, CompleteMeasure R M K U ∧ PressesDown R M K U ∧
      (∀ a, R a U ↔ sub R a K ∧ S σ (j a)) := by
  obtain ⟨diff,small⟩ := smallImage_of_exact_seed_cut R M S N j he hK inside cut
  obtain ⟨U,hu,eqU⟩ := seed_measure R M S N j he K σ inside diff small owned
  have m := (PortableMeasure.realize_measure R M 0 1 ![K,U]).1
    ((realize_measureAt_any R M 0 1 ![K,U]).2 hu)
  exact ⟨U,m,seed_pressesDown R M S N j he K U σ inside (fun y => (cut y).1) eqU,eqU⟩

#print axioms seed_pressesDown
#print axioms exists_normal_measure_of_exact_seed_cut
end KaragilaYuan.SyntacticForcingModel.InternalSeed

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel ZFSyntax
open GlobalUltrapowerSentence (criticalAt diagonalAt)
open CriticalSentenceParts (ordinalAt)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 800000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (C : PortableCandidate.Certificate R M K U)

/-- The image is an ordinal in the source, not merely an ordinal
relative to the ultrapower's range. The range is actually transitive. -/
theorem diagonal_image_ordinal {a : A} (ha : CodedOrdinal R a) :
    CodedOrdinal R (PortableCandidate.diagonalMap R M C a).val := by
  let E := PortableCandidate.diagonalMap R M C a
  let Tr := PortableCandidate.range_transitive R M K U
  have hSrc : realize R vonNeumannOneFormula (fun _ => a) :=
    (realize_vonNeumannOne R a).2
      ⟨fun y z hy hz => ha.1 z y hz hy,
        fun x y z hx hy hz => (CodedOrdinal.member R M ha hx).1 z y hz hy⟩
  have hUp := (PortableCandidate.diagonal_elementary_native R M C vonNeumannOneFormula
    (fun _ => a)).2 hSrc
  obtain ⟨h₁,h₂⟩ := (realize_vonNeumannOne (FiniteRowTransfer.On R) E).1 hUp
  apply CodedOrdinal.of_transitive_members R M
  · intro x y hxy hy
    let y' : {y // FiniteRowTransfer.Range R K U y} := ⟨y,Tr hy E.property⟩
    let x' : {x // FiniteRowTransfer.Range R K U x} := ⟨x,Tr hxy y'.property⟩
    exact h₁ y' x' hy hxy
  · intro a ha x y hxy hy
    let a' : {x // FiniteRowTransfer.Range R K U x} := ⟨a,Tr ha E.property⟩
    let y' : {x // FiniteRowTransfer.Range R K U x} := ⟨y,Tr hy a'.property⟩
    let x' : {x // FiniteRowTransfer.Range R K U x} := ⟨x,Tr hxy y'.property⟩
    exact h₂ a' y' x' ha hy hxy

include C in
theorem realizes_literal_critical (hU : CompleteMeasure R M K U)
    (hK : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (hN : PressesDown R M K U) :
    realize R (criticalAt 0 0 1) (![K,U] : Fin 2 → A) := by
  have fixed := actual_diagonal_literal_below R M hU C hK.1
  have moved := actual_diagonal_moves_index R M hU C hK hω hN
  let η := (PortableCandidate.diagonalMap R M C K).val
  refine ⟨?_,η,?_,moved,?_⟩
  · apply (InternalSeed.realize_boundedAll_any R 0 (diagonalAt 1 2 0 0) ![K,U]).2
    intro b hb
    exact (PortableCandidate.diagonalMap_agreement R M C 1 2 0 0 (extend b ![K,U]) rfl rfl).2
      (fixed b hb)
  · exact (realize_ordinalAt_internal R M 0 (extend η ![K,U])).2
      (diagonal_image_ordinal R M C hK.1)
  · exact (PortableCandidate.diagonalMap_agreement R M C 1 2 1 0 (extend η ![K,U]) rfl rfl).2 rfl

#print axioms diagonal_image_ordinal
#print axioms realizes_literal_critical
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

