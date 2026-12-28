import KYOriginalSection3Semantics
import KYOriginal33RankPositive
import KYPortableLiteralStageTables
import KYOriginalRankLiftEvidence
import KYSyntacticPreparedEndpoint
import KYPortableNativeImageContext

/-! The actual owned restriction graph of a lifted embedding on Vκ+1.
The only additional fact the pure rank-critical sentence requires is
internal Tarski elementarity of this exact graph. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundHS GroundDischarge
open OriginalSection3
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension S R) (j : A → B)
local notation "ω" => InternalOmega.omega R M

include M in
theorem nativeOrdinal_of_internal_ordinal {κ : A} (hκ : CodedOrdinal R κ) :
    FiniteRowTransfer.NativeOrdinal R κ := by
  exact ⟨fun y x hy hx => hκ.1 x y hx hy,
    fun y hy z x hz hx => (CodedOrdinal.member R M hκ hy).1 x z hx hz⟩

include N in
theorem end_maps_nativeOrdinal {α : B} (hα : CodedOrdinal S α) :
    FiniteRowTransfer.NativeOrdinal R (E.map α) := by
  constructor
  · intro y x hy hx
    obtain ⟨b,hb,rfl⟩ := E.lift_member α y hy
    obtain ⟨a,ha,rfl⟩ := E.lift_member b x hx
    exact (E.mem_iff a α).2 (hα.1 a b ha hb)
  · intro x hx y z hy hz
    obtain ⟨u,hu,rfl⟩ := E.lift_member α x hx
    obtain ⟨b,hb,rfl⟩ := E.lift_member u y hy
    obtain ⟨a,ha,rfl⟩ := E.lift_member b z hz
    exact (E.mem_iff a u).2 ((CodedOrdinal.member S N hα hu).1 a b ha hb)

include N in
theorem owned_rank_has_pure_criticalAt (elem : Elementary R S j) {κ : A}
    (hκ : CodedOrdinal R κ) {σ : B} (inside : S σ (j κ))
    (cut : ∀ y, S y σ ↔ ∃ x, R x κ ∧ y=j x)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a))
    (literalElementary : ∀ D g, HierarchyStage R M (InternalOmega.succ R M κ) D →
      FunctionCode R M g D (E.map (j D)) →
      (∀ a b, InternalSeed.Edge R M g a b ↔ R a D ∧ b=E.map (j a)) →
      realize R (TarskiElementarity.elementaryAt (3 : Fin 5) 2 1 0)
        ![g,E.map (j D),D,ω,κ]) :
    realize R (someRankCriticalAt (1 : Fin 2) 0) ![ω,κ] := by
  obtain ⟨D,hD⟩ := hierarchy_stage_exists R M (CodedOrdinal.succ R M hκ)
  obtain ⟨L,hL⟩ := images D
  let T := E.map (j D)
  let θ : Def R (fun x => R x L) := ⟨1,.mem 0 1,fun _ => L,fun _ => Iff.rfl⟩
  let g := sep R M (product R M D T) θ
  have edge (a b : A) : InternalSeed.Edge R M g a b ↔ R a D ∧ b=E.map (j a) := by
    change R (pair R M a b) g ↔ _
    rw [mem_sep R M _ θ, pair_mem_product R M]
    change (R a D ∧ R b T) ∧ InternalSeed.Edge R M L a b ↔ _
    rw [hL]
    exact ⟨And.right,fun ⟨ha,e⟩ => ⟨⟨ha,e.symm ▸
      (E.mem_iff (j a) (j D)).2 ((mem_map R S j elem a D).2 ha)⟩,ha,e⟩⟩
  have graph : FunctionCode R M g D T := by
    refine ⟨?_,?_,fun a b c hb hc => ((edge a b).1 hb).2.trans ((edge a c).1 hc).2.symm⟩
    · intro a ha
      exact ⟨E.map (j a),(E.mem_iff (j a) (j D)).2 ((mem_map R S j elem a D).2 ha),
        (edge _ _).2 ⟨ha,rfl⟩⟩
    · intro p hp
      exact (mem_product R M D T p).1 ((mem_sep R M _ θ p).1 hp).1
  have hDT := hierarchy_stage_transitive R M (CodedOrdinal.succ R M hκ) hD
  have htB : InternalTransitive S (j D) :=
    (realize_transitiveCodeAt S 0 (fun _ : Fin 1 => j D)).1
      ((elem (transitiveCodeAt 0) (fun _ : Fin 1 => D)).2
        ((realize_transitiveCodeAt R 0 (fun _ : Fin 1 => D)).2 hDT))
  have ht : InternalTransitive R T := by
    intro a b ha hb
    obtain ⟨y,hy,rfl⟩ := E.lift_member (j D) b hb
    obtain ⟨x,hx,rfl⟩ := E.lift_member y a ha
    exact (E.mem_iff x (j D)).2 (htB x y hx hy)
  obtain ⟨fix,_,move⟩ := owned_lift_fixes_literal_cut R M S N E j elem hκ inside cut images
  have hκB : CodedOrdinal S (j κ) :=
    (realize_ordinalAt_internal S N 0 (fun _ : Fin 1 => j κ)).1
      ((elem (CriticalSentenceParts.ordinalAt 0) (fun _ : Fin 1 => κ)).2
        ((realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => κ)).2 hκ))
  have hc : R κ D := ordinal_mem_successor_hierarchy_stage R M hκ hD
  have allL : ∀ a, R a κ → FiniteRowTransfer.Edge R g a a := by
    intro a ha
    have hD' := hDT a κ ha hc
    exact (InternalAtomic.PortableEaston.literal_edge_iff_ordEdge R M g a a).2 ((edge a a).2 ⟨hD',(fix a ha).symm⟩)
  have goL : ∃ a, FiniteRowTransfer.NativeOrdinal R a ∧ R κ a ∧ FiniteRowTransfer.Edge R g κ a :=
    ⟨E.map (j κ),end_maps_nativeOrdinal R S N E hκB,move,
      (InternalAtomic.PortableEaston.literal_edge_iff_ordEdge R M _ _ _).2 ((edge _ _).2 ⟨hc,rfl⟩)⟩
  let η : Fin 5 → A := ![g,T,D,ω,κ]
  have eqη : extend g (extend T (extend D (![ω,κ] : Fin 2 → A)))=η := by
    funext i
    fin_cases i <;> rfl
  have he : realize R (TarskiElementarity.elementaryAt (3 : Fin 5) 2 1 0) η :=
    literalElementary D g hD graph edge
  change ∃ D T g, realize R (rankCriticalAt (4 : Fin 5) 3 2 1 0)
    (extend g (extend T (extend D (![ω,κ] : Fin 2 → A))))
  exact ⟨D,T,g,eqη.symm ▸ (realizes_rankCritical R M 4 3 2 1 0 η).2
    ⟨nativeOrdinal_of_internal_ordinal R M hκ,hD,ht,graph,⟨allL,goL⟩,he⟩⟩

#print axioms owned_rank_has_pure_criticalAt
end
end KaragilaYuan.SyntacticForcingModel.InternalZF

namespace KYGroundModel

open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed ZFSyntax OriginalSection3
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u
variable {A : Type u} {R : A → A → Prop} {M : WModelOfZF R} {κ : A}
local notation "ω" => InternalOmega.omega R M

theorem NativeRankLift.cut_fixed (L : NativeRankLift R M κ) :
    ∀ a, R a κ → L.endMap.map (L.j a)=a :=
  (owned_lift_fixes_literal_cut R M L.S L.N L.endMap L.j L.elem L.ordinal L.below L.cut L.images).1

theorem NativeRankLift.omega_image (L : NativeRankLift R M κ) :
    L.endMap.map (L.j ω)=ω :=
  (congrArg L.endMap.map (InternalAtomic.PortableTail.elementary_image_omega R M L.S L.N L.j L.elem)).trans
    (L.endMap.omega_map L.S R L.N M)

def NativeRankLift.LiteralCompare (L : NativeRankLift R M κ) : Prop :=
  ∀ D g, HierarchyStage R M (InternalOmega.succ R M κ) D →
    FunctionCode R M g D (L.endMap.map (L.j D)) →
    (∀ a b, InternalSeed.Edge R M g a b ↔ R a D ∧ b=L.endMap.map (L.j a)) →
    realize R (TarskiElementarity.elementaryAt (3 : Fin 5) 2 1 0)
      ![g,L.endMap.map (L.j D),D,ω,κ]

theorem NativeRankLift.pureCritical (L : NativeRankLift R M κ) (compare : L.LiteralCompare) :
    realize R (someRankCriticalAt (1 : Fin 2) 0) ![ω,κ] :=
  owned_rank_has_pure_criticalAt R M L.S L.N L.endMap L.j L.elem L.ordinal L.below L.cut L.images compare

theorem NativeRankLift.pure31 (L : NativeRankLift R M κ) (compare : L.LiteralCompare)
    (neg : ¬ realize R (someMeasureWithChoiceAt (1 : Fin 2)) ![ω,κ]) :
    realize R phi31 Axioms.emptyEnv := by
  let ρ : Fin 2 → A := extend ω (extend κ Axioms.emptyEnv)
  have eq : ρ = ![ω,κ] := by
    funext i
    fin_cases i <;> rfl
  change ∃ k n, realize R (CriticalSentenceParts.omegaAt (0 : Fin 2))
    (extend n (extend k Axioms.emptyEnv)) ∧
    (realize R (someRankCriticalAt (1 : Fin 2) 0) (extend n (extend k Axioms.emptyEnv)) ∧
      ¬ realize R (someMeasureWithChoiceAt (1 : Fin 2)) (extend n (extend k Axioms.emptyEnv)))
  refine ⟨κ,ω,(realize_omegaAt_internal R M 0 ρ).2 rfl,?_⟩
  change realize R (someRankCriticalAt (1 : Fin 2) 0) ρ ∧
    ¬ realize R (someMeasureWithChoiceAt (1 : Fin 2)) ρ
  rw [eq]
  exact ⟨L.pureCritical compare,neg⟩

theorem NativeRankLift.pure33 (L : NativeRankLift R M κ) (compare : L.LiteralCompare)
    (neg : ¬ realize R (someCountablyClosedRankCriticalAt (1 : Fin 2) 0) ![ω,κ]) :
    realize R phi33 Axioms.emptyEnv := by
  let ρ : Fin 2 → A := extend ω (extend κ Axioms.emptyEnv)
  have eq : ρ = ![ω,κ] := by
    funext i
    fin_cases i <;> rfl
  change ∃ k n, realize R (CriticalSentenceParts.omegaAt (0 : Fin 2))
    (extend n (extend k Axioms.emptyEnv)) ∧
    (realize R (someRankCriticalAt (1 : Fin 2) 0) (extend n (extend k Axioms.emptyEnv)) ∧
      ¬ realize R (someCountablyClosedRankCriticalAt (1 : Fin 2) 0) (extend n (extend k Axioms.emptyEnv)))
  refine ⟨κ,ω,(realize_omegaAt_internal R M 0 ρ).2 rfl,?_⟩
  change realize R (someRankCriticalAt (1 : Fin 2) 0) ρ ∧
    ¬ realize R (someCountablyClosedRankCriticalAt (1 : Fin 2) 0) ρ
  rw [eq]
  exact ⟨L.pureCritical compare,neg⟩

#print axioms NativeRankLift.pure31
#print axioms NativeRankLift.pure33
end
end KYGroundModel
