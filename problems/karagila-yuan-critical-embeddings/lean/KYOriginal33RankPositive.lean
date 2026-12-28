import KYOriginal33LiftCut
import KYSetRestriction
import KYFiniteOrbitAmenability

/-! A same-model rank-critical witness from an amenable global lift.
It is a W-owned graph on the actual V_{κ+1}, with actual transitive
target and elementarity for every external standard membership formula. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 780000
universe u v

variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension S R) (j : A → B)

include N in
theorem owned_semantic_rank_embedding (elem : Elementary R S j) {κ : A}
    (hκ : CodedOrdinal R κ) {σ : B} (inside : S σ (j κ))
    (cut : ∀ y, S y σ ↔ ∃ x, R x κ ∧ y=j x)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a)) :
    ∃ D T G : A, HierarchyStage R M (InternalOmega.succ R M κ) D ∧
      InternalTransitive R T ∧
      ∃ (e : {x : A // R x D} → {x : A // R x T}),
        Elementary (FiniteRowTransfer.On R) (FiniteRowTransfer.On R) e ∧
        (∀ (x : {x : A // R x D}) y, FiniteRowTransfer.Edge R G x.val y ↔ y=(e x).val) ∧
        (∀ p, R p G → ∃ (x : {x : A // R x D}), FiniteRowTransfer.NativePair R p x.val (e x).val) ∧
        (∀ x : {x : A // R x D}, R x.val κ → (e x).val=x.val) ∧
        ∃ hk : R κ D, R κ (e ⟨κ,hk⟩).val ∧
          FiniteRowTransfer.NativeOrdinal R (e ⟨κ,hk⟩).val := by
  obtain ⟨D,hD⟩ := hierarchy_stage_exists R M (CodedOrdinal.succ R M hκ)
  obtain ⟨L,hL⟩ := images D
  obtain ⟨G,hEntries,hG⟩ := FiniteRowTransfer.exists_exact_function_graph R M
    (GroundHS.pairMemAt (2 : Fin 3) 1 0) ![L] D (fun a => E.map (j a)) (by
      intro a ha b
      rw [realize_pairMemAt_any R M]
      exact (hL a b).trans (and_iff_right ha))
  let T := E.map (j D)
  have htD : InternalTransitive R D := hierarchy_stage_transitive R M (CodedOrdinal.succ R M hκ) hD
  have htB : InternalTransitive S (j D) :=
    (realize_transitiveCodeAt S 0 (fun _ : Fin 1 => j D)).1
      ((elem (transitiveCodeAt 0) (fun _ : Fin 1 => D)).2
        ((realize_transitiveCodeAt R 0 (fun _ : Fin 1 => D)).2 htD))
  have htT : InternalTransitive R T := by
    intro a b ha hb
    obtain ⟨y,hy,rfl⟩ := E.lift_member (j D) b hb
    obtain ⟨x,hx,rfl⟩ := E.lift_member y a ha
    exact (E.mem_iff x (j D)).2 (htB x y hx hy)
  let l (x : {x : A // R x D}) : {x : B // S x (j D)} :=
    ⟨j x.val,(mem_map R S j elem x.val D).2 x.property⟩
  let h (y : {y : B // S y (j D)}) : {x : A // R x T} :=
    ⟨E.map y.val,(E.mem_iff y.val (j D)).2 y.property⟩
  have bij : Function.Bijective h := by
    refine ⟨fun a b he => Subtype.ext (E.map.injective (congrArg Subtype.val he)),?_⟩
    intro x
    obtain ⟨y,hy,hy'⟩ := E.lift_member (j D) x.val x.property
    exact ⟨⟨y,hy⟩,Subtype.ext hy'⟩
  have eH : Elementary (FiniteRowTransfer.On S) (FiniteRowTransfer.On R) h := by
    intro n φ ρ
    exact realize_of_bijective_mem_map h bij (fun x y => E.mem_iff x.val y.val) φ ρ
  have eL : Elementary (FiniteRowTransfer.On R) (FiniteRowTransfer.On S) l := by
    intro n φ ρ
    exact restrictedEmbedding_elementary j elem D φ ρ
  let e := h ∘ l
  have eE : Elementary (FiniteRowTransfer.On R) (FiniteRowTransfer.On R) e := by
    intro n φ ρ
    exact (eH φ (l ∘ ρ)).trans (eL φ ρ)
  obtain ⟨fix,_,move⟩ := owned_lift_fixes_literal_cut R M S N E j elem hκ inside cut images
  have hκB : CodedOrdinal S (j κ) :=
    (realize_ordinalAt_internal S N 0 (fun _ : Fin 1 => j κ)).1
      ((elem (CriticalSentenceParts.ordinalAt 0) (fun _ : Fin 1 => κ)).2
        ((realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => κ)).2 hκ))
  have hκNat : FiniteRowTransfer.NativeOrdinal R (E.map (j κ)) := by
    constructor
    · intro y x hy hx
      obtain ⟨b,hb,rfl⟩ := E.lift_member (j κ) y hy
      obtain ⟨a,ha,rfl⟩ := E.lift_member b x hx
      exact (E.mem_iff a (j κ)).2 (hκB.1 a b ha hb)
    · intro x hx y z hy hz
      obtain ⟨u,hu,rfl⟩ := E.lift_member (j κ) x hx
      obtain ⟨b,hb,rfl⟩ := E.lift_member u y hy
      obtain ⟨a,ha,rfl⟩ := E.lift_member b z hz
      exact (E.mem_iff a u).2 ((CodedOrdinal.member S N hκB hu).1 a b ha hb)
  refine ⟨D,T,G,hD,htT,e,eE,?_,?_,?_,ordinal_mem_successor_hierarchy_stage R M hκ hD,move,hκNat⟩
  · intro x y
    exact (hG x.val y).trans (and_iff_right x.property)
  · intro p hp
    obtain ⟨a,ha,hpair⟩ := (hEntries p).1 hp
    exact ⟨⟨a,ha⟩,hpair⟩
  · intro x hx
    exact fix x.val hx

#print axioms owned_semantic_rank_embedding
end KaragilaYuan.SyntacticForcingModel.InternalZF
