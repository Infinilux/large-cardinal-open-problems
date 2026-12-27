import KYPriorEastonRows
import KYActualPriorGroundCollapse

set_option maxHeartbeats 450000
set_option Elab.async false

/-! Exact transport of the literal relative Easton condition and sparse row
pools. Both are defined in the original and collapsed transitive models by
the same finite formulas and independently constructed by ground ZF. -/
namespace KYGroundModel.PriorEastonTransport
open KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll realize_boundedAll NormalOn)
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

noncomputable def liftedGround : CodedGround PEmpty.{u+1} where
  ground := Set.range (collapse (M:=M) AC hΩ hΩK hU)
  transitive := fun ha hb => collapse_transitive (M:=M) AC hΩ hΩK hU ha hb
  condCode p := nomatch p
  decode _ := none
  decode_entries := by simp

noncomputable def j (a : GroundType C) :
    GroundType (liftedGround M AC hΩ hΩK hU) :=
  relativeJ (M:=M) AC hΩ hΩK hU a

theorem j_elementary {n} (φ : Formula n) (env : Fin n → GroundType C) :
    realize (GroundMem (C:=liftedGround M AC hΩ hΩK hU)) φ
      (fun i => j M AC hΩ hΩK hU (env i)) ↔ realize GroundMem φ env :=
  relativeJ_elementary (M:=M) AC hΩ hΩK hU φ env

theorem liftedZF : GroundModelZF (liftedGround M AC hΩ hΩK hU) := by
  intro φ ha
  have h := (j_elementary M AC hΩ hΩK hU φ Fin.elim0).2 (M φ ha)
  have he : (fun i : Fin 0 => j M AC hΩ hΩK hU (Fin.elim0 i)) = Axioms.emptyEnv := by
    funext i
    exact Fin.elim0 i
  rw [he] at h
  exact h

def boundsAt {n} (A L K : Fin n) : Formula n :=
  boundedAll A (Axioms.all (Axioms.imp
    (pairMemAt L.succ.succ 1 0) (subsetsAt 0 K.succ.succ)))

theorem realize_boundsAt {B : Type u} (V : CodedGround B)
    (Z : GroundModelZF V) {n} (A L K : Fin n) (η : Fin n → GroundType V) :
    realize GroundMem (boundsAt A L K) η ↔ BoundsWithin V (η A) (η L) (η K) := by
  simp only [boundsAt,realize_boundedAll V,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt V Z,realize_subsetsAt V,BoundsWithin]
  exact ⟨fun h a α ha hα => h a ha α hα,fun h a ha α hα => h a α ha hα⟩

theorem exact_set_unique {B : Type u} (V : CodedGround B) {x y : GroundType V}
    (h : ∀ p : GroundType V, p.val ∈ x.val ↔ p.val ∈ y.val) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => (h ⟨z,V.transitive hz x.property⟩).1 hz,
    fun hz => (h ⟨z,V.transitive hz y.property⟩).2 hz⟩

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

theorem exact_conditions_transfer (Q A W L Bit Cutoff : GroundType C)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A W L Bit Cutoff) :
    ∀ p : GroundType V₁, p.val ∈ (J Q).val ↔ Condition V₁ p (J A) (J W) (J L) (J Bit) (J Cutoff) := by
  let φ : Formula 6 := PriorEastonConditions.poolAt 0 1 2 3 4 5
  have hs := (PriorEastonConditions.realize_poolAt C (M:=M) 0 1 2 3 4 5 ![Q,A,W,L,Bit,Cutoff]).2 hQ
  have ht := (j_elementary M AC hΩ hΩK hU φ ![Q,A,W,L,Bit,Cutoff]).2 hs
  exact (PriorEastonConditions.realize_poolAt V₁ (M:=Z₁) 0 1 2 3 4 5
    (fun i => J (![Q,A,W,L,Bit,Cutoff] i))).1 ht

theorem exact_rows_transfer (G Q A W L Zero : GroundType C)
    (hG : ∀ g : GroundType C, g.val ∈ G.val ↔ g.val ∈ Q.val ∧ PriorEastonRows.Rows C g A W L Zero) :
    ∀ g : GroundType V₁, g.val ∈ (J G).val ↔
      g.val ∈ (J Q).val ∧ PriorEastonRows.Rows V₁ g (J A) (J W) (J L) (J Zero) := by
  let φ : Formula 6 := PriorEastonRows.poolAt 0 1 2 3 4 5
  have hs := (PriorEastonRows.realize_poolAt C (M:=M) 0 1 2 3 4 5 ![G,Q,A,W,L,Zero]).2 hG
  have ht := (j_elementary M AC hΩ hΩK hU φ ![G,Q,A,W,L,Zero]).2 hs
  exact (PriorEastonRows.realize_poolAt V₁ (M:=Z₁) 0 1 2 3 4 5
    (fun i => J (![G,Q,A,W,L,Zero] i))).1 ht

theorem exact_bounds_transfer (A L : GroundType C) (h : BoundsWithin C A L K) :
    BoundsWithin V₁ (J A) (J L) (J K) := by
  have hs := (realize_boundsAt C M 0 1 2 ![A,L,K]).2 h
  have ht := (j_elementary M AC hΩ hΩK hU (boundsAt 0 1 2) ![A,L,K]).2 hs
  exact (realize_boundsAt V₁ Z₁ 0 1 2 (fun i => J (![A,L,K] i))).1 ht

/-- The source and target pools really are independently formed by internal
Power and Separation. Elementarity identifies their literal set codes,
rather than postulating compatibility of two typed presentations. -/
theorem paired_exact_pools (A W L Bit Cutoff Zero : GroundType C)
    (hL : BoundsWithin C A L K) :
    ∃ Q G : GroundType C, ∃ Q' G' : GroundType V₁,
      (∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A W L Bit Cutoff) ∧
      (∀ g : GroundType C, g.val ∈ G.val ↔ g.val ∈ Q.val ∧ PriorEastonRows.Rows C g A W L Zero) ∧
      (∀ p : GroundType V₁, p.val ∈ Q'.val ↔ Condition V₁ p (J A) (J W) (J L) (J Bit) (J Cutoff)) ∧
      (∀ g : GroundType V₁, g.val ∈ G'.val ↔ g.val ∈ Q'.val ∧ PriorEastonRows.Rows V₁ g (J A) (J W) (J L) (J Zero)) ∧
      J Q = Q' ∧ J G = G' := by
  obtain ⟨Q,hQ⟩ := PriorEastonConditions.exists_pool C (M:=M) A W L Bit Cutoff K hL
  obtain ⟨G,hG⟩ := PriorEastonRows.exists_pool C (M:=M) Q A W L Zero
  have hL' := exact_bounds_transfer M AC hΩ hΩK hU A L hL
  obtain ⟨Q',hQ'⟩ := PriorEastonConditions.exists_pool V₁ (M:=Z₁)
    (J A) (J W) (J L) (J Bit) (J Cutoff) (J K) hL'
  obtain ⟨G',hG'⟩ := PriorEastonRows.exists_pool V₁ (M:=Z₁) Q' (J A) (J W) (J L) (J Zero)
  have hQt := exact_conditions_transfer M AC hΩ hΩK hU Q A W L Bit Cutoff hQ
  have hGt := exact_rows_transfer M AC hΩ hΩK hU G Q A W L Zero hG
  have hEq : J Q = Q' := exact_set_unique V₁ (fun p => (hQt p).trans (hQ' p).symm)
  refine ⟨Q,G,Q',G',hQ,hG,hQ',hG',hEq,exact_set_unique V₁ (fun g => ?_)⟩
  exact (hGt g).trans ((hEq.symm ▸ (hG' g)).symm)

#print axioms paired_exact_pools
end KYGroundModel.PriorEastonTransport
