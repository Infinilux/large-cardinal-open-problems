import KYOriginalSection3Semantics
import KYOriginal33Paired
import KYOriginal33TarskiFromRaw

/-! The external-standard rank obstruction implies the exact negative
first-order clause: native Tarski certificates give standard
elementarity for every candidate owned graph. The positive converse
(Tarski table construction for the lifted graph) is not used here. -/
namespace KYGroundModel.OriginalSection3
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed ZFSyntax FiniteRowTransfer GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem semantic33_excludes_pure_closed_swapped {κ : A} (sem : Semantic33At R M κ) :
    ¬ realize R (someCountablyClosedRankCriticalAt (1 : Fin 2) 0)
      (![InternalOmega.omega R M,κ] : Fin 2 → A) := by
  obtain ⟨D,hD,⟨_,_,_,pos⟩,negative⟩ := sem
  obtain ⟨κD,_,_⟩ := pos.moves
  intro h
  let env : Fin 2 → A := ![InternalOmega.omega R M,κ]
  change realize R (someCountablyClosedRankCriticalAt (1 : Fin 2) 0) env at h
  obtain ⟨D',T,G,crit,closed⟩ := h
  let ρ := extend G (extend T (extend D' env))
  have hCrit : realize R (rankCriticalAt (4 : Fin 5) 3 2 1 0) ρ := crit
  obtain ⟨κOrd,hD',tr,funCode,movement,tarski⟩ :=
    (realizes_rankCritical R M 4 3 2 1 0 ρ).1 hCrit
  have ord : CodedOrdinal R κ :=
    (realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => κ)).1
      ((realize_nativeOrdinal R 0 (fun _ : Fin 1 => κ)).2 κOrd)
  have eq : D' = D := hierarchy_stage_unique R M (CodedOrdinal.succ R M ord) hD' hD
  subst D'
  have hTarski : realize R (TarskiElementarity.elementaryAt (3 : Fin 5) 2 1 0)
      (extend G (extend T (extend D env))) := tarski
  obtain ⟨_,e,he,helem⟩ := NativeTarski.elementary_of_realize R M 3 2 1 0
    (extend G (extend T (extend D env))) ⟨κ,κD⟩ hTarski
  have reads (x : {a : A // R a D}) (y : A) :
      FiniteRowTransfer.Edge R G x.val y ↔ y = (e x).val :=
    ⟨fun h => funCode.single _ _ _ ((rankGraph_edge_iff R M _ _ _).1 h) (he x),
      fun h => h.symm ▸ (rankGraph_edge_iff R M _ _ _).2 (he x)⟩
  have E : Rank33Map R κ D T G e := by
    refine ⟨tr,(fun φ ν => (helem φ ν).symm),reads,?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,y,hx,_,ep⟩ := funCode.entries p hp
      let a : {a : A // R a D} := ⟨x,hx⟩
      have hpR := (rankGraph_pair_iff R M _ _ _).2 ep
      exact ⟨a,(reads a y).1 ⟨p,hp,hpR⟩ ▸ hpR⟩
    · intro x hx
      exact ((reads x x.val).1 (movement.1 x.val hx)).symm
    · obtain ⟨v,hv,hkv,hG⟩ := movement.2
      have eq' := (reads ⟨κ,κD⟩ v).1 hG
      exact ⟨κD,eq' ▸ hkv,eq' ▸ hv⟩
  exact negative T G e E ((realize_rankGraph_countablyClosed R M 3 1
    (extend G (extend T (extend D env)))).1 closed)

#print axioms semantic33_excludes_pure_closed_swapped
end KYGroundModel.OriginalSection3
