import KYOriginalSpectorZF

/-! Coded ordinary ultrafilters for the original Spector theorem.
No κ-completeness, nonprincipality, or well-foundedness is imposed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 750000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

structure SpectorUltrafilter (K U : A) : Prop where
  proper : R K U ∧ ∀ s, R s U → sub R s K ∧ ∃ i, R i s
  upward : ∀ s, R s U → ∀ t, sub R t K ∧ sub R s t → R t U
  inter : ∀ s, R s U → ∀ t, R t U → Large R K U (fun i => R i s ∧ R i t)
  ultra : ∀ s, sub R s K → R s U ∨ Large R K U (fun i => ¬ R i s)

theorem SpectorUltrafilter.ofComplete {U : A} (H : CompleteMeasure R M K U) :
    SpectorUltrafilter R K U := ⟨H.proper,H.upward,H.inter,H.ultra⟩

def properOwnedMeasure {U : A} (hU : SpectorUltrafilter R K U) : InternalU (data R M K) where
  Large := LargeTrace R K U
  whole := ⟨K,hU.proper.1,fun _ h => h,fun i => ⟨fun _ => trivial,fun _ => i.property⟩⟩
  proper := by
    rintro ⟨b,hb,hsub,hread⟩
    obtain ⟨z,hz⟩ := (hU.proper.2 _ hb).2
    exact (hread ⟨z,hsub z hz⟩).1 hz
  upwards := by
    rintro P Q _ ⟨c,hc,hQc⟩ hPQ ⟨b,hb,hbK,hPb⟩
    have hbc : sub R b c := fun z hz => (hQc ⟨z,hbK z hz⟩).2 (hPQ _ ((hPb ⟨z,hbK z hz⟩).1 hz))
    exact ⟨c,hU.upward b hb c ⟨hc,hbc⟩,hc,hQc⟩
  intersection := by
    rintro P Q _ _ ⟨b,hb,_,hPb⟩ ⟨c,hc,_,hQc⟩
    obtain ⟨d,hd,hread⟩ := hU.inter b hb c hc
    refine ⟨d,hd,fun z hz => ((hread z).1 hz).1,fun i => ?_⟩
    exact (hread i.val).trans ⟨fun h => ⟨(hPb i).1 h.2.1,(hQc i).1 h.2.2⟩,
      fun h => ⟨i.property,(hPb i).2 h.1,(hQc i).2 h.2⟩⟩
  complement := by
    rintro P ⟨b,hb,hread⟩
    constructor
    · rintro ⟨c,hc,_,hneg⟩ ⟨d,hd,_,hpos⟩
      obtain ⟨v,hv,he⟩ := hU.inter c hc d hd
      obtain ⟨i,hi⟩ := (hU.proper.2 v hv).2
      obtain ⟨hik,hic,hid⟩ := (he i).1 hi
      exact (hneg ⟨i,hik⟩).1 hic ((hpos ⟨i,hik⟩).1 hid)
    · intro hNP
      rcases hU.ultra b hb with h|⟨c,hc,hC⟩
      · exact (hNP ⟨b,h,hb,hread⟩).elim
      · exact ⟨c,hc,fun z hz => ((hC z).1 hz).1,
          fun i => (hC i.val).trans ⟨fun h => (not_congr (hread i)).1 h.2,
            fun h => ⟨i.property,(not_congr (hread i)).2 h⟩⟩⟩


theorem spector_theorem_2_5_owned {U : A} (hU : SpectorUltrafilter R K U) :
    let F := properOwnedMeasure R M K hU
    let C := sourceClosure R M K (actual_internal_rank_bounds R M)
    (Spector.DiagonalElementary C F ↔ UChoice F) ∧
    (Spector.Extensional (ultraMem C F) ↔ UChoice F) ∧
    (Spector.DetectsEmpty C F (InternalOmega.zero R M) ↔ UChoice F) :=
  spector_theorem_2_5 R M K (properOwnedMeasure R M K hU)

#print axioms spector_theorem_2_5_owned
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
