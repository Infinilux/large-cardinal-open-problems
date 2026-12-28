import KYPortableMeasureNormal

set_option Elab.async false
set_option maxHeartbeats 165000

namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega
open ZFSyntax GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
open GlobalUltrapowerSentence Q42Theory
open PriorGroundWellOrderTransfer (groundWellOrderingSentence wellOrderingOfAt uniqueLeastAt leastAt)
open GroundRelationRecursion (subsetsAt)
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem realize_namedChoice :
    realize R groundWellOrderingSentence emptyEnv ↔ NamedChoice R M := by
  simp only [groundWellOrderingSentence,wellOrderingOfAt,uniqueLeastAt,leastAt,NamedChoice,
    LeastNamed,sub,subsetsAt,edge,realize_bAll,realize_bEx,realize_all,realize_imp,realize,
    Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize_pairMemAt_any R M]
  refine forall_congr' (fun B => exists_congr (fun W => forall_congr' (fun X => ?_)))
  exact ⟨fun h hs hn => h ⟨hs,hn.imp (fun _ h => ⟨h,True.intro⟩)⟩,
    fun h hp => h hp.1 (hp.2.imp (fun _ h => h.1))⟩

end KYGroundModel.PortableMeasure

namespace KYGroundModel.Q42Theory
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel.InternalZF
open ZFSyntax CriticalSentenceParts UltrapowerSentence GlobalUltrapowerSentence PortableMeasure
open KYFinalRank (memLanguage)
open PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open scoped Classical FirstOrder
universe u
variable {A : Type u}

def normalSourceSentence : Formula 0 :=
  .ex (.ex (.ex ((omegaAt 2).and ((uncountableCardinalAt 1 2).and (normalMeasureAt 1 0)))))

/-- Explicit measured-ordinal witness version. The κ argument is
identical before and after normalization. -/
theorem normalize_source_witness (R : A → A → Prop) (M : WModelOfZF R)
    (hChoice : realize R groundWellOrderingSentence Axioms.emptyEnv) {ω K U : A}
    (hω : realize R (omegaAt 2) (vec3 U K ω))
    (hK : realize R (uncountableCardinalAt 1 2) (vec3 U K ω))
    (hU : realize R (measureAt 1 0) (vec3 U K ω)) :
    ∃ V, realize R (normalMeasureAt 1 0) (vec3 V K ω) := by
  have AC := (realize_namedChoice R M).1 hChoice
  have hω' : ω = KaragilaYuan.SyntacticForcingModel.InternalOmega.omega R M :=
    (realize_omega_model R M 2 (vec3 U K ω)).1 hω
  have hK' := codedOrdinal_of_internal_uncountableCardinal R M 1 2 (vec3 U K ω) hK
  have hU' := (realize_measure R M 1 0 (vec3 U K ω)).1 hU
  have hωK : R ω K := hK.2.1
  obtain ⟨_,V,_,_,hV,hNorm⟩ := normalize_internal R M AC (hω' ▸ hωK) hK' hU'
  exact ⟨V,(realize_normal_measure R M 1 0 (vec3 V K ω)).2 ⟨hV,hNorm⟩⟩

private theorem forget_measure_slot (R : A → A → Prop)
    (φ : Formula 2) (U V K ω : A) :
    realize R (φ.rename Fin.succ) (vec3 U K ω) ↔
      realize R (φ.rename Fin.succ) (vec3 V K ω) :=
  (realize_rename R φ Fin.succ (vec3 U K ω)).trans
    (realize_rename R φ Fin.succ (vec3 V K ω)).symm

private theorem omega_slot :
    omegaAt (2 : Fin 3) = (omegaAt (1 : Fin 2)).rename Fin.succ := rfl

private theorem uncountable_slot :
    uncountableCardinalAt (1 : Fin 3) 2 =
      (uncountableCardinalAt (0 : Fin 2) 1).rename Fin.succ := rfl

/-- Every model of the exact plain measurable theory already realizes
the normal-measure sentence, using only externally standard ZFC axioms. -/
theorem source_realizes_normal (R : A → A → Prop) (H : RealizesTheory R sourceTheory) :
    realize R normalSourceSentence Axioms.emptyEnv := by
  obtain ⟨M,hChoice,hMeas⟩ := (realizes_source_iff R).1 H
  change (∃ ω K U : A, realize R (omegaAt 2) (vec3 U K ω) ∧
    realize R (uncountableCardinalAt 1 2) (vec3 U K ω) ∧
    realize R (measureAt 1 0) (vec3 U K ω)) at hMeas
  obtain ⟨ω,K,U,hω,hK,hU⟩ := hMeas
  obtain ⟨V,hV⟩ := normalize_source_witness R M hChoice hω hK hU
  change ∃ ω K V : A, realize R (omegaAt 2) (vec3 V K ω) ∧
    realize R (uncountableCardinalAt 1 2) (vec3 V K ω) ∧
    realize R (normalMeasureAt 1 0) (vec3 V K ω)
  refine ⟨ω,K,V,?_,?_,hV⟩
  · rw [omega_slot] at hω ⊢
    exact (forget_measure_slot R (omegaAt 1) U V K ω).1 hω
  · rw [uncountable_slot] at hK ⊢
    exact (forget_measure_slot R (uncountableCardinalAt 0 1) U V K ω).1 hK

theorem source_models_normal [memLanguage.Structure A] (H : A ⊨ Source) :
    A ⊨ compileSentence normalSourceSentence :=
  (compileSentence_realize _).2 (source_realizes_normal membershipRelation
    ((mathlibTheory_models_iff _).1 H))

#print axioms normalize_source_witness
#print axioms source_realizes_normal
#print axioms source_models_normal
end KYGroundModel.Q42Theory

