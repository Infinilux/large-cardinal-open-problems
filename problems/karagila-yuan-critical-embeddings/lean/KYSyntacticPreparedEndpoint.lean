import KYSyntacticSuccessorPreservation
import KYSyntacticMeasuredPreservation
import KYPortableCheckOmega

/-! Literal preparation targets for the one measurable input. The syntax is
the already frozen Q4.2 source and prepared language. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.CriticalSentenceParts (emptyAt succAt inductiveAt omegaAt subsetAt)
open KYGroundModel.CriticalClosedBound (injectsAt)
open KYGroundModel.GlobalUltrapowerSentence (uncountableCardinalAt)
open KYGroundModel.PriorEastonStages (internalPowerAt succCardAt bijAt)
open KYGroundModel.UltrapowerSentence (normalMeasureAt)
open KYGroundModel.PortableMeasure
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

universe u
variable {A B : Type u} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S)
variable (e : EndExtension R S)

theorem realize_inductiveAt_internal {n} (x : Fin n) (ρ : Fin n → A) :
    realize R (inductiveAt x) ρ ↔ InternalOmega.Inductive R M (ρ x) := by
  simp only [inductiveAt, emptyAt, realize, Axioms.realize_all, Axioms.realize_imp,
    InternalOmega.Inductive]
  constructor
  · rintro ⟨⟨z,hz,hz'⟩, hs⟩
    have he : z=InternalOmega.zero R M := ext R M _ _ (fun v =>
      ⟨fun h => (hz' v h).elim,fun h => (InternalOmega.not_mem_zero R M v h).elim⟩)
    refine ⟨he ▸ hz,?_⟩
    intro a ha
    obtain ⟨b,hb,hb'⟩ := hs a ha
    have he' : b=InternalOmega.succ R M a :=
      (InternalOmega.realize_successorAt R M 1 0 (extend b (extend a ρ))).1 hb'
    exact he' ▸ hb
  · rintro ⟨hz,hs⟩
    exact ⟨⟨_,hz,InternalOmega.not_mem_zero R M⟩,
      fun a ha => ⟨_,hs a ha,(InternalOmega.realize_successorAt R M 1 0
        (extend (InternalOmega.succ R M a) (extend a ρ))).2 rfl⟩⟩

theorem realize_omegaAt_internal {n} (x : Fin n) (ρ : Fin n → A) :
    realize R (omegaAt x) ρ ↔ ρ x=InternalOmega.omega R M := by
  simp only [omegaAt, realize, Axioms.realize_all, Axioms.realize_imp,
    realize_inductiveAt_internal R M, subsetAt]
  change (InternalOmega.Inductive R M (ρ x) ∧
    ∀ t, InternalOmega.Inductive R M t → sub R (ρ x) t) ↔ _
  constructor
  · rintro ⟨hi,hmin⟩
    exact ext R M _ _ (fun a =>
      ⟨fun ha => (InternalOmega.mem_omega R M a).2 (fun t ht => hmin t ht a ha),
       fun ha => (InternalOmega.mem_omega R M a).1 ha _ hi⟩)
  · intro he
    rw [he]
    exact ⟨InternalOmega.omega_inductive R M,fun t ht a ha =>
      (InternalOmega.mem_omega R M a).1 ha t ht⟩

theorem EndExtension.omega_map :
    e.map (InternalOmega.omega R M) = InternalOmega.omega S N := by
  apply InternalAtomic.PortableCheck.omega_agrees_of_exact_members R M S N e.map
  intro x y
  exact ⟨fun h => by obtain ⟨z,hz,he⟩ := e.lift_member x y h; exact ⟨z,hz,he.symm⟩,
    fun ⟨z,hz,he⟩ => he.symm ▸ (e.mem_iff _ _).2 hz⟩

theorem coded_diagonal_injection (b : A) : ∃ F, CodedInjection R M b (product R M b b) F := by
  let φ : Formula 1 := .ex (.ex ((pairAt 2 1 0).and (pairAt 0 1 1)))
  have hDef : Def R (fun p => ∃ x z, p=pair R M x z ∧ z=pair R M x x) :=
    ⟨0,φ,Axioms.emptyEnv,fun p => by simp only [φ,realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M b (product R M b b)
    (fun x z => z = pair R M x x) hDef
  refine ⟨F,CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_⟩
  · intro x hx
    exact ⟨_,(pair_mem_product R M b b x x).2 ⟨hx,hx⟩,rfl⟩
  · intro x y z _ _ _ hy hz
    exact hy.trans hz.symm
  · intro x y z _ _ _ hx hy
    exact (pair_inj R M (hx.symm.trans hy)).1

theorem realize_uncountableCardinalAt_internal {n} (k w : Fin n) (ρ : Fin n → A) :
    realize R (uncountableCardinalAt k w) ρ ↔ CodedOrdinal R (ρ k) ∧ R (ρ w) (ρ k) ∧
      (∀ a, R a (ρ k) → ¬ ∃ f, CodedInjection R M (ρ k) a f) := by
  simp only [uncountableCardinalAt,realize,realize_ordinalAt_internal R M,
    realize_bAll,realize_injectsAt_internal R M]
  rfl

theorem uncountableCardinal_of_complete {K W U : A}
    (hK : CodedOrdinal R K) (hWK : R W K) (hU : CompleteMeasure R M K U) :
    CodedOrdinal R K ∧ R W K ∧ (∀ a, R a K → ¬ ∃ f, CodedInjection R M K a f) := by
  refine ⟨hK,hWK,?_⟩
  intro a ha hf
  obtain ⟨f,hf⟩ := hf
  obtain ⟨g,hg⟩ := coded_diagonal_injection R M a
  obtain ⟨t,ht⟩ := coded_compose R M hf hg
  exact CompleteMeasure.no_short_square_embedding R M hU ha ⟨t,ht⟩

theorem realize_internalPowerAt_internal {n} (a p : Fin n) (ρ : Fin n → A) :
    realize R (internalPowerAt a p) ρ ↔ ∀ z, R z (ρ p) ↔ sub R z (ρ a) := by
  simp only [internalPowerAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    GroundRelationRecursion.subsetsAt,Axioms.realize_imp,sub]
  rfl

/-- Exact preparation sentence from the remaining ordinary-forcing inputs:
the end extension adds no subsets of κ and has a coded bijection from
the old κ⁺ to the unchanged P(κ). Choice in the extension is a separate
clause of the prepared *theory*, not assumed by this sentence lemma. -/
theorem EndExtension.realize_normalGCH_of_noNewSubsets_and_bij
    {bound K theta U : A} {F : B} (hOK : R (InternalOmega.omega R M) K)
    (hCard : CodedSuccessorCard R M bound K theta)
    (hMeas : CompleteMeasure R M K U) (hNorm : PressesDown R M K U)
    (hNew : NoNewSubsetsAt R S e K)
    (hBij : CodedBijection S N (e.map theta) (power S N (e.map K)) F) :
    realize S Q42Theory.normalGCHSentence Axioms.emptyEnv := by
  have hK := CodedOrdinal.member R M hCard.2.1.1 hCard.2.2.1
  have hNorm' := e.normalMeasure_of_noNewSubsets R S M N hK hNew hMeas hNorm
  have hSucc := e.codedSuccessorCard_of_measured_noNewSubsets R M S N hCard hMeas hNew
  have hOK' : S (InternalOmega.omega S N) (e.map K) :=
    (e.omega_map R S M N) ▸ (e.mem_iff _ _).2 hOK
  have hInf := uncountableCardinal_of_complete S N (e.codedOrdinal_map R S hK) hOK' hNorm'.1
  simp only [Q42Theory.normalGCHSentence,Q42Theory.localGCHAt,realize,
    realize_omegaAt_internal S N,realize_uncountableCardinalAt_internal S N,
    realize_normal_measure S N,realize_succCardAt_internal S N,
    realize_internalPowerAt_internal S,realize_bijAt_internal S N]
  exact ⟨InternalOmega.omega S N,e.map K,e.map U,rfl,hInf,hNorm',
    e.map bound,e.map theta,power S N (e.map K),F,hSucc,mem_power S N _,hBij⟩

#print axioms realize_omegaAt_internal
#print axioms EndExtension.omega_map
#print axioms uncountableCardinal_of_complete
#print axioms EndExtension.realize_normalGCH_of_noNewSubsets_and_bij
end KaragilaYuan.SyntacticForcingModel.InternalZF
