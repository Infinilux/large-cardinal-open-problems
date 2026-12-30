import KYPortableEastonBoundedPower
import KYPortableEastonHistoryUnion
import KYSyntacticInternalRankBounds
import KYSyntacticMeasuredSquare

/-! The actual source Easton pool has model-owned size at most κ.
Each bounded five-coordinate box obtains an actual decoder below κ.
The picked injection graph is shared, and the machine code remembers
the least literal bound and the local number. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open InternalSeed (FunctionCode)
open KYGroundModel.UltrapowerSentence (boundedAll)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1650000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def boxCodecAt {n} (K β I : Fin n) : Formula n :=
  .ex ((finitePowerAt 9 β.succ 0).and (injectionAt 0 K.succ I.succ))

private theorem realize_boxCodecAt {n} (K β I : Fin n) (ρ : Fin n → A) :
    realize R (boxCodecAt K β I) ρ ↔
      CodedInjection R M (finitePower R M 9 (ρ β)) (ρ K) (ρ I) := by
  simp only [boxCodecAt,realize,realize_finitePowerAt R M,realize_injectionAt R M]
  constructor
  · rintro ⟨X,e,hX⟩
    change X=finitePower R M 9 (ρ β) at e
    change CodedInjection R M X (ρ K) (ρ I) at hX
    exact e ▸ hX
  · intro h
    exact ⟨_,rfl,h⟩

theorem exists_old_box_code_table (AC : NamedChoice R M)
    {K : A} (hK : CodedOrdinal R K) (hStrong : CodedStrongLimit R M K) :
    ∃ B G, FunctionCode R M G K B ∧
      ∀ β I, ordEdge R M G β I → CodedInjection R M (finitePower R M 9 β) K I := by
  have ex (β : A) (hβ : R β K) :
      ∃ I, CodedInjection R M (finitePower R M 9 β) K I := by
    obtain ⟨γ,I,hγ,hI⟩ := finitePower_injects_below_strongLimit R M 9 hStrong hβ
    exact ⟨I,hI.sub_codomain R M (fun i hi => hK.1 i γ hi hγ)⟩
  let P β I := CodedInjection R M (finitePower R M 9 β) K I
  let φ : Formula 3 := boxCodecAt 2 1 0
  have read (β I : A) : realize R φ (extend I (extend β ![K])) ↔ P β I :=
    realize_boxCodecAt R M 2 1 0 _
  obtain ⟨B,hB⟩ := collection_of_rank_bounds R M (actual_internal_rank_bounds R M) φ ![K] K
  let ψ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and (boxCodecAt 3 1 0)))
  have hψ : Def R (fun p => ∃ β I, p=pair R M β I ∧ P β I) := by
    refine ⟨1,ψ,![K],fun p => ?_⟩
    simp only [ψ,P,realize,realize_pairAt_any R M,realize_boxCodecAt R M]
    rfl
  obtain ⟨G,hG,hRead⟩ := choose_history_rows R M AC K B P hψ (fun β hβ => by
    obtain ⟨I,hI⟩ := ex β hβ
    obtain ⟨L,hL,e⟩ := hB β hβ ⟨I,(read β I).2 hI⟩
    exact ⟨L,hL,(read β L).1 e⟩)
  exact ⟨B,G,hG,hRead⟩

def FirstBox (p β : A) : Prop :=
  TupleBound R M p β ∧ ∀ γ, R γ β → ¬ TupleBound R M p γ

private def firstBoxAt {n} (p β : Fin n) : Formula n :=
  (tupleBoundAt p β).and (boundedAll β (.not (tupleBoundAt p.succ 0)))

private theorem realize_firstBoxAt {n} (p β : Fin n) (ρ : Fin n → A) :
    realize R (firstBoxAt p β) ρ ↔ FirstBox R M (ρ p) (ρ β) := by
  simp only [firstBoxAt,realize,realize_model_boundedAll R,realize_tupleBoundAt R M,FirstBox]
  rfl

theorem exists_first_box {p K : A} (hK : CodedOrdinal R K)
    (hP : ∃ β, R β K ∧ TupleBound R M p β) :
    ∃ β, R β K ∧ FirstBox R M p β := by
  let ψ : Def R (TupleBound R M p) := ⟨1,tupleBoundAt 1 0,![p],fun β =>
    realize_tupleBoundAt R M 1 0 _⟩
  let B := sep R M K ψ
  have hB := mem_sep R M K ψ
  obtain ⟨β,hβ,hm⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) B
    (hP.imp (fun β e => (hB β).2 e))
  obtain ⟨hβK,hT⟩ := (hB β).1 hβ
  exact ⟨β,hβK,hT,fun γ hγ hγT =>
    hm γ hγ ((hB γ).2 ⟨hK.1 γ β hγ hβK,hγT⟩)⟩

private def boxEncodeAt {n} (K G Sq p k : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((Formula.mem 3 K.succ.succ.succ.succ).and
      ((firstBoxAt p.succ.succ.succ.succ 3).and
        ((pairMemAt G.succ.succ.succ.succ 3 2).and
          ((pairMemAt 2 p.succ.succ.succ.succ 1).and
            ((pairAt 0 3 1).and (pairMemAt Sq.succ.succ.succ.succ 0 k.succ.succ.succ.succ)))))))))

def BoxEncode (K G Sq p k : A) : Prop :=
  ∃ β I t, R β K ∧ FirstBox R M p β ∧ ordEdge R M G β I ∧ ordEdge R M I p t ∧
    ordEdge R M Sq (pair R M β t) k

private theorem realize_boxEncodeAt {n} (K G Sq p k : Fin n) (ρ : Fin n → A) :
    realize R (boxEncodeAt K G Sq p k) ρ ↔ BoxEncode R M (ρ K) (ρ G) (ρ Sq) (ρ p) (ρ k) := by
  simp only [boxEncodeAt,realize,BoxEncode,ordEdge,realize_firstBoxAt R M,
    realize_pairMemAt_any R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨β,I,t,c,hβ,hB,hG,hI,he,hSq⟩
    exact ⟨β,I,t,hβ,hB,hG,hI,he ▸ hSq⟩
  · rintro ⟨β,I,t,hβ,hB,hG,hI,hSq⟩
    exact ⟨β,I,t,_,hβ,hB,hG,hI,rfl,hSq⟩

theorem source_Easton_literal_size {K Q Sq : A} (AC : NamedChoice R M)
    (hK : CodedOrdinal R K) (hStrong : CodedStrongLimit R M K)
    (hSq : CodedInjection R M (product R M K K) K Sq)
    (hQ : ∀ p, R p Q → ∃ β, R β K ∧ TupleBound R M p β) :
    ∃ E, CodedInjection R M Q K E := by
  obtain ⟨B,G,hG,hRead⟩ := exists_old_box_code_table R M AC hK hStrong
  let φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (boxEncodeAt 3 4 5 1 0)))
  have hφ : Def R (fun x => ∃ p k, x=pair R M p k ∧ BoxEncode R M K G Sq p k) := by
    refine ⟨3,φ,![K,G,Sq],fun x => ?_⟩
    simp only [φ,realize,realize_pairAt_any R M,realize_boxEncodeAt R M]
    rfl
  obtain ⟨E,hE,hEnt⟩ := owned_graph_trace R M Q K _ hφ
  refine ⟨E,CodedInjection.of_trace R M hE hEnt ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨β,hβ,hFirst⟩ := exists_first_box R M hK (hQ p hp)
    obtain ⟨I,_,eG⟩ := hG.total β hβ
    have hInj := hRead β I eG
    have hP := condition_in_finitePower R M (CodedOrdinal.member R M hK hβ) hFirst.1
    obtain ⟨t,ht,eI⟩ := hInj.total p hP
    obtain ⟨k,hk,eSq⟩ := hSq.total _ ((pair_mem_product R M K K β t).2 ⟨hβ,ht⟩)
    exact ⟨k,hk,β,I,t,hβ,hFirst,eG,eI,eSq⟩
  · rintro p k l _ _ _ ⟨β,I,t,hβ,hB,eG,eI,eSq⟩ ⟨γ,J,s,hγ,hB',eG',eI',eSq'⟩
    have e : β=γ := by
      rcases hK.2 β γ hβ hγ with e | e | e
      · exact e
      · exact (hB'.2 β e hB.1).elim
      · exact (hB.2 γ e hB'.1).elim
    subst γ
    have e' := hG.single _ _ _ eG eG'
    subst J
    have et := (hRead β I eG).single _ _ _ eI eI'
    exact hSq.single _ _ _ eSq (et.symm ▸ eSq')
  · rintro p q k _ _ _ ⟨β,I,t,hβ,hB,eG,eI,eSq⟩ ⟨γ,J,s,hγ,hB',eG',eI',eSq'⟩
    obtain ⟨eβ,et⟩ := pair_inj R M (hSq.one _ _ _ eSq eSq')
    subst γ
    subst s
    have e' := hG.single _ _ _ eG eG'
    subst J
    exact (hRead β I eG).one _ _ _ eI eI'

/-- Actual source old forcing Q, not an arbitrary small dense suborder. -/
theorem ActualSource.condition_pool_injects_into_measured_cut {D C Cuts K U : A}
    (src : ActualSource R M D C Cuts K) (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) (hStrong : CodedStrongLimit R M K) :
    ∃ E, CodedInjection R M src.Q K E := by
  obtain ⟨Sq,hSq⟩ := coded_square_of_completeMeasure R M hU src.geometry.kappaInitial.1
  exact source_Easton_literal_size R M AC src.geometry.kappaInitial.1 hStrong hSq
    (fun p hp => ActualSource.condition_tupleBound R M src hp)

#print axioms source_Easton_literal_size
#print axioms ActualSource.condition_pool_injects_into_measured_cut
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
