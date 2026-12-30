import KYPortableActualHighClosure
import KYOriginalEastonPool

/-! Internal length-<κ⁺ high-tail closure for the original paper's
Add(α,α) coordinates. Regularity of α gives a common strict bound for
the slices of the entire owned history before doing the small packing.
-/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open InternalSeed (FunctionCode)
open UltrapowerSentence (boundedAll)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1600000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "edge₀" => InternalSeed.Edge R M

def SliceBoundCandidate (F α i b : A) : Prop :=
  ∃ p E J, edge₀ F i p ∧ CoordinateSlice R M p α E ∧ CodedInjection R M E b J

private def sliceBoundAt {n} (F α i b : Fin n) : Formula n :=
  .ex (.ex (.ex ((pairMemAt F.succ.succ.succ i.succ.succ.succ 2).and
    ((PriorEastonConditions.coordSliceAt 2 α.succ.succ.succ 1).and
      (injectionAt 1 b.succ.succ.succ 0)))))

private theorem realize_sliceBoundAt {n} (F α i b : Fin n) (ρ : Fin n → A) :
    realize R (sliceBoundAt F α i b) ρ ↔
      SliceBoundCandidate R M (ρ F) (ρ α) (ρ i) (ρ b) := by
  simp only [sliceBoundAt,realize,SliceBoundCandidate,InternalSeed.Edge,realize_pairMemAt_any R M,
    realize_slice R M,realize_injectionAt R M]
  rfl

theorem common_small_slice_bound {Q a F D Ω L Bit Cuts α : A}
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (pool : Pool R M Q D Ω L Bit Cuts) (hF : FunctionCode R M F a Q)
    (width : WidthIdentity R D L) (hα : R α D) (haα : R a α)
    (hReg : realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α)) :
    ∃ b, R b α ∧ ∀ i, R i a → SliceBoundCandidate R M F α i b := by
  let P := SliceBoundCandidate R M F α
  let φ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and (sliceBoundAt 3 4 1 0)))
  have hφ : Def R (fun z => ∃ i b, z=pair R M i b ∧ P i b) := by
    refine ⟨2,φ,![F,α],fun z => ?_⟩
    simp only [φ,realize,P,realize_pairAt_any R M,realize_sliceBoundAt R M]
    rfl
  obtain ⟨T,hT,hRead⟩ := choose_history_rows R M AC a α P hφ (by
    intro i hi
    obtain ⟨p,hp,e⟩ := hF.total i hi
    obtain ⟨L',E,J,b,hb,hL,hE,hJ⟩ := ((pool p).1 hp).small α hα
    have eL := ((width α L').1 hL).2
    exact ⟨b,eL ▸ hb,p,E,J,e,hE,hJ⟩)
  simp only [PriorEastonStages.regularAt,realize,realize_model_boundedAll R,
    realize_cardAt_internal R M,InternalSeed.realize_arrowAt_any R M,
    realize_cofinal_graph R M] at hReg
  have hN : ¬ ∀ z, R z α → ∃ i b, R i a ∧ R b α ∧ edge₀ T i b ∧ (R z b ∨ z=b) :=
    fun h => hReg.2 a haα ⟨T,hT,h⟩
  push Not at hN
  obtain ⟨b,hb,hLess⟩ := hN
  refine ⟨b,hb,fun i hi => ?_⟩
  obtain ⟨d,hd,e⟩ := hT.total i hi
  have hn := hLess i d hi hd e
  have hdb : R d b := (hReg.1.1.2 b d hb hd).resolve_left hn.2 |>.resolve_left hn.1
  obtain ⟨p,E,J,hp,hE,hJ⟩ := hRead i d e
  obtain ⟨I,hI⟩ := coded_inclusion R M
    (fun x hx => (CodedOrdinal.member R M hReg.1.1 hb).1 x d hx hdb)
  obtain ⟨K,hK⟩ := coded_compose R M hJ hI
  exact ⟨p,E,K,hp,hE,hK⟩

private def selectSliceInjAt {n} (F α b i J : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt F.succ.succ i.succ.succ 1).and
    ((PriorEastonConditions.coordSliceAt 1 α.succ.succ 0).and
      (injectionAt 0 b.succ.succ J.succ.succ))))

def BoundedSliceInjection (F α b i J : A) : Prop :=
  ∃ p E, edge₀ F i p ∧ CoordinateSlice R M p α E ∧ CodedInjection R M E b J

private theorem realize_selectSliceInjAt {n} (F α b i J : Fin n) (ρ : Fin n → A) :
    realize R (selectSliceInjAt F α b i J) ρ ↔
      BoundedSliceInjection R M (ρ F) (ρ α) (ρ b) (ρ i) (ρ J) := by
  simp only [selectSliceInjAt,realize,BoundedSliceInjection,InternalSeed.Edge,realize_pairMemAt_any R M,
    realize_slice R M,realize_injectionAt R M]
  rfl

theorem choose_bounded_slice_injections {a F α b : A}
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (hEx : ∀ i, R i a → SliceBoundCandidate R M F α i b) :
    ∃ B G, FunctionCode R M G a B ∧
      ∀ i J, edge₀ G i J → BoundedSliceInjection R M F α b i J := by
  let φ : Formula 5 := selectSliceInjAt 2 3 4 1 0
  have hφ (i J : A) : realize R φ (extend J (extend i ![F,α,b])) ↔
      BoundedSliceInjection R M F α b i J := realize_selectSliceInjAt R M 2 3 4 1 0 _
  obtain ⟨B,hB⟩ := collection_of_rank_bounds R M (actual_internal_rank_bounds R M) φ ![F,α,b] a
  let ψ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (selectSliceInjAt 3 4 5 1 0)))
  have hψ : Def R (fun z => ∃ i J, z=pair R M i J ∧ BoundedSliceInjection R M F α b i J) := by
    refine ⟨3,ψ,![F,α,b],fun z => ?_⟩
    simp only [ψ,realize,realize_pairAt_any R M,realize_selectSliceInjAt R M]
    rfl
  obtain ⟨G,hG,hRead⟩ := choose_history_rows R M AC a B _ hψ (fun i hi => by
    obtain ⟨p,E,J,hp,hE,hJ⟩ := hEx i hi
    obtain ⟨J',hJ',e⟩ := hB i hi ⟨J,(hφ i J).2 ⟨p,E,hp,hE,hJ⟩⟩
    exact ⟨J',hJ',(hφ i J').1 e⟩)
  exact ⟨B,G,hG,hRead⟩

private def appearsAt {n} (F i z : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (.mem z.succ 0))

private theorem realize_appearsAt {n} (F i z : Fin n) (ρ : Fin n → A) :
    realize R (appearsAt F i z) ρ ↔ Appears R M (ρ F) (ρ i) (ρ z) := by
  simp only [appearsAt,realize,Appears,InternalSeed.Edge,realize_pairMemAt_any R M]
  rfl

private def earliestAt {n} (F i z : Fin n) : Formula n :=
  (appearsAt F i z).and (boundedAll i (.not (appearsAt F.succ 0 z.succ)))

private theorem realize_earliestAt {n} (F i z : Fin n) (ρ : Fin n → A) :
    realize R (earliestAt F i z) ρ ↔ Earliest R M (ρ F) (ρ i) (ρ z) := by
  simp only [earliestAt,realize,realize_model_boundedAll R,realize_appearsAt R M,Earliest]
  rfl

private def sliceGraphicAt {n} (F G Sq z k : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((earliestAt F.succ.succ.succ.succ 3 z.succ.succ.succ.succ).and
      ((pairMemAt G.succ.succ.succ.succ 3 2).and
        ((pairMemAt 2 z.succ.succ.succ.succ 1).and
          ((pairAt 0 3 1).and (pairMemAt Sq.succ.succ.succ.succ 0 k.succ.succ.succ.succ))))))))

private theorem realize_sliceGraphicAt {n} (F G Sq z k : Fin n) (ρ : Fin n → A) :
    realize R (sliceGraphicAt F G Sq z k) ρ ↔ SliceGraphic R M (ρ F) (ρ G) (ρ Sq) (ρ z) (ρ k) := by
  simp only [sliceGraphicAt,realize,SliceGraphic,InternalSeed.Edge,realize_earliestAt R M,
    realize_pairMemAt_any R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨i,J,b,c,hI,hG,hJ,hc,hSq⟩
    exact ⟨i,J,b,hI,hG,hJ,hc ▸ hSq⟩
  · rintro ⟨i,J,b,hI,hG,hJ,hSq⟩
    exact ⟨i,J,b,_,hI,hG,hJ,rfl,hSq⟩

theorem history_union_slice_injects_bounded {a F Q p α X B G Sq b ξ : A}
    (ha : CodedOrdinal R a) (hF : FunctionCode R M F a Q)
    (hP : HistoryUnion R M F p) (hX : CoordinateSlice R M p α X)
    (hG : FunctionCode R M G a B) (hChoose : ∀ i J, edge₀ G i J → BoundedSliceInjection R M F α b i J)
    (hSq : CodedInjection R M (product R M a b) ξ Sq) :
    ∃ J, CodedInjection R M X ξ J := by
  let Φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (sliceGraphicAt 3 4 5 1 0)))
  have hΦ : Def R (fun x => ∃ z k, x=pair R M z k ∧ SliceGraphic R M F G Sq z k) := by
    refine ⟨3,Φ,![F,G,Sq],fun x => ?_⟩
    simp only [Φ,realize,realize_pairAt_any R M,realize_sliceGraphicAt R M]
    rfl
  obtain ⟨J,hJ,hEnt⟩ := owned_graph_trace R M X ξ _ hΦ
  have hiType (z i : A) (h : Earliest R M F i z) : R i a := by
    obtain ⟨q,e,_⟩ := h.1
    exact (history_edge_typed R M hF e).1
  refine ⟨J,CodedInjection.of_trace R M hJ hEnt ?_ ?_ ?_⟩
  · intro z hz
    obtain ⟨hzp,t,eq⟩ := (hX z).1 hz
    obtain ⟨i,hi,hI⟩ := exists_earliest R M hP (fun i q he => (history_edge_typed R M hF he).1) hzp
    obtain ⟨J',_,eG⟩ := hG.total i hi
    obtain ⟨q,E,eF,hE,hInj⟩ := hChoose i J' eG
    obtain ⟨q',eF',hq'⟩ := hI.1
    have e := hF.single _ _ _ eF' eF
    have hZE := (hE z).2 ⟨e ▸ hq',t,eq⟩
    obtain ⟨b,hb,hJ'⟩ := hInj.total z hZE
    obtain ⟨k,hk,eSq⟩ := hSq.total _ ((pair_mem_product R M a _ i b).2 ⟨hi,hb⟩)
    exact ⟨k,hk,i,J',b,hI,eG,hJ',eSq⟩
  · rintro z k k' _ _ _ ⟨i,I,b,hI,eG,eI,eSq⟩ ⟨i',I',b',hI',eG',eI',eSq'⟩
    have e := earliest_unique R M ha (hiType z i hI) (hiType z i' hI') hI hI'
    subst i'
    have e' := hG.single _ _ _ eG eG'
    subst I'
    obtain ⟨_,_,_,_,hInj⟩ := hChoose i I eG
    have eb := hInj.single _ _ _ eI eI'
    exact hSq.single _ _ _ eSq (eb.symm ▸ eSq')
  · rintro z z' k _ _ _ ⟨i,I,b,hI,eG,eI,eSq⟩ ⟨i',I',b',hI',eG',eI',eSq'⟩
    obtain ⟨ei,eb⟩ := pair_inj R M (hSq.one _ _ _ eSq eSq')
    subst i'
    subst b'
    have e' := hG.single _ _ _ eG eG'
    subst I'
    obtain ⟨_,_,_,_,hInj⟩ := hChoose i I eG
    exact hInj.one _ _ _ eI eI'

theorem product_below_strong_limit {a b α : A} (hα : CodedOrdinal R α)
    (ha : R a α) (hb : R b α) (hStrong : CodedStrongLimit R M α) :
    ∃ ξ J, R ξ α ∧ CodedInjection R M (product R M a b) ξ J := by
  have h1 := CodedOrdinal.member R M hα ha
  have h2 := CodedOrdinal.member R M hα hb
  obtain ⟨c,hc,hac,hbc⟩ : ∃ c, R c α ∧ sub R a c ∧ sub R b c := by
    rcases CodedOrdinal.sub_or_sub R M h1 h2 with h | h
    · exact ⟨b,hb,h,fun _ e => e⟩
    · exact ⟨a,ha,fun _ e => e,h⟩
  obtain ⟨J,hJ⟩ := coded_inclusion R M hac
  obtain ⟨S,hS⟩ := coded_inclusion R M hbc
  obtain ⟨T,hT⟩ := coded_product R M hJ hS
  obtain ⟨K,hK⟩ := coded_inclusion_square_into_twice_power R M c
  obtain ⟨γ,V,hγ,hV⟩ := hStrong c hc
  obtain ⟨V',hV'⟩ := power_injection_of_coded R M hV
  obtain ⟨ξ,X,hξ,hX⟩ := hStrong γ hγ
  obtain ⟨P₁,p₁⟩ := coded_compose R M hT hK
  obtain ⟨P₂,p₂⟩ := coded_compose R M p₁ hV'
  obtain ⟨P₃,p₃⟩ := coded_compose R M p₂ hX
  exact ⟨ξ,P₃,hξ,p₃⟩

private theorem init_of_reg {δ : A}
    (h : realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ)) :
    CodedInitial R M δ :=
  (realize_cardAt_internal R M 0 (fun _ : Fin 1 => δ)).1 h.1

private theorem length_below_high_initial {κ Θ W a δ : A}
    (hΘ : CodedSuccessorCard R M W κ Θ) (ha : R a Θ)
    (hδ : CodedInitial R M δ) (hκδ : R κ δ) : R a δ := by
  rcases CodedOrdinal.compare R M hΘ.2.1.1 hδ.1 with e | h | h
  · exact e ▸ ha
  · exact hδ.1.1 a Θ ha h
  · exact (hΘ.2.2.2 δ h ⟨hδ,hκδ⟩).elim

private theorem original_history_union_lower_bound
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    {κ Θ W Q a F D Ω L Bit Cuts : A} (pool : Pool R M Q D Ω L Bit Cuts)
    (hΘ : CodedSuccessorCard R M W κ Θ) (ha : R a Θ)
    (hF : FunctionCode R M F a Q) (hDesc : CodedDescending R M Q a F)
    (width : WidthIdentity R D L)
    (hCuts : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (hStage : ∀ α, R α D → R (InternalOmega.zero R M) α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α)
    (high : ∀ i q α, edge₀ F i q → R α D → Active R M q α → R κ α) :
    ∃ p, R p Q ∧ HistoryUnion R M F p ∧ BelowHistory R M Q F p := by
  obtain ⟨p,hP⟩ := exists_history_union R M F
  have hO := CodedOrdinal.member R M hΘ.2.1.1 ha
  refine ⟨p,(pool p).2 ⟨history_union_valid R M pool hF hP,
    history_union_partial R M pool hO hF hDesc hP,?_,?_⟩,hP,history_union_below R M hP⟩
  · intro δ hδ
    obtain ⟨hz,hReg⟩ := hCuts δ hδ
    have hI := init_of_reg R M hReg
    by_cases h : R κ δ
    · have hLen := length_below_high_initial R M hΘ ha hI h
      exact history_union_bounded_at_regular_cut R M AC pool hF hP hδ hLen hReg
    · refine ⟨InternalOmega.zero R M,hz,fun α hα hαδ hAct => ?_⟩
      obtain ⟨i,q,he,hA⟩ := (history_union_active R M hP).1 hAct
      exact (h (hI.1.1 κ α (high i q α he hα hA) hαδ)).elim
  · intro α hα
    obtain ⟨hzero,hReg,hSL⟩ := hStage α hα
    have hI := init_of_reg R M hReg
    have hL : FiniteRowTransfer.Edge R L α α := (width α α).2 ⟨hα,rfl⟩
    let ψ : Def R (fun z => ∃ t, z = pair R M α t) := by
      refine ⟨1,.ex (pairAt 1 2 0),![α],fun z => ?_⟩
      simp only [realize,realize_pairAt_any R M]
      rfl
    let X := sep R M p ψ
    have hX : CoordinateSlice R M p α X := mem_sep R M p ψ
    by_cases h : ∃ i q, edge₀ F i q ∧ Active R M q α
    · obtain ⟨i,q,he,hA⟩ := h
      have hLen := length_below_high_initial R M hΘ ha hI (high i q α he hα hA)
      obtain ⟨b,hb,hCand⟩ := common_small_slice_bound R M AC pool hF width hα hLen hReg
      obtain ⟨B,G,hG,hRead⟩ := choose_bounded_slice_injections R M AC hCand
      obtain ⟨ξ,Sq,hξ,hSq⟩ := product_below_strong_limit R M hI.1 hLen hb hSL
      obtain ⟨J,hJ⟩ := history_union_slice_injects_bounded R M hO hF hP hX hG hRead hSq
      exact ⟨α,X,J,ξ,hξ,hL,hX,hJ⟩
    · have hEmpty : sub R X (InternalOmega.zero R M) := by
        intro z hz
        obtain ⟨hzp,t,et⟩ := (hX z).1 hz
        exact (h ((history_union_active R M hP).1 ⟨t,et ▸ hzp⟩)).elim
      obtain ⟨J,hJ⟩ := coded_inclusion R M hEmpty
      exact ⟨α,X,J,InternalOmega.zero R M,hzero,hL,hX,hJ⟩

theorem original_high_easton_prefix_closed {κ Θ W Q T D Ω L Bit Cuts : A}
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (pool : Pool R M Q D Ω L Bit Cuts) (highPool : HighPool R M Q T D κ)
    (hΘ : CodedSuccessorCard R M W κ Θ) (width : WidthIdentity R D L)
    (hCuts : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (hStage : ∀ α, R α D → R (InternalOmega.zero R M) α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α) :
    CodedPrefixClosure R M Θ T := by
  intro a F ha hF hDesc
  have hFQ : FunctionCode R M F a Q := by
    refine ⟨?_,?_,hF.single⟩
    · intro i hi
      obtain ⟨p,hp,h⟩ := hF.total i hi
      exact ⟨p,((highPool p).1 hp).1,h⟩
    · intro z hz
      obtain ⟨i,p,hi,hp,h⟩ := hF.entries z hz
      exact ⟨i,p,hi,((highPool p).1 hp).1,h⟩
  have hDescQ : CodedDescending R M Q a F := by
    intro i j p q hi hj hij _ _ e e'
    exact hDesc i j p q hi hj hij (history_edge_typed R M hF e).2
      (history_edge_typed R M hF e').2 e e'
  have hEach (i q α : A) (eq : edge₀ F i q) (hα : R α D) (hA : Active R M q α) : R κ α :=
    ((highPool q).1 (history_edge_typed R M hF eq).2).2 α hα hA
  obtain ⟨p,hp,hUnion,hBelow⟩ :=
    original_history_union_lower_bound R M AC pool hΘ ha hFQ hDescQ width hCuts hStage hEach
  refine ⟨p,(highPool p).2 ⟨hp,?_⟩,?_⟩
  · intro α hα hA
    obtain ⟨i,q,e,hq⟩ := (history_union_active R M hUnion).1 hA
    exact hEach i q α e hα hq
  · intro p' hp' h
    exact hBelow p' ((highPool p').1 hp').1 h

#print axioms common_small_slice_bound
#print axioms history_union_slice_injects_bounded
#print axioms original_high_easton_prefix_closed
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
