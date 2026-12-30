import KYPortableEastonHistoryUnion
import KYSyntacticLiteralEastonStagePacks
import KYSyntacticSuccessorSmallness
import KYSyntacticInternalRankBounds

/-! Old model arithmetic for the local size of a descending Easton
union. One old injection of each row slice is chosen internally;
each union member uses its first occurrence in the true history.
The resulting injection into the local stage uses its own square. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS InternalZF
open InternalSeed (FunctionCode)
open KYGroundModel.UltrapowerSentence (boundedAll)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 2100000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "edge₀" => InternalSeed.Edge R M

private def selectSliceInjAt {n} (F α i J : Fin n) : Formula n :=
  .ex (.ex ((pairMemAt F.succ.succ i.succ.succ 1).and
    ((PriorEastonConditions.coordSliceAt 1 α.succ.succ 0).and
      (injectionAt 0 α.succ.succ J.succ.succ))))

def SliceInjCandidate (F α i J : A) : Prop :=
  ∃ p E, edge₀ F i p ∧ CoordinateSlice R M p α E ∧ CodedInjection R M E α J

private theorem realize_selectSliceInjAt {n} (F α i J : Fin n) (ρ : Fin n → A) :
    realize R (selectSliceInjAt F α i J) ρ ↔
      SliceInjCandidate R M (ρ F) (ρ α) (ρ i) (ρ J) := by
  simp only [selectSliceInjAt,realize,SliceInjCandidate,InternalSeed.Edge,realize_pairMemAt_any R M,
    realize_slice R M,realize_injectionAt R M]
  rfl

theorem choose_slice_injections {Q a F D Ω C Bit Cuts α L bound : A}
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (pool : Pool R M Q D Ω C Bit Cuts) (hF : FunctionCode R M F a Q)
    (ha : R α D)
    (hSingle : ∀ L', FiniteRowTransfer.Edge R C α L' → L'=L)
    (hSucc : CodedSuccessorCard R M bound α L) :
    ∃ B G, FunctionCode R M G a B ∧
      ∀ i J, edge₀ G i J → SliceInjCandidate R M F α i J := by
  have hEx (i : A) (hi : R i a) : ∃ J, SliceInjCandidate R M F α i J := by
    obtain ⟨p,hp,he⟩ := hF.total i hi
    obtain ⟨L',E,J,β,hβ,hL',hE,hJ⟩ := ((pool p).1 hp).small α ha
    have eq := hSingle L' hL'
    have hβ' : R β L := eq ▸ hβ
    obtain ⟨I,hI⟩ := smallness_below_coded_successor R M hSucc hβ'
    obtain ⟨A',hA'⟩ := coded_compose R M hJ hI
    exact ⟨A',p,E,he,hE,hA'⟩
  let φ : Formula 4 := selectSliceInjAt 2 3 1 0
  have hφ (i J : A) : realize R φ (extend J (extend i ![F,α])) ↔
      SliceInjCandidate R M F α i J := realize_selectSliceInjAt R M 2 3 1 0 _
  obtain ⟨B,hB⟩ := collection_of_rank_bounds R M (actual_internal_rank_bounds R M) φ ![F,α] a
  let ψ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and (selectSliceInjAt 3 4 1 0)))
  have hψ : Def R (fun z => ∃ i J, z=pair R M i J ∧ SliceInjCandidate R M F α i J) := by
    refine ⟨2,ψ,![F,α],fun z => ?_⟩
    simp only [ψ,realize,realize_pairAt_any R M,realize_selectSliceInjAt R M]
    rfl
  obtain ⟨G,hG,hRead⟩ := choose_history_rows R M AC a B _ hψ (fun i hi => by
    obtain ⟨J,hJ⟩ := hEx i hi
    obtain ⟨J',hJ',e⟩ := hB i hi ⟨J,(hφ i J).2 hJ⟩
    exact ⟨J',hJ',(hφ i J').1 e⟩)
  exact ⟨B,G,hG,hRead⟩

private def appearsAt {n} (F i z : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and (.mem z.succ 0))

def Appears (F i z : A) : Prop := ∃ p, edge₀ F i p ∧ R z p

private theorem realize_appearsAt {n} (F i z : Fin n) (ρ : Fin n → A) :
    realize R (appearsAt F i z) ρ ↔ Appears R M (ρ F) (ρ i) (ρ z) := by
  simp only [appearsAt,realize,Appears,InternalSeed.Edge,realize_pairMemAt_any R M]
  rfl

private def earliestAt {n} (F i z : Fin n) : Formula n :=
  (appearsAt F i z).and (boundedAll i (.not (appearsAt F.succ 0 z.succ)))

def Earliest (F i z : A) : Prop := Appears R M F i z ∧ ∀ j, R j i → ¬ Appears R M F j z

private theorem realize_earliestAt {n} (F i z : Fin n) (ρ : Fin n → A) :
    realize R (earliestAt F i z) ρ ↔ Earliest R M (ρ F) (ρ i) (ρ z) := by
  simp only [earliestAt,realize,realize_model_boundedAll R,realize_appearsAt R M,Earliest]
  rfl

theorem exists_earliest {a F p z : A} (hF : HistoryUnion R M F p)
    (hTyped : ∀ i q, edge₀ F i q → R i a) (hz : R z p) :
    ∃ i, R i a ∧ Earliest R M F i z := by
  let φ : Def R (fun i => Appears R M F i z) :=
    ⟨2,appearsAt 1 0 2,![F,z],fun i => realize_appearsAt R M 1 0 2 _⟩
  let L := sep R M a φ
  have hL := mem_sep R M a φ
  obtain ⟨i,q,he,hq⟩ := (hF z).1 hz
  obtain ⟨j,hj,hm⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) L
    ⟨i,(hL i).2 ⟨hTyped i q he,q,he,hq⟩⟩
  refine ⟨j,((hL j).1 hj).1,((hL j).1 hj).2,?_⟩
  rintro t ht ⟨r,hr,hzr⟩
  exact hm t ht ((hL t).2 ⟨hTyped t r hr,r,hr,hzr⟩)

theorem earliest_unique {a F z i j : A} (ha : CodedOrdinal R a)
    (hi : R i a) (hj : R j a) (h : Earliest R M F i z) (h' : Earliest R M F j z) : i=j := by
  rcases ha.2 i j hi hj with e|e|e
  · exact e
  · exact (h'.2 i e h.1).elim
  · exact (h.2 j e h'.1).elim

private def sliceGraphicAt {n} (F G Sq z k : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex
    ((earliestAt F.succ.succ.succ.succ 3 z.succ.succ.succ.succ).and
      ((pairMemAt G.succ.succ.succ.succ 3 2).and
        ((pairMemAt 2 z.succ.succ.succ.succ 1).and
          ((pairAt 0 3 1).and (pairMemAt Sq.succ.succ.succ.succ 0 k.succ.succ.succ.succ))))))))

def SliceGraphic (F G Sq z k : A) : Prop := ∃ i J b,
  Earliest R M F i z ∧ edge₀ G i J ∧ edge₀ J z b ∧ edge₀ Sq (pair R M i b) k

private theorem realize_sliceGraphicAt {n} (F G Sq z k : Fin n) (ρ : Fin n → A) :
    realize R (sliceGraphicAt F G Sq z k) ρ ↔ SliceGraphic R M (ρ F) (ρ G) (ρ Sq) (ρ z) (ρ k) := by
  simp only [sliceGraphicAt,realize,SliceGraphic,InternalSeed.Edge,realize_earliestAt R M,
    realize_pairMemAt_any R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨i,J,b,c,hI,hG,hJ,hc,hSq⟩
    exact ⟨i,J,b,hI,hG,hJ,hc ▸ hSq⟩
  · rintro ⟨i,J,b,hI,hG,hJ,hSq⟩
    exact ⟨i,J,b,_,hI,hG,hJ,rfl,hSq⟩

theorem history_union_slice_injects {a F Q p α X B G Sq : A}
    (ha : CodedOrdinal R a) (hLe : sub R a α) (hF : FunctionCode R M F a Q)
    (hP : HistoryUnion R M F p) (hX : CoordinateSlice R M p α X)
    (hG : FunctionCode R M G a B) (hChoose : ∀ i J, edge₀ G i J → SliceInjCandidate R M F α i J)
    (hSq : CodedInjection R M (product R M α α) α Sq) :
    ∃ J, CodedInjection R M X α J := by
  let Φ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (sliceGraphicAt 3 4 5 1 0)))
  have hΦ : Def R (fun x => ∃ z k, x=pair R M z k ∧ SliceGraphic R M F G Sq z k) := by
    refine ⟨3,Φ,![F,G,Sq],fun x => ?_⟩
    simp only [Φ,realize,realize_pairAt_any R M,realize_sliceGraphicAt R M]
    rfl
  obtain ⟨J,hJ,hEnt⟩ := owned_graph_trace R M X α _ hΦ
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
    obtain ⟨k,hk,eSq⟩ := hSq.total _ ((pair_mem_product R M α α i b).2 ⟨hLe i hi,hb⟩)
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

#print axioms choose_slice_injections
#print axioms history_union_slice_injects

/-- Explicit input conditions needed for the internal union. For a cut,
it is either inactive along the whole history, or truly regular beyond
the length. At each stage the local cutoff is the actual successor;
an active stage is beyond the history and has its actual square. -/
structure HistoryUnionArithmetic (a F D C Cuts : A) : Prop where
  cuts : ∀ δ, R δ Cuts →
    (R (InternalOmega.zero R M) δ ∧
      ∀ α, R α D → R α δ → ¬ ∃ i q, edge₀ F i q ∧ Active R M q α) ∨
    (R a δ ∧ realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
  stages : ∀ α, R α D → ∃ L W, FiniteRowTransfer.Edge R C α L ∧
    (∀ L', FiniteRowTransfer.Edge R C α L' → L'=L) ∧ CodedSuccessorCard R M W α L ∧
    ((¬ ∃ i q, edge₀ F i q ∧ Active R M q α) ∨
       (sub R a α ∧ ∃ Sq, CodedInjection R M (product R M α α) α Sq))

theorem easton_history_union_lower_bound
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    {Q a F D Ω C Bit Cuts : A} (pool : Pool R M Q D Ω C Bit Cuts)
    (ha : CodedOrdinal R a) (hF : FunctionCode R M F a Q)
    (hDesc : CodedDescending R M Q a F) (hAr : HistoryUnionArithmetic R M a F D C Cuts) :
    ∃ p, R p Q ∧ HistoryUnion R M F p ∧ BelowHistory R M Q F p := by
  obtain ⟨p,hP⟩ := exists_history_union R M F
  refine ⟨p,(pool p).2 ⟨history_union_valid R M pool hF hP,
    history_union_partial R M pool ha hF hDesc hP,?_,?_⟩,hP,history_union_below R M hP⟩
  · intro δ hδ
    rcases hAr.cuts δ hδ with ⟨hz,HE⟩ | ⟨hLen,hReg⟩
    · exact ⟨InternalOmega.zero R M,hz,fun α hα hαδ ha =>
        (HE α hα hαδ ((history_union_active R M hP).1 ha)).elim⟩
    · exact history_union_bounded_at_regular_cut R M AC pool hF hP hδ hLen hReg
  · intro α hα
    obtain ⟨L,W,hL,hUnique,hSucc,h⟩ := hAr.stages α hα
    let ψ : Def R (fun z => ∃ t, z = pair R M α t) := by
      refine ⟨1,.ex (pairAt 1 2 0),![α],fun z => ?_⟩
      simp only [realize,realize_pairAt_any R M]
      rfl
    let X := sep R M p ψ
    have hX : CoordinateSlice R M p α X := mem_sep R M p ψ
    have hαL : R α L := hSucc.2.2.1
    rcases h with hNone|⟨hLe,Sq,hSq⟩
    · have hEmpty : sub R X α := by
        intro z hz
        obtain ⟨hzp,t,et⟩ := (hX z).1 hz
        exact (hNone ((history_union_active R M hP).1 ⟨t,et ▸ hzp⟩)).elim
      obtain ⟨J,hJ⟩ := coded_inclusion R M hEmpty
      exact ⟨L,X,J,α,hαL,hL,hX,hJ⟩
    · obtain ⟨B,G,hG,hRead⟩ := choose_slice_injections R M AC pool hF hα hUnique hSucc
      obtain ⟨J,hJ⟩ := history_union_slice_injects R M ha hLe hF hP hX hG hRead hSq
      exact ⟨L,X,J,α,hαL,hL,hX,hJ⟩

#print axioms easton_history_union_lower_bound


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

/-- Verify the full support and cardinal arithmetic inputs from the
same model's literal successor, active stages and cutoff tables.
The high-only fact is about each actual member of the given history. -/
theorem easton_history_arithmetic_of_high
    {κ Θ W a F D C Cuts : A}
    (hΘ : CodedSuccessorCard R M W κ Θ) (ha : R a Θ)
    (hCuts : ∀ δ, R δ Cuts →
      R (InternalOmega.zero R M) δ ∧ realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (hStage : ∀ α, R α D →
      CodedInitial R M α ∧ R (InternalOmega.omega R M) α ∧ CodedStrongLimit R M α)
    (hNext : ∀ α, R α D → ∃ L V, FiniteRowTransfer.Edge R C α L ∧
      (∀ L', FiniteRowTransfer.Edge R C α L' → L'=L) ∧ CodedSuccessorCard R M V α L)
    (high : ∀ i q α, edge₀ F i q → R α D → Active R M q α → R κ α) :
    HistoryUnionArithmetic R M a F D C Cuts := by
  refine ⟨?_,?_⟩
  · intro δ hδ
    obtain ⟨hz,hReg⟩ := hCuts δ hδ
    have hI := init_of_reg R M hReg
    by_cases h : R κ δ
    · exact .inr ⟨length_below_high_initial R M hΘ ha hI h,hReg⟩
    · refine .inl ⟨hz,fun α hα hαδ hx => ?_⟩
      obtain ⟨i,q,he,hA⟩ := hx
      have hh := hI.1.1 κ α (high i q α he hα hA) hαδ
      exact h hh
  · intro α hα
    obtain ⟨L,V,hL,hUnique,hS⟩ := hNext α hα
    obtain ⟨hI,hΩ,hStrong⟩ := hStage α hα
    refine ⟨L,V,hL,hUnique,hS,?_⟩
    by_cases h : ∃ i q, edge₀ F i q ∧ Active R M q α
    · obtain ⟨i,q,he,hA⟩ := h
      have hLen := length_below_high_initial R M hΘ ha hI (high i q α he hα hA)
      exact .inr ⟨fun z hz => hI.1.1 z a hz hLen,inaccessible_stage_square R M hI hΩ hStrong⟩
    · exact .inl h

#print axioms easton_history_arithmetic_of_high

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
