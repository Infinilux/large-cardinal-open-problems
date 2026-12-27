import KYPriorSelectorOrbit
import KYPriorSelectorTail
import KYPriorEastonTruthContext
import KYActualRowClosedObstruction
import KYHighRow
import KYOrdinalAdmission
import KYGroundRank

set_option maxHeartbeats 2400000
set_option Elab.async false

/-! The §5 rank-critical row-closure obstruction for a genuine prior
transitive ground using its own cardinal arithmetic, literal names,
generic filter, and support orbit. -/
namespace KYGroundModel.PriorActualRowObstruction

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS
open KYForcingNames.Atomic
open GroundNameAction GroundForcing
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAssembly
open PriorEastonRowAction PriorEastonActualNoChoice PriorEastonFamilyAdmission
open PriorEastonRowAction PriorEastonTruthContext PriorEastonStages
open PriorEastonSupport (natTag FixesBelow)
open PriorEastonRowAdmission (nativeRootCoding)
open PriorGlobalNames PriorGlobalSupport PriorGlobalRank PriorGlobalSemantic
open PriorSelectorTail PriorSelectorOrbit SmallSupportBridge
open KYFinalRank
open KYCohenNames.ChoiceTruth (PairClosed)
open UniformSupportChoice.ActualNameBridge (acceptable pairSetName pairSetName_hs)
open FirstOrder
open scoped FirstOrder Classical KYGroundModel.SmallSupportBridge
noncomputable section
universe u v
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {A Ω K L R : GroundType C}
variable {G : Type v} [Group G] [MulAction G (Typed Q.val)] [Small.{u} G]

/-- Only the mathematical cofinality of the actual active set and the
hypothetical graph are premises beyond the actual presentation and
ordinary external generic. The guard admission and active value truth
are not postulated. -/
theorem prior_no_rowClosed_of_critical_graph
    (hΩ : Ω.val=ωSet) (hK : Inaccessible C Ω K)
    (stages : StageData C Ω K A L R)
    (hCof : KYFinalRank.UnboundedIn A.val K.val)
    (pool : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R)
    (S : LiteralAction C M G (Q:=Q) A Ω L R)
    (H : ℕ → Subgroup G) (hH : Antitone H) (hNorm : ∀ n, (H n).Normal)
    (prefixExact : ∀ m (g : G), g∈H m ↔ FixesBelow C (S.codeOf g) (natTag C hΩ m))
    (Ctx : Context (codeGround C Q) (code (Q:=Q.val)) H)
    (groupInj : Function.Injective Ctx.supports.groupCode)
    (top : ℙ) (hTop : ∀ p, p≤top) (fixedTop : ∀ g : G, g • top=top)
    (F : Set ℙ) (extF : ExternalF C Q F)
    (N : Set ZFSet.{u}) (hN : TransitivePart N) :
    let W := EvalW (codeGround C Q).arena (smallH H) F
    ∀ e : rankPart W K.val.rank ↪ₑ[memLanguage] N,
      (∀ (x : rankPart W K.val.rank) (β : Ordinal.{u}), β<K.val.rank →
        x.val=β.toZFSet → (e x).val=x.val) →
      (∀ x : rankPart W K.val.rank, x.val=K.val → (e x).val≠x.val) →
      ∀ (root : T) (E : Name ℙ), (codeGround C Q).decode root.val=some E →
      Name.HS (Generated H) E → RepresentsElementaryGraph e (Name.val F E) →
      ¬ RelativeRowClosed W N := by
  intro W e hfix hmove root E hroot hsE hGraph
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let V := C'.arena
  let Hs := smallH H
  let ctx := smallContext H Ctx
  let κ := K.val.rank
  let X := rankPart W κ
  let fam := globalFamilyName C M stages.graph top Ω
  let f (n : ℕ) := selectorTerms C M hΩ stages.graph top n
  have hTopF : top∈F := by
    obtain ⟨p,hp⟩ := extF.nonempty
    exact extF.up hp (hTop p)
  have hW : TransitivePart W := evalW_trans V Hs F
  have hX : TransitivePart X := rankPart_trans hW
  have ht (g : Shrink.{u} G) : g • top=top := fixedTop (Shrink.mulEquiv g)
  have hsH := smallH_antitone H hH
  have hsNormal := smallH_normal H hNorm
  have hKo := hK.2.1.1.1
  have hKOrd : K.val=κ.toZFSet := hKo.toZFSet_rank_eq.symm
  have hSub : A.val⊆K.val := fun x hx =>
    ((stages.active ⟨x,C.transitive hx A.property⟩).mp hx).1
  have admCheck (x : T) : V.admits (Name.check top x.val) :=
    GroundCheck.arbitrary_checkName_admitted C' M' (nativeRootCoding C Q) top x.property
  have hCheckW (x : T) : x.val∈W :=
    ⟨Name.check top x.val,admCheck x,check_hs Hs top ht _,Name.val_check hTopF _⟩
  let belongs (x : T) (hx : x.val.rank≤κ) : X := ⟨x.val,hCheckW x,hx⟩
  let Ak := belongs A (ZFSet.rank_mono hSub)
  let Kk := belongs K le_rfl
  let I := belongs Ω (ZFSet.rank_lt_of_mem hK.1).le
  have nMem (n : ℕ) : (natTag C hΩ n).val∈Ω.val :=
    hΩ.symm ▸ (mem_ωSet _).mpr ⟨n,rfl⟩
  have nLt (n : ℕ) : (n : Ordinal.{u})<κ := by
    have hn := (ZFSet.rank_lt_of_mem (nMem n)).trans (ZFSet.rank_lt_of_mem hK.1)
    change (natSet n).rank<κ at hn
    simpa only [natSet,Ordinal.rank_toZFSet] using hn
  let idx (n : ℕ) : X := belongs (natTag C hΩ n) (by
    change (natSet n).rank≤κ
    simpa only [natSet,Ordinal.rank_toZFSet] using (nLt n).le)
  obtain ⟨hFam, hSelectors⟩ := actual_global_and_selector_in_W C M
    hΩ stages pool S H hH prefixExact top fixedTop F
  obtain ⟨hFamRank,hPickRank⟩ := global_and_selectors_rank_le C M hΩ hK stages top hTopF
  let Ck : X := ⟨Name.val F fam,(inW_iff_small V H F _).mpr hFam,hFamRank⟩
  let fk (n : ℕ) : X := ⟨Name.val F (f n),(inW_iff_small V H F _).mpr
    (hSelectors (natTag C hΩ n) (nMem n)),hPickRank _⟩
  have hSel (n : ℕ) : SelectsAtEveryCoord Ak.val Ck.val (fk n).val (idx n).val :=
    actual_source_selects C M hΩ stages top hTopF (natTag C hΩ n) (nMem n)
  obtain ⟨ζ,η,d,hη,hηOrd,hhigh,hD⟩ :=
    high_row_from_critical hW hN e Ak Kk Ck (fk 0) (idx 0) hKOrd (hmove Kk rfl)
      hfix hSub hCof (hSel 0)
  have hEW : Name.val F E∈W := ⟨E,⟨root.val,root.property,hroot⟩,
    (hs_iff_small H E).mpr hsE,rfl⟩
  have hEA : (e Ak).val∈W := by
    have ha := (hGraph Ak (e Ak).val).mpr rfl
    exact (pairCoordinates_mem hW hEW ha).2
  have hηW : η.val∈W := hW hη hEA
  have hηG : η.val∈C.ground := ordinal_in_ground C'
    (GroundRank.rankGround_of_groundZF C' M') (Generated Hs) F η.val hηW
      (hηOrd.symm ▸ ZFSet.isOrdinal_toZFSet ζ)
  let ηg : T := ⟨η.val,hηG⟩
  let τ := Name.check top η.val
  have hsE' := (hs_iff_small H E).mpr hsE
  obtain ⟨m,fixE⟩ := KYGroundModel.symmetric_iff.mp ((Name.hs_iff _ _).mp hsE).1
  have fixEs (g : Shrink.{u} G) (hg : g∈Hs m) : g • E=E :=
    fixE _ ((smallH_mem H m g).mp hg)
  obtain ⟨p,hp⟩ := extF.nonempty
  let z (n : ℕ) := atomicNestedValueName top E (f n) τ
  have admSeq : V.admits (orbitSeqName Hs m p top z) :=
    guardedSequence_admitted C M hΩ stages.graph H Ctx groupInj m p top root ηg E hroot fixE
  let names := admittedHS V (Generated Hs)
  have groundAction (g : Shrink.{u} G) (x : Name ℙ) (hx : V.admits x) :
      V.admits (g • x) :=
    canonicalGround_smul_admitted (code (Q:=Q.val)) code_injective C.ground C.transitive M' g
      (ctx.actions.specialize C' (code (Q:=Q.val)) Hs ctx.supports g) x hx
  have generic := genericOver_of_ground_globalMeeting (code (Q:=Q.val)) code_injective C.ground
    C.transitive M' Hs ctx F extF.nonempty (fun hp hle => extF.up hp hle)
    (fun hp hq => extF.directed hp hq) (by
      intro U hU dense
      obtain ⟨B,hB,trace⟩ := hU
      obtain ⟨r,hr,hB'⟩ := extF.meet ⟨B,hB⟩
        (fun p => by obtain ⟨q,hqp,hq⟩ := dense p; exact ⟨q,hqp,(trace q).mpr hq⟩)
      exact ⟨r,hr,(trace r).mp hB'⟩)
  have closed : ∀ ⦃x y⦄, x∈names → Name.Child y x → y∈names :=
    fun _ _ hx hy => admittedHS_child hx hy
  have hPairClosed : PairClosed names top :=
    fun _ _ hx hy =>
      ⟨pairSetName_admitted C' M' (nativeRootCoding C Q) top hx.1 hy.1,
        pairSetName_hs hsH top ht hx.2 hy.2⟩
  have atomGen : GenericOver (Atomic.obligations names) F := generic.mono Set.subset_union_left
  have hEn : E∈names := ⟨⟨root.val,root.property,hroot⟩,hsE'⟩
  have hτ : τ∈names := ⟨admCheck ηg,check_hs Hs top ht _⟩
  have hfn (n : ℕ) : f n∈names := ⟨indexedName_admitted C M true stages.graph top Ω _ _,
    (hs_iff_small H _).mpr (selector_hs C M hΩ stages pool S H hH prefixExact top fixedTop _ (nMem n))⟩
  have ord (g : Shrink.{u} G) (p q : ℙ) : g • p≤g • q ↔ p≤q :=
    literal_action_order C M S stages.graph pool (Shrink.mulEquiv g) p q
  have hsZ (n : ℕ) : Name.HS (acceptable Hs) (z n) := by
    obtain ⟨m',hfix'⟩ := KYGroundModel.symmetric_iff.mp ((Name.hs_iff _ _).mp (hfn n).2).1
    let k := max m m'
    apply Name.hs_atomicNestedValueName ord (acceptable Hs) (Hs k) ⟨k,le_rfl⟩
      (fun {U V} hU hUV => acceptable_upward Hs U hU V hUV) hsE' (fun g _ => ht g)
    · intro g hg
      exact fixEs g (hsH (Nat.le_max_left _ _) hg)
    · intro g hg
      exact hfix' g (hsH (Nat.le_max_right _ _) hg)
    · exact fun g _ => Name.smul_check g top (ht g) _
  have moved (n : ℕ) (g : Shrink.{u} G) : g • f n∈names :=
    (admittedHS_generated_smul_iff V Hs hsNormal groundAction g (f n)).mpr (hfn n)
  let gk (n : ℕ) (g : Hs m) : X :=
    ⟨Name.val F (g.val • f n),⟨_,(moved n g.val).1,(moved n g.val).2,rfl⟩,
      translated_selector_rank_le C M hΩ hK stages pool S (Shrink.mulEquiv g.val)
        top (ht g.val) _ (nMem n) hTopF⟩
  have bounds (n : ℕ) (g : Hs m) : ∃ (β : Ordinal.{u}) (b : X),
      β<κ ∧ b.val=β.toZFSet ∧ (e b).val=b.val ∧
        AgreeTail (fk n).val (gk n g).val Ak.val b.val := by
    obtain ⟨b,hb,hAgree⟩ := selector_tail_agrees C M hΩ hK stages pool S
      (Shrink.mulEquiv g.val) top (ht g.val) _ (nMem n) hTopF
    have hb' := ZFSet.rank_lt_of_mem hb
    have hbo := (hKo.mem hb).toZFSet_rank_eq.symm
    let B := belongs b hb'.le
    exact ⟨b.val.rank,B,hb',hbo,hfix B _ hb' hbo,hAgree⟩
  have active (n : ℕ) (g : Hs m) (_ : g.val • p∈F) :
      ZFSet.pair η.val (Name.val F (g.val • z n))∈(e (gk n g)).val := by
    let f' := gk n g
    have hSel' : SelectsAtEveryCoord Ak.val Ck.val f'.val (idx n).val :=
      translated_actual_selects C M hΩ stages pool S (Shrink.mulEquiv g.val)
        top (ht g.val) _ (nMem n) hTopF
    obtain ⟨_,_,y,_,_,hy,_⟩ :=
      elementary_actual_selector hX hN e Ak Ck f' (idx n) hSel' η.val hη
    have hFunc := elementary_functional hX hN e f'
      (translated_functional C M true stages.graph (Shrink.mulEquiv g.val) top (ht g.val) Ω _ _ hTopF)
    have htau : Name.val F τ=η.val := Name.val_check hTopF _
    have hOuter : ZFSet.pair (Name.val F (g.val • f n)) (e f').val∈Name.val F E :=
      (hGraph f' _).mpr rfl
    have hInner : ZFSet.pair (Name.val F τ) y∈(e f').val := htau.symm ▸ hy
    have hval : Name.val F (g.val • z n)=y := by
      change Name.val F (g.val • atomicNestedValueName top E (f n) τ)=y
      rw [smul_atomicNestedValueName ord g.val (ht g.val) (fixEs g.val g.property),
        Name.smul_check g.val top (ht g.val)]
      exact val_atomicNestedValueName names F atomGen closed hTopF hPairClosed hEn (moved n g.val)
        hτ (e f').val y hOuter hInner (fun v hv => (hGraph f' v).mp hv)
        (fun v hv => hFunc η.val v y (htau ▸ hv) hy)
    exact hval.symm ▸ hy
  have old : ∀ a ∈ Ak.val, ∃ d, ZFSet.pair a d∈Ck.val ∧ RowsOn ωSet d ∧
      ¬∃ w∈W, KYRankGraph.ChoiceFor d w := by
    intro a ha
    let a' : T := ⟨a,C.transitive ha A.property⟩
    let α := boundAt C stages.graph a' ha
    have hα := boundAt_edge C stages.graph a' ha
    let d := Name.val F (familyName C M top a' α Ω)
    have noChoice := actual_noChoice_externalF C M hΩ hKo stages pool S H hH prefixExact
      Ctx top hTop fixedTop a' α ha hα F extF
    refine ⟨d,(globalFamily_pair_iff C M stages.graph top Ω hTopF a' d).mpr ⟨ha,rfl⟩,
      hΩ ▸ family_rowsOn C M top a' α Ω hTopF,?_⟩
    rintro ⟨g,hg,hch⟩
    exact noChoice ⟨g,(inW_iff_small V H F _).mp hg,hch⟩
  have hiω : I.val=ωSet := hΩ
  have hiLt : Ordinal.omega0<κ := by
    have hs := ZFSet.rank_lt_of_mem hK.1
    rw [hΩ,ωSet,Ordinal.rank_toZFSet] at hs
    exact hs
  have hi' : (e I).val=I.val := hfix I _ hiLt hiω
  exact not_rowClosed_of_canonical_orbit V Hs F hsH hsNormal hN e Ak Ck I hiω hi'
    (globalFamily_functional C M stages.graph top Ω hTopF) old η hη hηOrd hhigh d hD
    m p top hp hTopF ht (fun hp hle => extF.up hp hle) (fun hp hq => extF.directed hp hq)
    (fun g => ord g.val) z hsZ admSeq fk idx gk
    (fun n => selector_functional C M stages.graph top Ω _ hTopF)
    (fun n g => translated_functional C M true stages.graph (Shrink.mulEquiv g.val)
      top (ht g.val) Ω _ _ hTopF)
    bounds hSel (fun n => (hfix (idx n) _ (nLt n) rfl).trans rfl) active

#print axioms prior_no_rowClosed_of_critical_graph

end
end KYGroundModel.PriorActualRowObstruction
