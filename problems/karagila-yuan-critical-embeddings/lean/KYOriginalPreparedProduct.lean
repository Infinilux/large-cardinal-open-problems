import KYOriginalExactSystem
import KYOriginalPreparedHigh
import KYOriginalSourceSize
import KYOriginalHeadOwnership
import KYOriginalNativeDiagonal
import KYOriginalTargetSlice
import KYOriginalPairedEquality

/-! The prepared original Add(α,α) system, on the same source and normal
chart. The real original tail filter and order factor give the product
projection, exact diagonal, and hereditarily symmetric old-head slice. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic InternalAtomic.PortableEaston InternalAtomic.PortableEaston.Original
open PortableTail PortableMove
open PortableCandidate (Certificate diagonalMap diagonal_elementary_native)
open Q42Composition (ActualPrepared)
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "E" => (chartTarget_inclusion R M (K:=K) (U:=U))
local notation "ω₀" => InternalOmega.omega R M
local notation "z" => InternalOmega.zero R M
local notation "z'" => InternalOmega.zero S N

variable (G : ActualEastonGeometry R M C)
local notation "k" => literalK R M G.seed

theorem ActualEastonGeometry.strict_source_cofinal (H₀ : ActualPrepared R M K U) :
    ∀ b, R b K → ∃ a, R a G.stages ∧ R b a := by
  intro b hb
  let t := InternalOmega.succ R M b
  have hbt : R b t := (InternalOmega.mem_succ R M b b).2 (.inl rfl)
  have ht : R t K := InternalAtomic.PortableCohen.internal_initial_succ_closed
    R M H₀.initial H₀.omega_mem hb
  obtain ⟨a,ha,hel⟩ := G.sourceExact.cofinal t ht
  exact ⟨a,ha,hel.elim
    (fun h => (CodedOrdinal.member R M H₀.initial.1 (((G.sourceExact.stages a).1 ha).1)).1 b t hbt h)
    (fun eq => eq ▸ hbt)⟩

theorem exists_prepared_original_system :
    Nonempty (ExactSystem R M G.stages G.cuts) :=
  exists_exact_system R M G.stages G.cuts
    (fun _ h => G.sourceExact.cutoffs.ordinal R M h)
    (fun _ h => G.sourceExact.cutoffs.nonzero R M h)
    (fun a ha => literal_active_geometry R M (((G.sourceExact.stages a).1 ha).2))

variable (Y : ExactSystem R M G.stages G.cuts)
local notation "X" => Y.action
local notation "ds" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "dt" => nativeValues S N (j Y.action.Q) (j Y.action.G) (j Y.I) (j Y.Inc) (j Y.action.Act)
local notation "L" => nativeLanguage
local notation "P" => Cond R L ds
local notation "Tq" => Cond S L dt
local notation "HP" => HSCode R L ds
local notation "HQ" => HSCode S L dt
local notation "laws" => native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "lawsT" => native_code_laws S N (j Y.action.Q) (j Y.action.G) (j Y.I) (j Y.Inc) (j Y.action.Act)
local instance : Preorder P := codePreorder R L ds laws
local instance : Preorder Tq := codePreorder S L dt lawsT

structure PreparedOriginalProduct where
  Head : Tgt
  Tail : Tgt
  H : A
  headEq : Head.val=Y.action.Q
  fixHead : ∀ p, R p Y.action.Q → (j p).val=p
  hH : OwnedForcingFilter R Tail.val H
  hTop : R (z').val H
  tailMeet : ∀ d, CodedDenseSubset S Tail d → ∃ t, R t H ∧ R t d.val
  i : LiteralCond S Head × LiteralCond S Tail ≃o Tq
  literal : ∀ p t, (i (p,t)).val=union S N p.val t.val
  Z : NativeImageProduct R M (j Y.action.Q).val Y.action.Q Tail.val H
  diag : ∀ g, R g Y.action.G → DiagonalProjection R M (j Y.action.Q).val Y.action.Q Z.projection
    (j Y.action.Act).val Y.action.Act (j g).val g
  slice : HQ → HP
  sliceRead : ∀ a, Slice R M (j Y.action.Q).val Z.projection a.val.val (slice a).val

theorem exists_prepared_original_product (H₀ : ActualPrepared R M K U) :
    Nonempty (PreparedOriginalProduct R M C G Y) := by
  have elem : Elementary R S j := diagonal_elementary_native R M C
  have strictCof := G.strict_source_cofinal R M C H₀
  have stageSmall (a : A) (ha : R a G.stages) : R a K := ((G.sourceExact.stages a).1 ha).1
  have sourceActive (a : A) (ha : R a G.stages) : R ω₀ a := (Y.active a ha).1
  have sourceStrong := (inaccessible_initial R M G.sourceExact.inaccessible).2.2
  have hCut := G.sourceExact.cutoffs.contains_kappa R M G.sourceExact.inaccessible
  obtain ⟨J,hQ⟩ := original_source_injects_into_measured_cut R M H₀ G.sourceExact X
  obtain ⟨Tail,tail,H,hH,hTop,tailMeet⟩ :=
    prepared_original_owned_high_filter R M C H₀ G X hQ
  let Head : Tgt := ⟨Y.action.Q,original_chart_contains_old_condition_pool R M C X H₀.choice
    H₀.initial.1 hCut stageSmall strictCof sourceActive H₀.complete sourceStrong G.seed G.below_fixed⟩
  have headEq : Head.val=Y.action.Q := rfl
  have fixHead := Y.action.ground_image_fixes_conditions S N R M j elem E
    H₀.initial.1 hCut stageSmall strictCof sourceActive G.below_fixed
  have activeT (a : Tgt) (ha : S a (j G.stages)) :
      S (InternalOmega.omega S N) a ∧ CodedInitial S N a ∧ CodedStrongLimit S N a := by
    obtain ⟨hω,hI,hStrong⟩ := literal_active_geometry S N (((G.targetExact.stages a).1 ha).2)
    exact ⟨(chart_internal_omega_image R M C) ▸ hω,hI,hStrong⟩
  obtain ⟨i,literal,high⟩ := Y.action.exact_image_order_factor S N R M j elem E
    Head Tail k (j Y.action.G) (j Y.I) (j Y.Inc) (j Y.action.Act) rfl headEq
    H₀.initial.1 H₀.omega_mem stageSmall G.below_fixed fixHead
    (G.target_cut_lifts R M C) tail (G.target_top_ordinal R M C) G.kappa_moves
    (fun a ha => ((G.targetExact.stages a).1 ha).1) G.kappa_not_stage activeT
    (G.target_cuts_ordinal R M C)
  obtain ⟨Z⟩ := exists_native_image_product S N R M E (j Y.action.Q) Head Tail
    (j Y.action.G) (j Y.I) (j Y.Inc) (j Y.action.Act) H headEq i literal
  have hHigh := end_high_entries S N R M E Tail high
  have diag := Y.action.native_product_diagonal R M S N E j elem Z H₀.initial H₀.omega_mem
    hCut stageSmall fixHead G.below_fixed hHigh
  have cutRead (a : Tgt) : S a k ↔ ∃ b, R b K ∧ a=j b := by
    constructor
    · intro h
      change R a.val K at h
      exact ⟨a.val,h,Subtype.ext (G.below_fixed a.val h).symm⟩
    · rintro ⟨b,h,rfl⟩
      change R (j b).val K
      rwa [G.below_fixed b h]
  let slice := Y.action.original_target_slice R M S N E j elem H₀.initial hCut stageSmall strictCof
    sourceActive H₀.omega_mem k (G.target_kappa_ordinal R M C) cutRead G.below_fixed
    Y.keyRead Y.supportRead Y.incidenceRead Z.projection Z.typed diag
  have sliceRead := Y.action.original_target_slice_exact R M S N E j elem H₀.initial hCut stageSmall strictCof
    sourceActive H₀.omega_mem k (G.target_kappa_ordinal R M C) cutRead G.below_fixed
    Y.keyRead Y.supportRead Y.incidenceRead Z.projection Z.typed diag
  exact ⟨⟨Head,Tail,H,headEq,fixHead,hH,hTop,tailMeet,i,literal,Z,diag,slice,sliceRead⟩⟩

variable (D₀ : PreparedOriginalProduct R M C G Y)

def PreparedOriginalProduct.tailTop : LiteralCond S D₀.Tail :=
  ⟨z',D₀.hH.typed _ D₀.hTop⟩

theorem PreparedOriginalProduct.tailTop_in :
    R (D₀.tailTop R M C G Y).val.val D₀.H := D₀.hTop

def PreparedOriginalProduct.paired :
    P × LiteralCond S D₀.Tail ≃o Tq :=
  OriginalPair.actualNativeFactor R M S N E j Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    D₀.Head D₀.Tail D₀.headEq D₀.i

theorem PreparedOriginalProduct.projectionRead (q : P × LiteralCond S D₀.Tail) (p : A) :
    R (pair R M (D₀.paired R M C G Y q).val.val p) D₀.Z.projection ↔
      R q.2.val.val D₀.H ∧ p=q.1.val :=
  OriginalPair.paired_projection_read R M S N E j Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    D₀.Head D₀.Tail D₀.headEq D₀.i D₀.literal D₀.H D₀.Z q p

theorem PreparedOriginalProduct.pairedEquality (F : Set P) (a b : HQ) :
    eventualEq (reindexFrame (codeFrame S L dt lawsT) (D₀.paired R M C G Y))
      (F ×ˢ {t : LiteralCond S D₀.Tail | R t.val.val D₀.H}) a b ↔
    eventualEq (codeFrame R L ds laws) F (D₀.slice a) (D₀.slice b) :=
  OriginalPair.actual_paired_eventual_equality R M S N E j Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    D₀.Head D₀.Tail D₀.headEq D₀.i D₀.literal (D₀.Z.outerPresentation R M D₀.headEq)
    (D₀.Z.outerLiteral R M D₀.headEq) D₀.H D₀.Z.projection
    (D₀.Z.outerProj R M D₀.headEq) F D₀.hH D₀.tailMeet D₀.slice D₀.sliceRead a b

#print axioms PreparedOriginalProduct.projectionRead
#print axioms PreparedOriginalProduct.pairedEquality

#print axioms exists_prepared_original_system
#print axioms exists_prepared_original_product
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
