import KYRemark32CriticalTail
import KYRemark32CriticalSlice
import KYOriginalPreparedProduct
import KYOriginalSourceSize

/-! Prepared factor and the same owned high generic for the original
system restricted above λ, with actual short labels.  This supplies the
complete condition-factor and name-slice data to the existing paired
symmetric lifting machinery. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalAtomic InternalAtomic.PortableEaston InternalAtomic.PortableEaston.Original
open InternalAtomic.PortableTail
open PortableCandidate (Certificate diagonalMap diagonal_elementary_native)
open Q42Composition (ActualPrepared)
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option quotPrecheck false
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)
local notation "E" => chartTarget_inclusion R M (K:=K) (U:=U)
local notation "ω₀" => InternalOmega.omega R M
local notation "z'" => InternalOmega.zero S N
variable (G : ActualEastonGeometry R M C)
local notation "k" => literalK R M G.seed
variable {D lam : A} (X : OriginalAction R M D G.cuts)

theorem prepared_original_restricted_owned_high_filter
    (H₀ : ActualPrepared R M K U) (hLam : R lam K)
    (read : ∀ a, R a D ↔ R a G.stages ∧ R lam a) :
    ∃ T : Tgt, HighPool S N (j X.Q) T (j D) k ∧
      ∃ H, OwnedForcingFilter R T.val H ∧ R (z').val H ∧
        ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t d.val := by
  have elem : Elementary R S j := diagonal_elementary_native R M C
  obtain ⟨X₀⟩ := exists_original_action R M G.stages G.cuts
  obtain ⟨J,hQ⟩ := original_source_injects_into_measured_cut R M H₀ G.sourceExact X₀
  obtain ⟨T,hT,H,hH,h0,Mt⟩ := prepared_original_owned_high_filter R M C H₀ G X₀ hQ
  have hLam' : S (j lam) k := by
    change R (j lam).val K
    rwa [G.below_fixed lam hLam]
  have stage (a : Tgt) (ha : S a (j G.stages)) : S z' a ∧ CodedOrdinal S a := by
    obtain ⟨hω,hIni,_⟩ := literal_active_geometry S N (((G.targetExact.stages a).1 ha).2)
    have hzω : S z' (j ω₀) := by
      rw [chart_internal_omega_image R M C]
      exact (InternalOmega.omega_inductive S N).1
    exact ⟨hIni.1.1 _ _ hzω hω,hIni.1⟩
  have next := original_high_pool_after_restriction S N
    (restricted_stages_image R S j elem read) (fun a ha => (stage a ha).1)
    hLam' (fun a ha => (stage a ha).2)
    (image_AddEastonCondition_pool R M S N j elem X₀)
    (image_AddEastonCondition_pool R M S N j elem X) hT
  exact ⟨T,next,H,hH,h0,Mt⟩

variable (I Inc : A)
local notation "ds" => nativeValues R M X.Q X.G I Inc X.Act
local notation "dt" => nativeValues S N (j X.Q) (j X.G) (j I) (j Inc) (j X.Act)
local notation "P" => Cond R nativeLanguage ds
local notation "Tq" => Cond S nativeLanguage dt
local notation "HP" => HSCode R nativeLanguage ds
local notation "HQ" => HSCode S nativeLanguage dt
local notation "laws" => native_code_laws R M X.Q X.G I Inc X.Act
local notation "lawsT" => native_code_laws S N (j X.Q) (j X.G) (j I) (j Inc) (j X.Act)
local instance : Preorder P := codePreorder R nativeLanguage ds laws
local instance : Preorder Tq := codePreorder S nativeLanguage dt lawsT

structure PreparedShortOriginalProduct where
  Head : Tgt
  Tail : Tgt
  H : A
  headEq : Head.val=X.Q
  fixHead : ∀ p, R p X.Q → (j p).val=p
  hH : OwnedForcingFilter R Tail.val H
  hTop : R (z').val H
  tailMeet : ∀ d, CodedDenseSubset S Tail d → ∃ t, R t H ∧ R t d.val
  i : LiteralCond S Head × LiteralCond S Tail ≃o Tq
  literal : ∀ p t, (i (p,t)).val=union S N p.val t.val
  Z : NativeImageProduct R M (j X.Q).val X.Q Tail.val H
  diag : ∀ g, R g X.G → DiagonalProjection R M (j X.Q).val X.Q Z.projection
    (j X.Act).val X.Act (j g).val g
  slice : HQ → HP
  sliceRead : ∀ a, Slice R M (j X.Q).val Z.projection a.val.val (slice a).val

theorem exists_prepared_original_restricted_product {B : A}
    (H₀ : ActualPrepared R M K U) (hLam : R lam K)
    (read : ∀ a, R a D ↔ R a G.stages ∧ R lam a)
    (keys : RowKeyPool R M D B)
    (supports : ∀ e, R e I ↔ ShortRowKeys R M B lam e)
    (inc : OriginalIncidence R M I X.G Inc) :
    Nonempty (PreparedShortOriginalProduct R M C G X I Inc) := by
  have elem : Elementary R S j := diagonal_elementary_native R M C
  obtain ⟨stageSmall,strictCof⟩ := restricted_stage_set_cofinal R M H₀.initial.1 hLam
    (fun a ha => ((G.sourceExact.stages a).1 ha).1) (G.strict_source_cofinal R M C H₀) read
  have sourceActive (a : A) (ha : R a D) : R ω₀ a :=
    (literal_active_geometry R M (((G.sourceExact.stages a).1 ((read a).1 ha).1).2)).1
  have sourceStrong := (inaccessible_initial R M G.sourceExact.inaccessible).2.2
  have hCut := G.sourceExact.cutoffs.contains_kappa R M G.sourceExact.inaccessible
  obtain ⟨Tail,tail,H,hH,hTop,tailMeet⟩ :=
    prepared_original_restricted_owned_high_filter R M C G X H₀ hLam read
  let Head : Tgt := ⟨X.Q,original_chart_contains_old_condition_pool R M C X H₀.choice
    H₀.initial.1 hCut stageSmall strictCof sourceActive H₀.complete sourceStrong G.seed G.below_fixed⟩
  have headEq : Head.val=X.Q := rfl
  have fixHead := X.ground_image_fixes_conditions S N R M j elem E
    H₀.initial.1 hCut stageSmall strictCof sourceActive G.below_fixed
  have readT := restricted_stages_image R S j elem read
  have activeT (a : Tgt) (ha : S a (j D)) :
      S (InternalOmega.omega S N) a ∧ CodedInitial S N a ∧ CodedStrongLimit S N a := by
    obtain ⟨hω,hI,hStrong⟩ := literal_active_geometry S N (((G.targetExact.stages a).1 ((readT a).1 ha).1).2)
    exact ⟨(chart_internal_omega_image R M C) ▸ hω,hI,hStrong⟩
  obtain ⟨i,literal,high⟩ := X.exact_image_order_factor S N R M j elem E
    Head Tail k (j X.G) (j I) (j Inc) (j X.Act) rfl headEq
    H₀.initial.1 H₀.omega_mem stageSmall G.below_fixed fixHead
    (G.target_cut_lifts R M C) tail (G.target_top_ordinal R M C) G.kappa_moves
    (fun a ha => ((G.targetExact.stages a).1 ((readT a).1 ha).1).1)
    (fun h => G.kappa_not_stage ((readT k).1 h).1) activeT (G.target_cuts_ordinal R M C)
  obtain ⟨Z⟩ := exists_native_image_product S N R M E (j X.Q) Head Tail
    (j X.G) (j I) (j Inc) (j X.Act) H headEq i literal
  have hHigh := end_high_entries S N R M E Tail high
  have diag := X.native_product_diagonal R M S N E j elem Z H₀.initial H₀.omega_mem
    hCut stageSmall fixHead G.below_fixed hHigh
  have cutRead (a : Tgt) : S a k ↔ ∃ b, R b K ∧ a=j b := by
    constructor
    · intro h
      change R a.val K at h
      exact ⟨a.val,h,Subtype.ext (G.below_fixed a.val h).symm⟩
    · rintro ⟨b,h,rfl⟩
      change R (j b).val K
      rwa [G.below_fixed b h]
  have reg : LiteralRegular S N k :=
    (realize_literalRegular S N 1 (![j ω₀,k] : Fin 2 → Tgt)).1 G.kappa_inaccessible.2.1
  obtain ⟨slice,sliceRead⟩ := X.exists_original_target_short_slice R M S N E j elem
    H₀.initial.1 hLam hCut stageSmall strictCof sourceActive k reg cutRead G.below_fixed
    keys supports inc Z.projection Z.typed diag
  exact ⟨⟨Head,Tail,H,headEq,fixHead,hH,hTop,tailMeet,i,literal,Z,diag,slice,sliceRead⟩⟩

variable (D₀ : PreparedShortOriginalProduct R M C G X I Inc)

def PreparedShortOriginalProduct.tailTop : LiteralCond S D₀.Tail :=
  ⟨z',D₀.hH.typed _ D₀.hTop⟩

def PreparedShortOriginalProduct.paired : P × LiteralCond S D₀.Tail ≃o Tq :=
  OriginalPair.actualNativeFactor R M S N E j X.Q X.G I Inc X.Act
    D₀.Head D₀.Tail D₀.headEq D₀.i

theorem PreparedShortOriginalProduct.projectionRead (q : P × LiteralCond S D₀.Tail) (p : A) :
    R (pair R M (D₀.paired R M C G X I Inc q).val.val p) D₀.Z.projection ↔
      R q.2.val.val D₀.H ∧ p=q.1.val :=
  OriginalPair.paired_projection_read R M S N E j X.Q X.G I Inc X.Act
    D₀.Head D₀.Tail D₀.headEq D₀.i D₀.literal D₀.H D₀.Z q p

theorem PreparedShortOriginalProduct.pairedEquality (F : Set P) (a b : HQ) :
    eventualEq (reindexFrame (codeFrame S nativeLanguage dt lawsT) (D₀.paired R M C G X I Inc))
      (F ×ˢ {t : LiteralCond S D₀.Tail | R t.val.val D₀.H}) a b ↔
    eventualEq (codeFrame R nativeLanguage ds laws) F (D₀.slice a) (D₀.slice b) :=
  OriginalPair.actual_paired_eventual_equality R M S N E j X.Q X.G I Inc X.Act
    D₀.Head D₀.Tail D₀.headEq D₀.i D₀.literal (D₀.Z.outerPresentation R M D₀.headEq)
    (D₀.Z.outerLiteral R M D₀.headEq) D₀.H D₀.Z.projection
    (D₀.Z.outerProj R M D₀.headEq) F D₀.hH D₀.tailMeet D₀.slice D₀.sliceRead a b

#print axioms PreparedShortOriginalProduct.pairedEquality
#print axioms prepared_original_restricted_owned_high_filter
#print axioms exists_prepared_original_restricted_product
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
