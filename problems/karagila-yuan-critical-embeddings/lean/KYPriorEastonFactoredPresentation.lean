import KYPriorEastonPairedPresentation
import KYActualPriorFactor
import KYForcingContextReindex

set_option maxHeartbeats 800000
set_option Elab.async false
set_option quotPrecheck false
set_option linter.style.haveILetI false

/-! Instantiate the exact actual pair from a single native system and its
literal j-image; then put the target on the already proved actual head-tail
order factor. The condition map is exactly p ↦ (p, empty). -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonAssembly (StageData stage_data_transfer zero bits)
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorEastonSupport
open KYGroundModel.PriorEastonTransport
open KYGroundModel.ForcingTransfer (Presentation Transport pullbackAction pullbackAction_equivariant)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) (hΩK : S.Ω.val∈S.K.val) {U : GroundType C}
variable (hU : NormalOn C S.K U)

local notation "V₁" => liftedGround M AC S.exactOmega hΩK hU
local notation "Z₁" => liftedZF M AC S.exactOmega hΩK hU
local notation "J" => j M AC S.exactOmega hΩK hU

theorem lifted_bits : J (bits C M) = bits (V₁) (Z₁) :=
  Subtype.ext (j_bit_tags C M AC S.exactOmega hΩK hU)

theorem lifted_zero : J (zero C M) = zero (V₁) (Z₁) :=
  Subtype.ext (j_zero_tag C M AC S.exactOmega hΩK hU)

theorem lifted_regular (hK : Regular C S.K) : Regular (V₁) (J S.K) := by
  have hs := (realize_regularAt C (M:=M) (n:=1) 0 (fun _ => S.K)).2 hK
  have ht := (j_elementary M AC S.exactOmega hΩK hU (regularAt 0) (fun _ => S.K)).2 hs
  exact (realize_regularAt (V₁) (M:=Z₁) (n:=1) 0 (fun _ => J S.K)).1 ht

theorem lifted_conditions (p : GroundType V₁) :
    p.val∈(J X.Q).val ↔ Condition (V₁) p (J S.A) (J S.Ω) (J S.L) (bits (V₁) (Z₁)) (J S.R) := by
  have ht := exact_conditions_transfer M AC S.exactOmega hΩK hU X.Q S.A S.Ω S.L (bits C M) S.R X.exactPool p
  simpa only [lifted_bits S AC hΩK hU] using ht

theorem lifted_rows (g : GroundType V₁) :
    g.val∈(J S.B).val ↔ g.val∈(J X.Q).val ∧
      PriorEastonRows.Rows (V₁) g (J S.A) (J S.Ω) (J S.L) (zero (V₁) (Z₁)) := by
  have hG (x : GroundType C) : x.val∈S.B.val ↔ x.val∈X.Q.val ∧
      PriorEastonRows.Rows C x S.A S.Ω S.L (zero C M) :=
    (S.pool x).trans (and_congr (X.exactPool x).symm Iff.rfl)
  have ht := exact_rows_transfer M AC S.exactOmega hΩK hU S.B X.Q S.A S.Ω S.L (zero C M) hG g
  simpa only [lifted_zero S AC hΩK hU] using ht

noncomputable def liftedSystem (hK : Regular C S.K) : System (V₁) (Z₁) where
  Ω := J S.Ω
  K := J S.K
  A := J S.A
  L := J S.L
  R := J S.R
  B := J S.B
  exactOmega := j_omega C M AC S.exactOmega hΩK hU
  ordinal := (lifted_regular S AC hΩK hU hK).1.1
  stages := stage_data_transfer C M AC S.exactOmega hΩK hU S.A S.L S.R S.stages
  pool g := (lifted_rows S X AC hΩK hU g).trans
    (and_congr (lifted_conditions S X AC hΩK hU g) Iff.rfl)

noncomputable abbrev liftedPoset (hK : Regular C S.K) : PosetPool (liftedSystem S X AC hΩK hU hK) where
  Q := J X.Q
  exactPool := lifted_conditions S X AC hΩK hU

variable (hK : Regular C S.K)
local notation "S₁" => liftedSystem S X AC hΩK hU hK
local notation "X₁" => liftedPoset S X AC hΩK hU hK
local notation "Q₁" => (X₁).Q
local notation "HIGH" => actualHighPool M AC S.exactOmega hΩK hU hK.1.1 X.Q

theorem factored_literal_pair :
    letI := actualMulAction S X
    letI := actualMulAction S₁ X₁
    ∃ e : Typed X.Q.val × Typed (HIGH).val ≃o Typed (Q₁).val,
    letI := pullbackAction (K:=group S₁) e
    ∃ A : Presentation (Typed X.Q.val) (group S),
    ∃ B : Presentation (Typed X.Q.val × Typed (HIGH).val) (group S₁),
    ∃ hA : A.carrier=C.ground,
    ∃ _hB : B.carrier=(V₁).ground,
    ∃ r₁ : Typed (HIGH).val,
      code r₁=∅ ∧ A.enc=code (Q:=X.Q.val) ∧
      B.enc=(fun w : Typed X.Q.val × Typed (HIGH).val => code w.1 ∪ code w.2) ∧
      A.chain=chain S ∧ B.chain=chain S₁ ∧
      (∀ p t, code (e (p,t))=code p∪code t) ∧
      (∀ n, (A.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ n, (B.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ g : group S, (A.context.supports.groupCode g).val=(groupCode S g).val) ∧
      (∀ g : group S₁, (B.context.supports.groupCode g).val=(groupCode S₁ g).val) ∧
      ∃ T : Transport A B,
        (∀ a : A.Object, (T.map a).val=(J (retype hA a)).val) ∧
        (∀ p, (T.map (A.condition p)).val = B.enc (p,r₁)) := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  obtain ⟨A,B,hA,hB,encA,encB,chainA,chainB,tagA,tagB,gcodeA,gcodeB,T,hT⟩ :=
    paired_literal_presentations M AC S.exactOmega hΩK hU S X S₁ X₁ rfl rfl rfl
  obtain ⟨eRaw,hu,_⟩ := actual_prior_factor M AC S.exactOmega hΩK hU hK S.stages X.exactPool
  let e : Typed X.Q.val × Typed (HIGH).val ≃o Typed (Q₁).val := eRaw
  obtain ⟨r₁,hr₁⟩ := code_surjective (actual_high_pool_top M AC S.exactOmega hΩK hU hK S.stages X.exactPool)
  letI := pullbackAction (K:=group S₁) e
  have action (g : group S₁) (q : Typed X.Q.val × Typed (HIGH).val) :
      e (g • q) = g • e q := (e.apply_symm_apply _)
  let B' := B.reindex e action
  let T' := T.reindexTarget e action
  have encB' (w : Typed X.Q.val × Typed (HIGH).val) : B'.enc w=code w.1∪code w.2 := by
    change B.enc (e w) = _
    rw [encB]
    exact hu w.1 w.2
  refine ⟨e,A,B',hA,hB,r₁,hr₁,encA,funext encB',chainA,show B'.chain=chain S₁ from chainB,hu,tagA,tagB,gcodeA,gcodeB,T',hT,?_⟩
  intro p
  change (T.map (A.condition p)).val = B'.enc (p,r₁)
  have hUnion (a : ZFSet.{u}) : a∪∅=a := by
    ext z
    rw [ZFSet.mem_union]
    simp
  rw [hT (A.condition p),encB',hr₁,hUnion]
  have hp : (retype hA (A.condition p)).val = code p := congrFun encA p
  have he : retype hA (A.condition p)=groundCondition S X p := Subtype.ext hp
  rw [he]
  exact original_condition_code_fixed M AC S.exactOmega hΩK hU hK S.stages _
    (groundCondition_good S X p)

theorem factored_tagged_pair :
    letI := actualMulAction S X
    letI := actualMulAction S₁ X₁
    ∃ e : Typed X.Q.val × Typed (HIGH).val ≃o Typed (Q₁).val,
    letI := pullbackAction (K:=group S₁) e
    ∃ A : Presentation (Typed X.Q.val) (group S),
    ∃ B : Presentation (Typed X.Q.val × Typed (HIGH).val) (group S₁),
    ∃ hA : A.carrier=C.ground,
    ∃ _hB : B.carrier=(V₁).ground,
    ∃ r₁ : Typed (HIGH).val,
      code r₁=∅ ∧ A.enc=code (Q:=X.Q.val) ∧
      B.enc=(fun w : Typed X.Q.val × Typed (HIGH).val => code w.1 ∪ code w.2) ∧
      A.chain=chain S ∧ B.chain=chain S₁ ∧
      (∀ p t, code (e (p,t))=code p∪code t) ∧
      (∀ n, (A.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      (∀ n, (B.context.supports.indexCode n).val=KYFinalRank.natSet n) ∧
      ∃ T : Transport A B,
        (∀ a : A.Object, (T.map a).val=(J (retype hA a)).val) ∧
        (∀ p, (T.map (A.condition p)).val = B.enc (p,r₁)) := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  obtain ⟨e,A,B,hA,hB,r₁,hr₁,encA,encB,chainA,chainB,hu,ta,tb,_,_,T,hT,hCond⟩ :=
    factored_literal_pair S X AC hΩK hU hK
  exact ⟨e,A,B,hA,hB,r₁,hr₁,encA,encB,chainA,chainB,hu,ta,tb,T,hT,hCond⟩

#print axioms factored_literal_pair

theorem factored_pair :
    letI := actualMulAction S X
    letI := actualMulAction S₁ X₁
    ∃ e : Typed X.Q.val × Typed (HIGH).val ≃o Typed (Q₁).val,
    letI := pullbackAction (K:=group S₁) e
    ∃ A : Presentation (Typed X.Q.val) (group S),
    ∃ B : Presentation (Typed X.Q.val × Typed (HIGH).val) (group S₁),
    ∃ hA : A.carrier=C.ground,
    ∃ _hB : B.carrier=(V₁).ground,
    ∃ r₁ : Typed (HIGH).val,
      code r₁=∅ ∧ A.enc=code (Q:=X.Q.val) ∧
      B.enc=(fun w : Typed X.Q.val × Typed (HIGH).val => code w.1 ∪ code w.2) ∧
      A.chain=chain S ∧ B.chain=chain S₁ ∧
      ∃ T : Transport A B,
        (∀ a : A.Object, (T.map a).val=(J (retype hA a)).val) ∧
        (∀ p, (T.map (A.condition p)).val = B.enc (p,r₁)) := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  obtain ⟨e,A,B,hA,hB,r₁,hr₁,encA,encB,chainA,chainB,_,_,_,T,hT,hCond⟩ :=
    factored_tagged_pair S X AC hΩK hU hK
  exact ⟨e,A,B,hA,hB,r₁,hr₁,encA,encB,chainA,chainB,T,hT,hCond⟩

#print axioms factored_tagged_pair
#print axioms liftedSystem
#print axioms factored_pair

end KYGroundModel.PriorEastonPresentation
