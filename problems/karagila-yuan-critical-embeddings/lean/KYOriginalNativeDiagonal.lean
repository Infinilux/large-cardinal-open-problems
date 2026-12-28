import KYOriginalOrderFactor
import KYPortableNativeImageProduct
import KYPortableSameHeadNativeSystemDiagonal

/-! The ordinary finite-row system has the same diagonal action on
literal product sections. This uses its real group and condition pool,
not the different source system used for Q4.2. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableTail PortableMove
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
universe u v
variable {A : Type u} {B : Type v}
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (E : EndExtension R S)
variable (J : B → A) (elem : Elementary S R J)
variable {D Cuts κ : B} (X : OriginalAction S N D Cuts)

include M elem in
theorem OriginalAction.native_diagonal
    (Tail H L : B) (hκ : CodedInitial S N κ)
    (hω : S (InternalOmega.omega S N) κ) (hCut : S κ Cuts) (below : sub S D κ)
    (fixHead : ∀ p, S p X.Q → E.map (J p)=p)
    (fixSmall : ∀ b, S b κ → E.map (J b)=b)
    (highEntries : ∀ t, S t Tail → ∀ x, S x t → ∃ a n i d b,
      x=PortableCohen.tuple S N a n i d b ∧ ¬ S a κ)
    (fac : LiteralCond S X.Q × LiteralCond S Tail ≃ LiteralCond S (E.map (J X.Q)))
    (literal : ∀ p t, (fac (p,t)).val=union S N p.val t.val)
    (projExact : ∀ (q : LiteralCond S (E.map (J X.Q))) p, S (pair S N q.val p) L ↔
      S (fac.symm q).2.val H ∧ p=(fac.symm q).1.val) :
    ∀ g, S g X.G → DiagonalProjection S N (E.map (J X.Q)) X.Q L
      (E.map (J X.Act)) X.Act (E.map (J g)) g := by
  intro g hg
  let zero := InternalOmega.zero S N
  have target := actual_ground_image_actionTable R S M N J elem X.Act X.G X.Q zero X.actions
  have source := literal_action_total S N (X.pool S N) X.groups X.actions X.widths hg
  obtain ⟨β,hβ,hBound⟩ := actual_group_active_bound S N (X.pool S N) X.groups hκ
    hω hCut below hg
  have zeroK : S zero κ := hκ.1.1 zero (InternalOmega.omega S N)
    (InternalOmega.omega_inductive S N).1 hω
  have hSub : sub S β κ := fun a ha => hκ.1.1 a β ha hβ
  exact actual_ground_image_diagonal R S M N E J elem X.Q X.G X.Act g zero β κ Tail H L
    target source hg fixHead (fixSmall zero zeroK) (fixSmall β hβ) hBound hSub highEntries fac literal projExact

include M elem in
theorem OriginalAction.native_product_diagonal {Tail H : B}
    (Z : NativeImageProduct S N (E.map (J X.Q)) X.Q Tail H)
    (hκ : CodedInitial S N κ) (hω : S (InternalOmega.omega S N) κ)
    (hCut : S κ Cuts) (below : sub S D κ)
    (fixHead : ∀ p, S p X.Q → E.map (J p)=p)
    (fixSmall : ∀ b, S b κ → E.map (J b)=b)
    (high : ∀ t, S t Tail → ∀ x, S x t → ∃ a n i δ b,
      x=PortableCohen.tuple S N a n i δ b ∧ ¬ S a κ) :
    ∀ g, S g X.G → DiagonalProjection S N (E.map (J X.Q)) X.Q Z.projection
      (E.map (J X.Act)) X.Act (E.map (J g)) g :=
  X.native_diagonal S N R M E J elem Tail H Z.projection hκ hω hCut below
    fixHead fixSmall high Z.factor.toEquiv Z.literal Z.read

#print axioms OriginalAction.native_product_diagonal
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
