import KYPortableNativeImageProduct
import KYPortableNativeActualPairing

/-! The old-head carrier change does not change the projection set.
Every condition of the actual paired frame reads the same head label
and tests the same high filter in that already-formed set. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF KYGroundModel ZFSyntax
open PortableEaston
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1450000
noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)

variable {Q₀ P₀ P₁ T₀ H : A} (Z : NativeImageProduct R M Q₀ P₀ T₀ H)

def NativeImageProduct.outerPresentation (head : P₁=P₀) :
    LiteralPresentation R Q₀ (LiteralCond R P₁ × LiteralCond R T₀) where
  code q := (Z.factor (literalCond_cast R head q.1,q.2)).val
  exactCode q := by
    constructor
    · intro h
      let z := Z.factor.symm ⟨q,h⟩
      refine ⟨((literalCond_cast R head).symm z.1,z.2),?_⟩
      simp only [OrderIso.apply_symm_apply]
      exact congrArg Subtype.val (Z.factor.apply_symm_apply ⟨q,h⟩)
    · rintro ⟨p,e⟩
      exact e ▸ (Z.factor (literalCond_cast R head p.1,p.2)).property
  order a b := by
    change (a.1≤b.1 ∧ a.2≤b.2) ↔
      Z.factor (literalCond_cast R head a.1,a.2)≤Z.factor (literalCond_cast R head b.1,b.2)
    rw [Z.factor.map_rel_iff]
    exact (and_congr (literalCond_cast R head).map_rel_iff Iff.rfl).symm

theorem NativeImageProduct.outerLiteral (head : P₁=P₀) (p : LiteralCond R P₁) (t : LiteralCond R T₀) :
    (Z.outerPresentation R M head).code (p,t)=union R M p.val t.val := by
  change (Z.factor (literalCond_cast R head p,t)).val=_
  rw [Z.literal,literalCond_cast_val]

theorem NativeImageProduct.outerProj (head : P₁=P₀)
    (q : LiteralCond R P₁ × LiteralCond R T₀) (p : A) :
    R (pair R M ((Z.outerPresentation R M head).code q) p) Z.projection ↔
      R q.2.val H ∧ p=q.1.val := by
  change R (pair R M (Z.factor (literalCond_cast R head q.1,q.2)).val p) Z.projection ↔ _
  rw [Z.read,Z.factor.symm_apply_apply,literalCond_cast_val]

variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (J : A → B)
variable {D C Cuts K : A} (sys : ActualSource R M D C Cuts K)
variable (Head Tail : B) (head : e.map Head=sys.Q)
local notation "Ω₀" => InternalOmega.omega R M
local notation "d" => nativeValues R M sys.Q sys.G Ω₀ sys.Inc sys.Act
local notation "t" => nativeValues S N (J sys.Q) (J sys.G) (J Ω₀) (J sys.Inc) (J sys.Act)
local notation "BP" => Cond R nativeLanguage d
local notation "Bt" => Cond S nativeLanguage t
local instance : Preorder BP := codePreorder R nativeLanguage d (native_code_laws R M sys.Q sys.G Ω₀ sys.Inc sys.Act)
local instance : Preorder Bt := codePreorder S nativeLanguage t (native_code_laws S N (J sys.Q) (J sys.G) (J Ω₀) (J sys.Inc) (J sys.Act))
local notation "ix" => sourceOldHeadOrderIso R M S e Head sys.Q sys.G Ω₀ sys.Inc sys.Act head

theorem NativeImageProduct.paired_projection_read
    (i : LiteralCond S Head × LiteralCond S Tail ≃o Bt)
    (literal : ∀ p t₀, (i (p,t₀)).val=union S N p.val t₀.val)
    (H : A) (Y : NativeImageProduct R M (e.map (J sys.Q)) sys.Q (e.map Tail) H) :
    ∀ q : BP × LiteralCond S Tail, ∀ p : A,
      R (pair R M (e.map (actualNativeFactor R M S N e J sys Head Tail head i q).val) p) Y.projection ↔
        R (e.map q.2.val) H ∧ p=q.1.val := by
  intro q p
  let a := (literal_end_orderIso S R e Head) (ix q.1)
  let b := (literal_end_orderIso S R e Tail) q.2
  have ha : a.val=q.1.val :=
    sourceOldHeadOrderIso_val R M S e Head sys.Q sys.G Ω₀ sys.Inc sys.Act head q.1
  have hb : b.val=e.map q.2.val := rfl
  have eq : (Y.outerPresentation R M head).code (a,b)=
      e.map (actualNativeFactor R M S N e J sys Head Tail head i q).val := by
    rw [Y.outerLiteral R M head]
    change union R M (e.map (ix q.1).val) (e.map q.2.val)=e.map (i (ix q.1,q.2)).val
    rw [← end_union_map S R N M e]
    exact congrArg e.map (literal (ix q.1) q.2).symm
  rw [← eq,Y.outerProj R M head]
  change R b.val H ∧ p=a.val ↔ R (e.map q.2.val) H ∧ p=q.1.val
  rw [ha,hb]

#print axioms NativeImageProduct.outerProj
#print axioms NativeImageProduct.paired_projection_read
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
