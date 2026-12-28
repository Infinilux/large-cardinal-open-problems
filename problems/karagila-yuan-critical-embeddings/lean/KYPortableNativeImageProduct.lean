import KYPortableEndLiteralOrder
import KYPortableTailProjection
import KYPortableSameHeadNativeSystemDiagonal
import KYPortableLiteralFactorEndCondition

/-! The same verified inner product is read in the outer source model.
Its resulting projection is an actual owned set code formed with the
same high filter, and the same code supports the group diagonal. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF KYGroundModel ZFSyntax
open PortableEaston InternalSeed
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1400000

noncomputable section
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension R S)

def literalCond_cast {Q Q' : B} (h : Q=Q') : LiteralCond S Q ≃o LiteralCond S Q' :=
  h ▸ OrderIso.refl _

theorem literalCond_cast_val {Q Q' : B} (h : Q=Q') (p : LiteralCond S Q) :
    (literalCond_cast S h p).val=p.val := by
  subst Q'
  rfl

variable (Q P T G I Inc Act : A)
local notation "d" => nativeValues R M Q G I Inc Act
local instance : Preorder (Cond R nativeLanguage d) :=
  codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

def native_as_literal : Cond R nativeLanguage d ≃o LiteralCond R Q where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro a b
    change sub R b.val a.val ↔ Extends R nativeLanguage d a b
    exact (realize_subAt R 1 0 (extend a.val (extend b.val d))).symm

def end_native_factor {P₀ : B} (head : E.map P=P₀)
    (i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d) :
    LiteralCond S P₀ × LiteralCond S (E.map T) ≃o LiteralCond S (E.map Q) :=
  (OrderIso.prodCongr
    ((literalCond_cast S head.symm).trans (literal_end_orderIso R S E P).symm)
    (literal_end_orderIso R S E T).symm).trans
      (i.trans ((native_as_literal R M Q G I Inc Act).trans (literal_end_orderIso R S E Q)))

theorem end_native_factor_literal {P₀ : B} (head : E.map P=P₀)
    (i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d)
    (literal : ∀ p t, (i (p,t)).val=union R M p.val t.val)
    (p : LiteralCond S P₀) (t : LiteralCond S (E.map T)) :
    (end_native_factor R M S E Q P T G I Inc Act head i (p,t)).val=union S N p.val t.val := by
  let p' := (literal_end_orderIso R S E P).symm (literalCond_cast S head.symm p)
  let t' := (literal_end_orderIso R S E T).symm t
  have readHead : E.map p'.val=p.val :=
    (congrArg Subtype.val ((literal_end_orderIso R S E P).apply_symm_apply _)).trans
      (literalCond_cast_val S head.symm p)
  have readTail : E.map t'.val=t.val :=
    congrArg Subtype.val ((literal_end_orderIso R S E T).apply_symm_apply _)
  simp only [end_native_factor,OrderIso.trans_apply]
  change E.map (i (p',t')).val=union S N p.val t.val
  rw [literal p' t',end_union_map R S M N E,readHead,readTail]

structure NativeImageProduct (Q₀ P₀ T₀ H : B) where
  factor : LiteralCond S P₀ × LiteralCond S T₀ ≃o LiteralCond S Q₀
  literal : ∀ p t, (factor (p,t)).val=union S N p.val t.val
  projection : B
  typed : TypedProjection S N Q₀ P₀ projection
  read : ∀ q : LiteralCond S Q₀, ∀ p, S (pair S N q.val p) projection ↔
    S (factor.symm q).2.val H ∧ p=(factor.symm q).1.val

def NativeImageProduct.presentation {Q₀ P₀ T₀ H : B}
    (Z : NativeImageProduct S N Q₀ P₀ T₀ H) :
    LiteralPresentation S Q₀ (LiteralCond S P₀ × LiteralCond S T₀) where
  code p := (Z.factor p).val
  exactCode q := ⟨fun h => ⟨Z.factor.symm ⟨q,h⟩,congrArg Subtype.val (Z.factor.apply_symm_apply _)⟩,
    fun ⟨p,e⟩ => e ▸ (Z.factor p).property⟩
  order _a _b := Z.factor.map_rel_iff.symm

theorem exists_native_image_product {P₀ : B} (H : B) (head : E.map P=P₀)
    (i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d)
    (literal : ∀ p t, (i (p,t)).val=union R M p.val t.val) :
    Nonempty (NativeImageProduct S N (E.map Q) P₀ (E.map T) H) := by
  let f := end_native_factor R M S E Q P T G I Inc Act head i
  have hf := end_native_factor_literal R M S N E Q P T G I Inc Act head i literal
  obtain ⟨L,hL,hRead⟩ := exists_exact_factor_projection S N (E.map Q) P₀ (E.map T) H f.toEquiv hf
  exact ⟨⟨f,hf,L,hL,hRead⟩⟩

theorem end_high_entries {k : A}
    (h : ∀ t, R t T → ∀ x, R x t → ∃ a n i δ b, x=PortableCohen.tuple R M a n i δ b ∧ ¬ R a k) :
    ∀ t, S t (E.map T) → ∀ x, S x t → ∃ a n i δ b,
      x=PortableCohen.tuple S N a n i δ b ∧ ¬ S a (E.map k) := by
  intro t ht x hx
  obtain ⟨t',ht',rfl⟩ := E.lift_member T t ht
  obtain ⟨x',hx',rfl⟩ := E.lift_member t' x hx
  obtain ⟨a,n,i,δ,b,rfl,ha⟩ := h t' ht' x' hx'
  exact ⟨E.map a,E.map n,E.map i,E.map δ,E.map b,end_tuple_value R M S N E a n i δ b,
    fun hb => ha ((E.mem_iff _ _).1 hb)⟩

include M in
theorem NativeImageProduct.diagonal {D C Cuts κ : B}
    (J : B → A) (ele : Elementary S R J) (sys : ActualSource S N D C Cuts κ)
    {T₀ H : B} (Z : NativeImageProduct S N (E.map (J sys.Q)) sys.Q T₀ H)
    (fixHead : ∀ p, S p sys.Q → E.map (J p)=p)
    (fixSmall : ∀ b, S b κ → E.map (J b)=b)
    (high : ∀ t, S t T₀ → ∀ x, S x t → ∃ a n i δ b,
      x=PortableCohen.tuple S N a n i δ b ∧ ¬ S a κ) :
    ∀ g, S g sys.G →
      DiagonalProjection S N (E.map (J sys.Q)) sys.Q Z.projection
        (E.map (J sys.Act)) sys.Act (E.map (J g)) g :=
  native_system_image_diagonal R S M N E J ele sys T₀ H Z.projection
    fixHead fixSmall high Z.factor.toEquiv Z.literal Z.read

#print axioms exists_native_image_product
#print axioms NativeImageProduct.diagonal
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
