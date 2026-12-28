import KYPortableTailEndAtoms
import KYPortableTailTargetEquality
import KYPortableSameHeadNativeReindex

/-! Condition carriers and recursion tags read literally through an
end inclusion. This is a representation change for the same factor. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1050000
noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)

def literal_end_orderIso (Q : A) : LiteralCond R Q ≃o LiteralCond S (e.map Q) where
  toFun p := ⟨e.map p.val,(e.mem_iff _ _).2 p.property⟩
  invFun := targetCondition R S e Q
  left_inv _p := Subtype.ext (e.map.injective (targetCondition_map R S e Q _))
  right_inv p := Subtype.ext (targetCondition_map R S e Q p)
  map_rel_iff' := e.sub_iff R S _ _

theorem literal_end_orderIso_val (Q : A) (p : LiteralCond R Q) :
    (literal_end_orderIso R S e Q p).val=e.map p.val := rfl

theorem end_maps_zero : e.map (InternalOmega.zero R M)=InternalOmega.zero S N := by
  apply ext S N
  intro x
  exact ⟨fun hx => by
    obtain ⟨y,hy,_⟩ := e.lift_member _ _ hx
    exact (InternalOmega.not_mem_zero R M y hy).elim,
    fun hx => (InternalOmega.not_mem_zero S N x hx).elim⟩

theorem end_maps_succ (a : A) : e.map (InternalOmega.succ R M a)=InternalOmega.succ S N (e.map a) := by
  unfold InternalOmega.succ
  rw [end_union_map R S M N e]
  exact congrArg (union S N (e.map a)) (e.upair_map R S M N a a)

theorem end_canonical_tags :
    endTags R S e (canonicalTags R M)=canonicalTags S N := by
  have z := end_maps_zero R S M N e
  have o := (end_maps_succ R S M N e (InternalOmega.zero R M)).trans
    (congrArg (InternalOmega.succ S N) z)
  have t := (end_maps_succ R S M N e (InternalOmega.succ R M (InternalOmega.zero R M))).trans
    (congrArg (InternalOmega.succ S N) o)
  have extTags (U V : Tags (A:=B)) (a : U.eq=V.eq) (b : U.mem=V.mem) (c : U.rev=V.rev) : U=V := by
    cases U; cases V
    congr
  exact extTags _ _ z o t

#print axioms end_canonical_tags
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
