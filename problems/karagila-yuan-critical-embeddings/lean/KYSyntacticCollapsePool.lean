import KYSyntacticSourceMeasuredSquare
import KYSyntacticCollapseDecisionRecursion
import KYPriorCollapseNative

/-! The literal preparatory collapse in any membership model of ZF:
small partial function graphs, read using the same pure collapse
formula as in the transitive prior-ground development. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll boundedEx oneToOneAt)
open PriorCollapseNative (collapseAt functionalAt nativeInjectionAt)
open KYGroundModel.GroundAtomic (prodMemAt)
open KYGroundModel.PortableMeasure (realize_arrow)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1000000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure CodedCollapseCondition (K D B p : A) : Prop where
  bound : sub R p (product R M D B)
  functional : ∀ a x y, ordEdge R M p a x → ordEdge R M p a y → x=y
  small : ∃ I, CodedInjection R M p K I

def CodedCollapsePool (K D B Q : A) : Prop :=
  ∀ p, R p Q ↔ CodedCollapseCondition R M K D B p

theorem realize_prodMemAt_internal {n} (x a b : Fin n) (env : Fin n → A) :
    realize R (prodMemAt x a b) env ↔ R (env x) (product R M (env a) (env b)) := by
  simp only [prodMemAt,realize,realize_pairAt_any R M,mem_product R M]
  rfl

theorem realize_nativeInjectionAt_internal {n} (f a b : Fin n) (env : Fin n → A) :
    realize R (nativeInjectionAt f a b) env ↔ CodedInjection R M (env a) (env b) (env f) := by
  simp only [nativeInjectionAt,oneToOneAt,realize,realize_arrow R M,
    realize_model_boundedAll R,Axioms.realize_imp,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨hF,hI⟩
    refine ⟨hF.total,hF.entries,hF.single,fun x y z hx hy => ?_⟩
    obtain ⟨hxd,hzb⟩ := KYGroundModel.PortableMeasure.edge_read R M hF hx
    obtain ⟨hyd,_⟩ := KYGroundModel.PortableMeasure.edge_read R M hF hy
    exact hI x hxd y hyd z hzb ⟨hx,hy⟩
  · intro hF
    exact ⟨⟨hF.total,hF.entries,hF.single⟩,fun x _ y _ z _ h => hF.one x y z h.1 h.2⟩

theorem realize_collapseAt_internal {n} (K D B p : Fin n) (env : Fin n → A) :
    realize R (collapseAt K D B p) env ↔
      CodedCollapseCondition R M (env K) (env D) (env B) (env p) := by
  simp only [collapseAt,functionalAt,realize_model_boundedAll R,realize_prodMemAt_internal R M,
    realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R M,
    realize_nativeInjectionAt_internal R M]
  exact ⟨fun ⟨hI,hF,hS⟩ => ⟨hI,fun x y z hy hz => hF x y z ⟨hy,hz⟩,hS⟩,
    fun h => ⟨h.bound,fun x y z hE => h.functional x y z hE.1 hE.2,h.small⟩⟩

theorem exists_codedCollapsePool (K D B : A) : ∃ Q, CodedCollapsePool R M K D B Q := by
  obtain ⟨Q,hQ⟩ := sepExists R M (power R M (product R M D B))
    ⟨3,collapseAt 1 2 3 0,![K,D,B],fun p =>
      realize_collapseAt_internal R M 1 2 3 0 (extend p ![K,D,B])⟩
  exact ⟨Q,fun p => (hQ p).trans ⟨And.right,fun hp => ⟨(mem_power R M _ _).2 hp.bound,hp⟩⟩⟩

def FamilyContains (x i F Q : A) : Prop :=
  ∃ p, R p Q ∧ ordEdge R M F i p ∧ R x p

def familyContainsAt {n} (x i F Q : Fin n) : Formula n :=
  boundedEx Q ((pairMemAt F.succ i.succ 0).and (.mem x.succ 0))

theorem realize_familyContainsAt {n} (x i F Q : Fin n) (env : Fin n → A) :
    realize R (familyContainsAt x i F Q) env ↔ FamilyContains R M (env x) (env i) (env F) (env Q) := by
  simp only [familyContainsAt,FamilyContains,ordEdge,realize_model_boundedEx R,realize,
    realize_pairMemAt_any R M]
  rfl

def FamilyUnion (a F Q x : A) : Prop := ∃ i, R i a ∧ FamilyContains R M x i F Q

theorem exists_coded_family_union (a F Q : A) :
    ∃ E, ∀ x, R x E ↔ FamilyUnion R M a F Q x := by
  let φ : Formula 4 := boundedEx 1 (familyContainsAt 1 0 3 4)
  have hφ : Def R (FamilyUnion R M a F Q) :=
    ⟨3,φ,![a,F,Q],by
      intro x
      simp only [φ,FamilyUnion,realize_model_boundedEx R,realize_familyContainsAt R M]
      rfl⟩
  obtain ⟨E,hE⟩ := sepExists R M (sUnion R M Q) hφ
  exact ⟨E,fun x => (hE x).trans ⟨And.right,fun h => ⟨
    by obtain ⟨_,_,p,hp,_,hx⟩ := h; exact (mem_sUnion R M _ _).2 ⟨p,hp,hx⟩,h⟩⟩⟩

#print axioms exists_codedCollapsePool
#print axioms realize_collapseAt_internal
#print axioms exists_coded_family_union
end KaragilaYuan.SyntacticForcingModel.InternalZF
