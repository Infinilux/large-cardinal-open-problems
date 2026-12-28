import KYSimplifiedLiftNames
import KYSimplifiedLiftSubgroups
import KYSyntacticSuccessorPreservation

/-! Feed a literal target-owned condition factor and actual subgroup
pullbacks into the general recursive name layer. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (e : EndExtension S R)

theorem subgroup_incidence_into_end_model {I G C : B}
    (h : SubgroupIncidence S N I G C) :
    SubgroupIncidence R M (e.map I) (e.map G) (e.map C) := by
  intro i g
  constructor
  · intro he
    obtain ⟨i',g',rfl,rfl,he'⟩ := end_pair_children S R N M e C he
    obtain ⟨hi,hg,hgi⟩ := (h i' g').1 he'
    exact ⟨(e.mem_iff _ _).2 hi,(e.mem_iff _ _).2 hg,(e.mem_iff _ _).2 hgi⟩
  · rintro ⟨hi,hg,hgi⟩
    obtain ⟨i',hi',rfl⟩ := e.lift_member I i hi
    obtain ⟨g',hg',rfl⟩ := e.lift_member G g hg
    exact (e.edge_iff S R N M _ _ _).2 ((h i' g').2 ⟨hi',hg',(e.mem_iff _ _).1 hgi⟩)

theorem SimplifiedNameFactor.of_target_codes (j : A → B) (elem : Elementary R S j)
    {P G I Inc Act GG ActTail one : A} {P' T F : B}
    (head : e.map P' = P)
    (factor : CodedBijection S N (product S N P' T) (j P) F)
    (action : ProductActionRead R M (e.map (j P)) (e.map F) GG (e.map (j Act)) Act ActTail)
    (diagGroup : ∀ g, R g G → ordEdge R M GG (pair R M g one) (e.map (j g)))
    (idAction : ∀ t u, PortableMove.CondMove R M ActTail one t u → t=u)
    (sourceInc : SubgroupIncidence R M I G Inc)
    (targetInc : SubgroupIncidence S N (j I) (j G) (j Inc))
    (pullback : ∀ i, R i (e.map (j I)) → ∃ k, R k I ∧
      ∀ g, R g G → R g k → R (e.map (j g)) i) :
    SimplifiedNameFactor R M S e j P G I Inc Act (e.map T) (e.map F) := by
  have fac := e.codedBijection_map S N R M factor
  rw [e.product_map S R N M,head] at fac
  have hGrp (g : A) (hg : R g G) : R (e.map (j g)) (e.map (j G)) := by
    have h := elem (Formula.mem (0 : Fin 2) 1) (![g,G] : Fin 2 → A)
    change (S (j g) (j G) ↔ R g G) at h
    exact (e.mem_iff _ _).2 (h.2 hg)
  exact ⟨fac,fun g hg => splitDiagonal_of_product_action R M action (diagGroup g hg) idAction,
    pullbackSupports_of_subgroups R M (e.map ∘ j)
      (subgroup_incidence_into_end_model R M S N e targetInc) sourceInc ⟨hGrp,pullback⟩⟩

#print axioms subgroup_incidence_into_end_model
#print axioms SimplifiedNameFactor.of_target_codes
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
