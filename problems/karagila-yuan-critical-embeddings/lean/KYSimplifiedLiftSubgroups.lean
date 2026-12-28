import KYSimplifiedLiftProjection

/-! Coordinatewise automorphism actions and actual subgroup-labelled
filters imply exactly the two hypotheses of name slicing. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 950000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "E" => ordEdge R M

/-- The group factor is in the same direction as the condition factor.
This predicate only needs the forward reading of the action. -/
def ProductActionRead (Q F GG ActT ActS ActTail : A) : Prop :=
  ∀ q q' p t p' t' g u h, R q Q → R q' Q →
    E F (pair R M p t) q → E F (pair R M p' t') q' →
    E GG (pair R M g u) h → PortableMove.CondMove R M ActT h q q' →
      PortableMove.CondMove R M ActS g p p' ∧
        PortableMove.CondMove R M ActTail u t t'

theorem splitDiagonal_of_product_action {Q F GG ActT ActS ActTail one h g : A}
    (act : ProductActionRead R M Q F GG ActT ActS ActTail)
    (image : E GG (pair R M g one) h)
    (idAction : ∀ t u, PortableMove.CondMove R M ActTail one t u → t=u) :
    SplitDiagonal R M Q F ActT ActS h g := by
  intro q q' p t p' t' hq hq' hF hF' hm
  obtain ⟨mH,mT⟩ := act q q' p t p' t' g one h hq hq' hF hF' image hm
  exact ⟨mH,idAction _ _ mT⟩

def SubgroupIncidence (I G C : A) : Prop :=
  ∀ i g, E C i g ↔ R i I ∧ R g G ∧ R g i

theorem exists_subgroup_incidence (I G : A) :
    ∃ C, SubgroupIncidence R M I G C := by
  let φ : Def R (fun z => ∃ i g, z=pair R M i g ∧ R g i) :=
    ⟨0,.ex (.ex ((pairAt 2 1 0).and (.mem 0 1))),Fin.elim0,fun z => by
      simp only [realize,realize_pairAt_any R M]; rfl⟩
  obtain ⟨C,hC,_⟩ := owned_graph_trace R M I G (fun i g => R g i) φ
  exact ⟨C,hC⟩

/-- Literal subgroup inverse image condition, not the assertion that a
slice is hereditarily symmetric. Superset labels also suffice. -/
def NamedSubgroupPullback (GT IT GS IS : A) (jG : A → A) : Prop :=
  (∀ g, R g GS → R (jG g) GT) ∧
    ∀ i, R i IT → ∃ k, R k IS ∧ ∀ g, R g GS → R g k → R (jG g) i

theorem pullbackSupports_of_subgroups {GT IT CT GS IS CS : A} (jG : A → A)
    (target : SubgroupIncidence R M IT GT CT) (source : SubgroupIncidence R M IS GS CS)
    (pb : NamedSubgroupPullback R GT IT GS IS jG) :
    PullbackSupports R M GT IT CT GS IS CS jG := by
  intro i hi
  obtain ⟨k,hk,hSub⟩ := pb.2 i hi
  refine ⟨k,hk,fun g hg hkg => ?_⟩
  have hIn := hSub g hg ((source k g).1 hkg).2.2
  exact ⟨pb.1 g hg,(target i (jG g)).2 ⟨hi,pb.1 g hg,hIn⟩⟩

#print axioms splitDiagonal_of_product_action
#print axioms exists_subgroup_incidence
#print axioms pullbackSupports_of_subgroups
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
