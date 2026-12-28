import KYSyntacticMostowskiRecursion
import KYPortableCandidateCharts

/-! The set-coded Mostowski theorem inside an arbitrary model of
standard first-order ZF. The hypotheses concern only internally
owned sets. The conclusion is the literal collapse shape consumed
by the normal ultrapower bridge. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open UltrapowerSentence (boundedAll boundedEx collapseAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1450000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def RelationExtensional (D rel : A) : Prop :=
  ∀ x y, R x D → R y D →
    (∀ z, R z D → (ordEdge R M rel z x ↔ ordEdge R M rel z y)) → x=y

def relationExtensionalAt {n} (D rel : Fin n) : Formula n :=
  boundedAll D (boundedAll D.succ (Axioms.imp
    (boundedAll D.succ.succ (Axioms.equiv
      (pairMemAt rel.succ.succ.succ 0 2) (pairMemAt rel.succ.succ.succ 0 1)))
    (.eq 1 0)))

theorem realize_relationExtensionalAt {n} (D rel : Fin n) (env : Fin n → A) :
    realize R (relationExtensionalAt D rel) env ↔ RelationExtensional R M (env D) (env rel) := by
  simp only [relationExtensionalAt,RelationExtensional,ordEdge,Axioms.realize_imp,Axioms.realize_equiv,
    realize_model_boundedAll R,realize_pairMemAt_any R M,realize]
  exact ⟨fun h x y hx hy h' => h x hx y hy h',fun h x hx y hy h' => h x y hx hy h'⟩

private def collapsePointInjectiveAt {n} (D F x : Fin n) : Formula n :=
  boundedAll D (Axioms.all (Axioms.imp
    ((pairMemAt F.succ.succ x.succ.succ 0).and (pairMemAt F.succ.succ 1 0))
    (.eq x.succ.succ 1)))

private theorem realize_collapsePointInjectiveAt {n} (D F x : Fin n) (env : Fin n → A) :
    realize R (collapsePointInjectiveAt D F x) env ↔
      ∀ y, R y (env D) → ∀ v, ordEdge R M (env F) (env x) v →
        ordEdge R M (env F) y v → env x=y := by
  simp only [collapsePointInjectiveAt,ordEdge,realize_model_boundedAll R,Axioms.realize_all,
    Axioms.realize_imp,realize,realize_pairMemAt_any R M]
  exact ⟨fun h y hy v hf hg => h y hy v ⟨hf,hg⟩,
    fun h y hy v hpair => h y hy v hpair.1 hpair.2⟩

theorem mostowski_recursion_injective {D rel F : A}
    (hw : SetWF R D (ordEdge R M rel)) (he : RelationExtensional R M D rel)
    (hF : PartialMostowski R M D rel D F) :
    ∀ x, R x D → ∀ y, R y D → ∀ v, ordEdge R M F x v → ordEdge R M F y v → x=y := by
  let P x := ∀ y, R y D → ∀ v, ordEdge R M F x v → ordEdge R M F y v → x=y
  have bad : Def R (fun x => ¬ P x) :=
    ⟨2,.not (collapsePointInjectiveAt 1 2 0),![D,F],fun x =>
      not_congr (realize_collapsePointInjectiveAt R M 1 2 0 (extend x ![D,F]))⟩
  apply inductionOn_def R M hw bad
  intro x hx IH y hy v hFx hFy
  apply he x y hx hy
  intro z hz
  constructor
  · intro hzx
    obtain ⟨u,hFu⟩ := hF.total z hz
    have huv := (hF.recursion x v hFx u).2 ⟨z,hz,hzx,hFu⟩
    obtain ⟨w,hw',hwy,hFw⟩ := (hF.recursion y v hFy u).1 huv
    have e := IH z hz hzx w hw' u hFu hFw
    exact e.symm ▸ hwy
  · intro hzy
    obtain ⟨u,hFu⟩ := hF.total z hz
    have huv := (hF.recursion y v hFy u).2 ⟨z,hz,hzy,hFu⟩
    obtain ⟨w,hw',hwx,hFw⟩ := (hF.recursion x v hFx u).1 huv
    have e := IH w hw' hwx z hz u hFw hFu
    exact e ▸ hwx

theorem mostowski_actual_range {D rel F : A}
    (hF : PartialMostowski R M D rel D F) :
    ∃ T, InternalTransitive R T ∧
      (∀ v, R v T ↔ ∃ x, R x D ∧ ordEdge R M F x v) ∧
      KYGroundModel.PortableMeasure.Graph R M F D T := by
  let φ : Formula 3 := boundedEx 1 (pairMemAt 3 0 1)
  have hφ : Def R (fun v => ∃ x, R x D ∧ ordEdge R M F x v) :=
    ⟨2,φ,![D,F],by
      intro v
      simp only [φ,realize_model_boundedEx R,realize_pairMemAt_any R M,ordEdge]
      rfl⟩
  obtain ⟨T,hT⟩ := sepExists R M (sUnion R M (sUnion R M F)) hφ
  have hRange (v : A) : R v T ↔ ∃ x, R x D ∧ ordEdge R M F x v :=
    (hT v).trans ⟨And.right,fun h => ⟨by
      obtain ⟨x,_,e⟩ := h
      exact coded_graph_value_in_double_union R M (i:=x) e,h⟩⟩
  refine ⟨T,?_,hRange,⟨?_,?_,hF.single⟩⟩
  · intro a b hab hb
    obtain ⟨x,_,hx⟩ := (hRange b).1 hb
    obtain ⟨y,hy,_,e⟩ := (hF.recursion x b hx a).1 hab
    exact (hRange a).2 ⟨y,hy,e⟩
  · intro x hx
    obtain ⟨v,e⟩ := hF.total x hx
    exact ⟨v,(hRange v).2 ⟨x,hx,e⟩,e⟩
  · intro p hp
    obtain ⟨x,v,hx,rfl⟩ := hF.entries p hp
    exact ⟨x,v,hx,(hRange v).2 ⟨x,hx,hp⟩,rfl⟩

theorem exists_coded_mostowskiCollapse {D rel : A}
    (hw : SetWF R D (ordEdge R M rel)) (he : RelationExtensional R M D rel) :
    ∃ F T, PortableCandidate.CollapseFor R M F D T rel := by
  obtain ⟨F,hF⟩ := exists_mostowski_recursion R M hw
  obtain ⟨T,hT,hRange,hGraph⟩ := mostowski_actual_range R M hF
  have hI := mostowski_recursion_injective R M hw he hF
  refine ⟨F,T,⟨hT,hGraph,fun v hv => (hRange v).1 hv,
    fun a ha b hb v _ e => hI a ha b hb v e.1 e.2,?_⟩⟩
  intro a ha b _hb u _hu v _hv edges
  obtain ⟨hFx,hFy⟩ := edges
  constructor
  · intro hab
    exact (hF.recursion b v hFy u).2 ⟨a,ha,hab,hFx⟩
  · intro hxy
    obtain ⟨c,hc,hcb,hFc⟩ := (hF.recursion b v hFy u).1 hxy
    exact (hI c hc a ha u hFc hFx) ▸ hcb

theorem exists_coded_mostowskiCollapse_formula {D rel : A}
    (hw : SetWF R D (ordEdge R M rel)) (he : RelationExtensional R M D rel) :
    ∃ F T, realize R (collapseAt 0 1 2 3) ![F,D,T,rel] := by
  obtain ⟨F,T,h⟩ := exists_coded_mostowskiCollapse R M hw he
  exact ⟨F,T,(PortableCandidate.realize_collapseFor R M 0 1 2 3 ![F,D,T,rel]).2 h⟩

#print axioms mostowski_recursion_injective
#print axioms exists_coded_mostowskiCollapse
#print axioms exists_coded_mostowskiCollapse_formula
end KaragilaYuan.SyntacticForcingModel.InternalZF
