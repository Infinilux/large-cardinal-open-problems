import KYCor26SmallPartition

/-! Small condition/support labels: passing from individual ground
decisions to an owned dense set of uniform decisions. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def UniformSupportDecision (I U T p : A) : Prop :=
  ∃ e, R e I ∧ ∃ B, R B U ∧ ∀ i, R i B → edge R M T (pair R M p e) i

def uniformSupportDecisionAt {n : Nat} (I U T p : Fin n) : Formula n :=
  .ex ((Formula.mem 0 I.succ).and (.ex ((Formula.mem 0 U.succ.succ).and
    (Axioms.all (Axioms.imp (.mem 0 1)
      (.ex ((pairAt 0 p.succ.succ.succ.succ 3).and
        (pairMemAt T.succ.succ.succ.succ 0 1))))))))

theorem realize_uniformSupportDecisionAt {n : Nat} (I U T p : Fin n) (ρ : Fin n → A) :
    realize R (uniformSupportDecisionAt I U T p) ρ ↔
      UniformSupportDecision R M (ρ I) (ρ U) (ρ T) (ρ p) := by
  simp only [uniformSupportDecisionAt,UniformSupportDecision,realize,Axioms.realize_all,
    Axioms.realize_imp,realize_pairMemAt_any R M,realize_pairAt_any R M,edge]
  exact exists_congr fun e => and_congr_right fun _ => exists_congr fun B =>
    and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ =>
      ⟨fun ⟨t,e,h⟩ => e ▸ h,fun h => ⟨pair R M (ρ p) e,rfl,h⟩⟩

theorem small_ground_support_dense {K U Q I T δ J : A}
    (hU : CompleteMeasure R M K U) (hδ : R δ K)
    (num : CodedInjection R M (product R M Q I) δ J)
    (decide : ∀ q, R q Q → ∀ i, R i K →
      ∃ p e, R p Q ∧ R e I ∧ sub R q p ∧ edge R M T (pair R M p e) i) :
    ∃ D, (∀ p, R p D ↔ R p Q ∧ UniformSupportDecision R M I U T p) ∧
      ∀ q, R q Q → ∃ p, R p Q ∧ sub R q p ∧ R p D := by
  let ψ : Def R (fun p => UniformSupportDecision R M I U T p) :=
    ⟨3,uniformSupportDecisionAt 1 2 3 0,![I,U,T],fun p =>
      realize_uniformSupportDecisionAt R M 1 2 3 0 (extend p ![I,U,T])⟩
  obtain ⟨D,hD⟩ := sepExists R M Q ψ
  refine ⟨D,hD,?_⟩
  intro q hq
  let Φ : Formula 7 := .ex (.ex (.ex ((Formula.mem 2 5).and ((Formula.mem 1 6).and
    ((subAt 7 2).and ((pairAt 0 2 1).and ((pairMemAt 8 0 4).and (pairMemAt 9 0 3))))))))
  have read (x j : A) : realize R Φ (extend x (extend j ![Q,I,q,J,T])) ↔
      ∃ p e, R p Q ∧ R e I ∧ sub R q p ∧
        ordEdge R M J (pair R M p e) j ∧ edge R M T (pair R M p e) x := by
    simp only [Φ,realize,realize_subAt R,realize_pairMemAt_any R M,realize_pairAt_any R M,
      ordEdge,edge]
    exact ⟨fun ⟨p,e,t,hp,he,hqp,eq,hj,hx⟩ => ⟨p,e,hp,he,hqp,eq ▸ hj,eq ▸ hx⟩,
      fun ⟨p,e,hp,he,hqp,hj,hx⟩ => ⟨p,e,pair R M p e,hp,he,hqp,rfl,hj,hx⟩⟩
  obtain ⟨j,_,B,hB,hB'⟩ := large_some_of_cover R M hU hδ Φ ![Q,I,q,J,T] (fun x hx => by
    obtain ⟨p,e,hp,he,hqp,hpx⟩ := decide q hq x hx
    obtain ⟨j,hj,ep⟩ := num.total _ ((pair_mem_product R M _ _ _ _).2 ⟨hp,he⟩)
    exact ⟨j,hj,(read x j).2 ⟨p,e,hp,he,hqp,ep,hpx⟩⟩)
  obtain ⟨x,hx⟩ := (hU.proper.2 _ hB).2
  obtain ⟨p,e,hp,he,hqp,hj,_⟩ := (read x j).1 ((hB' x).1 hx).2
  refine ⟨p,hp,hqp,(hD p).2 ⟨hp,e,he,B,hB,?_⟩⟩
  intro y hy
  obtain ⟨p',e',_,_,_,hj',hs⟩ := (read y j).1 ((hB' y).1 hy).2
  exact (num.one _ _ _ hj' hj) ▸ hs

#print axioms small_ground_support_dense
end KYGroundModel.PortableMeasure
