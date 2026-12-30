import KYOriginal33LiftCut
import KYSyntacticCumulativeHierarchy
import KYFiniteRowTransfer

/-! The lifted embedding fixes all internally hereditarily finite elements.
Use definable induction on the model's own naturals, rather than external
well-foundedness; the finite-stage agreement is separated explicitly. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundHS GroundDischarge
open UltrapowerSentence (boundedAll)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension S R) (j : A → B)

theorem owned_lift_fixes_internal_HF (elem : Elementary R S j) {κ H : A}
    (hκ : CodedOrdinal R κ) (hω : R (InternalOmega.omega R M) κ)
    (hH : HierarchyStage R M (InternalOmega.omega R M) H)
    (levels : ∀ i, R i (InternalOmega.omega R M) → ∀ X, HierarchyStage R M i X → E.map (j X)=X)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a)) :
    ∀ a, R a H → E.map (j a)=a := by
  let ω := InternalOmega.omega R M
  have oω : CodedOrdinal R ω := CodedOrdinal.member R M hκ hω
  obtain ⟨G,hG⟩ := images H
  let P (i : A) := ∀ X, HierarchyStage R M i X → ∀ a, R a X → InternalSeed.Edge R M G a a
  let θ : Formula 2 := Axioms.all (Axioms.imp (hierarchyStageAt 1 0)
    (boundedAll 0 (pairMemAt 3 0 0)))
  have pDef : Def R P :=
    ⟨1,θ,fun _ => G,fun i => by
      simp only [θ, P,Axioms.realize_all,Axioms.realize_imp,realize_hierarchyStageAt R M,
        realize_boundedAll_any,realize_pairMemAt_any R M]
      rfl⟩
  have fixed (a : A) (ha : InternalSeed.Edge R M G a a) : E.map (j a)=a :=
    ((hG a a).1 ha).2.symm
  have subset_transfer (a X : A) (h : sub R a X) : sub S (j a) (j X) := by
    have ht := (FiniteRowTransfer.realize_subset R 0 1 (![a,X] : Fin 2 → A)).2 h
    exact (FiniteRowTransfer.realize_subset S 0 1 (j ∘ (![a,X] : Fin 2 → A))).1
      ((elem (FiniteRowTransfer.subsetAt 0 1) ![a,X]).2 ht)
  have all : ∀ i, R i ω → P i := by
    apply InternalOmega.induction_def R M pDef
    · intro X hX a ha
      have oz := CodedOrdinal.member R M oω (InternalOmega.omega_inductive R M).1
      obtain ⟨n,Y,hn,_,_⟩ := (hierarchy_stage_equation R M oz hX a).1 ha
      exact (InternalOmega.not_mem_zero R M n hn).elim
    · intro i hi ih X hX a ha
      let i' := InternalOmega.succ R M i
      have hi' : R i' ω := (InternalOmega.omega_inductive R M).2 i hi
      have oi := CodedOrdinal.member R M oω hi
      have oi' := CodedOrdinal.member R M oω hi'
      obtain ⟨Y,hY⟩ := hierarchy_stage_exists R M oi
      obtain ⟨n,Z,hn,hZ,hsub⟩ := (hierarchy_stage_equation R M oi' hX a).1 ha
      have subset : sub R a Y := by
        rcases (InternalOmega.mem_succ R M i n).1 hn with e|hn'
        · have eq := hierarchy_stage_unique R M oi (e ▸ hZ) hY
          exact eq ▸ hsub
        · exact fun w hw => hierarchy_stage_monotone R M oi hn' hZ hY w (hsub w hw)
      have fold := ih Y hY
      have fixY := levels i hi Y hY
      have eA : E.map (j a)=a := by
        apply ext R M
        intro w
        constructor
        · intro hw
          obtain ⟨t,ht,rfl⟩ := E.lift_member (j a) w hw
          have hwY : R (E.map t) Y := fixY ▸ (E.mem_iff t (j Y)).2 (subset_transfer a Y subset t ht)
          have hwfix := fixed _ (fold _ hwY)
          have e : j (E.map t)=t := E.map.injective hwfix
          exact (mem_map R S j elem (E.map t) a).1 (e.symm ▸ ht)
        · intro hw
          have hF := fixed w (fold w (subset w hw))
          exact hF ▸ (E.mem_iff (j w) (j a)).2 ((mem_map R S j elem w a).2 hw)
      exact (hG a a).2 ⟨hierarchy_stage_monotone R M oω hi' hX hH a ha,eA.symm⟩
  intro a ha
  obtain ⟨i,X,hi,hX,hsub⟩ := (hierarchy_stage_equation R M oω hH a).1 ha
  have oi := CodedOrdinal.member R M oω hi
  obtain ⟨Y,hY⟩ := hierarchy_stage_exists R M (CodedOrdinal.succ R M oi)
  have h := hierarchy_stage_succ_contains_subset R M oi hX hY hsub
  exact fixed a (all _ ((InternalOmega.omega_inductive R M).2 i hi) Y hY a h)

#print axioms owned_lift_fixes_internal_HF
end
end KaragilaYuan.SyntacticForcingModel.InternalZF
