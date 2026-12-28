import KYOriginal31HFFixed

/-! Simultaneous internal finite-stage fixation and pointwise fixation.
No initial Power Set preservation is assumed. -/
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
local notation "ω" => InternalOmega.omega R M

def stageSubsetAt : Formula 2 := boundedAll 0 (FiniteRowTransfer.subsetAt 0 2)

theorem realize_stageSubsetAt (ρ : Fin 2 → A) :
    realize R stageSubsetAt ρ ↔ ∀ a, R a (ρ 0) → sub R a (ρ 1) := by
  simp only [stageSubsetAt,realize_boundedAll_any,FiniteRowTransfer.realize_subset]
  rfl

theorem owned_lift_fixes_internal_finite_stages (elem : Elementary R S j) {κ H : A}
    (hκ : CodedOrdinal R κ) (hω : R ω κ)
    (hH : HierarchyStage R M ω H)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a)) :
    ∀ i, R i ω → ∀ X, HierarchyStage R M i X → E.map (j X)=X := by
  have oω : CodedOrdinal R ω := CodedOrdinal.member R M hκ hω
  have hHistory := hH
  obtain ⟨F,hF,_⟩ := hHistory
  obtain ⟨C,hC⟩ := hF
  let pool := union R M H C
  obtain ⟨G,hG⟩ := images pool
  let P (i : A) := ∀ X, HierarchyStage R M i X →
    InternalSeed.Edge R M G X X ∧ ∀ a, R a X → InternalSeed.Edge R M G a a
  let θ : Formula 2 := Axioms.all (Axioms.imp (hierarchyStageAt 1 0)
    ((pairMemAt 2 0 0).and (boundedAll 0 (pairMemAt 3 0 0))))
  have pDef : Def R P :=
    ⟨1,θ,fun _ => G,fun i => by
      simp only [θ,P,Axioms.realize_all,Axioms.realize_imp,realize_hierarchyStageAt R M,
        realize_boundedAll_any,realize_pairMemAt_any R M,realize]
      rfl⟩
  have fix (a : A) (ha : InternalSeed.Edge R M G a a) : E.map (j a)=a :=
    ((hG a a).1 ha).2.symm
  have stageMem {i X : A} (hi : R i ω) (hX : HierarchyStage R M i X) : R X pool := by
    have hi' := (InternalOmega.mem_succ R M ω i).2 (.inr hi)
    obtain ⟨Y,hYC,hFY⟩ := hC.fn.total i hi'
    have hY := hierarchy_stage_of_history R M (CodedOrdinal.succ R M oω) hi' ⟨C,hC⟩ hFY
    have e := hierarchy_stage_unique R M (CodedOrdinal.member R M oω hi) hY hX
    exact (mem_union R M _ _ _).2 (.inr (e ▸ hYC))
  have subset_transfer (a X : A) (h : sub R a X) : sub S (j a) (j X) := by
    have ht := (FiniteRowTransfer.realize_subset R 0 1 (![a,X] : Fin 2 → A)).2 h
    exact (FiniteRowTransfer.realize_subset S 0 1 (j ∘ (![a,X] : Fin 2 → A))).1
      ((elem (FiniteRowTransfer.subsetAt 0 1) ![a,X]).2 ht)
  have all : ∀ i, R i ω → P i := by
    apply InternalOmega.induction_def R M pDef
    · intro X hX
      have h0 := (InternalOmega.omega_inductive R M).1
      have oz := CodedOrdinal.member R M oω h0
      have no (a : A) (ha : R a X) : False := by
        obtain ⟨n,Y,hn,_,_⟩ := (hierarchy_stage_equation R M oz hX a).1 ha
        exact (InternalOmega.not_mem_zero R M n hn).elim
      have no' (a : B) (ha : S a (j X)) : False :=
        (elem (.not (.ex (.mem 0 1))) (fun _ : Fin 1 => X)).2
          (fun ⟨b,hb⟩ => no b hb) ⟨a,ha⟩
      have eX : E.map (j X)=X := ext R M _ _ fun a =>
        ⟨fun h => by obtain ⟨x,hx,_⟩ := E.lift_member (j X) a h; exact (no' x hx).elim,
         fun h => (no a h).elim⟩
      exact ⟨(hG X X).2 ⟨stageMem h0 hX,eX.symm⟩,fun a ha => (no a ha).elim⟩
    · intro i hi ih X hX
      let i' := InternalOmega.succ R M i
      have hi' : R i' ω := (InternalOmega.omega_inductive R M).2 i hi
      have oi := CodedOrdinal.member R M oω hi
      have oi' := CodedOrdinal.member R M oω hi'
      obtain ⟨Y,hY⟩ := hierarchy_stage_exists R M oi
      have subset (a : A) (ha : R a X) : sub R a Y := by
        obtain ⟨n,Z,hn,hZ,hsub⟩ := (hierarchy_stage_equation R M oi' hX a).1 ha
        rcases (InternalOmega.mem_succ R M i n).1 hn with e|hn'
        · have eq := hierarchy_stage_unique R M oi (e ▸ hZ) hY
          exact eq ▸ hsub
        · exact fun w hw => hierarchy_stage_monotone R M oi hn' hZ hY w (hsub w hw)
      obtain ⟨hYi,hYfix⟩ := ih Y hY
      have fixY := fix Y hYi
      have afix (a : A) (ha : R a X) : E.map (j a)=a := by
        apply ext R M
        intro w
        constructor
        · intro hw
          obtain ⟨t,ht,rfl⟩ := E.lift_member (j a) w hw
          have hwY : R (E.map t) Y :=
            fixY ▸ (E.mem_iff t (j Y)).2 (subset_transfer a Y (subset a ha) t ht)
          have hwfix := fix _ (hYfix _ hwY)
          have e : j (E.map t)=t := E.map.injective hwfix
          exact (mem_map R S j elem (E.map t) a).1 (e.symm ▸ ht)
        · intro hw
          have hF := fix w (hYfix w (subset a ha w hw))
          exact hF ▸ (E.mem_iff (j w) (j a)).2 ((mem_map R S j elem w a).2 hw)
      let ρ : Fin 2 → A := ![X,Y]
      have transfer : ∀ a, S a (j X) → sub S a (j Y) :=
        (realize_stageSubsetAt S (j ∘ ρ)).1 ((elem stageSubsetAt ρ).2 ((realize_stageSubsetAt R ρ).2 subset))
      have eX : E.map (j X)=X := by
        apply ext R M
        intro a
        constructor
        · intro ha
          obtain ⟨t,ht,rfl⟩ := E.lift_member (j X) a ha
          apply hierarchy_stage_succ_contains_subset R M oi hY hX
          intro b hb
          obtain ⟨x,hx,rfl⟩ := E.lift_member t b hb
          exact fixY ▸ (E.mem_iff x (j Y)).2 (transfer t ht x hx)
        · intro ha
          exact afix a ha ▸ (E.mem_iff (j a) (j X)).2 ((mem_map R S j elem a X).2 ha)
      exact ⟨(hG X X).2 ⟨stageMem hi' hX,eX.symm⟩,fun a ha =>
        (hG a a).2 ⟨(mem_union R M _ _ _).2 (.inl
          (hierarchy_stage_monotone R M oω hi' hX hH a ha)),(afix a ha).symm⟩⟩
  intro i hi X hX
  exact fix X (all i hi X hX).1

include N in
theorem owned_lift_fixes_HF_structure (elem : Elementary R S j) {κ H : A}
    (hκ : CodedOrdinal R κ) (hω : R ω κ)
    (hH : HierarchyStage R M ω H)
    (cutFixed : ∀ i, R i κ → E.map (j i)=i)
    (jω : E.map (j ω)=ω)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a)) :
    E.map (j H)=H ∧ ∀ a, R a H → E.map (j a)=a := by
  have oω : CodedOrdinal R ω := CodedOrdinal.member R M hκ hω
  have oJ : CodedOrdinal S (j ω) :=
    (realize_ordinalAt_internal S N 0 (fun _ : Fin 1 => j ω)).1
      ((elem (CriticalSentenceParts.ordinalAt 0) (fun _ : Fin 1 => ω)).2
        ((realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => ω)).2 oω))
  have stage (i X : A) (h : HierarchyStage R M i X) : HierarchyStage S N (j i) (j X) :=
    (realize_hierarchyStageAt S N 0 1 (j ∘ (![i,X] : Fin 2 → A))).1
      ((elem (hierarchyStageAt 0 1) ![i,X]).2 ((realize_hierarchyStageAt R M 0 1 _).2 h))
  have levels := owned_lift_fixes_internal_finite_stages R M S E j elem hκ hω hH images
  have hFix := owned_lift_fixes_internal_HF R M S E j elem hκ hω hH levels images
  refine ⟨ext R M _ _ (fun x => ⟨?_,?_⟩),hFix⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := E.lift_member (j H) x hx
    obtain ⟨i,Y,hi,hY,hsub⟩ := (hierarchy_stage_equation S N oJ (stage ω H hH) a).1 ha
    let n := E.map i
    have hn : R n ω := jω ▸ (E.mem_iff i (j ω)).2 hi
    have hEq : j n=i := E.map.injective (cutFixed n (hκ.1 _ _ hn hω))
    obtain ⟨X,hX⟩ := hierarchy_stage_exists R M (CodedOrdinal.member R M oω hn)
    have e : Y=j X := hierarchy_stage_unique S N (CodedOrdinal.member S N oJ hi) hY (hEq ▸ stage n X hX)
    apply (hierarchy_stage_equation R M oω hH (E.map a)).2
    refine ⟨n,X,hn,hX,fun y hy => ?_⟩
    obtain ⟨t,ht,rfl⟩ := E.lift_member a y hy
    have hYMem : S t (j X) := e ▸ hsub t ht
    exact levels n hn X hX ▸ (E.mem_iff t (j X)).2 hYMem
  · intro hx
    exact hFix x hx ▸ (E.mem_iff (j x) (j H)).2 ((mem_map R S j elem x H).2 hx)

#print axioms owned_lift_fixes_internal_finite_stages
#print axioms owned_lift_fixes_HF_structure
end
end KaragilaYuan.SyntacticForcingModel.InternalZF
