import KYPriorCollapseNext

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! The genuinely owned κ⁺-closed collapse adds no subsets of the actual
K to the class of ordinary valuations of admitted names. A single
prior-owned decision condition is obtained by true ordinal recursion
inside the prior ground; ordinary genericity suffices to meet it. -/
namespace KYGroundModel.PriorCollapseNative
open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll realize_boundedAll)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorCollapseTransfer (Product)
open KYGroundModel.PriorEastonStages (SuccCard)
open KYGroundModel.PriorPureRecursion (Run actual_ordinal_recursion restrict_edge)
open KYGroundModel.PriorInternalInjection
open KYGroundModel.GroundAtomic
open KYGroundModel.WBaseClosure (modelSep)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
local notation "V" => codeGround C Q

include M in
theorem history_lower (AC : GroundWellOrdering C)
    {W K S B Sq a H : T} (pool : ExactPool K S B Q)
    (hK : K.val.IsOrdinal) (hS : SuccCard C W K S)
    (hSq : Injection C Sq (Product M K K) K)
    (ha : a.val∈S.val) (D : PosetCodes V (code (Q:=Q.val)))
    (root : T) (x : Name ℙ) (hx : (V).decode root.val=some x)
    (anchor top : ℙ) (R : T)
    (hRun : Run (fun i H q => EvalLeast i H q (actualDecisionEnv M D root anchor top R)) Q a H) :
    ∃ q : T, q.val∈Q.val ∧ code anchor⊆q.val ∧ BelowHistory q H Q := by
  let αEnv := actualDecisionEnv M D root anchor top R
  have goodFrom (i q : T) (hi : i.val∈a.val) (hq : q.val∈Q.val)
      (he : ZFSet.pair i.val q.val∈H.val) :
      ∃ E : T, PriorPureRecursion.Restricts H i E ∧ EvalGood i E q αEnv := by
    obtain ⟨E,hE,hL⟩ := hRun.steps i q hi hq he
    exact ⟨E,hE,((least_iff M root (conditionObject Q top) Q (conditionObject Q anchor) R
      i E q (atomParams M D)).1 hL).1⟩
  have hDesc : Descending a Q H := by
    intro i j p q hi hj hij hp hq hip hjq
    obtain ⟨E,hE,hGood⟩ := goodFrom j q hj hq hjq
    obtain ⟨r,hr⟩ := code_surjective hq
    have hBelow := ((good_iff M D root x hx anchor top R j E q hq r hr.symm).1 hGood).2.1
    exact hBelow p hp ⟨i,(restrict_edge C hE _ _).2 ⟨hij,hip⟩⟩
  by_cases nonempty : ∃ i : T, i.val∈a.val
  · obtain ⟨q,hq,_,hLower⟩ :=
      actual_collapse_closed_below_successor M AC pool hK hS hSq ha hRun.fn hDesc
    obtain ⟨i,hi⟩ := nonempty
    obtain ⟨r',hr',he⟩ := hRun.fn.total i.val hi
    let r : T := ⟨r',C.transitive hr' Q.property⟩
    obtain ⟨E,_,hGood⟩ := goodFrom i r hi hr' he
    obtain ⟨t,ht⟩ := code_surjective hr'
    have ha_r := (good_iff M D root x hx anchor top R i E r hr' t ht.symm).1 hGood
    have anchorR : code anchor⊆r.val := by
      change code anchor⊆r'
      rw [← ht]
      exact (le_iff_code t anchor).1 ha_r.1
    refine ⟨q,hq,fun z hz => hLower i r hi hr' he (anchorR hz),?_⟩
    rintro p hp ⟨j,hej⟩
    obtain ⟨i',hi',p',_,he'⟩ := hRun.fn.entries _ hej
    have hj : j.val∈a.val := (ZFSet.pair_inj.1 he').1.symm ▸ hi'
    exact hLower j p hj hp hej
  · refine ⟨conditionObject Q anchor,code_mem anchor,fun _ h => h,?_⟩
    rintro p hp ⟨j,hej⟩
    obtain ⟨i',hi',p',_,he'⟩ := hRun.fn.entries _ hej
    exact (nonempty ⟨⟨i',C.transitive hi' a.property⟩,hi'⟩).elim

def FullDecision {Y : Type u} [Preorder Y] (q top : Y) (K : T) (x : Name Y) : Prop :=
  ∀ i : T, i.val∈K.val → CheckDecision q top i.val x

include M in
theorem full_decision_dense (AC : GroundWellOrdering C)
    {W K S B Sq : T} (pool : ExactPool K S B Q) (hK : K.val.IsOrdinal) (hS : SuccCard C W K S)
    (hSq : Injection C Sq (Product M K K) K)
    (D : PosetCodes V (code (Q:=Q.val)))
    (root : T) (x : Name ℙ) (hx : (V).decode root.val=some x) (anchor top : ℙ) :
    ∃ q≤anchor, FullDecision q top K x := by
  obtain ⟨R,hR⟩ := AC Q
  let env := actualDecisionEnv M D root anchor top R
  let runner := fun i H q => EvalLeast i H q env
  have unique (i H q r : T) (hq : runner i H q) (hr : runner i H r) : q=r :=
    least_unique M root (conditionObject Q top) Q (conditionObject Q anchor) R i H q r
      (atomParams M D) hR hq hr
  have next (i H : T) (hi : i.val∈K.val) (hH : Run runner Q i H) :
      ∃ q : T, q.val∈Q.val ∧ runner i H q := by
    have hiS := hS.2.1.1.isTransitive.mem_trans hi hS.2.2.1
    obtain ⟨r,hr,hAnchor,hHist⟩ := history_lower M AC pool hK hS hSq hiS D root x hx anchor top R hH
    obtain ⟨p,hp⟩ := code_surjective hr
    obtain ⟨q,hqr,hDec⟩ := check_decision_dense p top i.val x
    let q' := conditionObject Q q
    have hGood : EvalGood i H q' env := (good_iff M D root x hx anchor top R i H q'
      (code_mem q) q rfl).2 ⟨hqr.trans ((le_iff_code p anchor).2 (hp.symm ▸ hAnchor)),
        fun r' hr' hf z hz => (le_iff_code q p).1 hqr (hp.symm ▸ hHist r' hr' hf hz),hDec⟩
    obtain ⟨w,hw,_⟩ := choose_least M root (conditionObject Q top) Q (conditionObject Q anchor) R
      i H (atomParams M D) hR ⟨q',hGood⟩
    exact ⟨w,good_mem ((least_iff M root (conditionObject Q top) Q (conditionObject Q anchor) R
      i H w (atomParams M D)).1 hw).1,hw⟩
  obtain ⟨H,hH⟩ := actual_ordinal_recursion C M K Q hK nextLeastF env next unique
  obtain ⟨q,hq,hAnchor,hHist⟩ := history_lower M AC pool hK hS hSq hS.2.2.1 D root x hx anchor top R hH
  obtain ⟨p,hp⟩ := code_surjective hq
  refine ⟨p,(le_iff_code p anchor).2 (hp.symm ▸ hAnchor),?_⟩
  intro i hi
  obtain ⟨r',hr',he⟩ := hH.fn.total i.val hi
  let r : T := ⟨r',C.transitive hr' Q.property⟩
  obtain ⟨E,_,hLeast⟩ := hH.steps i r hi hr' he
  obtain ⟨s,hs⟩ := code_surjective hr'
  have hGood := ((least_iff M root (conditionObject Q top) Q (conditionObject Q anchor) R
    i E r (atomParams M D)).1 hLeast).1
  have hd := ((good_iff M D root x hx anchor top R i E r hr' s hs.symm).1 hGood).2.2
  have hle : p≤s := (le_iff_code p s).2 (hp.symm ▸ hs.symm ▸ hHist r hr' ⟨i,he⟩)
  exact check_decision_mono hle hd

def fullDecisionF : Formula 11 :=
  boundedAll 1 (checkDecideAt 1 0 3 4 5 ![6,7,8,9,10,11])

def subsetRowF : Formula 10 := checkMemAt 1 0 2 3 ![4,5,6,7,8,9]

include M in
theorem realize_fullDecisionF (D : PosetCodes V (code (Q:=Q.val))) (root K : T)
    (x : Name ℙ) (hx : (V).decode root.val=some x) (q top : ℙ) :
    realize GroundMem fullDecisionF
      (extend (conditionObject Q q) (extend K (extend root (extend (conditionObject Q top)
        (extend Q (atomParams M D)))))) ↔ FullDecision q top K x := by
  simp only [fullDecisionF,FullDecision,realize_boundedAll C]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  apply realize_checkDecideAt M D _ _ _ _ _ _ _ ?_ q top rfl rfl rfl x hx
  intro j
  fin_cases j <;> rfl

include M in
/-- No new subset of K is the valuation of an admitted ordinary name.
Semantically only the stated ordinary generic is needed; its decision
density is verified with an actual prior-owned ordinal recursion. -/
theorem evaluated_subset_owned (AC : GroundWellOrdering C)
    {W K S B Sq : T} (pool : ExactPool K S B Q) (hK : K.val.IsOrdinal) (hS : SuccCard C W K S)
    (hSq : Injection C Sq (Product M K K) K)
    (D : PosetCodes V (code (Q:=Q.val)))
    (root : T) (x : Name ℙ) (hx : (V).decode root.val=some x)
    (top : ℙ) (F : Set ℙ) (gF : ExternalF C Q F) (htop : top∈F)
    (hSub : Name.val F x⊆K.val) :
    Name.val F x∈C.ground := by
  let params := extend K (extend root (extend (conditionObject Q top) (extend Q (atomParams M D))))
  have dense (p : T) (hp : p.val∈Q.val) : ∃ q : T, q.val∈Q.val ∧ p.val⊆q.val ∧
      realize GroundMem fullDecisionF (extend q params) := by
    obtain ⟨p',hp'⟩ := code_surjective hp
    obtain ⟨q,hq,hFull⟩ := full_decision_dense M AC pool hK hS hSq D root x hx p' top
    exact ⟨conditionObject Q q,code_mem q,hp' ▸ (le_iff_code q p').1 hq,
      (realize_fullDecisionF M D root K x hx q top).2 hFull⟩
  obtain ⟨q,hq,hFull⟩ := meet_defined M F gF fullDecisionF params dense
  have hqFull := (realize_fullDecisionF M D root K x hx q top).1 hFull
  have hadmit : (V).arena.admits x := ⟨root.val,root.property,hx⟩
  let params' := extend (conditionObject Q q) (extend root (extend (conditionObject Q top) (atomParams M D)))
  obtain ⟨b,hb⟩ := modelSep (n:=9) C M subsetRowF params' K
  have hBit (i : T) : realize GroundMem subsetRowF (extend i params') ↔ MemForce q (Name.check top i.val) x := by
    unfold subsetRowF
    apply realize_checkMemAt M D _ _ _ _ _ _ ?_ q top rfl rfl x hx
    intro j
    fin_cases j <;> rfl
  have eq : b.val=Name.val F x := by
    apply ZFSet.ext
    intro i
    constructor
    · intro hi
      let i' : T := ⟨i,C.transitive hi b.property⟩
      obtain ⟨hiK,hiBit⟩ := (hb i').1 hi
      exact (check_decision_sound M D F gF q top hq htop i' x hadmit (hqFull i' hiK)).2 ((hBit i').1 hiBit)
    · intro hi
      have hiK := hSub hi
      let i' : T := ⟨i,C.transitive hiK K.property⟩
      exact (hb i').2 ⟨hiK,(hBit i').2 ((check_decision_sound M D F gF q top hq htop i' x hadmit
        (hqFull i' hiK)).1 hi)⟩
  exact eq ▸ b.property

include M in
/-- The collapse uses its own reverse-inclusion order graph from the ground.
No atomic table or forcing decision procedure is an input. -/
theorem evaluated_subset_owned_native (AC : GroundWellOrdering C)
    {W K S B Sq : T} (pool : ExactPool K S B Q) (hK : K.val.IsOrdinal) (hS : SuccCard C W K S)
    (hSq : Injection C Sq (Product M K K) K)
    (root : T) (x : Name ℙ) (hx : (V).decode root.val=some x)
    (top : ℙ) (F : Set ℙ) (gF : ExternalF C Q F) (htop : top∈F)
    (hSub : Name.val F x⊆K.val) : Name.val F x∈C.ground := by
  obtain ⟨D⟩ := typedPosetCodes C (M:=M) Q
  exact evaluated_subset_owned M AC pool hK hS hSq D root x hx top F gF htop hSub

#print axioms full_decision_dense
#print axioms evaluated_subset_owned
#print axioms evaluated_subset_owned_native

end KYGroundModel.PriorCollapseNative
