import KYPriorCollapseDecisionSyntax
import KYPriorPureRecursion

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Exact pure prior formulas selecting the least next decision condition
from the actual condition pool, relative to one prior-owned well-order. -/
namespace KYGroundModel.PriorCollapseNative
open KYForcingNames KYForcingNames.Atomic GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence (boundedAll realize_boundedAll)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.GroundAtomic
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.WBaseClosure (modelSep)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
local notation "V" => codeGround C Q

def belowHistoryAt {n : ℕ} (q H Q : Fin n) : Formula n :=
  boundedAll Q (Axioms.imp (.ex (pairMemAt H.succ.succ 0 1)) (subsetsAt 0 q.succ))

def BelowHistory (q H Q : T) : Prop :=
  ∀ r : T, r.val∈Q.val → (∃ j : T, ZFSet.pair j.val r.val∈H.val) → r.val⊆q.val

include M in
theorem realize_belowHistoryAt {n : ℕ} (q H Q : Fin n) (env : Fin n → T) :
    realize GroundMem (belowHistoryAt q H Q) env ↔ BelowHistory (env q) (env H) (env Q) := by
  simp only [belowHistoryAt,BelowHistory,realize_boundedAll C,Axioms.realize_imp,
    realize,realize_pairMemAt C M,realize_subsetsAt C]
  rfl

def nextGoodAt {n : ℕ} (q i H root top Q anchor : Fin n) (A : Fin 6 → Fin n) : Formula n :=
  (Formula.mem q Q).and ((subsetsAt anchor q).and
    ((belowHistoryAt q H Q).and (checkDecideAt q i root top Q A)))

def nextGoodF : Formula 14 :=
  nextGoodAt 0 1 2 3 4 5 6 ![8,9,10,11,12,13]

private def substituteCandidate : Fin 14 → Fin 15 :=
  Fin.cases 0 (fun j => j.succ.succ)

def nextLeastF : Formula 14 :=
  nextGoodF.and (boundedAll 5 (Axioms.imp
    (relabel substituteCandidate nextGoodF)
    (Axioms.disj (.eq 0 1) (pairMemAt 8 1 0))))

def decisionEnv (root top Q anchor R : T) (A : Fin 6 → T) : Fin 11 → T :=
  extend root (extend top (extend Q (extend anchor (extend R A))))

def EvalGood (i H q : T) (env : Fin 11 → T) : Prop :=
  realize GroundMem nextGoodF (extend q (extend i (extend H env)))

def EvalLeast (i H q : T) (env : Fin 11 → T) : Prop :=
  realize GroundMem nextLeastF (extend q (extend i (extend H env)))

noncomputable def actualDecisionEnv (D : PosetCodes V (code (Q:=Q.val)))
    (root : T) (anchor top : ℙ) (R : T) : Fin 11 → T :=
  decisionEnv root (conditionObject Q top) Q (conditionObject Q anchor) R (atomParams M D)

include M in
theorem good_iff (D : PosetCodes V (code (Q:=Q.val))) (root : T) (x : Name ℙ)
    (hx : (V).decode root.val=some x) (anchor top : ℙ) (R i H q : T) (hq : q.val∈Q.val)
    (p : ℙ) (hp : q.val=code p) :
    EvalGood i H q (actualDecisionEnv M D root anchor top R) ↔
      p≤anchor ∧ BelowHistory q H Q ∧ CheckDecision p top i.val x := by
  let ρ := extend q (extend i (extend H (actualDecisionEnv M D root anchor top R)))
  change realize GroundMem (nextGoodAt 0 1 2 3 4 5 6 ![8,9,10,11,12,13]) ρ ↔ _
  have hA : ∀ j : Fin 6, ρ (![8,9,10,11,12,13] j)=atomParams M D j := by
    intro j
    fin_cases j <;> rfl
  have hcheck := realize_checkDecideAt M D 0 1 3 4 5 ![8,9,10,11,12,13] ρ hA p top hp rfl rfl x hx
  simp only [nextGoodAt,realize,realize_subsetsAt C,realize_belowHistoryAt (M:=M),hcheck]
  change q.val∈Q.val ∧ code anchor⊆q.val ∧ BelowHistory q H Q ∧ CheckDecision p top i.val x ↔ _
  have hAnch : code anchor⊆q.val ↔ p≤anchor := by rw [hp,le_iff_code]
  rw [hAnch]
  exact ⟨And.right,fun h => ⟨hq,h⟩⟩

theorem good_mem {root top Q anchor R : T} {A : Fin 6 → T} {i H q : T}
    (h : EvalGood i H q (decisionEnv root top Q anchor R A)) : q.val∈Q.val :=
  h.1

include M in
theorem least_iff (root top Q anchor R i H q : T) (A : Fin 6 → T) :
    EvalLeast i H q (decisionEnv root top Q anchor R A) ↔
      EvalGood i H q (decisionEnv root top Q anchor R A) ∧
      ∀ r : T, r.val∈Q.val → EvalGood i H r (decisionEnv root top Q anchor R A) →
        r=q ∨ ZFSet.pair q.val r.val∈R.val := by
  let env := extend i (extend H (decisionEnv root top Q anchor R A))
  have e (r : T) : extend r (extend q env) ∘ substituteCandidate = extend r env := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    rfl
  simp only [EvalLeast,nextLeastF,realize,realize_boundedAll C,Axioms.realize_imp,
    Axioms.realize_disj,realize_pairMemAt C M,realize_relabel]
  change (realize GroundMem nextGoodF (extend q env) ∧
    ∀ r : T, r.val∈Q.val →
      realize GroundMem nextGoodF (extend r (extend q env) ∘ substituteCandidate) →
      r=q ∨ ZFSet.pair q.val r.val∈R.val) ↔ _
  simp only [e,EvalGood,env]

include M in
theorem choose_least (root top Q anchor R i H : T)
    (A : Fin 6 → T)
    (hR : ∀ D : T, D.val⊆Q.val → (∃ p : T, p.val∈D.val) →
      ∃! p : T, p.val∈D.val ∧ ∀ q : T, q.val∈D.val → q=p ∨ ZFSet.pair p.val q.val∈R.val)
    (nonempty : ∃ p : T, EvalGood i H p (decisionEnv root top Q anchor R A)) :
    ∃! p : T, EvalLeast i H p (decisionEnv root top Q anchor R A) := by
  let params := decisionEnv root top Q anchor R A
  obtain ⟨D,hD⟩ := modelSep (n:=13) C M nextGoodF (extend i (extend H params)) Q
  have hCut (p : T) : p.val∈D.val ↔ EvalGood i H p params :=
    (hD p).trans ⟨And.right,fun h => ⟨good_mem h,h⟩⟩
  have subD : D.val⊆Q.val := fun p hp => good_mem ((hCut ⟨p,C.transitive hp D.property⟩).1 hp)
  obtain ⟨p,hp,hpUnique⟩ := hR D subD (by
    obtain ⟨a,ha⟩ := nonempty
    exact ⟨a,(hCut a).2 ha⟩)
  refine ⟨p,(least_iff M root top Q anchor R i H p A).2
    ⟨(hCut p).1 hp.1,fun q _ hq => hp.2 q ((hCut q).2 hq)⟩,?_⟩
  intro q hq
  obtain ⟨hq₁,hq₂⟩ := (least_iff M root top Q anchor R i H q A).1 hq
  exact hpUnique q ⟨(hCut q).2 hq₁,fun r hr => hq₂ r (subD hr) ((hCut r).1 hr)⟩

include M in
theorem least_unique (root top Q anchor R i H q r : T) (A : Fin 6 → T)
    (hR : ∀ D : T, D.val⊆Q.val → (∃ p : T, p.val∈D.val) →
      ∃! p : T, p.val∈D.val ∧ ∀ q : T, q.val∈D.val → q=p ∨ ZFSet.pair p.val q.val∈R.val)
    (hq : EvalLeast i H q (decisionEnv root top Q anchor R A))
    (hr : EvalLeast i H r (decisionEnv root top Q anchor R A)) : q=r := by
  obtain ⟨p,_,h⟩ := choose_least M root top Q anchor R i H A hR
    ⟨q,((least_iff M root top Q anchor R i H q A).1 hq).1⟩
  exact (h q hq).trans (h r hr).symm

#print axioms least_unique

end KYGroundModel.PriorCollapseNative
