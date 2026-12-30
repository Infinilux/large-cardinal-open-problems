import KYSyntacticInternalHistory

/-! The paper's binary-decision algorithm over an arbitrary ZF model.
The supplied closed poset is read by reverse inclusion on its real coded
conditions. The history is one model-owned graph and the choice of each
new condition is by its model-owned well order. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open GroundOrbit (relabel realize_relabel)
open KYGroundModel.UltrapowerSentence (boundedAll)
open InternalSeed (FunctionCode Edge)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 950000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def BinaryDecision {n} (χ : Formula (n+2)) (ρ : Fin n → A) (i p : A) : Prop :=
  realize R χ (extend p (extend i ρ))

def binaryDecisionAt {n m} (χ : Formula (n+2)) (p i : Fin m) (xs : Fin n → Fin m) : Formula m :=
  relabel (extend p (extend i xs)) χ

theorem realize_binaryDecisionAt {n m} (χ : Formula (n+2)) (p i : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (binaryDecisionAt χ p i xs) ρ ↔ BinaryDecision R χ (ρ ∘ xs) (ρ i) (ρ p) := by
  have e : ρ ∘ extend p (extend i xs) = extend (ρ p) (extend (ρ i) (ρ ∘ xs)) := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    exact Fin.cases rfl (fun _ => rfl) k
  rw [binaryDecisionAt,BinaryDecision,realize_relabel,e]

def BelowHistory (Q H q : A) : Prop :=
  ∀ r, R r Q → (∃ j, Edge R M H j r) → sub R r q

def belowHistoryAt {n} (q H Q : Fin n) : Formula n :=
  boundedAll Q (Axioms.imp (.ex (pairMemAt H.succ.succ 0 1)) (subAt 0 q.succ))

theorem realize_belowHistoryAt {n} (q H Q : Fin n) (ρ : Fin n → A) :
    realize R (belowHistoryAt q H Q) ρ ↔ BelowHistory R M (ρ Q) (ρ H) (ρ q) := by
  simp only [belowHistoryAt,BelowHistory,Edge,realize_model_boundedAll R,Axioms.realize_imp,
    realize,realize_pairMemAt_any R M,realize_subAt R]
  rfl

def GoodDecider {n} (χ : Formula (n+2)) (ρ : Fin n → A) (Q anchor i H q : A) : Prop :=
  R q Q ∧ sub R anchor q ∧ BelowHistory R M Q H q ∧ BinaryDecision R χ ρ i q

def goodDeciderAt {n m} (χ : Formula (n+2)) (q i H Q anchor : Fin m)
    (xs : Fin n → Fin m) : Formula m :=
  (Formula.mem q Q).and ((subAt anchor q).and
    ((belowHistoryAt q H Q).and (binaryDecisionAt χ q i xs)))

theorem realize_goodDeciderAt {n m} (χ : Formula (n+2)) (q i H Q anchor : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (goodDeciderAt χ q i H Q anchor xs) ρ ↔
      GoodDecider R M χ (ρ ∘ xs) (ρ Q) (ρ anchor) (ρ i) (ρ H) (ρ q) := by
  simp only [goodDeciderAt,GoodDecider,realize,realize_subAt R,realize_belowHistoryAt R M,
    realize_binaryDecisionAt R]

def LeastDecider {n} (χ : Formula (n+2)) (ρ : Fin n → A) (Q anchor L i H q : A) : Prop :=
  GoodDecider R M χ ρ Q anchor i H q ∧
    ∀ r, R r Q → GoodDecider R M χ ρ Q anchor i H r → (r=q ∨ ordEdge R M L q r)

def leastDeciderAt {n m} (χ : Formula (n+2)) (q i H Q anchor L : Fin m)
    (xs : Fin n → Fin m) : Formula m :=
  (goodDeciderAt χ q i H Q anchor xs).and
    (boundedAll Q (Axioms.imp
      (goodDeciderAt χ 0 i.succ H.succ Q.succ anchor.succ (fun j => (xs j).succ))
      (Axioms.disj (.eq 0 q.succ) (pairMemAt L.succ q.succ 0))))

theorem realize_leastDeciderAt {n m} (χ : Formula (n+2)) (q i H Q anchor L : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (leastDeciderAt χ q i H Q anchor L xs) ρ ↔
      LeastDecider R M χ (ρ ∘ xs) (ρ Q) (ρ anchor) (ρ L) (ρ i) (ρ H) (ρ q) := by
  simp only [leastDeciderAt,LeastDecider,realize,realize_model_boundedAll R,Axioms.realize_imp,
    Axioms.realize_disj,realize_pairMemAt_any R M,ordEdge,realize_goodDeciderAt R M]
  rfl

def leastDecisionFormula {n} (χ : Formula (n+2)) : Formula ((n+3)+3) :=
  leastDeciderAt χ 0 1 2 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ)

def deciderParams {n} (ρ : Fin n → A) (Q anchor L : A) : Fin (n+3) → A :=
  extend Q (extend anchor (extend L ρ))

theorem historyStep_leastDecision {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    (Q anchor L i H q : A) :
    HistoryStep R (leastDecisionFormula χ) (deciderParams ρ Q anchor L) i H q ↔
      LeastDecider R M χ ρ Q anchor L i H q := by
  exact realize_leastDeciderAt R M χ 0 1 2 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ)
    (extend q (extend i (extend H (deciderParams ρ Q anchor L))))

theorem leastDecider_exists {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    {Q anchor L i H : A} (hW : SetWF R Q (ordEdge R M L))
    (hL : OrderLinear R M Q L) (h : ∃ p, GoodDecider R M χ ρ Q anchor i H p) :
    ∃ q, LeastDecider R M χ ρ Q anchor L i H q := by
  obtain ⟨D,hD⟩ := sepExists R M Q
    ⟨n+4,goodDeciderAt χ 0 1 2 3 4 (fun j => j.succ.succ.succ.succ.succ),
      extend i (extend H (extend Q (extend anchor ρ))),fun p =>
      realize_goodDeciderAt R M χ 0 1 2 3 4 (fun j => j.succ.succ.succ.succ.succ)
        (extend p (extend i (extend H (extend Q (extend anchor ρ)))))⟩
  have subQ : sub R D Q := fun p hp => ((hD p).1 hp).1
  have nonempty : ∃ p, R p D := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p,(hD p).2 ⟨hp.1,hp⟩⟩
  obtain ⟨q,hq,hmin⟩ := hW D subQ nonempty
  refine ⟨q,((hD q).1 hq).2,?_⟩
  intro r hr hgood
  rcases hL r q hr (subQ q hq) with e|hbad|he
  · exact Or.inl e
  · exact (hmin r ((hD r).2 ⟨hr,hgood⟩) hbad).elim
  · exact Or.inr he

theorem leastDecider_unique {n} {χ : Formula (n+2)} {ρ : Fin n → A}
    {Q anchor L i H q r : A} (hW : SetWF R Q (ordEdge R M L))
    (hq : LeastDecider R M χ ρ Q anchor L i H q)
    (hr : LeastDecider R M χ ρ Q anchor L i H r) : q=r := by
  rcases hq.2 r hr.1.1 hr.1 with e|hqr
  · exact e.symm
  rcases hr.2 q hq.1.1 hq.1 with e|hrq
  · exact e
  exact (setWF_noSwap R M hW hq.1.1 hr.1.1 hqr hrq).elim

def CodedDescending (Q a F : A) : Prop :=
  ∀ i j p q, R i a → R j a → R i j → R p Q → R q Q →
    Edge R M F i p → Edge R M F j q → sub R p q

/-- Closure applies only to a graph owned by the model. It includes the
final length K as well as all proper initial lengths of K. -/
def CodedClosedThrough (K Q : A) : Prop :=
  ∀ a F, (R a K ∨ a=K) → FunctionCode R M F a Q →
    CodedDescending R M Q a F → ∃ q, R q Q ∧ BelowHistory R M Q F q

theorem leastHistory_lower {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    {K Q anchor L a F : A} (hAnchor : R anchor Q) (ha : R a K ∨ a=K)
    (closed : CodedClosedThrough R M K Q)
    (hRun : HistoryRun R M (HistoryStep R (leastDecisionFormula χ) (deciderParams ρ Q anchor L)) Q a F) :
    ∃ q, R q Q ∧ sub R anchor q ∧ BelowHistory R M Q F q := by
  have reads (i q : A) (hi : R i a) (hq : R q Q) (he : Edge R M F i q) :
      ∃ H, RestrictsOrderGraph R M F i H ∧ GoodDecider R M χ ρ Q anchor i H q := by
    obtain ⟨H,hH,hS⟩ := hRun.steps i q hi hq he
    exact ⟨H,hH,((historyStep_leastDecision R M χ ρ Q anchor L i H q).1 hS).1⟩
  have hDesc : CodedDescending R M Q a F := by
    intro i j p q hi hj hij hp hq he hf
    obtain ⟨H,hH,hgood⟩ := reads j q hj hq hf
    exact hgood.2.2.1 p hp ⟨i,(restrictOrderGraph_edge R M hH i p).2 ⟨hij,he⟩⟩
  by_cases nonempty : ∃ i, R i a
  · obtain ⟨q,hq,hbelow⟩ := closed a F ha hRun.fn hDesc
    obtain ⟨i,hi⟩ := nonempty
    obtain ⟨p,hp,he⟩ := hRun.fn.total i hi
    obtain ⟨_,_,hgood⟩ := reads i p hi hp he
    exact ⟨q,hq,fun x hx => hbelow p hp ⟨i,he⟩ x (hgood.2.1 x hx),hbelow⟩
  · refine ⟨anchor,hAnchor,fun _ h => h,?_⟩
    rintro p _ ⟨i,he⟩
    obtain ⟨j,_,hj,_,_⟩ := hRun.fn.entries _ he
    exact (nonempty ⟨j,hj⟩).elim

/-- Portable counterpart of the native collapse's full_decision_dense:
one internal condition extending any given anchor decides all K bits.
The closure and one-bit forcing lemmas are separate poset-specific inputs. -/
theorem internal_closed_decide_all {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    {K Q L anchor : A} (hK : CodedOrdinal R K) (hAnchor : R anchor Q)
    (hW : SetWF R Q (ordEdge R M L)) (hL : OrderLinear R M Q L)
    (closed : CodedClosedThrough R M K Q)
    (decide : ∀ i p, R i K → R p Q →
      ∃ q, R q Q ∧ sub R p q ∧ BinaryDecision R χ ρ i q)
    (mono : ∀ i p q, R i K → R p Q → R q Q → sub R p q →
      BinaryDecision R χ ρ i p → BinaryDecision R χ ρ i q) :
    ∃ q, R q Q ∧ sub R anchor q ∧ ∀ i, R i K → BinaryDecision R χ ρ i q := by
  let step := HistoryStep R (leastDecisionFormula χ) (deciderParams ρ Q anchor L)
  have unique (i H q r : A) (hq : step i H q) (hr : step i H r) : q=r :=
    leastDecider_unique R M hW ((historyStep_leastDecision R M χ ρ Q anchor L i H q).1 hq)
      ((historyStep_leastDecision R M χ ρ Q anchor L i H r).1 hr)
  have next (i H : A) (hi : R i K) (hH : HistoryRun R M step Q i H) :
      ∃ q, R q Q ∧ step i H q := by
    obtain ⟨p,hp,hAP,hPH⟩ := leastHistory_lower R M χ ρ hAnchor (.inl hi) closed hH
    obtain ⟨q,hq,hPQ,hDec⟩ := decide i p hi hp
    have hgood : GoodDecider R M χ ρ Q anchor i H q :=
      ⟨hq,fun x hx => hPQ x (hAP x hx),fun r hr he x hx => hPQ x (hPH r hr he x hx),hDec⟩
    obtain ⟨r,hr⟩ := leastDecider_exists R M χ ρ hW hL ⟨q,hgood⟩
    exact ⟨r,hr.1.1,(historyStep_leastDecision R M χ ρ Q anchor L i H r).2 hr⟩
  obtain ⟨F,hF⟩ := internal_formula_history_recursion R M (leastDecisionFormula χ)
    (deciderParams ρ Q anchor L) K Q hK next unique
  obtain ⟨q,hq,hAQ,hFQ⟩ := leastHistory_lower R M χ ρ hAnchor (.inr rfl) closed hF
  refine ⟨q,hq,hAQ,?_⟩
  intro i hi
  obtain ⟨p,hp,he⟩ := hF.fn.total i hi
  obtain ⟨H,_,hpS⟩ := hF.steps i p hi hp he
  have hpDec := ((historyStep_leastDecision R M χ ρ Q anchor L i H p).1 hpS).1.2.2.2
  exact mono i p q hi hp hq (hFQ p hp ⟨i,he⟩) hpDec

#print axioms leastDecider_exists
#print axioms leastHistory_lower
#print axioms internal_closed_decide_all
end KaragilaYuan.SyntacticForcingModel.InternalZF
