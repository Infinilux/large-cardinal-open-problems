import KYSyntacticCollapseDecisionRecursion
import KYPortableCheckFormation
import KYStandardGroundDense

/-! Portable prep-collapse decisions for actual checked membership codes,
and reconstruction of their generic trace on K by ground Separation.
The only closure input is for model-owned descending histories. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.UltrapowerSentence (boundedAll)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1200000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {k : ℕ} (L : CodeLanguage k) (d : Fin k → A) (laws : CodeLaws R L d)
local notation "P₀" => Cond R L d
local notation "X" => HSCode R L d
variable (Q top : A) (ck : A → HSCode R L d)
variable (checks : ∀ x, Check R top x (ck x).val)

def checkBitAt {m} (p i root top : Fin m) (xs : Fin k → Fin m) : Formula m :=
  .ex ((checkAt top.succ i.succ 0).and
    (memAt L p.succ 0 root.succ (fun j => (xs j).succ)))

include M checks in
theorem realize_checkBitAt {m} (p i root t : Fin m) (xs : Fin k → Fin m) (η : Fin m → A)
    (hxs : η ∘ xs=d) (q : P₀) (x : X) (hq : η p=q.val) (hx : η root=x.val)
    (ht : η t=top) :
    realize R (checkBitAt L p i root t xs) η ↔ MemAtom R L d q (ck (η i)) x := by
  have same (b : A) : extend b η ∘ (fun j => (xs j).succ)=d := hxs
  simp only [checkBitAt,realize,realize_checkAt R,realize_memAt R L]
  have hb (b : A) : Check R (η t) (η i) b ↔ b=(ck (η i)).val := by
    rw [ht]
    refine ⟨fun h => check_unique R M h (checks (η i)),?_⟩
    rintro rfl
    exact checks _
  constructor
  · rintro ⟨b,hcheck,hmem⟩
    have he := (hb b).1 hcheck
    change realize R L.memForce (extend q.val (extend (ck (η i)).val (extend x.val d)))
    rw [←hq,←he,←hx,←same b]
    exact hmem
  · intro h
    refine ⟨(ck (η i)).val,(hb _).2 rfl,?_⟩
    change realize R L.memForce
      (extend (η p) (extend (ck (η i)).val (extend (η root) (extend _ η ∘ (fun j => (xs j).succ)))))
    rw [hq,hx,same]
    exact h

def checkDecisionAt {m} (p i root top Q : Fin m) (xs : Fin k → Fin m) : Formula m :=
  Axioms.disj (checkBitAt L p i root top xs)
    (boundedAll Q (Axioms.imp (subAt p.succ 0)
      (.not (checkBitAt L 0 i.succ root.succ top.succ (fun j => (xs j).succ)))))

def CheckDecision (q : P₀) (a x : X) : Prop :=
  MemAtom R L d q a x ∨ ∀ r : P₀, Extends R L d r q → ¬ MemAtom R L d r a x

variable (condExact : ∀ p, R p Q ↔ realize R L.condition (extend p d))
variable (belowExact : ∀ p q : Cond R L d, Extends R L d p q ↔ sub R q.val p.val)

include M checks condExact belowExact in
theorem realize_checkDecisionAt {m} (p i root t KQ : Fin m) (xs : Fin k → Fin m) (η : Fin m → A)
    (hxs : η ∘ xs=d) (q : P₀) (x : X) (hq : η p=q.val) (hx : η root=x.val)
    (ht : η t=top) (hQ : η KQ=Q) :
    realize R (checkDecisionAt L p i root t KQ xs) η ↔ CheckDecision R L d q (ck (η i)) x := by
  rw [checkDecisionAt,Axioms.realize_disj,realize_checkBitAt R M L d top ck checks p i root t xs η hxs q x hq hx ht,
    realize_model_boundedAll R,CheckDecision]
  apply or_congr Iff.rfl
  simp only [Axioms.realize_imp,realize_subAt R,realize]
  change (∀ r, R r (η KQ) → sub R (η p) r →
    ¬ realize R (checkBitAt L 0 i.succ root.succ t.succ (fun j => (xs j).succ)) (extend r η)) ↔ _
  rw [hQ,hq]
  constructor
  · intro h r hr hmem
    apply h r.val ((condExact _).2 r.property) ((belowExact r q).1 hr)
    exact (realize_checkBitAt R M L d top ck checks 0 i.succ root.succ t.succ
      (fun j => (xs j).succ) (extend r.val η) hxs r x rfl hx ht).2 hmem
  · intro h r hr hle hpos
    let r' : P₀ := ⟨r,(condExact r).1 hr⟩
    exact h r' ((belowExact r' q).2 hle)
      ((realize_checkBitAt R M L d top ck checks 0 i.succ root.succ t.succ
        (fun j => (xs j).succ) (extend r η) hxs r' x rfl hx ht).1 hpos)

def checkDecisionFormula : Formula ((k+3)+2) :=
  checkDecisionAt L 0 1 2 3 4 (fun j => j.succ.succ.succ.succ.succ)

def checkParams (x : X) : Fin (k+3) → A := extend x.val (extend top (extend Q d))

include M checks condExact belowExact in
theorem realize_checkDecisionFormula (q : P₀) (i : A) (x : X) :
    BinaryDecision R (checkDecisionFormula L) (checkParams R L d Q top x) i q.val ↔
      CheckDecision R L d q (ck i) x :=
  realize_checkDecisionAt R M L d Q top ck checks condExact belowExact
    0 1 2 3 4 (fun j => j.succ.succ.succ.succ.succ)
    (extend q.val (extend i (checkParams R L d Q top x))) rfl q x rfl rfl rfl rfl

include laws in
theorem checkDecision_dense (p : P₀) (a x : X) :
    ∃ q : P₀, Extends R L d q p ∧ CheckDecision R L d q a x := by
  by_cases h : ∃ q : P₀, Extends R L d q p ∧ MemAtom R L d q a x
  · obtain ⟨q,hq,hm⟩ := h
    exact ⟨q,hq,.inl hm⟩
  · exact ⟨p,laws.leRefl p,.inr fun q hq hm => h ⟨q,hq,hm⟩⟩

include laws in
theorem checkDecision_mono {p q : P₀} (a x : X) (hle : Extends R L d q p)
    (h : CheckDecision R L d p a x) : CheckDecision R L d q a x :=
  h.elim (fun hpos => .inl (laws.memMono q p a x hle hpos))
    (fun hneg => .inr fun r hr => hneg r (laws.leTrans r q p hr hle))

include laws checks condExact belowExact in
theorem concrete_all_checkDecisions {K W : A} (hK : CodedOrdinal R K)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedClosedThrough R M K Q) (p : P₀) (x : X) :
    ∃ q : P₀, Extends R L d q p ∧ ∀ i, R i K → CheckDecision R L d q (ck i) x := by
  let χ := checkDecisionFormula L
  let ρ := checkParams R L d Q top x
  have reads (q : P₀) (i : A) : BinaryDecision R χ ρ i q.val ↔ CheckDecision R L d q (ck i) x :=
    realize_checkDecisionFormula R M L d Q top ck checks condExact belowExact q i x
  have one (i p' : A) (_ : R i K) (hp' : R p' Q) :
      ∃ q, R q Q ∧ sub R p' q ∧ BinaryDecision R χ ρ i q := by
    let p₁ : P₀ := ⟨p',(condExact p').1 hp'⟩
    obtain ⟨q,hq,hd⟩ := checkDecision_dense R L d laws p₁ (ck i) x
    exact ⟨q.val,(condExact q.val).2 q.property,(belowExact q p₁).1 hq,(reads q i).2 hd⟩
  have mono (i p' q' : A) (_ : R i K) (hp' : R p' Q) (hq' : R q' Q)
      (hle : sub R p' q') (h : BinaryDecision R χ ρ i p') : BinaryDecision R χ ρ i q' := by
    let p₁ : P₀ := ⟨p',(condExact p').1 hp'⟩
    let q₁ : P₀ := ⟨q',(condExact q').1 hq'⟩
    exact (reads q₁ i).2 (checkDecision_mono R L d laws (ck i) x
      ((belowExact q₁ p₁).2 hle) ((reads p₁ i).1 h))
  obtain ⟨q,hq,hqp,hFull⟩ := internal_closed_decide_all R M χ ρ hK
    ((condExact p.val).2 p.property) hW hLin closed one mono
  let q₁ : P₀ := ⟨q,(condExact q).1 hq⟩
  exact ⟨q₁,(belowExact q₁ p).2 hqp,fun i hi => (reads q₁ i).1 (hFull i hi)⟩

def fullCheckDecisionF : Formula (k+5) :=
  boundedAll 1 (checkDecisionAt L 1 0 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ))

def checkBitSliceF : Formula (k+4) :=
  checkBitAt L 1 0 2 3 (fun j => j.succ.succ.succ.succ)

include M checks condExact belowExact in
theorem realize_fullCheckDecisionF (K : A) (q : P₀) (x : X) :
    realize R (fullCheckDecisionF L) (extend q.val (extend K (checkParams R L d Q top x))) ↔
      ∀ i, R i K → CheckDecision R L d q (ck i) x := by
  rw [fullCheckDecisionF,realize_model_boundedAll R]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  exact realize_checkDecisionAt R M L d Q top ck checks condExact belowExact
    1 0 3 4 5 (fun j => j.succ.succ.succ.succ.succ.succ)
    (extend i (extend q.val (extend K (checkParams R L d Q top x)))) rfl q x rfl rfl rfl rfl

section GenericTrace
variable [hLaws : Fact (CodeLaws R L d)]
local notation "actualLaws" => (Fact.out : CodeLaws R L d)
local notation "B₀" => codeFrame R L d actualLaws
local instance : Preorder P₀ := codePreorder R L d actualLaws

theorem checkDecision_membership (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    {p : P₀} (hp : p∈F) (a x : X) (h : CheckDecision R L d p a x) :
    genericMem B₀ F hF (classOf B₀ F hF a) (classOf B₀ F hF x) ↔ MemAtom R L d p a x := by
  rw [class_mem]
  constructor
  · rintro ⟨q,hq,hmem⟩
    rcases h with hpos|hneg
    · exact hpos
    · obtain ⟨r,_,hrp,hrq⟩ := hF.directed hp hq
      exact (hneg r hrp ((actualLaws).memMono r q a x hrq hmem)).elim
  · exact fun hpos => ⟨p,hp,hpos⟩

include checks condExact belowExact in
/-- Every generic trace on the literal old K is a set of the source
model. This uses actual ground-code decision density and ordinary
meeting of ground-owned dense sets, not an assumed no-new-subsets rule. -/
theorem closed_generic_trace_owned {K W : A} (hK : CodedOrdinal R K)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedClosedThrough R M K Q)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ D : A, (∀ p : P₀, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D) (x : X) :
    ∃ S, ∀ i, R i S ↔ R i K ∧
      genericMem B₀ F hF (classOf B₀ F hF (ck i)) (classOf B₀ F hF x) := by
  let d' := extend K (checkParams R L d Q top x)
  obtain ⟨D,hD⟩ := sepExists R M Q
    ⟨k+4,fullCheckDecisionF L,d',fun _ => Iff.rfl⟩
  have hFull (q : P₀) : R q.val D ↔ ∀ i, R i K → CheckDecision R L d q (ck i) x := by
    rw [hD q.val,realize_fullCheckDecisionF R M L d Q top ck checks condExact belowExact K q x]
    exact ⟨And.right,fun h => ⟨(condExact q.val).2 q.property,h⟩⟩
  obtain ⟨q,hq,hDec⟩ := meet D (fun p => by
    obtain ⟨r,hr,h⟩ := concrete_all_checkDecisions R M L d actualLaws Q top ck checks condExact belowExact
      hK hW hLin closed p x
    exact ⟨r,hr,(hFull r).2 h⟩)
  let env := extend q.val (extend x.val (extend top d))
  obtain ⟨S,hS⟩ := sepExists R M K ⟨k+3,checkBitSliceF L,env,fun _ => Iff.rfl⟩
  refine ⟨S,fun i => (hS i).trans ?_⟩
  apply and_congr_right
  intro hi
  exact (realize_checkBitAt R M L d top ck checks 1 0 2 3 (fun j => j.succ.succ.succ.succ)
    (extend i env) rfl q x rfl rfl rfl).trans
    (checkDecision_membership R L d F hF hq (ck i) x ((hFull q).1 hDec i hi)).symm

include checks condExact belowExact in
/-- In the ordinary quotient, with literal check interpretation and
Extensionality, the computed source trace is the entire named subset. -/
theorem closed_generic_subset_is_check {K W : A} (hK : CodedOrdinal R K)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedClosedThrough R M K Q)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ D : A, (∀ p : P₀, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (eval : ∀ a : A, ∀ v : GenericModel B₀ F hF,
      genericMem B₀ F hF v (classOf B₀ F hF (ck a)) ↔
        ∃ i, R i a ∧ v=classOf B₀ F hF (ck i))
    (extensional : ∀ a b : GenericModel B₀ F hF,
      (∀ v, genericMem B₀ F hF v a ↔ genericMem B₀ F hF v b) → a=b)
    (x : X)
    (hSub : ∀ v, genericMem B₀ F hF v (classOf B₀ F hF x) →
      genericMem B₀ F hF v (classOf B₀ F hF (ck K))) :
    ∃ S : A, sub R S K ∧ classOf B₀ F hF x=classOf B₀ F hF (ck S) := by
  obtain ⟨S,hS⟩ := closed_generic_trace_owned R M L d Q top ck checks condExact belowExact
    hK hW hLin closed F hF meet x
  refine ⟨S,fun i hi => ((hS i).1 hi).1,extensional _ _ ?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := (eval K v).1 (hSub v hv)
    exact (eval S _).2 ⟨i,(hS i).2 ⟨hi,hv⟩,rfl⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := (eval S v).1 hv
    exact ((hS i).1 hi).2

end GenericTrace

#print axioms concrete_all_checkDecisions
#print axioms closed_generic_trace_owned
#print axioms closed_generic_subset_is_check
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
