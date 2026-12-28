import KYSyntacticCodedOrdinal
import KYSyntacticSeedMeasure
import KYPriorPureRecursion

/-! The preparatory collapse's finite-formula recursion inside a possibly
externally ill-founded model. Every history is an object of that model.
The run is built by separating one actual bounded graph, not by claiming
that the model contains an externally constructed sequence. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open GroundOrbit (realize_relabel)
open KYGroundModel.CriticalSentenceParts (arrowAt)
open KYGroundModel.PriorPureRecursion (indexedPairAt restrictAt stepAt runAt)
open InternalSeed (FunctionCode Edge realize_arrowAt_any)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1050000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def HistoryStep {n : ℕ} (φ : Formula (n+3)) (ρ : Fin n → A) (i H q : A) : Prop :=
  realize R φ (extend q (extend i (extend H ρ)))

structure HistoryRun (step : A → A → A → Prop) (B a F : A) : Prop where
  fn : FunctionCode R M F a B
  steps : ∀ i q, R i a → R q B → Edge R M F i q →
    ∃ H, RestrictsOrderGraph R M F i H ∧ step i H q

theorem realize_indexedPairAt_model {n} (z i : Fin n) (ρ : Fin n → A) :
    realize R (indexedPairAt z i) ρ ↔ ∃ a b, R a (ρ i) ∧ ρ z=pair R M a b := by
  simp only [indexedPairAt,realize_model_boundedEx R,realize,realize_pairAt_any R M]
  exact ⟨fun ⟨a,ha,b,hb⟩ => ⟨a,b,ha,hb⟩,fun ⟨a,b,ha,hb⟩ => ⟨a,ha,b,hb⟩⟩

theorem realize_restrictAt_model {n} (F i H : Fin n) (ρ : Fin n → A) :
    realize R (restrictAt F i H) ρ ↔ RestrictsOrderGraph R M (ρ F) (ρ i) (ρ H) := by
  simp only [restrictAt,RestrictsOrderGraph,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_indexedPairAt_model R M]
  rfl

theorem realize_historyStepAt {n m} (φ : Formula (n+3)) (q i H : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (stepAt φ q i H xs) ρ ↔ HistoryStep R φ (ρ ∘ xs) (ρ i) (ρ H) (ρ q) := by
  have e : ρ ∘ extend q (extend i (extend H xs)) =
      extend (ρ q) (extend (ρ i) (extend (ρ H) (ρ ∘ xs))) := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun k' => ?_) k
    exact Fin.cases rfl (fun _ => rfl) k'
  rw [stepAt,HistoryStep,realize_relabel,e]

theorem realize_historyRunAt {n m} (φ : Formula (n+3)) (a F B : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (runAt φ a F B xs) ρ ↔ HistoryRun R M (HistoryStep R φ (ρ ∘ xs)) (ρ B) (ρ a) (ρ F) := by
  simp only [runAt,realize,realize_arrowAt_any R M,realize_model_boundedAll R,Axioms.realize_imp,
    realize_pairMemAt_any R M,realize_restrictAt_model R M,realize_historyStepAt R]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁,fun i q hi hq he => h₂ i hi q hq he⟩,
    fun ⟨h₁,h₂⟩ => ⟨h₁,fun i hi q hq he => h₂ i q hi hq he⟩⟩

theorem restriction_nested {F i H j J : A} (hH : RestrictsOrderGraph R M F i H)
    (hJ : RestrictsOrderGraph R M F j J) (hj : sub R j i) :
    RestrictsOrderGraph R M H j J := by
  intro z
  constructor
  · intro hz
    obtain ⟨hf,a,b,ha,he⟩ := (hJ z).1 hz
    exact ⟨(hH z).2 ⟨hf,a,b,hj a ha,he⟩,a,b,ha,he⟩
  · rintro ⟨hh,a,b,ha,he⟩
    exact (hJ z).2 ⟨((hH z).1 hh).1,a,b,ha,he⟩

theorem historyRun_restrict {step : A → A → A → Prop} {B a F i H : A}
    (ha : CodedOrdinal R a) (hi : R i a) (hF : HistoryRun R M step B a F)
    (hH : RestrictsOrderGraph R M F i H) : HistoryRun R M step B i H := by
  have lift (j : A) (hj : R j i) : R j a := ha.1 j i hj hi
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨q,hq,he⟩ := hF.fn.total j (lift j hj)
    exact ⟨q,hq,(restrictOrderGraph_edge R M hH j q).2 ⟨hj,he⟩⟩
  · intro z hz
    obtain ⟨hf,x,w,hx,he⟩ := (hH z).1 hz
    obtain ⟨y,v,_,hv,he'⟩ := hF.fn.entries z hf
    exact ⟨x,w,hx,(pair_inj R M (he.symm.trans he')).2.symm ▸ hv,he⟩
  · intro j q r hq hr
    exact hF.fn.single j q r ((restrictOrderGraph_edge R M hH j q).1 hq).2
      ((restrictOrderGraph_edge R M hH j r).1 hr).2
  · intro j q hj hq he
    obtain ⟨J,hJ,hs⟩ := hF.steps j q (lift j hj) hq ((restrictOrderGraph_edge R M hH j q).1 he).2
    exact ⟨J,restriction_nested R M hH hJ (fun z hz => (ha.member R M hi).1 z j hz hj),hs⟩

private def outputAgreementAt {n} (i F G : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt F.succ.succ i.succ.succ 1).and (pairMemAt G.succ.succ i.succ.succ 0)) (.eq 1 0)))

private theorem realize_outputAgreementAt {n} (i F G : Fin n) (ρ : Fin n → A) :
    realize R (outputAgreementAt i F G) ρ ↔
      ∀ q r, Edge R M (ρ F) (ρ i) q → Edge R M (ρ G) (ρ i) r → q=r := by
  simp only [outputAgreementAt,Edge,Axioms.realize_all,Axioms.realize_imp,realize,
    realize_pairMemAt_any R M]
  exact ⟨fun h q r hq hr => h q r ⟨hq,hr⟩,fun h q r he => h q r he.1 he.2⟩

theorem historyRun_unique {step : A → A → A → Prop} {B a F G : A}
    (ha : CodedOrdinal R a) (hF : HistoryRun R M step B a F) (hG : HistoryRun R M step B a G)
    (unique : ∀ i H q r, step i H q → step i H r → q=r) : F=G := by
  let agree (i : A) := ∀ q r, Edge R M F i q → Edge R M G i r → q=r
  have defn : Def R (fun i => ¬ agree i) :=
    ⟨2,.not (outputAgreementAt 0 1 2),![F,G],fun i =>
      not_congr (realize_outputAgreementAt R M 0 1 2 (extend i ![F,G]))⟩
  have allAgree : ∀ i, R i a → agree i := by
    apply inductionOn_def R M (membership_setWF R M a) defn
    intro i hi ih q r he hf
    obtain ⟨j,q',_,hq,hj⟩ := hF.fn.entries _ he
    obtain ⟨k,r',_,hr,hk⟩ := hG.fn.entries _ hf
    have hq' : R q B := (pair_inj R M hj).2.symm ▸ hq
    have hr' : R r B := (pair_inj R M hk).2.symm ▸ hr
    obtain ⟨H,hH,hqS⟩ := hF.steps i q hi hq' he
    obtain ⟨J,hJ,hrS⟩ := hG.steps i r hi hr' hf
    have e : H=J := by
      apply ext R M
      intro z
      constructor
      · intro hz
        obtain ⟨hzF,j',v,hji,rfl⟩ := (hH z).1 hz
        have hj' := ha.1 j' i hji hi
        obtain ⟨w,_,hw⟩ := hG.fn.total j' hj'
        have eq := ih j' hj' hji v w hzF hw
        exact (hJ _).2 ⟨eq.symm ▸ hw,j',v,hji,rfl⟩
      · intro hz
        obtain ⟨hzG,j',v,hji,rfl⟩ := (hJ z).1 hz
        have hj' := ha.1 j' i hji hi
        obtain ⟨w,_,hw⟩ := hF.fn.total j' hj'
        have eq := ih j' hj' hji w v hw hzG
        exact (hH _).2 ⟨eq ▸ hw,j',v,hji,rfl⟩
    exact unique i H q r hqS (e.symm ▸ hrS)
  apply ext R M
  intro z
  constructor
  · intro hz
    obtain ⟨i,q,hi,_,rfl⟩ := hF.fn.entries z hz
    obtain ⟨r,_,hr⟩ := hG.fn.total i hi
    exact (allAgree i hi q r hz hr).symm ▸ hr
  · intro hz
    obtain ⟨i,r,hi,_,rfl⟩ := hG.fn.entries z hz
    obtain ⟨q,_,hq⟩ := hF.fn.total i hi
    exact (allAgree i hi q r hq hz) ▸ hq

private def historyEntryAt {n m} (φ : Formula (n+3)) (z B : Fin m)
    (xs : Fin n → Fin m) : Formula m :=
  .ex (.ex (.ex ((pairAt z.succ.succ.succ 2 1).and
    ((runAt φ 2 0 B.succ.succ.succ (fun j => (xs j).succ.succ.succ)).and
     (stepAt φ 1 2 0 (fun j => (xs j).succ.succ.succ))))))

private theorem realize_historyEntryAt {n m} (φ : Formula (n+3)) (z B : Fin m)
    (xs : Fin n → Fin m) (ρ : Fin m → A) :
    realize R (historyEntryAt φ z B xs) ρ ↔
      ∃ i q H, ρ z=pair R M i q ∧ HistoryRun R M (HistoryStep R φ (ρ ∘ xs)) (ρ B) i H ∧
        HistoryStep R φ (ρ ∘ xs) i H q := by
  simp only [historyEntryAt,realize,realize_pairAt_any R M,realize_historyRunAt R M,realize_historyStepAt R]
  rfl

/-- Model-owned graph of all output rows with a valid earlier history. -/
theorem collect_history_rows {n} (φ : Formula (n+3)) (ρ : Fin n → A) (a B : A) :
    ∃ F, ∀ z, R z F ↔ ∃ i q H, R i a ∧ R q B ∧ z=pair R M i q ∧
      HistoryRun R M (HistoryStep R φ ρ) B i H ∧ HistoryStep R φ ρ i H q := by
  obtain ⟨F,hF⟩ := sepExists R M (product R M a B)
    ⟨n+1,historyEntryAt φ 0 1 (fun j => j.succ.succ),extend B ρ,fun z =>
      realize_historyEntryAt R M φ 0 1 (fun j => j.succ.succ) (extend z (extend B ρ))⟩
  refine ⟨F,fun z => (hF z).trans ?_⟩
  constructor
  · rintro ⟨hp,i,q,H,he,hRun,hStep⟩
    have hm : R (pair R M i q) (product R M a B) := he ▸ hp
    obtain ⟨hi,hq⟩ := (pair_mem_product R M a B i q).1 hm
    exact ⟨i,q,H,hi,hq,he,hRun,hStep⟩
  · rintro ⟨i,q,H,hi,hq,he,hRun,hStep⟩
    exact ⟨he.symm ▸ (pair_mem_product R M a B i q).2 ⟨hi,hq⟩,i,q,H,he,hRun,hStep⟩

/-- Once each predecessor has a run, a run on the whole internally
ordinal domain is constructed by one Separation inside its product. -/
theorem assemble_historyRun {n} (φ : Formula (n+3)) (ρ : Fin n → A) (a B : A)
    (ha : CodedOrdinal R a)
    (allLocal : ∀ i, R i a → ∃ H, HistoryRun R M (HistoryStep R φ ρ) B i H)
    (next : ∀ i H, R i a → HistoryRun R M (HistoryStep R φ ρ) B i H →
      ∃ q, R q B ∧ HistoryStep R φ ρ i H q)
    (unique : ∀ i H q r, HistoryStep R φ ρ i H q → HistoryStep R φ ρ i H r → q=r) :
    ∃ F, HistoryRun R M (HistoryStep R φ ρ) B a F := by
  obtain ⟨F,hF⟩ := collect_history_rows R M φ ρ a B
  have edge (i q : A) : Edge R M F i q ↔ R i a ∧ R q B ∧
      ∃ H, HistoryRun R M (HistoryStep R φ ρ) B i H ∧ HistoryStep R φ ρ i H q := by
    constructor
    · intro h
      obtain ⟨j,r,H,hj,hr,e,hRun,hStep⟩ := (hF _).1 h
      obtain ⟨rfl,rfl⟩ := pair_inj R M e
      exact ⟨hj,hr,H,hRun,hStep⟩
    · rintro ⟨hi,hq,H,hRun,hStep⟩
      exact (hF _).2 ⟨i,q,H,hi,hq,rfl,hRun,hStep⟩
  have hfn : FunctionCode R M F a B := by
    constructor
    · intro i hi
      obtain ⟨H,hH⟩ := allLocal i hi
      obtain ⟨q,hq,hStep⟩ := next i H hi hH
      exact ⟨q,hq,(edge i q).2 ⟨hi,hq,H,hH,hStep⟩⟩
    · intro z hz
      obtain ⟨i,q,H,hi,hq,e,_,_⟩ := (hF z).1 hz
      exact ⟨i,q,hi,hq,e⟩
    · intro i q r hq hr
      obtain ⟨hi,_,H,hH,hS⟩ := (edge i q).1 hq
      obtain ⟨_,_,J,hJ,hT⟩ := (edge i r).1 hr
      have e := historyRun_unique R M (ha.member R M hi) hH hJ unique
      exact unique i H q r hS (e.symm ▸ hT)
  refine ⟨F,hfn,?_⟩
  intro i q hi _ he
  obtain ⟨_,_,H,hH,hS⟩ := (edge i q).1 he
  have carries (j v : A) (hj : R j i) (hv : R v B) (he' : Edge R M H j v) :
      Edge R M F j v := by
    obtain ⟨J,hJ,hT⟩ := hH.steps j v hj hv he'
    exact (edge j v).2 ⟨ha.1 j i hj hi,hv,J,
      historyRun_restrict R M (ha.member R M hi) hj hH hJ,hT⟩
  refine ⟨H,?_,hS⟩
  intro z
  constructor
  · intro hz
    obtain ⟨j,v,hj,hv,rfl⟩ := hH.fn.entries z hz
    exact ⟨carries j v hj hv hz,j,v,hj,rfl⟩
  · rintro ⟨hf,j,v,hj,rfl⟩
    obtain ⟨w,hw,he'⟩ := hH.fn.total j hj
    exact (hfn.single j w v (carries j w hj hw he') hf) ▸ he'

/-- Finite-formula ordinal recursion in an arbitrary model of ZF. An
external well order, an external collection of histories, and standardness
of the model's ordinal are not assumptions. -/
theorem internal_formula_history_recursion {n} (φ : Formula (n+3)) (ρ : Fin n → A) (a B : A)
    (ha : CodedOrdinal R a)
    (next : ∀ i H, R i a → HistoryRun R M (HistoryStep R φ ρ) B i H →
      ∃ q, R q B ∧ HistoryStep R φ ρ i H q)
    (unique : ∀ i H q r, HistoryStep R φ ρ i H q → HistoryStep R φ ρ i H r → q=r) :
    ∃ F, HistoryRun R M (HistoryStep R φ ρ) B a F := by
  have bad : Def R (fun i => ¬ ∃ F, HistoryRun R M (HistoryStep R φ ρ) B i F) :=
    ⟨n+1,.not (.ex (runAt φ 1 0 2 (fun j => j.succ.succ.succ))),extend B ρ,by
      intro i
      simp only [realize,realize_historyRunAt R M]
      rfl⟩
  have allLocal : ∀ i, R i a → ∃ F, HistoryRun R M (HistoryStep R φ ρ) B i F := by
    apply inductionOn_def R M (membership_setWF R M a) bad
    intro i hi ih
    have bound (j : A) (hj : R j i) := ha.1 j i hj hi
    exact assemble_historyRun R M φ ρ i B (ha.member R M hi)
      (fun j hj => ih j (bound j hj) hj)
      (fun j H hj hH => next j H (bound j hj) hH) unique
  exact assemble_historyRun R M φ ρ a B ha allLocal next unique

#print axioms realize_historyRunAt
#print axioms historyRun_unique
#print axioms assemble_historyRun
#print axioms internal_formula_history_recursion
end KaragilaYuan.SyntacticForcingModel.InternalZF
