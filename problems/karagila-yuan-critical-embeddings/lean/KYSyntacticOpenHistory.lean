import KYSyntacticInternalHistory
import KYPortableMeasureSyntax

/-! Internal ordinal recursion without an a priori common range
bound. Each history is still an actual, bounded graph. Replacement
collects the unique coded output pair at each index. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open GroundOrbit (realize_relabel)
open KYGroundModel.PriorPureRecursion (runAt stepAt)
open KYGroundModel.PortableMeasure (replace_range)
open InternalSeed (FunctionCode Edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def OpenRun (step : A → A → A → Prop) (a F : A) : Prop :=
  ∃ B, HistoryRun R M step B a F

def openRunAt {n m} (φ : Formula (n+3)) (a F : Fin m) (xs : Fin n → Fin m) : Formula m :=
  .ex (runAt φ a.succ F.succ 0 (fun j => (xs j).succ))

theorem realize_openRunAt {n m} (φ : Formula (n+3)) (a F : Fin m)
    (xs : Fin n → Fin m) (env : Fin m → A) :
    realize R (openRunAt φ a F xs) env ↔
      OpenRun R M (HistoryStep R φ (env ∘ xs)) (env a) (env F) := by
  simp only [openRunAt,OpenRun,realize,realize_historyRunAt R M]
  rfl

theorem historyRun_widen {step : A → A → A → Prop} {B C a F : A}
    (h : HistoryRun R M step B a F) (hBC : sub R B C) :
    HistoryRun R M step C a F := by
  refine ⟨⟨?_,?_,h.fn.single⟩,?_⟩
  · intro i hi
    obtain ⟨q,hq,he⟩ := h.fn.total i hi
    exact ⟨q,hBC q hq,he⟩
  · intro z hz
    obtain ⟨i,q,hi,hq,e⟩ := h.fn.entries z hz
    exact ⟨i,q,hi,hBC q hq,e⟩
  · intro i q hi _ he
    obtain ⟨j,y,_,hy,e⟩ := h.fn.entries _ he
    obtain ⟨rfl,rfl⟩ := pair_inj R M e
    exact h.steps i q hi hy he

theorem openRun_unique {step : A → A → A → Prop} {a F G : A}
    (ha : CodedOrdinal R a) (hF : OpenRun R M step a F) (hG : OpenRun R M step a G)
    (unique : ∀ i H q r, step i H q → step i H r → q=r) : F=G := by
  obtain ⟨B,hB⟩ := hF
  obtain ⟨C,hC⟩ := hG
  exact historyRun_unique R M ha
    (historyRun_widen R M hB (fun x hx => (mem_union R M _ _ _).2 (Or.inl hx)))
    (historyRun_widen R M hC (fun x hx => (mem_union R M _ _ _).2 (Or.inr hx)))
    unique

theorem openRun_total {step : A → A → A → Prop} {a F i : A}
    (hF : OpenRun R M step a F) (hi : R i a) : ∃ q, Edge R M F i q := by
  obtain ⟨B,hB⟩ := hF
  obtain ⟨q,_,e⟩ := hB.fn.total i hi
  exact ⟨q,e⟩

theorem openRun_single {step : A → A → A → Prop} {a F i y z : A}
    (hF : OpenRun R M step a F) (ey : Edge R M F i y) (ez : Edge R M F i z) : y=z := by
  obtain ⟨B,hB⟩ := hF
  exact hB.fn.single i y z ey ez

/-- Any prefix read uses an actual domain cut and a Separation
restriction. Both histories may have the same local range bound. -/
theorem openRun_restrict_closed_prefix {step : A → A → A → Prop} {a i F H : A}
    (ha : CodedOrdinal R a) (hi : i=a ∨ R i a)
    (hF : OpenRun R M step a F) (hH : RestrictsOrderGraph R M F i H) :
    OpenRun R M step i H := by
  obtain ⟨B,hB⟩ := hF
  rcases hi with rfl|hi'
  · have he : H=F := ext R M _ _ (fun p => ⟨fun hp => ((hH p).1 hp).1,fun hp => by
      obtain ⟨i,q,hi,_,rfl⟩ := hB.fn.entries _ hp
      exact (hH _).2 ⟨hp,i,q,hi,rfl⟩⟩)
    exact ⟨B,he.symm ▸ hB⟩
  · exact ⟨B,historyRun_restrict R M ha hi' hB hH⟩

private def openHistoryPairF {n} (φ : Formula (n+3)) : Formula (n+2) :=
  .ex (.ex ((pairAt 2 3 1).and
    ((openRunAt φ 3 0 (fun j => j.succ.succ.succ.succ)).and
     (stepAt φ 1 3 0 (fun j => j.succ.succ.succ.succ)))))

private theorem realize_openHistoryPairF {n} (φ : Formula (n+3)) (ρ : Fin n → A) (p i : A) :
    realize R (openHistoryPairF φ) (extend p (extend i ρ)) ↔
      ∃ q H, p=pair R M i q ∧ OpenRun R M (HistoryStep R φ ρ) i H ∧
        HistoryStep R φ ρ i H q := by
  simp only [openHistoryPairF,realize,realize_pairAt_any R M,realize_openRunAt R M,
    realize_historyStepAt R]
  rfl

theorem coded_graph_value_in_double_union {F i q : A} (he : Edge R M F i q) :
    R q (sUnion R M (sUnion R M F)) := by
  have h₀ : R (upair R M i q) (pair R M i q) :=
    (mem_upair R M _ _ _).2 (Or.inr rfl)
  have h₁ := (mem_sUnion R M F (upair R M i q)).2 ⟨pair R M i q,he,h₀⟩
  exact (mem_sUnion R M _ _).2 ⟨upair R M i q,h₁,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩

theorem assemble_openRun {n} (φ : Formula (n+3)) (ρ : Fin n → A) (a : A)
    (ha : CodedOrdinal R a)
    (allLocal : ∀ i, R i a → ∃ H, OpenRun R M (HistoryStep R φ ρ) i H)
    (next : ∀ i H, ∃ q, HistoryStep R φ ρ i H q)
    (unique : ∀ i H q r, HistoryStep R φ ρ i H q → HistoryStep R φ ρ i H r → q=r) :
    ∃ F, OpenRun R M (HistoryStep R φ ρ) a F := by
  obtain ⟨F,hF₀⟩ := replace_range R M a (openHistoryPairF φ) ρ (by
    intro i hi
    obtain ⟨H,hH⟩ := allLocal i hi
    obtain ⟨q,hq⟩ := next i H
    refine ⟨pair R M i q,(realize_openHistoryPairF R M φ ρ _ i).2 ⟨q,H,rfl,hH,hq⟩,?_⟩
    intro p hp
    obtain ⟨r,J,eq,hJ,hr⟩ := (realize_openHistoryPairF R M φ ρ p i).1 hp
    have hHJ := openRun_unique R M (CodedOrdinal.member R M ha hi) hH hJ unique
    exact eq.trans (congrArg (pair R M i) (unique i H r q (hHJ.symm ▸ hr) hq)))
  have hF (p : A) : R p F ↔ ∃ i q H, R i a ∧ p=pair R M i q ∧
      OpenRun R M (HistoryStep R φ ρ) i H ∧ HistoryStep R φ ρ i H q := by
    constructor
    · intro hp
      obtain ⟨i,hi,he⟩ := (hF₀ p).1 hp
      obtain ⟨q,H,eq,hH,hq⟩ := (realize_openHistoryPairF R M φ ρ p i).1 he
      exact ⟨i,q,H,hi,eq,hH,hq⟩
    · rintro ⟨i,q,H,hi,eq,hH,hq⟩
      exact (hF₀ p).2 ⟨i,hi,(realize_openHistoryPairF R M φ ρ p i).2 ⟨q,H,eq,hH,hq⟩⟩
  have edge (i q : A) : Edge R M F i q ↔ R i a ∧
      ∃ H, OpenRun R M (HistoryStep R φ ρ) i H ∧ HistoryStep R φ ρ i H q := by
    constructor
    · intro h
      obtain ⟨j,r,H,hj,e,hH,hq⟩ := (hF _).1 h
      obtain ⟨rfl,rfl⟩ := pair_inj R M e
      exact ⟨hj,H,hH,hq⟩
    · rintro ⟨hi,H,hH,hq⟩
      exact (hF _).2 ⟨i,q,H,hi,rfl,hH,hq⟩
  let B := sUnion R M (sUnion R M F)
  have hfn : FunctionCode R M F a B := by
    constructor
    · intro i hi
      obtain ⟨H,hH⟩ := allLocal i hi
      obtain ⟨q,hq⟩ := next i H
      have he := (edge i q).2 ⟨hi,H,hH,hq⟩
      exact ⟨q,coded_graph_value_in_double_union R M he,he⟩
    · intro z hz
      obtain ⟨i,q,_,hi,rfl,_,_⟩ := (hF z).1 hz
      exact ⟨i,q,hi,coded_graph_value_in_double_union R M hz,rfl⟩
    · intro i q r hq hr
      obtain ⟨hi,H,hH,hq'⟩ := (edge i q).1 hq
      obtain ⟨_,J,hJ,hr'⟩ := (edge i r).1 hr
      have hHJ := openRun_unique R M (CodedOrdinal.member R M ha hi) hH hJ unique
      exact unique i H q r hq' (hHJ.symm ▸ hr')
  refine ⟨F,B,hfn,fun i q hi _ he => ?_⟩
  obtain ⟨_,H,⟨D,hH⟩,hq⟩ := (edge i q).1 he
  have carries (j v : A) (hj : R j i) (hv : R v D) (e : Edge R M H j v) : Edge R M F j v := by
    obtain ⟨J,hJ,hStep⟩ := hH.steps j v hj hv e
    exact (edge j v).2 ⟨ha.1 j i hj hi,J,
      ⟨D,historyRun_restrict R M (CodedOrdinal.member R M ha hi) hj hH hJ⟩,hStep⟩
  refine ⟨H,?_,hq⟩
  intro z
  constructor
  · intro hz
    obtain ⟨j,v,hj,hv,rfl⟩ := hH.fn.entries z hz
    exact ⟨carries j v hj hv hz,j,v,hj,rfl⟩
  · rintro ⟨hf,j,v,hj,rfl⟩
    obtain ⟨w,hw,eh⟩ := hH.fn.total j hj
    exact (hfn.single j w v (carries j w hj hw eh) hf) ▸ eh

theorem internal_open_formula_recursion {n} (φ : Formula (n+3)) (ρ : Fin n → A) (a : A)
    (ha : CodedOrdinal R a)
    (next : ∀ i H, ∃ q, HistoryStep R φ ρ i H q)
    (unique : ∀ i H q r, HistoryStep R φ ρ i H q → HistoryStep R φ ρ i H r → q=r) :
    ∃ F, OpenRun R M (HistoryStep R φ ρ) a F := by
  let S := HistoryStep R φ ρ
  have bad : Def R (fun i => ¬ ∃ F, OpenRun R M S i F) :=
    ⟨n,.not (.ex (openRunAt φ 1 0 (fun j => j.succ.succ))),ρ,by
      intro i
      simp only [realize,realize_openRunAt R M,S]
      rfl⟩
  have hLocal : ∀ i, R i a → ∃ H, OpenRun R M S i H := by
    apply inductionOn_def R M (membership_setWF R M a) bad
    intro i hi ih
    exact assemble_openRun R M φ ρ i (CodedOrdinal.member R M ha hi)
      (fun j hj => ih j (ha.1 j i hj hi) hj) next unique
  exact assemble_openRun R M φ ρ a ha hLocal next unique

#print axioms assemble_openRun
#print axioms internal_open_formula_recursion
end KaragilaYuan.SyntacticForcingModel.InternalZF
