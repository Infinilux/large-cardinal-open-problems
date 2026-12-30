import KYRemark32LocalMeeting

/-! The decision-table construction below a condition in the given
generic. Unlike global density, this only needs the name to be forced
to be a function below that condition. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableMove PortableCheck PortableSlice
open KYGroundModel.PortableMeasure (NamedChoice)
open KYGroundModel.UltrapowerSentence (boundedAll)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩

theorem internal_closed_decide_all_below {n} (χ : Formula (n+2)) (ρ : Fin n → A)
    {K Q L anchor : A} (hK : CodedOrdinal R K) (hAnchor : R anchor Q)
    (hW : SetWF R Q (ordEdge R M L)) (hL : OrderLinear R M Q L)
    (closed : CodedClosedThrough R M K Q)
    (decide : ∀ i p, R i K → R p Q → sub R anchor p →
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
    obtain ⟨q,hq,hPQ,hDec⟩ := decide i p hi hp hAP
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

theorem owned_short_decisionTable_dense_below {n} (χ : Formula (n+3)) (ρ : Fin n → A)
    {μ Q T p : A} (hμ : CodedOrdinal R μ) (hp : R p Q)
    (hW : SetWF R Q (ordEdge R M T)) (hT : OrderLinear R M Q T)
    (closed : CodedClosedThrough R M μ Q)
    (decide : ∀ i r, R i μ → R r Q → sub R p r → ∃ q b, R q Q ∧ sub R r q ∧ ValueDecision R χ ρ i q b)
    (mono : ∀ i r q b, R i μ → R r Q → R q Q → sub R r q →
      ValueDecision R χ ρ i r b → ValueDecision R χ ρ i q b)
    (unique : ∀ i q b c, R i μ → R q Q → ValueDecision R χ ρ i q b → ValueDecision R χ ρ i q c → b=c) :
    ∃ q L, R q Q ∧ sub R p q ∧
      FunctionCode R M L μ (sUnion R M (sUnion R M L)) ∧
      ∀ i b, Edge R M L i b ↔ R i μ ∧ ValueDecision R χ ρ i q b := by
  obtain ⟨q,hq,hpq,hAll⟩ := internal_closed_decide_all_below R M (.ex χ) ρ hμ hp hW hT closed
    (fun i r hi hr hpr => by
      obtain ⟨q,b,hq,hqr,hb⟩ := decide i r hi hr hpr
      exact ⟨q,hq,hqr,(someDecision_iff R χ ρ i q).2 ⟨b,hb⟩⟩)
    (fun i r q hi hr hq hrq hd => by
      obtain ⟨b,hb⟩ := (someDecision_iff R χ ρ i r).1 hd
      exact (someDecision_iff R χ ρ i q).2 ⟨b,mono i r q b hi hr hq hrq hb⟩)
  have total (i : A) (hi : R i μ) : ∃! b, ValueDecision R χ ρ i q b := by
    obtain ⟨b,hb⟩ := (someDecision_iff R χ ρ i q).1 (hAll i hi)
    exact ⟨b,hb,fun c hc => unique i q c b hi hq hc hb⟩
  obtain ⟨L,hL⟩ := exists_owned_decisionTable R M χ ρ total
  have edge (i b : A) : Edge R M L i b ↔ R i μ ∧ ValueDecision R χ ρ i q b := by
    change R (pair R M i b) L ↔ _
    rw [hL]
    constructor
    · rintro ⟨i',b',hi,hb,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M h
      exact ⟨hi,hb⟩
    · exact fun ⟨hi,hb⟩ => ⟨i,b,hi,hb,rfl⟩
  have bound (i b : A) (he : Edge R M L i b) : R b (sUnion R M (sUnion R M L)) := by
    exact (mem_sUnion R M _ _).2 ⟨upair R M i b,
      (mem_sUnion R M _ _).2 ⟨pair R M i b,he,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩,
      (mem_upair R M _ _ _).2 (Or.inr rfl)⟩
  refine ⟨q,L,hq,hpq,⟨?_,?_,?_⟩,edge⟩
  · intro i hi
    obtain ⟨b,hb,_⟩ := total i hi
    have he := (edge i b).2 ⟨hi,hb⟩
    exact ⟨b,bound i b he,he⟩
  · intro w hw
    obtain ⟨i,b,hi,hb,e⟩ := (hL w).1 hw
    exact ⟨i,b,hi,bound i b ((edge i b).2 ⟨hi,hb⟩),e⟩
  · intro i b c hb hc
    exact unique i q b c ((edge i b).1 hb).1 hq ((edge i b).1 hb).2 ((edge i c).1 hc).2

theorem exists_evaluated_decision_table_below {n} (χ : Formula (n+3)) (ρ : Fin n → A)
    {μ lam T : A} (hμ : CodedOrdinal R μ) (hlam : CodedOrdinal R lam) (hμlam : R μ lam)
    (closed : CodedPrefixClosure R M lam Q)
    (hW : SetWF R Q (ordEdge R M T)) (hT : OrderLinear R M Q T)
    (AC : NamedChoice R M) (short : CommonSupportOfLength R M μ G I Inc)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (hf : ∀ g, R g G → CondMove R M Act g top top)
    (hm : MeetSupports R M G I Inc)
    {anchor : P₀}
    (decide : ∀ i r, R i μ → R r Q → sub R anchor.val r → ∃ q b, R q Q ∧ sub R r q ∧ ValueDecision R χ ρ i q b)
    (mono : ∀ i r q b, R i μ → R r Q → R q Q → sub R r q →
      ValueDecision R χ ρ i r b → ValueDecision R χ ρ i q b)
    (unique : ∀ i q b c, R i μ → R q Q → ValueDecision R χ ρ i q b → ValueDecision R χ ρ i q c → b=c)
    (hHS : ∀ i q b, R i μ → R q Q → ValueDecision R χ ρ i q b → ClosedHS R M b Q G I Inc Act z)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (ha : anchor ∈ F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    ∃ q ∈ F, q≤anchor ∧ ∃ B : GenericModel B₀ F hF, ∀ w,
      genericMem B₀ F hF w B ↔
        ∃ i, R i μ ∧ ∃ c b : A₀, Check R top i c.val ∧ ValueDecision R χ ρ i q.val b.val ∧
          w=pair (genericMem B₀ F hF) W (classOf B₀ F hF c) (classOf B₀ F hF b) := by
  have closed' : CodedClosedThrough R M μ Q := by
    intro i H hi hH hdesc
    rcases hi with hi | rfl
    · exact closed i H (hlam.1 i μ hi hμlam) hH hdesc
    · exact closed i H hμlam hH hdesc
  let φ : Formula (n+2) := allDecidedAt χ 1 0 (fun j => j.succ.succ)
  let D : Def R (fun q => ∀ i, R i μ → ∃ b, ValueDecision R χ ρ i q b) :=
    ⟨n+1,φ,extend μ ρ,fun q => realize_allDecidedAt R χ 1 0 (fun j => j.succ.succ) (extend q (extend μ ρ))⟩
  obtain ⟨P,hP⟩ := sepExists R M Q D
  have ord (p q : P₀) : p≤q ↔ sub R q.val p.val :=
    code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z] p q
  have den (p : P₀) (hpa : p≤anchor) : ∃ q ≤ p, R q.val P := by
    have pd (i r : A) (hi : R i μ) (hr : R r Q) (hp : sub R p.val r) :
        ∃ q b, R q Q ∧ sub R r q ∧ ValueDecision R χ ρ i q b :=
      decide i r hi hr (fun x hx => hp x ((ord p anchor).1 hpa x hx))
    obtain ⟨q,L,hq,hpq,fn,read⟩ := owned_short_decisionTable_dense_below R M χ ρ hμ p.property
      hW hT closed' pd mono unique
    exact ⟨⟨q,hq⟩,(ord ⟨q,hq⟩ p).2 hpq,(hP q).2 ⟨hq,fun i hi => by
      obtain ⟨b,_,hb⟩ := fn.total i hi
      exact ⟨b,((read i b).1 hb).2⟩⟩⟩
  obtain ⟨q,hq,hqa,he⟩ := meet_below_owned_anchor R M Q G I Inc Act F hF meet ha P den
  have all := ((hP q.val).1 he).2
  have total (i : A) (hi : R i μ) : ∃! b, ValueDecision R χ ρ i q.val b := by
    obtain ⟨b,hb⟩ := all i hi
    exact ⟨b,hb,fun c hc => unique i q.val c b hi q.property hc hb⟩
  obtain ⟨L,hL⟩ := exists_owned_decisionTable R M χ ρ total
  have edge (i b : A) : Edge R M L i b ↔ R i μ ∧ ValueDecision R χ ρ i q.val b := by
    change R (pair R M i b) L ↔ _
    rw [hL]
    constructor
    · rintro ⟨i',b',hi,hb,h⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M h
      exact ⟨hi,hb⟩
    · exact fun ⟨hi,hb⟩ => ⟨i,b,hi,hb,rfl⟩
  have bound (i b : A) (h : Edge R M L i b) : R b (sUnion R M (sUnion R M L)) :=
    (mem_sUnion R M _ _).2 ⟨upair R M i b,
      (mem_sUnion R M _ _).2 ⟨pair R M i b,h,(mem_upair R M _ _ _).2 (Or.inr rfl)⟩,
      (mem_upair R M _ _ _).2 (Or.inr rfl)⟩
  have fn : FunctionCode R M L μ (sUnion R M (sUnion R M L)) := by
    constructor
    · intro i hi
      obtain ⟨b,hb,_⟩ := total i hi
      have h := (edge i b).2 ⟨hi,hb⟩
      exact ⟨b,bound i b h,h⟩
    · intro w hw
      obtain ⟨i,b,hi,hb,e⟩ := (hL w).1 hw
      exact ⟨i,b,hi,bound i b ((edge i b).2 ⟨hi,hb⟩),e⟩
    · intro i b c hb hc
      obtain ⟨hi,hb'⟩ := (edge i b).1 hb
      exact unique i q.val b c hi q.property hb' ((edge i c).1 hc).2
  have hs (i b : A) (h : Edge R M L i b) : ClosedHS R M b Q G I Inc Act z :=
    hHS i q.val b ((edge i b).1 h).1 q.property ((edge i b).1 h).2
  obtain ⟨j,hj,hfix⟩ := common_support_of_owned_table R M AC fn short hs
  have hL' (i : A) (hi : R i μ) : ∃! b, R (pair R M i b) L := by
    obtain ⟨b,hb,hu⟩ := total i hi
    exact ⟨b,(edge i b).2 ⟨hi,hb⟩,fun c hc => hu c ((edge i c).1 hc).2⟩
  obtain ⟨B,hB⟩ := exists_evaluated_sequence R M Q G I Inc Act top ht htop hf hm hj hL'
    (fun i b _ hb => hs i b hb) (fun g hg hg' i b _ hb => hfix g hg hg' i b hb) F hF W meet
  refine ⟨q,hq,hqa,B,fun w => (hB w).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,hi,c,b,hc,hb,e⟩
    exact ⟨i,hi,c,b,hc,((edge i b.val).1 hb).2,e⟩
  · rintro ⟨i,hi,c,b,hc,hb,e⟩
    exact ⟨i,hi,c,b,hc,(edge i b.val).2 ⟨hi,hb⟩,e⟩

#print axioms exists_evaluated_decision_table_below
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
