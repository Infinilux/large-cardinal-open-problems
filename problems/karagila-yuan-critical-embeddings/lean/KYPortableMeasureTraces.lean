import KYPortableMeasureSyntax
import KYPriorMeasureTraces

set_option Elab.async false
set_option maxHeartbeats 700000

/-! Definable trace families and completeness in arbitrary models.
The graph of the family is a single actual Replacement output. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel.InternalZF
open ZFSyntax GroundDischarge GroundHS UltrapowerSentence
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem trace_sub {K S : A} {p : A → Prop} (h : IsTrace R K S p) : sub R S K :=
  fun x hx => ((h x).1 hx).1

include M in
theorem trace_unique {K S T : A} {p : A → Prop} (hS : IsTrace R K S p) (hT : IsTrace R K T p) :
    S=T := ext R M S T (fun i => (hS i).trans (hT i).symm)

theorem large_mono {K U S : A} {p q : A → Prop} (hU : CompleteMeasure R M K U)
    (h : Large R K U p) (hS : IsTrace R K S q) (imp : ∀ i, R i K → p i → q i) :
    Large R K U q := by
  obtain ⟨T,ht,hT⟩ := h
  exact ⟨S,hU.upward T ht S ⟨trace_sub R hS,fun i hi =>
    (hS i).2 ⟨((hT i).1 hi).1,imp i ((hT i).1 hi).1 ((hT i).1 hi).2⟩⟩,hS⟩

theorem large_congr {K U : A} {p q : A → Prop} (h : Large R K U p)
    (e : ∀ i, R i K → (p i ↔ q i)) : Large R K U q := by
  obtain ⟨S,hs,hS⟩ := h
  exact ⟨S,hs,fun i => (hS i).trans (and_congr_right (e i))⟩

theorem large_and {K U : A} {p q : A → Prop} (hU : CompleteMeasure R M K U)
    (hp : Large R K U p) (hq : Large R K U q) : Large R K U (fun i => p i ∧ q i) := by
  obtain ⟨S,hs,hS⟩ := hp
  obtain ⟨T,ht,hT⟩ := hq
  obtain ⟨B,hb,hB⟩ := hU.inter S hs T ht
  exact ⟨B,hb,fun i => by simp only [hB i,hS i,hT i]; tauto⟩

theorem large_not {K U S : A} {p : A → Prop} (hU : CompleteMeasure R M K U)
    (hS : IsTrace R K S p) (hn : ¬ Large R K U p) : Large R K U (fun i => ¬ p i) := by
  rcases hU.ultra S (trace_sub R hS) with hs|⟨T,ht,hT⟩
  · exact (hn ⟨S,hs,hS⟩).elim
  · exact ⟨T,ht,fun i => by simp only [hT i,hS i]; tauto⟩

theorem no_large_empty {K U : A} {p : A → Prop} (hU : CompleteMeasure R M K U)
    (h : Large R K U p) (impossible : ∀ i, R i K → ¬ p i) : False := by
  obtain ⟨S,hs,hS⟩ := h
  obtain ⟨i,hi⟩ := (hU.proper.2 S hs).2
  exact impossible i ((hS i).1 hi).1 ((hS i).1 hi).2

include M in
theorem exists_trace (K : A) {n : ℕ} (φ : Formula (n+1)) (env : Fin n → A) :
    ∃ S, IsTrace R K S (fun i => realize R φ (extend i env)) :=
  sepExists R M K ⟨n,φ,env,fun _ => Iff.rfl⟩

private def traceShift {n : ℕ} : Fin (n+2) → Fin (n+5) :=
  Fin.cases 0 (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ))

private def traceGraphF {n : ℕ} (φ : Formula (n+2)) : Formula (n+3) :=
  .ex ((pairAt 1 2 0).and (traceAt 3 0 (φ.rename traceShift)))

private theorem realize_traceGraphF (K out b : A) {n : ℕ} (φ : Formula (n+2)) (env : Fin n → A) :
    realize R (traceGraphF φ) (extend out (extend b (extend K env))) ↔
      ∃ S, out = pair R M b S ∧ IsTrace R K S (fun i => realize R φ (extend i (extend b env))) := by
  simp only [traceGraphF,realize,realize_pairAt_any R M,realize_trace,realize_rename,IsTrace]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  have ev (i : A) : (fun j : Fin (n+2) =>
      extend i (extend S (extend out (extend b (extend K env)))) (traceShift j)) =
      extend i (extend b env) := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
  exact forall_congr' fun i => by rw [ev i]; rfl

theorem trace_graph (K D U : A) {n : ℕ} (φ : Formula (n+2)) (env : Fin n → A)
    (h : ∀ b, R b D → Large R K U (fun i => realize R φ (extend i (extend b env)))) :
    ∃ G, Graph R M G D U ∧ ∀ b S, edge R M G b S →
      IsTrace R K S (fun i => realize R φ (extend i (extend b env))) := by
  obtain ⟨G,hG⟩ := replace_range R M D (traceGraphF φ) (extend K env) (by
    intro b hb
    obtain ⟨S,_,hS⟩ := h b hb
    refine ⟨pair R M b S,(realize_traceGraphF R M K _ b φ env).2 ⟨S,rfl,hS⟩,?_⟩
    intro z hz
    obtain ⟨T,e,hT⟩ := (realize_traceGraphF R M K z b φ env).1 hz
    exact e.trans (congrArg (pair R M b) (trace_unique R M hT hS)))
  have read (p : A) : R p G ↔ ∃ b S, R b D ∧ p = pair R M b S ∧
      IsTrace R K S (fun i => realize R φ (extend i (extend b env))) := by
    constructor
    · intro hp
      obtain ⟨b,hb,hp'⟩ := (hG p).1 hp
      obtain ⟨S,e,hS⟩ := (realize_traceGraphF R M K p b φ env).1 hp'
      exact ⟨b,S,hb,e,hS⟩
    · rintro ⟨b,S,hb,e,hS⟩
      exact (hG p).2 ⟨b,hb,(realize_traceGraphF R M K p b φ env).2 ⟨S,e,hS⟩⟩
  have edgeTrace (b S : A) (e : edge R M G b S) :
      R b D ∧ IsTrace R K S (fun i => realize R φ (extend i (extend b env))) := by
    obtain ⟨b',S',hb,eq,hS⟩ := (read _).1 e
    obtain ⟨rfl,rfl⟩ := pair_inj R M eq
    exact ⟨hb,hS⟩
  refine ⟨G,⟨?_,?_,?_⟩,fun b S h => (edgeTrace b S h).2⟩
  · intro b hb
    obtain ⟨S,hs,hS⟩ := h b hb
    exact ⟨S,hs,(read _).2 ⟨b,S,hb,rfl,hS⟩⟩
  · intro p hp
    obtain ⟨b,S,hb,e,hS⟩ := (read _).1 hp
    obtain ⟨T,ht,hT⟩ := h b hb
    exact ⟨b,S,hb,(trace_unique R M hS hT).symm ▸ ht,e⟩
  · intro b S T hs ht
    exact trace_unique R M (edgeTrace b S hs).2 (edgeTrace b T ht).2

theorem large_bounded_all {K U D : A} (hU : CompleteMeasure R M K U)
    (hD : R D K) {n : ℕ} (φ : Formula (n+2)) (env : Fin n → A)
    (h : ∀ b, R b D → Large R K U (fun i => realize R φ (extend i (extend b env)))) :
    Large R K U (fun i => ∀ b, R b D → realize R φ (extend i (extend b env))) := by
  obtain ⟨G,hG,hRead⟩ := trace_graph R M K D U φ env h
  obtain ⟨S,hs,hS⟩ := hU.complete D hD G hG
  refine ⟨S,hs,fun i => (hS i).trans (and_congr_right fun hi => ?_)⟩
  constructor
  · intro hall b hb
    obtain ⟨s,_,e⟩ := hG.total b hb
    exact ((hRead b s e i).1 (hall b hb s e)).2
  · intro hall b hb s e
    exact (hRead b s e i).2 ⟨hi,hall b hb⟩

#print axioms trace_graph
#print axioms large_bounded_all
end KYGroundModel.PortableMeasure

