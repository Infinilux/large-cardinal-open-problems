import KYQ42Theory
import KYSyntacticInternalZF

set_option Elab.async false
set_option maxHeartbeats 650000

/-! Semantic measure and graph laws for arbitrary membership models of
ZF. The external relation need not be well founded, and all codes are
objects of that model. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel.InternalZF
open ZFSyntax CriticalSentenceParts UltrapowerSentence GlobalUltrapowerSentence
open GroundDischarge GroundHS
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def edge (F x y : A) : Prop := R (pair R M x y) F

structure Graph (F X Y : A) : Prop where
  total : ∀ x, R x X → ∃ y, R y Y ∧ edge R M F x y
  entries : ∀ p, R p F → ∃ x y, R x X ∧ R y Y ∧ p = pair R M x y
  single : ∀ x y z, edge R M F x y → edge R M F x z → y = z

theorem edge_read {F X Y x y : A} (h : Graph R M F X Y) (e : edge R M F x y) :
    R x X ∧ R y Y := by
  obtain ⟨x',y',hx,hy,e'⟩ := h.entries _ e
  obtain ⟨rfl,rfl⟩ := pair_inj R M e'
  exact ⟨hx,hy⟩

theorem realize_arrow {n : ℕ} (f x y : Fin n) (env : Fin n → A) :
    realize R (arrowAt f x y) env ↔ Graph R M (env f) (env x) (env y) := by
  simp only [arrowAt,realize,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt_any R M,realize_pairAt_any R M]
  exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨h₁,h₂,fun x y z e₁ e₂ => h₃ x y z ⟨e₁,e₂⟩⟩,
    fun h => ⟨h.total,h.entries,fun x y z e => h.single x y z e.1 e.2⟩⟩

theorem realize_bAll {n : ℕ} (a : Fin n) (φ : Formula (n+1)) (env : Fin n → A) :
    realize R (boundedAll a φ) env ↔ ∀ b, R b (env a) → realize R φ (extend b env) := by
  simp only [boundedAll,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

theorem realize_bEx {n : ℕ} (a : Fin n) (φ : Formula (n+1)) (env : Fin n → A) :
    realize R (boundedEx a φ) env ↔ ∃ b, R b (env a) ∧ realize R φ (extend b env) := by
  simp only [boundedEx,realize]
  rfl

def IsTrace (K B : A) (p : A → Prop) : Prop := ∀ i, R i B ↔ R i K ∧ p i
def Large (K U : A) (p : A → Prop) : Prop := ∃ B, R B U ∧ IsTrace R K B p

theorem realize_trace {n : ℕ} (K S : Fin n) (φ : Formula (n+1)) (env : Fin n → A) :
    realize R (traceAt K S φ) env ↔
      IsTrace R (env K) (env S) (fun i => realize R φ (extend i env)) := by
  simp only [traceAt,IsTrace,Axioms.realize_all,Axioms.realize_equiv,realize]
  rfl

structure CompleteMeasure (K U : A) : Prop where
  proper : R K U ∧ ∀ s, R s U → sub R s K ∧ ∃ i, R i s
  upward : ∀ s, R s U → ∀ t, sub R t K ∧ sub R s t → R t U
  inter : ∀ s, R s U → ∀ t, R t U → Large R K U (fun i => R i s ∧ R i t)
  ultra : ∀ s, sub R s K → R s U ∨ Large R K U (fun i => ¬ R i s)
  nonprincipal : ∀ b, R b K → Large R K U (fun i => i ≠ b)
  complete : ∀ α, R α K → ∀ F, Graph R M F α U →
    Large R K U (fun i => ∀ j, R j α → ∀ s, edge R M F j s → R i s)

def PressesDown (K U : A) : Prop :=
  ∀ F, Graph R M F K K → ∀ s, R s U →
    (∀ i, R i s → ∀ y, edge R M F i y → R y i) →
    ∃ y, R y K ∧ Large R K U (fun i => edge R M F i y)

theorem realize_measure {n : ℕ} (K U : Fin n) (env : Fin n → A) :
    realize R (measureAt K U) env ↔ CompleteMeasure R M (env K) (env U) := by
  simp only [measureAt,properAt,upwardAt,intersectionAt,complementAt,coSingletonAt,
    completeAt,subsetAt,emptyAt,IsTrace,realize_bAll,realize_bEx,realize_trace,
    realize_arrow R M,realize_pairMemAt_any R M,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_disj,realize,not_forall,not_not]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.proper,h.upward,h.inter,h.ultra,h.nonprincipal,h.complete⟩⟩

theorem realize_normal {n : ℕ} (K U : Fin n) (env : Fin n → A) :
    realize R (normalAt K U) env ↔ PressesDown R M (env K) (env U) := by
  simp only [normalAt,regressiveOnAt,PressesDown,Large,IsTrace,edge,realize_bAll,realize_bEx,
    realize_trace,realize_arrow R M,realize_pairMemAt_any R M,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

theorem realize_normal_measure {n : ℕ} (K U : Fin n) (env : Fin n → A) :
    realize R (normalMeasureAt K U) env ↔
      CompleteMeasure R M (env K) (env U) ∧ PressesDown R M (env K) (env U) := by
  rw [← realize_measure R M K U,← realize_normal R M K U]
  simp only [normalMeasureAt,measureAt,realize]
  tauto

include M in
theorem replace_range (X : A) {n : ℕ} (φ : Formula (n+2)) (env : Fin n → A)
    (h : ∀ x, R x X → ∃ y, realize R φ (extend y (extend x env)) ∧
      ∀ z, realize R φ (extend z (extend x env)) → z=y) :
    ∃ Y, ∀ y, R y Y ↔ ∃ x, R x X ∧ realize R φ (extend y (extend x env)) :=
  (realize_axReplacement R φ env).1
    ((realize_allClose R (axReplacement φ)).1 (M _ (.replacement φ)) env) X h

#print axioms realize_normal_measure
#print axioms replace_range
end KYGroundModel.PortableMeasure

