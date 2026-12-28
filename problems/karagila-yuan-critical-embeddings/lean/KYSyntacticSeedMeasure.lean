import KYSyntacticInternalZF
import KYGlobalUltrapowerSentence
import Mathlib.Tactic.FinCases

set_option Elab.async false
set_option maxHeartbeats 550000

/-! The positive seed-measure construction carried out in an arbitrary
membership model. Its conclusion is the exact pure measure clause in
PhiKY, not an ambient ultrafilter on externally all subsets. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalSeed
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYGroundModel.GroundHS (pairMemAt)
open KYGroundModel.GroundDischarge (pairAt)
open KYGroundModel.GroundOrbit (relabel realize_relabel)
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx traceAt)
open KYGroundModel.CriticalSentenceParts (subsetAt emptyAt arrowAt)
open KYGroundModel.GlobalUltrapowerSentence (measureAt properUltrafilterAt)
open scoped Classical

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (Z : WModelOfZF R)
variable (S : B → B → Prop) (Y : WModelOfZF S) (j : A → B)

def Elementary : Prop :=
  ∀ {n : ℕ} (φ : Formula n) (ρ : Fin n → A), realize S φ (j ∘ ρ) ↔ realize R φ ρ

theorem realize_boundedAll_any {C : Type*} (V : C → C → Prop) {n}
    (a : Fin n) (φ : Formula (n+1)) (ρ : Fin n → C) :
    realize V (boundedAll a φ) ρ ↔ ∀ x, V x (ρ a) → realize V φ (extend x ρ) := by
  simp only [boundedAll,Axioms.realize_all,Axioms.realize_imp,realize]
  rfl

theorem realize_boundedEx_any {C : Type*} (V : C → C → Prop) {n}
    (a : Fin n) (φ : Formula (n+1)) (ρ : Fin n → C) :
    realize V (boundedEx a φ) ρ ↔ ∃ x, V x (ρ a) ∧ realize V φ (extend x ρ) := by
  simp only [boundedEx,realize]
  rfl

theorem realize_traceAt_any {C : Type*} (V : C → C → Prop) {n}
    (k s : Fin n) (φ : Formula (n+1)) (ρ : Fin n → C) :
    realize V (traceAt k s φ) ρ ↔ ∀ i, V i (ρ s) ↔ V i (ρ k) ∧ realize V φ (extend i ρ) := by
  simp only [traceAt,Axioms.realize_all,Axioms.realize_equiv,realize]
  rfl

def Edge (g a b : A) : Prop := R (pair R Z a b) g

structure FunctionCode (g a b : A) : Prop where
  total : ∀ x, R x a → ∃ y, R y b ∧ Edge R Z g x y
  entries : ∀ p, R p g → ∃ x y, R x a ∧ R y b ∧ p=pair R Z x y
  single : ∀ x y z, Edge R Z g x y → Edge R Z g x z → y=z

theorem realize_arrowAt_any {n} (g a b : Fin n) (ρ : Fin n → A) :
    realize R (arrowAt g a b) ρ ↔ FunctionCode R Z (ρ g) (ρ a) (ρ b) := by
  simp only [arrowAt,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R Z,
    realize_pairAt_any R Z,and_imp]
  exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨h₁,h₂,h₃⟩, fun h => ⟨h.total,h.entries,h.single⟩⟩

def Measure (K U : A) : Prop :=
  (R K U ∧ ∀ s, R s U → sub R s K ∧ ∃ x, R x s) ∧
  (∀ s, R s U → ∀ t, sub R t K → sub R s t → R t U) ∧
  (∀ s, R s U → ∀ t, R t U → ∃ z, R z U ∧ ∀ i, R i z ↔ R i K ∧ R i s ∧ R i t) ∧
  (∀ s, sub R s K → R s U ∨ ∃ t, R t U ∧ ∀ i, R i t ↔ R i K ∧ ¬ R i s) ∧
  (∀ x, R x K → ∃ t, R t U ∧ ∀ i, R i t ↔ R i K ∧ i≠x) ∧
  (∀ α, R α K → ∀ f, FunctionCode R Z f α U →
    ∃ s, R s U ∧ ∀ i, R i s ↔ R i K ∧ ∀ q, R q α → ∀ t, Edge R Z f q t → R i t)

theorem realize_measureAt_any {n} (k u : Fin n) (ρ : Fin n → A) :
    realize R (measureAt k u) ρ ↔ Measure R Z (ρ k) (ρ u) := by
  simp only [measureAt,KYGroundModel.UltrapowerSentence.properAt,
    KYGroundModel.UltrapowerSentence.upwardAt,KYGroundModel.UltrapowerSentence.intersectionAt,
    KYGroundModel.UltrapowerSentence.complementAt,KYGroundModel.UltrapowerSentence.coSingletonAt,
    KYGroundModel.UltrapowerSentence.completeAt,realize_boundedAll_any,realize_boundedEx_any,
    realize_traceAt_any,subsetAt,emptyAt,realize_arrowAt_any R Z,realize_pairMemAt_any R Z,
    Axioms.realize_all,Axioms.realize_imp,Axioms.realize_disj,realize,Measure,sub,Edge,and_imp]
  push Not
  rfl

variable (elementary : Elementary R S j)

include elementary in
theorem mem_map (a b : A) : S (j a) (j b) ↔ R a b :=
  elementary (.mem (0 : Fin 2) 1) (extend a (extend b Fin.elim0))

include elementary in
theorem subset_map (a b : A) : sub S (j a) (j b) ↔ sub R a b :=
  (realize_subAt S 0 1 (j ∘ (![a,b] : Fin 2 → A))).symm.trans
    ((elementary (InternalZF.subAt 0 1) ![a,b]).trans (realize_subAt R 0 1 _))

include elementary in
theorem edge_map (f a b : A) : Edge S Y (j f) (j a) (j b) ↔ Edge R Z f a b :=
  (realize_pairMemAt_any S Y 0 1 2 (j ∘ (![f,a,b] : Fin 3 → A))).symm.trans
    ((elementary (pairMemAt 0 1 2) ![f,a,b]).trans (realize_pairMemAt_any R Z 0 1 2 _))

include elementary in
theorem function_map (f a b : A) : FunctionCode S Y (j f) (j a) (j b) ↔ FunctionCode R Z f a b :=
  (realize_arrowAt_any S Y 0 1 2 (j ∘ (![f,a,b] : Fin 3 → A))).symm.trans
    ((elementary (arrowAt 0 1 2) ![f,a,b]).trans (realize_arrowAt_any R Z _ _ _ _))

include elementary in
theorem trace_map {n : ℕ} (k t : A) (φ : Formula (n+1)) (ρ : Fin n → A)
    (h : ∀ i, R i t ↔ R i k ∧ realize R φ (extend i ρ)) :
    ∀ i, S i (j t) ↔ S i (j k) ∧ realize S φ (extend i (j ∘ ρ)) := by
  let f : Fin (n+1) → Fin (n+3) := extend 0 (fun i => i.succ.succ.succ)
  let φ' : Formula (n+2) := traceAt 1 0 (relabel f φ)
  have envSrc (x : A) :
      extend x (extend t (extend k ρ)) ∘ f=extend x ρ := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have envTgt (x : B) :
      extend x (extend (j t) (extend (j k) (j ∘ ρ))) ∘ f=extend x (j ∘ ρ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hS : realize R φ' (extend t (extend k ρ)) := by
    apply (realize_traceAt_any R 1 0 (relabel f φ) (extend t (extend k ρ))).2
    intro i
    rw [realize_relabel,envSrc i]
    exact h i
  have hT := (elementary φ' (extend t (extend k ρ))).2 hS
  have envJ : j ∘ extend t (extend k ρ) = extend (j t) (extend (j k) (j ∘ ρ)) := by
    funext i
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) i
  rw [envJ] at hT
  have HT := (realize_traceAt_any S 1 0 (relabel f φ)
    (extend (j t) (extend (j k) (j ∘ ρ)))).1 hT
  intro i
  have hI := HT i
  rw [realize_relabel,envTgt i] at hI
  exact hI

/-- It suffices that the source owns the restrictions of the lift on the
set of subsets of K, with a model-owned graph read against the seed. This
does not assume the existence of a measure or even of its set of traces. -/
structure OwnedSeedTest (K : A) (σ : B) : Prop where
  exists_graph : ∃ g seed : A, ∀ a, sub R a K →
    (S σ (j a) ↔ ∃ y, Edge R Z g a y ∧ R seed y)

/-- An exact graph of the lift on the model's own subsets, and an actual
same-model code map for target values, discharge the test interface. -/
theorem ownedSeedTest_of_exact_graph (K : A) (σ : B) (ι : B → A)
    (mem : ∀ y, S σ (j y) ↔ R (ι σ) (ι (j y))) (g : A)
    (exactGraph : ∀ a y, Edge R Z g a y ↔ sub R a K ∧ y=ι (j a)) :
    OwnedSeedTest R Z S j K σ := by
  refine ⟨⟨g,ι σ,fun a ha => (mem a).trans ?_⟩⟩
  exact ⟨fun h => ⟨ι (j a),(exactGraph _ _).2 ⟨ha,rfl⟩,h⟩,
    fun ⟨y,hy,h⟩ => ((exactGraph a y).1 hy).2 ▸ h⟩

theorem seed_cut (K : A) (σ : B) (own : OwnedSeedTest R Z S j K σ) :
    ∃ U : A, ∀ a, R a U ↔ sub R a K ∧ S σ (j a) := by
  obtain ⟨g,seed,exactGraph⟩ := own.exists_graph
  let defn : InternalZF.Def R (fun a => ∃ y, Edge R Z g a y ∧ R seed y) :=
    ⟨2,.ex ((pairMemAt 2 1 0).and (.mem 3 0)),![g,seed],fun a => by
      simp only [realize,realize_pairMemAt_any R Z,Edge];rfl⟩
  let U := InternalZF.sep R Z (power R Z K) defn
  refine ⟨U,fun a => (mem_sep R Z _ defn a).trans ?_⟩
  exact ((mem_power R Z K a).and Iff.rfl).trans
    (and_congr_right fun ha => (exactGraph a ha).symm)

def intersectPredicate : Formula 3 := .and (.mem 0 1) (.mem 0 2)
def complementPredicate : Formula 2 := .not (.mem 0 1)
def coSingletonPredicate : Formula 2 := .not (.eq 0 1)
def completePredicate : Formula 3 :=
  boundedAll 1 (Axioms.all (Axioms.imp (pairMemAt 4 1 0) (.mem 2 0)))

theorem realize_completePredicate_here (α f i : A) :
    realize R completePredicate (extend i (![α,f] : Fin 2 → A)) ↔
      ∀ q, R q α → ∀ t, Edge R Z f q t → R i t := by
  simp only [completePredicate,realize_boundedAll_any,Axioms.realize_all,Axioms.realize_imp,
    realize_pairMemAt_any R Z,realize,Edge]
  rfl

include Z elementary in
theorem seed_trace {n : ℕ} (K U : A) (σ : B) (inside : S σ (j K))
    (eqU : ∀ a, R a U ↔ sub R a K ∧ S σ (j a))
    (φ : Formula (n+1)) (ρ : Fin n → A)
    (witness : realize S φ (extend σ (j ∘ ρ))) :
    ∃ a, R a U ∧ ∀ i, R i a ↔ R i K ∧ realize R φ (extend i ρ) := by
  obtain ⟨a,ha⟩ := sepExists R Z K (show InternalZF.Def R (fun i =>
    realize R φ (extend i ρ)) from ⟨n,φ,ρ,fun _ => Iff.rfl⟩)
  have hsub : sub R a K := fun i hi => ((ha i).1 hi).1
  have hm : S σ (j a) := (trace_map R S j elementary K a φ ρ ha σ).2 ⟨inside,witness⟩
  exact ⟨a,(eqU a).2 ⟨hsub,hm⟩,ha⟩

include Y elementary in
theorem seed_measure (K : A) (σ : B) (inside : S σ (j K))
    (different : ∀ a, R a K → σ≠j a)
    (smallImage : ∀ a, R a K → ∀ x, S x (j a) → ∃ b, R b a ∧ x=j b)
    (own : OwnedSeedTest R Z S j K σ) :
    ∃ U : A, Measure R Z K U ∧ ∀ a, R a U ↔ sub R a K ∧ S σ (j a) := by
  obtain ⟨U,eqU⟩ := seed_cut R Z S j K σ own
  have seedLarge (a : A) (h : R a U) := ((eqU a).1 h).2
  refine ⟨U,?_,eqU⟩
  unfold Measure
  refine ⟨⟨(eqU K).2 ⟨fun _ h => h,inside⟩,?_⟩,?_,?_,?_,?_,?_⟩
  · intro a ha
    have he : realize S (.ex (.mem (0 : Fin 2) 1)) (j ∘ (fun _ : Fin 1 => a)) :=
      ⟨σ,seedLarge a ha⟩
    have hr : realize R (.ex (.mem (0 : Fin 2) 1)) (fun _ : Fin 1 => a) :=
      (elementary (.ex (.mem (0 : Fin 2) 1)) (fun _ : Fin 1 => a)).1 he
    exact ⟨((eqU a).1 ha).1,hr⟩
  · intro a ha b hb hab
    exact (eqU b).2 ⟨hb,(subset_map R S j elementary a b).2 hab σ (seedLarge a ha)⟩
  · intro a ha b hb
    let ρ : Fin 2 → A := extend a (extend b Fin.elim0)
    have hσ : realize S intersectPredicate (extend σ (j ∘ ρ)) :=
      ⟨seedLarge a ha,seedLarge b hb⟩
    exact seed_trace R Z S j elementary K U σ inside eqU intersectPredicate ρ hσ
  · intro a ha
    by_cases hσ : S σ (j a)
    · exact .inl ((eqU a).2 ⟨ha,hσ⟩)
    · let ρ : Fin 1 → A := fun _ => a
      have hσ' : realize S complementPredicate (extend σ (j ∘ ρ)) := hσ
      exact .inr (seed_trace R Z S j elementary K U σ inside eqU complementPredicate ρ hσ')
  · intro a ha
    let ρ : Fin 1 → A := fun _ => a
    have hσ : realize S coSingletonPredicate (extend σ (j ∘ ρ)) := different a ha
    exact seed_trace R Z S j elementary K U σ inside eqU coSingletonPredicate ρ hσ
  · intro α hα f hf
    have hf' := (function_map R Z S Y j elementary f α U).2 hf
    have hCut : ∀ b : B, S b (j α) → ∀ c : B, Edge S Y (j f) b c → S σ c := by
      intro b hb c hc
      obtain ⟨b₀,hb₀,rfl⟩ := smallImage α hα b hb
      obtain ⟨c₀,hc₀,hf₀⟩ := hf.total b₀ hb₀
      have eq : c=j c₀ := hf'.single _ _ _ hc ((edge_map R Z S Y j elementary _ _ _).2 hf₀)
      exact eq.symm ▸ seedLarge c₀ hc₀
    have envMap : (j ∘ (![α,f] : Fin 2 → A)) = (![j α,j f] : Fin 2 → B) := by
      funext i
      fin_cases i <;> rfl
    have hTarget : realize S completePredicate (extend σ (![j α,j f] : Fin 2 → B)) :=
      (realize_completePredicate_here S Y (j α) (j f) σ).2 hCut
    have hTest : realize S completePredicate (extend σ (j ∘ (![α,f] : Fin 2 → A))) :=
      envMap.symm ▸ hTarget
    have hTrace : ∃ a, R a U ∧ ∀ i, R i a ↔ R i K ∧
        realize R completePredicate (extend i (![α,f] : Fin 2 → A)) :=
      seed_trace R Z S j elementary K U σ inside eqU completePredicate (![α,f] : Fin 2 → A) hTest
    obtain ⟨a,ha,hs⟩ := hTrace
    exact ⟨a,ha,fun i => (hs i).trans (Iff.rfl.and (realize_completePredicate_here R Z α f i))⟩

include Y elementary in
theorem seed_measure_pure (K : A) (σ : B) (inside : S σ (j K))
    (different : ∀ a, R a K → σ≠j a)
    (smallImage : ∀ a, R a K → ∀ x, S x (j a) → ∃ b, R b a ∧ x=j b)
    (own : OwnedSeedTest R Z S j K σ) :
    ∃ U : A, realize R (measureAt 0 1) (![K,U] : Fin 2 → A) := by
  obtain ⟨U,hU,_⟩ := seed_measure R Z S Y j elementary K σ inside different smallImage own
  exact ⟨U,(realize_measureAt_any R Z 0 1 ![K,U]).2 hU⟩

theorem proper_filter_of_measure_formula {n} (k u : Fin n) (ρ : Fin n → A) :
    realize R (measureAt k u) ρ → realize R (properUltrafilterAt k u) ρ := by
  simp only [measureAt,properUltrafilterAt,realize]
  rintro ⟨a,b,c,d,_,_⟩
  exact ⟨a,b,c,d⟩

include Y elementary in
theorem seed_properUltrafilter_pure (K : A) (σ : B) (inside : S σ (j K))
    (different : ∀ a, R a K → σ≠j a)
    (smallImage : ∀ a, R a K → ∀ x, S x (j a) → ∃ b, R b a ∧ x=j b)
    (own : OwnedSeedTest R Z S j K σ) :
    ∃ U : A, realize R (properUltrafilterAt 0 1) (![K,U] : Fin 2 → A) := by
  obtain ⟨U,hU⟩ := seed_measure_pure R Z S Y j elementary K σ inside different smallImage own
  exact ⟨U,proper_filter_of_measure_formula R 0 1 ![K,U] hU⟩

#print axioms seed_cut
#print axioms seed_measure_pure
end KaragilaYuan.SyntacticForcingModel.InternalSeed
