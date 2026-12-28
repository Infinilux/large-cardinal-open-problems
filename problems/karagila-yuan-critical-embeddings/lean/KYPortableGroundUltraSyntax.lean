import KYSyntacticInternalZF
import KYWBaseClosure

/-! Port the existing pure membership graph-substitution compiler to
any membership model of ZF. Pair lookups are internal model objects;
neither source transitivity nor external well-foundedness is used. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.WBaseClosure (Source substitute traceAt witnessAt traceF witnessF familyF)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 950000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def Reads {n} (s : Source n) (η : Fin n → A) (y : A) : Prop :=
  match s with
  | .direct i => y = η i
  | .apply i g => R (pair R M (η i) y) (η g)

private theorem query_old {n} (s : Source n) (y a : A) (η : Fin n → A) :
    realize R (s.up.up.query 1) (extend a (extend y η)) ↔ Reads R M s η y := by
  cases s <;> simp only [Reads,Source.up,Source.query,realize,realize_pairMemAt_any R M] <;> rfl

private theorem query_new {n} (s : Source n) (y a : A) (η : Fin n → A) :
    realize R (s.up.up.query 0) (extend a (extend y η)) ↔ Reads R M s η a := by
  cases s <;> simp only [Reads,Source.up,Source.query,realize,realize_pairMemAt_any R M] <;> rfl

theorem owned_substitute_correct {n m} (φ : Formula n) (ν : Fin n → Source m)
    (η : Fin m → A) (ρ : Fin n → A)
    (reads : ∀ i y, Reads R M (ν i) η y ↔ y = ρ i) :
    realize R (substitute φ ν) η ↔ realize R φ ρ := by
  induction φ generalizing m with
  | eq i j =>
    simp only [substitute,realize,query_old R M,query_new R M]
    change (∃ a b : A, Reads R M (ν i) η a ∧ Reads R M (ν j) η b ∧ a=b) ↔ _
    simp only [reads]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => ha ▸ hb ▸ h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | mem i j =>
    simp only [substitute,realize,query_old R M,query_new R M]
    change (∃ a b : A, Reads R M (ν i) η a ∧ Reads R M (ν j) η b ∧ R a b) ↔ _
    simp only [reads]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => ha ▸ hb ▸ h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | not φ ih => exact not_congr (ih ν η ρ reads)
  | and φ ψ ihφ ihψ => exact (ihφ ν η ρ reads).and (ihψ ν η ρ reads)
  | ex φ ih =>
    simp only [substitute,realize]
    apply exists_congr
    intro a
    apply ih
    intro i y
    refine Fin.cases Iff.rfl (fun j => ?_) i
    have he (s : Source m) : Reads R M s.up (extend a η) y ↔ Reads R M s η y := by
      cases s <;> rfl
    exact (he (ν j)).trans (reads j y)

theorem owned_traceAt_correct {n m} (φ : Formula n) (a : Fin m) (gs : Fin n → Fin m)
    (η : Fin m → A) (vs : Fin n → A)
    (graph : ∀ i y, R (pair R M (η a) y) (η (gs i)) ↔ y = vs i) :
    realize R (traceAt φ a gs) η ↔ realize R φ vs :=
  owned_substitute_correct R M φ _ η vs graph

theorem owned_witnessAt_correct {n m} (φ : Formula (n+1)) (a y : Fin m)
    (gs : Fin n → Fin m) (η : Fin m → A) (vs : Fin n → A)
    (graph : ∀ i z, R (pair R M (η a) z) (η (gs i)) ↔ z = vs i) :
    realize R (witnessAt φ a y gs) η ↔ realize R φ (extend (η y) vs) := by
  apply owned_substitute_correct R M
  intro i w
  exact Fin.cases Iff.rfl (fun j => graph j w) i

theorem owned_familyF_correct {n} (φ : Formula (n+1)) (a b default : A)
    (gs vs : Fin n → A) (graph : ∀ i y, R (pair R M a y) (gs i) ↔ y = vs i) :
    realize R (familyF φ) (extend (pair R M a b) (extend default gs)) ↔
      realize R φ (extend b vs) ∨ (¬ realize R (.ex φ) vs) ∧ b = default := by
  let η := extend b (extend a (extend (pair R M a b) (extend default gs)))
  have hw := owned_witnessAt_correct R M φ 1 0 (fun j => j.succ.succ.succ.succ) η vs graph
  have he := owned_traceAt_correct R M (.ex φ) 1 (fun j => j.succ.succ.succ.succ) η vs graph
  simp only [familyF,realize,Axioms.realize_disj,realize_pairAt_any R M]
  constructor
  · rintro ⟨a',b',hPair,h⟩
    change pair R M a b=pair R M a' b' at hPair
    obtain ⟨ea,eb⟩ := pair_inj R M hPair
    subst a'
    subst b'
    exact (or_congr hw ((not_congr he).and Iff.rfl)).1 h
  · intro h
    exact ⟨a,b,rfl,(or_congr hw ((not_congr he).and Iff.rfl)).2 h⟩

#print axioms owned_substitute_correct
#print axioms owned_familyF_correct
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

