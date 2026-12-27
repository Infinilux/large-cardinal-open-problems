import KYQ42HenkinStructural
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Countable.Basic

/-! A compliant finite-context Henkin chain. Every query is decided,
and each accepted existential receives a fresh variable witness.
No truth or model existence is assumed. -/
namespace KYGroundModel.Q42Henkin

open KaragilaYuan.InternalLos
open Q42Deduction
open scoped Classical

set_option maxHeartbeats 1100000
set_option Elab.async false
set_option linter.style.haveILetI false

def forward {n m : ℕ} (h : n ≤ m) (i : Fin n) : Fin m :=
  ⟨m-n+i.val, by omega⟩

theorem forward_refl {n : ℕ} : forward (n:=n) le_rfl = id := by
  funext i
  apply Fin.ext
  simp [forward]

theorem forward_comp {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    forward h₂ ∘ forward h₁ = forward (h₁.trans h₂) := by
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,forward]
  omega

theorem forward_step {n m} (h : n ≤ m) :
    forward (n:=n) (m:=m+1) (h.trans (Nat.le_succ _)) = Fin.succ ∘ forward h := by
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,forward,Fin.val_succ]
  omega

structure HenkinStep (T : Set (Formula 0)) {n : ℕ} (Γ : List (Formula n)) (φ : Formula n) where
  next : List (Formula (n+1))
  consistent : ContextConsistent T next
  contains : ∀ ψ ∈ Γ, weaken ψ ∈ next
  decides :
    (weaken φ ∈ next ∧ ∀ body : Formula (n+1), φ = .ex body → body ∈ next) ∨
      weaken (.not φ) ∈ next

theorem exists_henkinStep {T : Set (Formula 0)} {n} {Γ : List (Formula n)}
    (hΓ : ContextConsistent T Γ) (φ : Formula n) : Nonempty (HenkinStep T Γ φ) := by
  rcases decide_consistent hΓ φ with h|h
  · by_cases hex : ∃ body : Formula (n+1), φ = .ex body
    · obtain ⟨body,rfl⟩ := hex
      let Δ := body :: ((Formula.ex body :: Γ).map weaken)
      refine ⟨⟨Δ,fresh_witness_consistent h (Derives.assume _ List.mem_cons_self),?_,.inl ⟨?_,?_⟩⟩⟩
      · intro ψ hψ
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ψ,List.mem_cons_of_mem _ hψ,rfl⟩)
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
      · intro p hp
        cases hp
        exact List.mem_cons_self
    · let Δ := (φ :: Γ).map weaken
      exact ⟨⟨Δ,fresh_variable_consistent h,fun ψ hψ =>
        List.mem_map.mpr ⟨ψ,List.mem_cons_of_mem _ hψ,rfl⟩,
        .inl ⟨List.mem_map.mpr ⟨φ,List.mem_cons_self,rfl⟩,fun body he => (hex ⟨body,he⟩).elim⟩⟩⟩
  · let Δ := ((Formula.not φ) :: Γ).map weaken
    exact ⟨⟨Δ,fresh_variable_consistent h,fun ψ hψ =>
      List.mem_map.mpr ⟨ψ,List.mem_cons_of_mem _ hψ,rfl⟩,
      .inr (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)⟩⟩

private def formulaCode : {n : ℕ} → Formula n → ℕ
  | _, .eq i j => Nat.pair 0 (Nat.pair i.val j.val)
  | _, .mem i j => Nat.pair 1 (Nat.pair i.val j.val)
  | _, .not φ => Nat.pair 2 (formulaCode φ)
  | _, .and φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | _, .ex φ => Nat.pair 4 (formulaCode φ)

private theorem formulaCode_injective {n : ℕ} : Function.Injective (@formulaCode n) := by
  intro φ
  induction φ with
  | eq i j =>
    rintro (⟨i',j'⟩|_|_|_|_) <;>
      simp [formulaCode,Nat.pair_eq_pair,Fin.val_inj]
  | mem i j =>
    intro ψ
    cases ψ <;> simp [formulaCode,Nat.pair_eq_pair,Fin.val_inj]
  | not φ ih =>
    intro ψ
    cases ψ <;> simp [formulaCode,Nat.pair_eq_pair]
    exact fun h => ih h
  | and φ ψ ihφ ihψ =>
    intro χ
    cases χ <;> simp [formulaCode,Nat.pair_eq_pair]
    exact fun h₁ h₂ => ⟨ihφ h₁,ihψ h₂⟩
  | ex φ ih =>
    intro ψ
    cases ψ <;> simp [formulaCode,Nat.pair_eq_pair]
    exact fun h => ih h

private instance formulaCountable (n : ℕ) : Countable (Formula n) :=
  formulaCode_injective.countable

private noncomputable def enumerate : ℕ → (Σ n : ℕ, Formula n) := by
  letI : Nonempty (Σ n : ℕ, Formula n) := ⟨⟨0,falseAt 0⟩⟩
  exact (exists_surjective_nat (Σ n : ℕ, Formula n)).choose

private theorem enumerate_surjective : Function.Surjective enumerate := by
  letI : Nonempty (Σ n : ℕ, Formula n) := ⟨⟨0,falseAt 0⟩⟩
  exact (exists_surjective_nat (Σ n : ℕ, Formula n)).choose_spec

private noncomputable def queryFrom (m : ℕ) (q : Σ n : ℕ, Formula n) : Formula m :=
  if h : q.1 ≤ m then rename (forward h) q.2 else falseAt m

noncomputable def query (m : ℕ) : Formula m :=
  queryFrom m (enumerate (Nat.unpair m).1)

theorem query_fair {n : ℕ} (φ : Formula n) : ∃ m, ∃ h : n ≤ m, query m = rename (forward h) φ := by
  obtain ⟨i,hi⟩ := enumerate_surjective (Sigma.mk n φ)
  let m := Nat.pair i n
  have hnm : n ≤ m := Nat.right_le_pair i n
  refine ⟨m,hnm,?_⟩
  have e : (Nat.unpair m).1 = i := by simp only [m,Nat.unpair_pair]
  rw [query,e,hi]
  exact dite_eq_left hnm

noncomputable def state (T : Set (Formula 0)) (hc : SyntacticallyConsistent T) :
    ∀ n : ℕ, { Γ : List (Formula n) // ContextConsistent T Γ }
  | 0 => ⟨[],hc⟩
  | n+1 =>
    let last := state T hc n
    let s := Classical.choice (exists_henkinStep last.property (query n))
    ⟨s.next,s.consistent⟩

noncomputable abbrev stage (T : Set (Formula 0)) (hc : SyntacticallyConsistent T) (n : ℕ) :=
  (state T hc n).val

theorem stage_consistent (T : Set (Formula 0)) (hc : SyntacticallyConsistent T) (n : ℕ) :
    ContextConsistent T (stage T hc n) :=
  (state T hc n).property

theorem stage_contains (T : Set (Formula 0)) (hc : SyntacticallyConsistent T)
    {n} {φ : Formula n} (hφ : φ ∈ stage T hc n) :
    weaken φ ∈ stage T hc (n+1) :=
  (Classical.choice (exists_henkinStep (state T hc n).property (query n))).contains _ hφ

theorem stage_decides (T : Set (Formula 0)) (hc : SyntacticallyConsistent T) (n : ℕ) :
    (weaken (query n) ∈ stage T hc (n+1) ∧
      ∀ body : Formula (n+1), query n = .ex body → body ∈ stage T hc (n+1)) ∨
      weaken (.not (query n)) ∈ stage T hc (n+1) :=
  (Classical.choice (exists_henkinStep (state T hc n).property (query n))).decides

theorem stage_transport {T : Set (Formula 0)} (hc : SyntacticallyConsistent T)
    {n m} (h : n ≤ m) {φ : Formula n} (d : Derives T (stage T hc n) φ) :
    Derives T (stage T hc m) (rename (forward h) φ) := by
  induction h with
  | refl =>
    rw [forward_refl,rename_id]
    exact d
  | @step m h ih =>
    rw [forward_step h,← rename_comp]
    exact derives_context_mono (derives_rename ih Fin.succ) (by
      intro θ hθ
      obtain ⟨ψ,hψ,rfl⟩ := List.mem_map.mp hθ
      exact stage_contains T hc hψ)

#print axioms exists_henkinStep
#print axioms query_fair
#print axioms stage_transport

end KYGroundModel.Q42Henkin
