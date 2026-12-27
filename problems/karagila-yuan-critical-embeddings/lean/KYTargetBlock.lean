import KYTarskiAssignmentBook

/-! Quantifier blocks for the pure target sentence. Bound variables
occupy slots 0,...,k-1; old free variables are shifted by k. -/

namespace KYGroundModel.TargetBlock

open GroundDischarge GroundHS KaragilaYuan.InternalLos

universe u
variable {P : Type u} (C : CodedGround P)

def existBlock : (k : ℕ) → {n : ℕ} → Formula (n+k) → Formula n
  | 0, _, f => f
  | k+1, _, f => existBlock k (.ex f)

def appendEnv {A : Type u} : (k : ℕ) → {n : ℕ} →
    (Fin k → A) → (Fin n → A) → Fin (n+k) → A
  | 0, _, _, ρ => ρ
  | k+1, _, ν, ρ => extend (ν 0) (appendEnv k (fun i => ν i.succ) ρ)

def oldSlot : (k : ℕ) → {n : ℕ} → Fin n → Fin (n+k)
  | 0, _, i => i
  | k+1, _, i => (oldSlot k i).succ

def newSlot {n k} (i : Fin k) : Fin (n+k) := ⟨i.val,i.isLt.trans_le (Nat.le_add_left k n)⟩

theorem appendEnv_old {A : Type u} {k n} (ν : Fin k → A) (ρ : Fin n → A) (i : Fin n) :
    appendEnv k ν ρ (oldSlot k i) = ρ i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (fun j => ν j.succ)

theorem appendEnv_new {A : Type u} {k n} (ν : Fin k → A) (ρ : Fin n → A) (i : Fin k) :
    appendEnv k ν ρ (newSlot (n:=n) i) = ν i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases rfl (fun j => ?_) i
    exact ih (fun l => ν l.succ) j

theorem realize_existBlock {n k} (f : Formula (n+k)) (ρ : Fin n → GroundType C) :
    realize GroundMem (existBlock k f) ρ ↔
      ∃ ν : Fin k → GroundType C, realize GroundMem f (appendEnv k ν ρ) := by
  induction k with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [existBlock,ih]
    change (∃ ν : Fin k → GroundType C, ∃ x : GroundType C,
      realize GroundMem f (extend x (appendEnv k ν ρ))) ↔ _
    constructor
    · rintro ⟨ν,x,h⟩
      exact ⟨extend x ν,h⟩
    · rintro ⟨ν,h⟩
      exact ⟨fun i => ν i.succ,ν 0,h⟩

end KYGroundModel.TargetBlock
