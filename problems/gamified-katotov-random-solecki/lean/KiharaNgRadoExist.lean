import KiharaNgProblem5
import Mathlib.Data.Nat.Bitwise

namespace KiharaNg

/-- Finite prescribed low bits with one extra high bit. -/
def packBits : ℕ → (ℕ→Bool) → ℕ
  | 0, _ => 1
  | n+1, p => Nat.bit (p 0) (packBits n (fun i => p (i+1)))

theorem packBits_large (n : ℕ) (p : ℕ→Bool) :
    2^n ≤ packBits n p := by
  induction n generalizing p with
  | zero => simp [packBits]
  | succ n ih =>
      rw [packBits,Nat.bit_val,Nat.pow_succ]
      have h := ih (fun i => p (i+1))
      omega

theorem packBits_test (n : ℕ) (p : ℕ→Bool) (i : ℕ) (hi : i<n) :
    (packBits n p).testBit i = p i := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => simp [packBits]
      | succ i =>
          rw [packBits,Nat.testBit_bit_succ,ih _ _ (by omega)]

/-- The usual binary graph: the bit of the larger vertex in the position
of the smaller vertex determines adjacency. -/
def binaryRado : SimpleGraph ℕ where
  Adj a b := a≠b ∧ (max a b).testBit (min a b) = true
  symm := by constructor; intro a b h; exact ⟨h.1.symm,by simpa [max_comm b a,min_comm b a] using h.2⟩
  loopless := by constructor; intro a; simp

theorem binaryRado_extension : Rado binaryRado := by
  classical
  intro S p
  let n := S.sup id + 1
  let v := packBits n (fun i => decide (p i))
  have hn : ∀ i∈S, i<n := by
    intro i hi
    have he := Finset.le_sup (f:=id) hi
    change i ≤ S.sup id at he
    exact Nat.lt_succ_of_le he
  have hv : n < v := Nat.lt_two_pow_self.trans_le (packBits_large _ _)
  refine ⟨v,fun h => Nat.lt_asymm hv (hn v h),?_⟩
  intro u hu
  have huv := (hn u hu).trans hv
  have hb : v.testBit u = decide (p u) := packBits_test _ _ _ (hn u hu)
  change (v≠u ∧ (max v u).testBit (min v u)=true) ↔ p u
  rw [max_eq_left huv.le,min_eq_right huv.le,hb]
  simp [Ne.symm huv.ne]

/-- Nonvacuous concrete instance in the literal natural-number alphabet. -/
theorem problem5_concrete :
    Rado binaryRado ∧
    GameReduce (randomIdeal binaryRado binaryRado_extension) soleckiNat ∧
    ¬ GameReduce soleckiNat (randomIdeal binaryRado binaryRado_extension) :=
  ⟨binaryRado_extension,problem5 binaryRado binaryRado_extension⟩

end KiharaNg

#print axioms KiharaNg.problem5_concrete
