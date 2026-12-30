import ActualTraceQuotient

namespace TraceIdeal
open IdealHierarchy
open TraceQuotient
open Chromatic (Unbounded Increasing)

-- Base forcing P(omega)/Fin with explicit positive representatives.
abbrev FinCondition := {P : Pred Nat // Unbounded P}

def FinLe (x y : FinCondition) : Prop := BaseLe x.val y.val

theorem finLe_refl (x : FinCondition) : FinLe x x :=
  ⟨0,fun _ _ h => h⟩

theorem finLe_trans {x y z : FinCondition} (h : FinLe x y) (h' : FinLe y z) :
    FinLe x z :=
  eventually_mono (eventually_inter h h') (fun _ hh hp => hh.2 (hh.1 hp))

theorem fin_chain (a : Nat → FinCondition) (h : ∀ i, FinLe (a (i+1)) (a i)) :
    ∀ i j, i ≤ j → FinLe (a j) (a i) := by
  intro i j hij
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i; exact finLe_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact finLe_refl _
    · exact finLe_trans (h j) (ih (by omega))

theorem finite_eventual (P : Nat → Pred Nat) (k : Nat)
    (h : ∀ j ≤ k, Eventually (P j)) :
    Eventually (fun n => ∀ j ≤ k, P j n) := by
  induction k with
  | zero =>
    obtain ⟨N,hN⟩ := h 0 (by omega)
    refine ⟨N,fun n hn j hj => ?_⟩
    have he : j = 0 := by omega
    rw [he]
    exact hN n hn
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨M,hM⟩ := h (k+1) (by omega)
    refine ⟨max N M,fun n hn j hj => ?_⟩
    by_cases he : j = k+1
    · subst j; exact hM n (by omega)
    · exact hN n (by omega) j (by omega)

def finiteMeet (a : Nat → FinCondition) (k : Nat) : Pred Nat :=
  fun n => ∀ j ≤ k, (a j).val n

theorem finiteMeet_unbounded (a : Nat → FinCondition) (h : ∀ i, FinLe (a (i+1)) (a i))
    (k : Nat) : Unbounded (finiteMeet a k) := by
  have htail := finite_eventual (fun j n => (a k).val n → (a j).val n) k
    (fun j hj => fin_chain a h j k hj)
  obtain ⟨N,hN⟩ := htail
  intro n
  obtain ⟨m,hm,hmP⟩ := (a k).property (max n N)
  exact ⟨m,by omega,fun j hj => hN m (by omega) j hj hmP⟩

noncomputable def chooseDiagonal (a : Nat → FinCondition)
    (h : ∀ i, FinLe (a (i+1)) (a i)) (n lo : Nat) : Nat :=
  Classical.choose (finiteMeet_unbounded a h n lo)

noncomputable def diagonalPoints (a : Nat → FinCondition)
    (h : ∀ i, FinLe (a (i+1)) (a i)) : Nat → Nat :=
  Nat.rec (chooseDiagonal a h 0 0) (fun n x => chooseDiagonal a h (n+1) (x+1))

theorem chooseDiagonal_spec (a : Nat → FinCondition)
    (h : ∀ i, FinLe (a (i+1)) (a i)) (n lo : Nat) :
    lo ≤ chooseDiagonal a h n lo ∧ finiteMeet a n (chooseDiagonal a h n lo) :=
  Classical.choose_spec (finiteMeet_unbounded a h n lo)

theorem diagonalPoints_inc (a : Nat → FinCondition) (h : ∀ i, FinLe (a (i+1)) (a i)) :
    Increasing (diagonalPoints a h) :=
  Chromatic.increasing_of_steps (fun n =>
    Nat.lt_of_succ_le (chooseDiagonal_spec a h (n+1) (diagonalPoints a h n+1)).1)

theorem diagonalPoints_mem (a : Nat → FinCondition) (h : ∀ i, FinLe (a (i+1)) (a i))
    (n : Nat) : finiteMeet a n (diagonalPoints a h n) := by
  cases n with
  | zero => exact (chooseDiagonal_spec a h 0 0).2
  | succ n => exact (chooseDiagonal_spec a h (n+1) (diagonalPoints a h n+1)).2

-- The base forcing is countably closed, directly by the diagonal subset.
theorem fin_forcing_countably_closed (a : Nat → FinCondition) (h : ∀ i, FinLe (a (i+1)) (a i)) :
    ∃ q : FinCondition, ∀ j, FinLe q (a j) := by
  let d := diagonalPoints a h
  let P : Pred Nat := fun m => ∃ n, d n = m
  have hd := diagonalPoints_inc a h
  have hp : Unbounded P := fun n => ⟨d n,Chromatic.increasing_ge hd n,n,rfl⟩
  refine ⟨⟨P,hp⟩,fun j => ⟨d j,fun m hm hmP => ?_⟩⟩
  obtain ⟨n,hn⟩ := hmP
  have hnj : j ≤ n := by
    apply Classical.byContradiction
    intro hh
    have hlt : d n < d j := hd n j (by omega)
    omega
  rw [← hn]
  exact diagonalPoints_mem a h n j hnj

-- A forcing-name decision interface: every individual bit can be
-- decided densely, decisions persist under stronger conditions. The
-- theorem below is the exact countable-closure decision argument,
-- independently of a particular construction of forcing names.
structure ClosurePoset (P : Type) where
  le : P → P → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r
  closed : ∀ a : Nat → P, (∀ n, le (a (n+1)) (a n)) → ∃ q, ∀ n, le q (a n)

def finClosurePoset : ClosurePoset FinCondition where
  le := FinLe
  refl := finLe_refl
  trans := finLe_trans
  closed := fin_forcing_countably_closed

structure BitDecisions {P : Type} (O : ClosurePoset P) where
  decides : P → Nat → Bool → Prop
  dense : ∀ p n, ∃ q, O.le q p ∧ ∃ b, decides q n b
  persistent : ∀ {p q n b}, O.le q p → decides p n b → decides q n b

noncomputable def decideStep {P : Type} {O : ClosurePoset P} (D : BitDecisions O)
    (p : P) (n : Nat) : P := Classical.choose (D.dense p n)

theorem decideStep_spec {P : Type} {O : ClosurePoset P} (D : BitDecisions O)
    (p : P) (n : Nat) : O.le (decideStep D p n) p ∧ ∃ b, D.decides (decideStep D p n) n b :=
  Classical.choose_spec (D.dense p n)

theorem decide_all_bits {P : Type} (O : ClosurePoset P) (D : BitDecisions O) (p : P) :
    ∃ q, O.le q p ∧ ∃ r : Nat → Bool, ∀ n, D.decides q n (r n) := by
  let a : Nat → P := Nat.rec (decideStep D p 0) (fun n prev => decideStep D prev (n+1))
  have ha : ∀ n, O.le (a (n+1)) (a n) := fun n => (decideStep_spec D (a n) (n+1)).1
  obtain ⟨q,hq⟩ := O.closed a ha
  have hm : ∀ n, ∃ b, D.decides (a n) n b := by
    intro n
    cases n with
    | zero => exact (decideStep_spec D p 0).2
    | succ n => exact (decideStep_spec D (a n) (n+1)).2
  exact ⟨q,O.trans (hq 0) (decideStep_spec D p 0).1,
    fun n => Classical.choose (hm n),fun n =>
      D.persistent (hq n) (Classical.choose_spec (hm n))⟩

theorem fin_decides_all_bits (D : BitDecisions finClosurePoset) (p : FinCondition) :
    ∃ q, FinLe q p ∧ ∃ r : Nat → Bool, ∀ n, D.decides q n (r n) :=
  decide_all_bits finClosurePoset D p

-- A countable sequence of subsets of omega is coded by a single subset
-- of omega using the earlier explicit bijective pair coding.
noncomputable def codeSequence (a : Nat → Pred Nat) : Pred Nat :=
  fun n => a (pairDecode n).1 (pairDecode n).2

def decodeSequence (r : Pred Nat) : Nat → Pred Nat :=
  fun i j => r (pairCode (i,j))

theorem decode_code_sequence (a : Nat → Pred Nat) :
    decodeSequence (codeSequence a) = a := by
  funext i j
  simp [decodeSequence,codeSequence,decode_code]

theorem code_decode_sequence (r : Pred Nat) :
    codeSequence (decodeSequence r) = r := by
  funext n
  have he : ((pairDecode n).1,(pairDecode n).2) = pairDecode n := Prod.eta _
  change r (pairCode ((pairDecode n).1,(pairDecode n).2)) = r n
  rw [he,code_decode]

#print axioms fin_forcing_countably_closed
#print axioms fin_decides_all_bits
#print axioms decode_code_sequence
end TraceIdeal
