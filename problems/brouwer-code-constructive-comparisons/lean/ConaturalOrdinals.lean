import ConstructiveOrdinal
import Mathlib.Data.Nat.Find
import Mathlib.Data.Bool.Basic

namespace BrouwerComparison

structure Conat where
  bits : ℕ → Bool
  decreasing : ∀ {i j : ℕ}, i ≤ j → bits j = true → bits i = true

theorem Conat.ext_bits {u v : Conat} (h : ∀ n, u.bits n = v.bits n) : u = v := by
  cases u; cases v
  cases funext h
  rfl

def underline (n : ℕ) : Conat where
  bits i := decide (i < n)
  decreasing hij h := decide_eq_true (Nat.lt_of_le_of_lt hij (of_decide_eq_true h))

theorem underline_true (n i : ℕ) : (underline n).bits i = true ↔ i < n := by
  simp [underline]

theorem underline_false (n i : ℕ) : (underline n).bits i = false ↔ n ≤ i := by
  simp [underline]

theorem underline_inj {m n : ℕ} (h : underline m = underline n) : m = n := by
  have he (i : ℕ) := congrArg (fun u : Conat => u.bits i) h
  rcases Nat.lt_trichotomy m n with hmn | hmn | hnm
  · have hf := (underline_false m m).mpr (Nat.le_refl _)
    have ht := (underline_true n m).mpr hmn
    exact False.elim (Bool.noConfusion (hf.symm.trans ((he m).trans ht)))
  · exact hmn
  · have ht := (underline_true m n).mpr hnm
    have hf := (underline_false n n).mpr (Nat.le_refl _)
    exact False.elim (Bool.noConfusion (ht.symm.trans ((he n).trans hf)))

def FiniteFiber (u : Conat) := {n : ℕ // underline n = u}

instance (u : Conat) : Subsingleton (FiniteFiber u) where
  allEq a b := Subtype.ext (underline_inj (a.2.trans b.2.symm))

def IsFinite (u : Conat) := Nonempty (FiniteFiber u)

theorem finite_of_zero {u : Conat} {n : ℕ} (h : u.bits n = false) : IsFinite u := by
  have hex : ∃ m, u.bits m = false := ⟨n,h⟩
  let m := Nat.find hex
  have hm : u.bits m = false := Nat.find_spec hex
  refine ⟨⟨m,Conat.ext_bits ?_⟩⟩
  intro i
  by_cases hi : i < m
  · have ht : u.bits i = true := by
      cases hb : u.bits i
      · exact False.elim (Nat.not_lt_of_ge (Nat.find_min' hex hb) hi)
      · rfl
    exact ((underline_true m i).mpr hi).trans ht.symm
  · have hmi : m ≤ i := Nat.le_of_not_gt hi
    have hf : u.bits i = false := by
      cases hb : u.bits i
      · rfl
      · exact False.elim (Bool.noConfusion (hm.symm.trans (u.decreasing hmi hb)))
    exact ((underline_false m i).mpr hmi).trans hf.symm

theorem bits_true_of_not_finite {u : Conat} (h : ¬ IsFinite u) (n : ℕ) : u.bits n = true := by
  cases hb : u.bits n
  · exact False.elim (h (finite_of_zero hb))
  · rfl

theorem zero_index_iff (u : Conat) : u.bits 0 = false ↔ u = underline 0 := by
  constructor
  · intro h
    apply Conat.ext_bits
    intro n
    have hf : u.bits n = false := by
      cases hn : u.bits n
      · rfl
      · exact False.elim (Bool.noConfusion (h.symm.trans (u.decreasing (Nat.zero_le n) hn)))
    exact hf.trans ((underline_false 0 n).mpr (Nat.zero_le n)).symm
  · intro h; rw [h]; rfl

def conLt (u v : Conat) : Prop := ∃ n, u = underline n ∧ v.bits n = true

theorem conLt_under (u : Conat) (n : ℕ) : conLt (underline n) u ↔ u.bits n = true := by
  constructor
  · rintro ⟨m,h,hm⟩
    rw [underline_inj h]; exact hm
  · exact fun h => ⟨n,rfl,h⟩

theorem conLt_trans {u v w : Conat} (h : conLt u v) (g : conLt v w) : conLt u w := by
  obtain ⟨n,rfl,hv⟩ := h
  obtain ⟨m,rfl,hw⟩ := g
  exact ⟨n,rfl,w.decreasing (Nat.le_of_lt ((underline_true m n).mp hv)) hw⟩

theorem conLt_wf : WellFounded conLt := by
  have hf (n : ℕ) : Acc conLt (underline n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      rintro u ⟨m,rfl,hm⟩
      exact ih m ((underline_true n m).mp hm)
  constructor
  intro u
  constructor
  rintro v ⟨n,rfl,_⟩
  exact hf n

def conOrd : COrd where
  Carrier := Conat
  lt := conLt
  trans := conLt_trans
  wf := conLt_wf
  ext u v h := by
    apply Conat.ext_bits
    intro n
    have hh := h (underline n)
    rw [conLt_under,conLt_under] at hh
    cases hu : u.bits n <;> cases hv : v.bits n <;> simp_all

/-- A standard natural number indexes the finite conatural, initially. -/
def natToCon : Sim natOrd conOrd where
  toFun := underline
  mono h := ⟨_,rfl,(underline_true _ _).mpr h⟩
  initial x z h := by
    obtain ⟨m,rfl,hm⟩ := h
    exact ⟨m,(underline_true _ _).mp hm,rfl⟩

/-- The actual extension of a family along the injective finite-conatural embedding. -/
abbrev Partial (A : ℕ → COrd) (u : Conat) :=
  (n : FiniteFiber u) → A n.val

def partialLt (A : ℕ → COrd) (u : Conat) (x y : Partial A u) : Prop :=
  ∃ n : FiniteFiber u, (A n.val).lt (x n) (y n)

def partialFrom (A : ℕ → COrd) {u : Conat} (n : FiniteFiber u) (x : A n.val) :
    Partial A u := fun m => (congrArg Subtype.val (Subsingleton.elim n m)) ▸ x

theorem partialFrom_eval (A : ℕ → COrd) {u : Conat} (n : FiniteFiber u) (x : A n.val) :
    partialFrom A n x n = x := rfl

theorem partial_evalFrom (A : ℕ → COrd) {u : Conat} (n : FiniteFiber u) (x : Partial A u) :
    partialFrom A n (x n) = x := by
  funext m
  cases Subsingleton.elim n m
  rfl

theorem partialLt_eval (A : ℕ → COrd) {u : Conat} (n : FiniteFiber u)
    (x y : Partial A u) : partialLt A u x y ↔ (A n.val).lt (x n) (y n) := by
  constructor
  · rintro ⟨m,hm⟩
    cases Subsingleton.elim n m
    exact hm
  · exact fun h => ⟨n,h⟩

def extendOrd (A : ℕ → COrd) (u : Conat) : COrd where
  Carrier := Partial A u
  lt := partialLt A u
  trans := by
    intro x y z h g
    obtain ⟨n,hn⟩ := h
    exact ⟨n,(A n.val).trans hn ((partialLt_eval A n y z).mp g)⟩
  wf := by
    constructor
    intro x
    constructor
    intro y hy
    obtain ⟨n,hn⟩ := hy
    have hw : WellFounded (partialLt A u) :=
      Subrelation.wf
        (fun h => (partialLt_eval A n _ _).mp h) (InvImage.wf (fun x : Partial A u => x n) (A n.val).wf)
    exact hw.apply y
  ext := by
    intro x y h
    funext n
    apply (A n.val).ext
    intro z
    have hh := h (partialFrom A n z)
    rw [partialLt_eval A n,partialLt_eval A n,partialFrom_eval] at hh
    exact hh

def finiteToExtend (A : ℕ → COrd) (n : ℕ) : Sim (A n) (extendOrd A (underline n)) where
  toFun x := partialFrom A ⟨n,rfl⟩ x
  mono h := (partialLt_eval A (⟨n,rfl⟩ : FiniteFiber (underline n)) _ _).mpr h
  initial x z h := by
    let i : FiniteFiber (underline n) := ⟨n,rfl⟩
    have hh := (partialLt_eval A i _ _).mp h
    exact ⟨z i,hh,partial_evalFrom A i z⟩

theorem finiteToExtend_surj (A : ℕ → COrd) (n : ℕ) :
    Function.Surjective (finiteToExtend A n) :=
  fun x => ⟨x ⟨n,rfl⟩,partial_evalFrom A ⟨n,rfl⟩ x⟩

/-- The original limited principle of omniscience for arbitrary binary sequences. -/
def LPO : Prop := ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ (∀ n, α n = false)

def prefixFalse (α : ℕ → Bool) : ℕ → Bool
| 0 => !(α 0)
| n+1 => prefixFalse α n && !(α (n+1))

theorem bool_not_true (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> simp

theorem prefixFalse_true (α : ℕ → Bool) (n : ℕ) :
    prefixFalse α n = true ↔ ∀ i ≤ n, α i = false := by
  induction n with
  | zero => simp [prefixFalse]
  | succ n ih =>
    simp only [prefixFalse, Bool.and_eq_true, bool_not_true, ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact h i (Nat.le_of_lt_succ hi)
      · exact g
    · intro h
      exact ⟨fun i hi => h i (Nat.le_trans hi (Nat.le_succ _)), h _ (Nat.le_refl _)⟩

theorem prefixFalse_false (α : ℕ → Bool) (n : ℕ) (h : prefixFalse α n = false) :
    ∃ i ≤ n, α i = true := by
  induction n with
  | zero =>
    exact ⟨0,Nat.le_refl _,by simpa [prefixFalse] using h⟩
  | succ n ih =>
    cases hn : α (n+1)
    · have hp : prefixFalse α n = false := by simpa [prefixFalse,hn] using h
      obtain ⟨i,hi,ha⟩ := ih hp
      exact ⟨i,Nat.le_trans hi (Nat.le_succ _),ha⟩
    · exact ⟨n+1,Nat.le_refl _,hn⟩

def prefixConat (α : ℕ → Bool) : Conat :=
  ⟨prefixFalse α, fun hij h => (prefixFalse_true α _).mpr
      fun k hk => (prefixFalse_true α _).mp h k (Nat.le_trans hk hij)⟩

theorem lpo_of_finite_cases (h : ∀ u : Conat, IsFinite u ∨ ¬ IsFinite u) : LPO := by
  intro α
  rcases h (prefixConat α) with ⟨⟨n,hn⟩⟩ | hy
  · left
    have hx : prefixFalse α n = false := by
      change (prefixConat α).bits n = false
      rw [← hn]
      exact (underline_false n n).mpr (Nat.le_refl _)
    obtain ⟨i,_,hi⟩ := prefixFalse_false α n hx
    exact ⟨i,hi⟩
  · right
    intro n
    exact (prefixFalse_true α n).mp (bits_true_of_not_finite hy n) n (Nat.le_refl _)

end BrouwerComparison
