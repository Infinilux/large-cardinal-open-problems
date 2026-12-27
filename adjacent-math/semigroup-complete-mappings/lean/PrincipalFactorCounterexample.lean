import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Equiv.Option

/-! Failure of the converse of the principal-factor criterion for infinite
semigroups, witnessed by ℤ × C₂. -/
namespace PrincipalFactorCounterexample

@[ext] structure ChainElt where
  lev : Int
  bit : Bool

@[simp] theorem xor_self (b : Bool) : xor b b = false := by cases b <;> rfl
@[simp] theorem xor_false_left (b : Bool) : xor false b = b := by cases b <;> rfl
@[simp] theorem xor_false_right (b : Bool) : xor b false = b := by cases b <;> rfl
theorem bit_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem bit_comm (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
@[simp] theorem xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  rw [bit_assoc, xor_self, xor_false_right]

instance : CommSemigroup ChainElt where
  mul x y := ⟨min x.lev y.lev, xor x.bit y.bit⟩
  mul_assoc a b c := by
    exact ChainElt.ext (min_assoc a.lev b.lev c.lev) (bit_assoc a.bit b.bit c.bit)
  mul_comm a b := by
    exact ChainElt.ext (min_comm a.lev b.lev) (bit_comm a.bit b.bit)

@[simp] theorem mul_lev (x y : ChainElt) : (x * y).lev = min x.lev y.lev := rfl
@[simp] theorem mul_bit (x y : ChainElt) : (x * y).bit = xor x.bit y.bit := rfl

def intBit (b : Bool) : Int := if b then 1 else 0
def parity (n : Int) : Bool := decide (n % 2 = 1)

theorem parity_succ (n : Int) : parity (n + 1) = !parity n := by
  unfold parity
  by_cases h : n % 2 = 1
  · have h' : (n + 1) % 2 ≠ 1 := by omega
    simp [h,h']
  · have h' : (n + 1) % 2 = 1 := by omega
    simp [h,h']

theorem parity_pred (n : Int) : parity (n - 1) = !parity n := by
  have h := parity_succ (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  calc parity (n - 1) = !!parity (n - 1) := by simp
    _ = !parity n := by rw [h]

def alpha (x : ChainElt) : ChainElt := ⟨x.lev + 1 + intBit x.bit, parity x.lev⟩
def invAlpha (y : ChainElt) : ChainElt :=
  let b := if parity (y.lev - 1) = y.bit then false else true
  ⟨y.lev - 1 - intBit b,b⟩

def permutation : ChainElt ≃ ChainElt where
  toFun := alpha
  invFun := invAlpha
  left_inv x := by
    rcases x with ⟨n,b⟩
    cases b
    · simp [alpha,invAlpha,intBit]
    · have e : n + 1 + intBit true - 1 = n + 1 := by simp [intBit]
      simp only [alpha,invAlpha,e,parity_succ]
      cases parity n <;> simp [intBit]
  right_inv y := by
    rcases y with ⟨n,b⟩
    by_cases h : parity (n - 1) = b
    · simp [alpha,invAlpha,h,intBit]
    · have h' : parity (n - 1) = !b := by
        cases hv : parity (n - 1) <;> cases b <;> simp_all
      simp [alpha,invAlpha,h,intBit,parity_pred (n - 1)]
      exact h' 

def productPermutation : ChainElt ≃ ChainElt where
  toFun x := ⟨x.lev,xor x.bit (parity x.lev)⟩
  invFun x := ⟨x.lev,xor x.bit (parity x.lev)⟩
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp

theorem completeMapping :
    Function.Bijective alpha ∧ Function.Bijective (fun x => x * alpha x) := by
  refine ⟨permutation.bijective, ?_⟩
  convert productPermutation.bijective using 1
  funext x
  have he : x.lev ≤ x.lev + 1 + intBit x.bit := by
    cases x.bit
    · simp [intBit]
    · change x.lev ≤ x.lev + 1 + 1
      omega
  exact ChainElt.ext (min_eq_left he) rfl

/-- The ordinary two-sided inverse semigroup property. -/
theorem inverseSemigroup : ∀ x : ChainElt, ∃! y, x * y * x = x ∧ y * x * y = y := by
  intro x
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · exact ChainElt.ext (by simp) (by simp)
  · exact ChainElt.ext (by simp) (by simp)
  · intro y hy
    apply ChainElt.ext
    · have e₁ := congrArg ChainElt.lev hy.1
      have e₂ := congrArg ChainElt.lev hy.2
      simp only [mul_lev] at e₁ e₂
      have h₁ : x.lev ≤ y.lev := e₁ ▸ (min_le_left _ _).trans (min_le_right _ _)
      have h₂ : y.lev ≤ x.lev := e₂ ▸ (min_le_left _ _).trans (min_le_right _ _)
      exact le_antisymm h₂ h₁
    · have e₁ := congrArg ChainElt.bit hy.1
      simp only [mul_bit, bit_comm x.bit y.bit, xor_cancel] at e₁
      exact e₁

def principalIdeal (x : ChainElt) : Set ChainElt :=
  {z | ∃ a b : ChainElt, z = a * x * b}

theorem idealIsDownset (x z : ChainElt) : z ∈ principalIdeal x ↔ z.lev ≤ x.lev := by
  constructor
  · rintro ⟨a,b,he⟩
    rw [he, mul_lev]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · intro h
    refine ⟨⟨z.lev, xor z.bit x.bit⟩, ⟨z.lev,false⟩, ?_⟩
    exact ChainElt.ext (by simp [min_eq_left h]) (by simp)

theorem sameJClass (x y : ChainElt) : principalIdeal x = principalIdeal y ↔ x.lev = y.lev := by
  constructor
  · intro h
    have hx := (idealIsDownset x x).mpr (le_refl _)
    have hy := (idealIsDownset y y).mpr (le_refl _)
    exact le_antisymm ((idealIsDownset y x).mp (h ▸ hx)) ((idealIsDownset x y).mp (h.symm ▸ hy))
  · intro he
    ext z
    rw [idealIsDownset,idealIsDownset,he]

abbrev Level (n : Int) := {x : ChainElt // x.lev = n}
abbrev PrincipalFactor (n : Int) := Option (Level n)

/-- Elements on this level multiply within it; adjoining zero gives its
principal factor. -/
def multiplyFactor (n : Int) : PrincipalFactor n → PrincipalFactor n → PrincipalFactor n
  | some x, some y => some ⟨x.val * y.val, by simp [x.property,y.property]⟩
  | _, _ => none

def mulZeroBool : Option Bool → Option Bool → Option Bool
  | some a, some b => some (xor a b)
  | _, _ => none

def factorEquiv (n : Int) : PrincipalFactor n ≃ Option Bool :=
  Equiv.optionCongr {
    toFun x := x.val.bit
    invFun b := ⟨⟨n,b⟩,rfl⟩
    left_inv := by rintro ⟨⟨m,b⟩,rfl⟩; rfl
    right_inv _ := rfl }

theorem factorEquiv_mul (n : Int) (x y : PrincipalFactor n) :
    factorEquiv n (multiplyFactor n x y) = mulZeroBool (factorEquiv n x) (factorEquiv n y) := by
  cases x <;> cases y <;> rfl

private theorem optionCases (b : Option Bool) : b = none ∨ b = some false ∨ b = some true := by
  cases b with
  | none => exact Or.inl rfl
  | some b => cases b <;> simp

private theorem obstruction : ∀ a b c : Option Bool, (a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ¬(mulZeroBool none a ≠ mulZeroBool (some false) b ∧
      mulZeroBool none a ≠ mulZeroBool (some true) c ∧
      mulZeroBool (some false) b ≠ mulZeroBool (some true) c) := by
  intro a b c
  rcases optionCases a with rfl|rfl|rfl <;> rcases optionCases b with rfl|rfl|rfl <;>
    rcases optionCases c with rfl|rfl|rfl <;> decide +kernel

theorem noOptionBoolCompleteMapping (f : Option Bool → Option Bool)
    (h : Function.Injective f) : ¬ Function.Injective fun x => mulZeroBool x (f x) := by
  intro hp
  have ab : (none : Option Bool) ≠ some false := by decide
  have ac : (none : Option Bool) ≠ some true := by decide
  have bc : (some false : Option Bool) ≠ some true := by decide
  exact obstruction _ _ _ ⟨fun e => ab (h e), fun e => ac (h e), fun e => bc (h e)⟩
    ⟨fun e => ab (hp e), fun e => ac (hp e), fun e => bc (hp e)⟩

theorem noPrincipalFactorCompleteMapping (n : Int) :
    ¬ ∃ f : PrincipalFactor n → PrincipalFactor n,
      Function.Bijective f ∧ Function.Bijective (fun x => multiplyFactor n x (f x)) := by
  rintro ⟨f,hf,hp⟩
  let e := factorEquiv n
  let f' := fun x => e (f (e.symm x))
  have hin : Function.Injective f' := e.injective.comp (hf.1.comp e.symm.injective)
  apply noOptionBoolCompleteMapping f' hin
  have hpo := e.injective.comp (hp.1.comp e.symm.injective)
  convert hpo using 1
  funext x
  change mulZeroBool x (e (f (e.symm x))) = e (multiplyFactor n (e.symm x) (f (e.symm x)))
  rw [factorEquiv_mul, Equiv.apply_symm_apply]

theorem counterexample :
    Infinite ChainElt ∧
      (Function.Bijective alpha ∧ Function.Bijective (fun x => x * alpha x)) ∧
      (∀ x : ChainElt, ∃! y, x * y * x = x ∧ y * x * y = y) ∧
      (∀ x y : ChainElt, principalIdeal x = principalIdeal y ↔ x.lev = y.lev) ∧
      ∀ n, ¬ ∃ f : PrincipalFactor n → PrincipalFactor n, Function.Bijective f ∧
        Function.Bijective (fun x => multiplyFactor n x (f x)) :=
  ⟨Infinite.of_injective (fun n : Nat => ⟨Int.ofNat n,false⟩) (fun _ _ h =>
       Int.ofNat.inj (congrArg ChainElt.lev h)), completeMapping, inverseSemigroup,
     sameJClass,noPrincipalFactorCompleteMapping⟩

#print axioms counterexample
#print axioms completeMapping
#print axioms inverseSemigroup
#print axioms sameJClass
#print axioms noPrincipalFactorCompleteMapping

end PrincipalFactorCounterexample
