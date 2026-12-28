/-
Baglini–Šobot, "Remarks on ultrafilters exponentiation", Problem 6.1.
We use Nat with the ultrafilters concentrated on positive integers. Functions
are unconstrained at 0; factor-picking and power invariance are imposed at
exactly the positive inputs as in the article.
-/
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

open Filter Set

namespace UltrafilterExponentiation

/-- The two operations have the same ordered arguments p = base, q = exponent,
but opposite orders of ultrafilter quantification. -/
def E₁ (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind (fun a => q.map (fun b => a ^ b))

def E₂ (q p : Ultrafilter ℕ) : Ultrafilter ℕ :=
  q.bind (fun b => p.map (fun a => a ^ b))

def mult (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind (fun a => q.map (fun b => a * b))

def FactorPicking (f : ℕ → ℕ) : Prop :=
  (∀ a, 0 < a → f a ∣ a) ∧
  (∀ a b, 0 < a → 0 < b → f (a ^ b) = f a)

/-- For positive a and f(a)>1, the finite bound a loses no possible exponent;
the next theorem proves this. -/
def exactExp (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  if f a = 1 then 1 else Nat.findGreatest (fun m => (f a)^m ∣ a) a

lemma exp_le_pow {r n : ℕ} (hr : 2 ≤ r) : n ≤ r ^ n :=
  n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr n)

theorem exactExp_characterizes (f : ℕ → ℕ) (hf : FactorPicking f)
    {a : ℕ} (ha : 0 < a) (h1 : f a ≠ 1) (m : ℕ) :
    (f a)^m ∣ a ↔ m ≤ exactExp f a := by
  have hpos : f a ≠ 0 := by
    intro hz
    have hd := hf.1 a ha
    rw [hz, zero_dvd_iff] at hd
    exact ha.ne' hd
  have h2 : 2 ≤ f a := by omega
  simp only [exactExp, h1, ite_false]
  constructor
  · intro h
    have hm : m ≤ a := (exp_le_pow h2).trans (Nat.le_of_dvd ha h)
    exact Nat.le_findGreatest hm h
  · intro h
    have hd : (f a) ^ (Nat.findGreatest (fun m => f a ^ m ∣ a) a) ∣ a :=
      Nat.findGreatest_spec (P := fun m => f a ^ m ∣ a) (m := 0) (Nat.zero_le a) (by simp)
    exact dvd_trans (pow_dvd_pow _ h) hd

/-- Above 0 the convention in the paper assigns exponent one when f(a)=1. -/
@[simp] theorem exactExp_of_one {f : ℕ → ℕ} {a : ℕ} (h : f a = 1) :
    exactExp f a = 1 := by simp [exactExp, h]

lemma prime_value {f : ℕ → ℕ} (hf : FactorPicking f) {r : ℕ} (hr : r.Prime) :
    f r = 1 ∨ f r = r :=
  hr.eq_one_or_self_of_dvd (f r) (hf.1 r hr.pos)

lemma value_primePower {f : ℕ → ℕ} (hf : FactorPicking f) {r : ℕ}
    (hr : r.Prime) {k : ℕ} (hk : 0 < k) : f (r ^ k) = f r :=
  hf.2 r k hr.pos hk

lemma exp_primePower {f : ℕ → ℕ} (hf : FactorPicking f) {r : ℕ}
    (hr : r.Prime) (hfr : f r = r) {n : ℕ} (hn : 0 < n) :
    exactExp f (r ^ n) = n := by
  have hfa : f (r ^ n) = r := (value_primePower hf hr hn).trans hfr
  have h1 : f (r ^ n) ≠ 1 := by rw [hfa]; exact hr.ne_one
  apply le_antisymm
  · have h := (exactExp_characterizes f hf (pow_pos hr.pos _) h1 (exactExp f (r ^ n))).mpr le_rfl
    rw [hfa, Nat.pow_dvd_pow_iff_le_right hr.one_lt] at h
    exact h
  · apply (exactExp_characterizes f hf (pow_pos hr.pos _) h1 n).mp
    rw [hfa]

/-- A fixed free ultrafilter extending the tail filter. -/
noncomputable def T : Ultrafilter ℕ := Ultrafilter.of atTop

lemma T_eventually_gt (n : ℕ) : ∀ᶠ x in (T : Filter ℕ), n < x :=
  (Ultrafilter.of_le (atTop : Filter ℕ)) (eventually_gt_atTop n)

lemma T_eventually_ge (n : ℕ) : ∀ᶠ x in (T : Filter ℕ), n ≤ x :=
  (Ultrafilter.of_le (atTop : Filter ℕ)) (eventually_ge_atTop n)

noncomputable def primeAbove (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes n)

lemma primeAbove_spec (n : ℕ) : n ≤ primeAbove n ∧ (primeAbove n).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes n)

/-- The two outer ingredients, on primes and on all positive multiples. -/
noncomputable def R : Ultrafilter ℕ := T.map primeAbove
noncomputable def S : Ultrafilter ℕ := T.map Nat.factorial

lemma R_prime : ∀ᶠ r in (R : Filter ℕ), r.Prime := by
  change ∀ᶠ n in (T : Filter ℕ), (primeAbove n).Prime
  exact Filter.Eventually.of_forall fun n => (primeAbove_spec n).2

lemma R_gt (n : ℕ) : ∀ᶠ r in (R : Filter ℕ), n < r := by
  change ∀ᶠ x in (T : Filter ℕ), n < primeAbove x
  exact (T_eventually_gt n).mono fun x hx => hx.trans_le (primeAbove_spec x).1

lemma S_gt (n : ℕ) : ∀ᶠ k in (S : Filter ℕ), n < k := by
  change ∀ᶠ x in (T : Filter ℕ), n < x.factorial
  exact (T_eventually_gt n).mono fun x hx => hx.trans_le (Nat.self_le_factorial x)

lemma S_dvd {m : ℕ} (hm : 0 < m) : ∀ᶠ k in (S : Filter ℕ), m ∣ k := by
  change ∀ᶠ x in (T : Filter ℕ), m ∣ x.factorial
  exact (T_eventually_ge m).mono fun _ hx => Nat.dvd_factorial hm hx

/-- p is the distribution of r^(2^k) for successive independent ultrafilters;
q is the distribution of 2^k. -/
noncomputable def pWitness : Ultrafilter ℕ :=
  R.bind (fun r => S.map (fun k => r ^ (2 ^ k)))

noncomputable def qWitness : Ultrafilter ℕ := S.map (fun k => 2 ^ k)

def Free (u : Ultrafilter ℕ) : Prop := ∀ n : ℕ, u ≠ pure n

lemma free_of_gt {u : Ultrafilter ℕ} (h : ∀ n, ∀ᶠ a in (u : Filter ℕ), n < a) :
    Free u := by
  intro n he
  have hn := h n
  rw [he] at hn
  change {a : ℕ | n < a} ∈ (pure n : Ultrafilter ℕ) at hn
  exact (Nat.lt_irrefl n) (Ultrafilter.mem_pure.mp hn)

lemma p_gt (n : ℕ) : ∀ᶠ a in (pWitness : Filter ℕ), n < a := by
  change ∀ᶠ r in (R : Filter ℕ), ∀ᶠ k in (S : Filter ℕ), n < r ^ (2 ^ k)
  filter_upwards [R_gt n, R_prime] with r hr hpr
  exact Filter.Eventually.of_forall (fun k =>
    hr.trans_le (le_self_pow₀ hpr.one_lt.le (by positivity)))

lemma q_gt (n : ℕ) : ∀ᶠ a in (qWitness : Filter ℕ), n < a := by
  change ∀ᶠ k in (S : Filter ℕ), n < 2 ^ k
  exact (S_gt n).mono fun k hk => hk.trans (k.lt_two_pow_self)

lemma p_prime_pick {f : ℕ → ℕ} (hf : FactorPicking f)
    (h1 : Ultrafilter.map f pWitness ≠ pure 1) :
    ∀ᶠ r in (R : Filter ℕ), r.Prime ∧ f r = r := by
  by_contra h
  have hnot := Ultrafilter.eventually_not.mpr h
  have hfc : ∀ᶠ a in (pWitness : Filter ℕ), f a = 1 := by
    change ∀ᶠ r in (R : Filter ℕ), ∀ᶠ k in (S : Filter ℕ), f (r ^ (2 ^ k)) = 1
    filter_upwards [R_prime, hnot] with r hr hnr
    have hfr : f r = 1 := (prime_value hf hr).resolve_right fun hfr => hnr ⟨hr,hfr⟩
    exact Filter.Eventually.of_forall fun k =>
      (value_primePower hf hr (by positivity)).trans hfr
  apply h1
  apply Ultrafilter.coe_injective
  rw [Ultrafilter.coe_pure]
  exact ((Ultrafilter.map f pWitness).neBot.eq_pure_iff).mpr hfc

lemma necessaryI {f : ℕ → ℕ} (hf : FactorPicking f)
    (h1 : Ultrafilter.map f pWitness ≠ pure 1) (g : ℕ → ℕ) :
    ∀ᶠ a in (pWitness : Filter ℕ), g (f a) < exactExp f a := by
  change ∀ᶠ r in (R : Filter ℕ), ∀ᶠ k in (S : Filter ℕ),
    g (f (r ^ (2 ^ k))) < exactExp f (r ^ (2 ^ k))
  filter_upwards [p_prime_pick hf h1] with r hr
  filter_upwards [S_gt (g r)] with k hk
  rw [value_primePower hf hr.1 (by positivity), hr.2,
    exp_primePower hf hr.1 hr.2 (by positivity)]
  exact hk.trans (k.lt_two_pow_self)

lemma exactExp_pushforward {f : ℕ → ℕ} (hf : FactorPicking f)
    (h1 : Ultrafilter.map f pWitness ≠ pure 1) : Ultrafilter.map (exactExp f) pWitness = qWitness := by
  apply Ultrafilter.ext
  intro B
  change (∀ᶠ r in (R : Filter ℕ), ∀ᶠ k in (S : Filter ℕ),
    exactExp f (r ^ (2 ^ k)) ∈ B) ↔ ∀ᶠ k in (S : Filter ℕ), 2 ^ k ∈ B
  refine Iff.trans ?_ (Filter.eventually_const (f := (R : Filter ℕ)))
  apply Filter.eventually_congr
  filter_upwards [p_prime_pick hf h1] with r hr
  have hE (k : ℕ) : exactExp f (r ^ (2 ^ k)) = 2 ^ k :=
    exp_primePower hf hr.1 hr.2 (n := 2 ^ k) (by positivity)
  simp_rw [hE]

/-- Distinguishing set; the modulus depends on the prime base, unlike the
individual marginal distributions. -/
def B : Set ℕ := {x | ∃ r h : ℕ, r.Prime ∧ r.factorial ∣ h ∧ x = r ^ (2 ^ h)}

lemma B_iff {r k l : ℕ} (hr : r.Prime) :
    (r ^ (2 ^ k)) ^ (2 ^ l) ∈ B ↔ r.factorial ∣ (k+l) := by
  have hpow : (r ^ (2 ^ k)) ^ (2 ^ l) = r ^ (2 ^ (k+l)) := by
    rw [← pow_mul, ← pow_add]
  constructor
  · rintro ⟨s,h,hs,hd,he⟩
    rw [hpow] at he
    obtain ⟨hrs,heq⟩ := hr.pow_inj' hs (by positivity) (by positivity) he
    have hkl : k+l = h := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) heq
    simpa [hrs,hkl] using hd
  · intro hd
    exact ⟨r,k+l,hr,hd,hpow⟩

lemma B_mem_E₁ : B ∈ E₁ pWitness qWitness := by
  change ∀ᶠ r in (R : Filter ℕ), ∀ᶠ k in (S : Filter ℕ),
    ∀ᶠ l in (S : Filter ℕ), (r ^ (2^k)) ^ (2^l) ∈ B
  filter_upwards [R_prime] with r hr
  filter_upwards [S_dvd (Nat.factorial_pos r)] with k hk
  filter_upwards [S_dvd (Nat.factorial_pos r)] with l hl
  exact (B_iff hr).mpr (dvd_add hk hl)

lemma B_notMem_E₂ : B ∉ E₂ qWitness pWitness := by
  change ¬ ∀ᶠ l in (S : Filter ℕ), ∀ᶠ r in (R : Filter ℕ),
    ∀ᶠ k in (S : Filter ℕ), (r ^ (2^k)) ^ (2^l) ∈ B
  apply Ultrafilter.eventually_not.mp
  filter_upwards [S_gt 0] with l hlpos
  apply Ultrafilter.eventually_not.mp
  filter_upwards [R_prime,R_gt l] with r hr hrl
  apply Ultrafilter.eventually_not.mp
  filter_upwards [S_dvd (Nat.factorial_pos r)] with k hk
  intro hb
  have hl := (Nat.dvd_add_iff_right hk).mpr ((B_iff hr).mp hb)
  have hlt : l < r.factorial := hrl.trans_le (Nat.self_le_factorial r)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hlpos hl)

/-- The exact counterexample to Problem 6.1. Both necessary conditions hold for
every admissible factor-picking map with nonprincipal-at-1 image. -/
theorem problem_6_1 :
    ∃ p q : Ultrafilter ℕ,
      Free p ∧ Free q ∧
      (∀ᶠ a in (p : Filter ℕ), 0 < a) ∧ (∀ᶠ b in (q : Filter ℕ), 0 < b) ∧
      (∀ f : ℕ → ℕ, FactorPicking f → Ultrafilter.map f p ≠ pure 1 →
        (∀ g : ℕ → ℕ, ∀ᶠ a in (p : Filter ℕ), g (f a) < exactExp f a) ∧
        mult (Ultrafilter.map (exactExp f) p) q = mult q (Ultrafilter.map (exactExp f) p)) ∧
      E₁ p q ≠ E₂ q p := by
  refine ⟨pWitness,qWitness,free_of_gt p_gt,free_of_gt q_gt,p_gt 0,q_gt 0,?_,?_⟩
  · intro f hf h1
    refine ⟨necessaryI hf h1,?_⟩
    rw [exactExp_pushforward hf h1]
  · intro he
    exact B_notMem_E₂ (he ▸ B_mem_E₁)

#print axioms exactExp_characterizes
#print axioms problem_6_1

end UltrafilterExponentiation

