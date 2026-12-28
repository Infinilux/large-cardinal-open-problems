/-
Baglini–Šobot, "Remarks on ultrafilters exponentiation", Problem 6.2.
Counterexample on the full two-marginal fiber. The nonstandard conclusion is
formalized in every elementary equivalent model of the expanded standard
arithmetic structure, with a predicate for each standard set and a function
symbol for each standard unary function, together with exponentiation.
-/
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Tactic

open Filter Set

namespace UltrafilterExponentiation62

noncomputable section

noncomputable def T : Ultrafilter ℕ := Ultrafilter.of atTop

lemma T_gt (n : ℕ) : ∀ᶠ x in (T : Filter ℕ), n < x :=
  (Ultrafilter.of_le (atTop : Filter ℕ)) (eventually_gt_atTop n)

noncomputable def primeAbove (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes n)

lemma primeAbove_spec (n : ℕ) : n ≤ primeAbove n ∧ (primeAbove n).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes n)

noncomputable def primeSeq : ℕ → ℕ
  | 0 => 2
  | n+1 => primeAbove (primeSeq n + 1)

lemma primeSeq_prime (n : ℕ) : (primeSeq n).Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (primeAbove_spec (primeSeq n + 1)).2

lemma primeSeq_mono : StrictMono primeSeq :=
  strictMono_nat_of_lt_succ fun n => (Nat.lt_succ_self _).trans_le
    (primeAbove_spec (primeSeq n + 1)).1

def P₀ : Set ℕ := range (fun n => primeSeq (2 * n))
def P₁ : Set ℕ := range (fun n => primeSeq (2 * n + 1))

lemma P₀_prime {r} (h : r ∈ P₀) : r.Prime := by
  obtain ⟨n,rfl⟩ := h
  exact primeSeq_prime _

lemma P₁_prime {r} (h : r ∈ P₁) : r.Prime := by
  obtain ⟨n,rfl⟩ := h
  exact primeSeq_prime _

lemma P_disj {r} (h0 : r ∈ P₀) (h1 : r ∈ P₁) : False := by
  obtain ⟨n,hn⟩ := h0
  obtain ⟨m,hm⟩ := h1
  have h := primeSeq_mono.injective (hn.trans hm.symm)
  omega

noncomputable def R₀ : Ultrafilter ℕ := T.map (fun n => primeSeq (2*n))
noncomputable def R₁ : Ultrafilter ℕ := T.map (fun n => primeSeq (2*n+1))

lemma R₀_mem : P₀ ∈ R₀ := by
  change ∀ᶠ n in (T : Filter ℕ), primeSeq (2*n) ∈ P₀
  exact Filter.Eventually.of_forall fun n => ⟨n,rfl⟩

lemma R₁_mem : P₁ ∈ R₁ := by
  change ∀ᶠ n in (T : Filter ℕ), primeSeq (2*n+1) ∈ P₁
  exact Filter.Eventually.of_forall fun n => ⟨n,rfl⟩

lemma R₀_gt (n : ℕ) : ∀ᶠ r in (R₀ : Filter ℕ), n < r := by
  change ∀ᶠ x in (T : Filter ℕ), n < primeSeq (2*x)
  filter_upwards [T_gt n] with x hx
  exact (show n < 2*x by omega).trans_le (primeSeq_mono.id_le _)

lemma R₁_gt (n : ℕ) : ∀ᶠ r in (R₁ : Filter ℕ), n < r := by
  change ∀ᶠ x in (T : Filter ℕ), n < primeSeq (2*x+1)
  filter_upwards [T_gt n] with x hx
  exact (show n < 2*x+1 by omega).trans_le (primeSeq_mono.id_le _)

def A : Set ℕ := {x | ∃ r ∈ P₀, ∃ k ∈ P₁, x = r ^ k}

noncomputable def p : Ultrafilter ℕ :=
  R₀.bind (fun r => R₁.map (fun k => r ^ k))

lemma A_mem : A ∈ p := by
  change ∀ᶠ r in (R₀ : Filter ℕ), ∀ᶠ k in (R₁ : Filter ℕ), r^k ∈ A
  filter_upwards [show ∀ᶠ r in (R₀ : Filter ℕ), r ∈ P₀ from R₀_mem] with r hr
  filter_upwards [show ∀ᶠ k in (R₁ : Filter ℕ), k ∈ P₁ from R₁_mem] with k hk
  exact ⟨r,hr,k,hk,rfl⟩

lemma p_gt (n : ℕ) : ∀ᶠ a in (p : Filter ℕ), n < a := by
  change ∀ᶠ r in (R₀ : Filter ℕ), ∀ᶠ k in (R₁ : Filter ℕ), n < r^k
  filter_upwards [R₀_gt n, show ∀ᶠ r in (R₀ : Filter ℕ), r ∈ P₀ from R₀_mem] with r hr hP
  filter_upwards [show ∀ᶠ k in (R₁ : Filter ℕ), k ∈ P₁ from R₁_mem] with k hk
  exact hr.trans_le (le_self_pow₀ (P₀_prime hP).one_lt.le (P₁_prime hk).ne_zero)

lemma p_free : ∀ n : ℕ, p ≠ pure n := by
  intro n he
  have h := p_gt n
  rw [he] at h
  change {a : ℕ | n < a} ∈ (pure n : Ultrafilter ℕ) at h
  exact (Nat.lt_irrefl n) (Ultrafilter.mem_pure.mp h)

def E (ab : ℕ × ℕ) : ℕ := ab.1 ^ ab.2

/-- Unique decoding of the ordered inputs of E on its large rectangle. -/
lemma E_injOn : Set.InjOn E (A ×ˢ A) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨c,d⟩ ⟨hc,hd⟩ he
  obtain ⟨r,hr,k,hk,rfl⟩ := ha
  obtain ⟨s,hs,l,hl,rfl⟩ := hb
  obtain ⟨r',hr',k',hk',rfl⟩ := hc
  obtain ⟨s',hs',l',hl',rfl⟩ := hd
  change (r^k)^(s^l) = (r'^k')^(s'^l') at he
  simp only [← pow_mul] at he
  have hpos : k * s ^ l ≠ 0 := Nat.mul_ne_zero (P₁_prime hk).ne_zero
    (pow_ne_zero _ (P₀_prime hs).ne_zero)
  have hpos' : k' * s' ^ l' ≠ 0 := Nat.mul_ne_zero (P₁_prime hk').ne_zero
    (pow_ne_zero _ (P₀_prime hs').ne_zero)
  obtain ⟨hrr,hM⟩ := (P₀_prime hr).pow_inj' (P₀_prime hr') hpos hpos' he
  have hkdvd : k ∣ k' * s' ^ l' := hM ▸ dvd_mul_right k (s^l)
  have hkk : k = k' := by
    rcases (P₁_prime hk).dvd_mul.mp hkdvd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq (P₁_prime hk) (P₁_prime hk')).mp h
    · have hks := (P₁_prime hk).dvd_of_dvd_pow h
      have heq := (Nat.prime_dvd_prime_iff_eq (P₁_prime hk) (P₀_prime hs')).mp hks
      exact (P_disj (heq.symm ▸ hs') hk).elim
  rw [← hkk] at hM
  have hsPow := mul_left_cancel₀ (P₁_prime hk).ne_zero hM
  obtain ⟨hss,hll⟩ := (P₀_prime hs).pow_inj' (P₀_prime hs')
    (P₁_prime hl).ne_zero (P₁_prime hl').ne_zero hsPow
  simp [hrr,hkk,hss,hll]

def Fiber (p : Ultrafilter ℕ) : Set (Ultrafilter (ℕ × ℕ)) :=
  {u | Ultrafilter.map Prod.fst u = p ∧ Ultrafilter.map Prod.snd u = p}

lemma rect_mem {p : Ultrafilter ℕ} {A : Set ℕ} (hA : A ∈ p)
    {u : Ultrafilter (ℕ × ℕ)} (hu : u ∈ Fiber p) : A ×ˢ A ∈ u := by
  have hfst : Prod.fst ⁻¹' A ∈ u := Ultrafilter.mem_map.mp (hu.1.symm ▸ hA)
  have hsnd : Prod.snd ⁻¹' A ∈ u := Ultrafilter.mem_map.mp (hu.2.symm ▸ hA)
  exact inter_mem hfst hsnd

lemma push_injOn_of_rect {p : Ultrafilter ℕ} {A : Set ℕ} (hA : A ∈ p)
    {F : (ℕ × ℕ) → ℕ} (hinj : Set.InjOn F (A ×ˢ A)) :
    Set.InjOn (Ultrafilter.map F) (Fiber p) := by
  intro u hu v hv he
  apply Ultrafilter.ext
  intro C
  have h (w : Ultrafilter (ℕ × ℕ)) (hw : A ×ˢ A ∈ w) :
      C ∈ w ↔ F '' (C ∩ (A ×ˢ A)) ∈ Ultrafilter.map F w := by
    rw [Ultrafilter.mem_map]
    constructor
    · intro hC
      exact mem_of_superset (inter_mem hC hw) (fun x hx => ⟨x,hx,rfl⟩)
    · intro hC
      apply mem_of_superset (inter_mem hC hw)
      rintro x ⟨⟨y,hy,hxy⟩,hx⟩
      have hyx : y = x := hinj hy.2 hx hxy
      exact hyx ▸ hy.1
  rw [h u (rect_mem hA hu), h v (rect_mem hA hv), he]

lemma p_cancellative : Set.InjOn (Ultrafilter.map E) (Fiber p) :=
  push_injOn_of_rect A_mem E_injOn

/-- The nontrivial perfect powers are b^m, with b,m>1.
Allowing 0 and 1 here only strengthens the no-generator statement. -/
def Primitive : Set ℕ :=
  {a | ∀ b m : ℕ, 1 < b → 1 < m → a ≠ b^m}

lemma primitive_base_of_primePower {a r k m : ℕ}
    (hr : r.Prime) (hk : 0 < k) (ha : a ∈ Primitive) (he : r^k = a^m) :
    a = r ∧ m = k := by
  have hbig : 1 < r^k := hr.one_lt.trans_le (le_self_pow₀ hr.one_lt.le hk.ne')
  have hm : m ≠ 0 := by
    intro h
    rw [h, pow_zero] at he
    exact (ne_of_gt hbig) he
  have haBig : 1 < a := by
    by_contra h
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with h0 | h1
    · rw [h0,zero_pow hm] at he
      exact (ne_of_gt (zero_lt_one.trans hbig)) he
    · rw [h1,one_pow] at he
      exact (ne_of_gt hbig) he
  have hfact := congrArg Nat.factorization he
  rw [hr.factorization_pow, Nat.factorization_pow] at hfact
  have hs : a.factorization = Finsupp.single r (a.factorization r) := by
    ext x
    by_cases hxr : x = r
    · simp [hxr]
    · have heq := congrArg (fun z : ℕ →₀ ℕ => z x) hfact
      simp [hxr, Finsupp.smul_apply] at heq ⊢
      exact heq.resolve_left hm
  let j := a.factorization r
  have haj : a = r^j := Nat.eq_pow_of_factorization_eq_single (by omega) hs
  have hj : j ≠ 0 := by
    intro hj
    simp [hj] at haj
    omega
  have hj1 : j = 1 := by
    by_contra h
    have hgt : 1 < j := by omega
    exact (ha r j hr.one_lt hgt) haj
  have har : a = r := by simpa [hj1] using haj
  refine ⟨har,?_⟩
  rw [har] at he
  exact (Nat.pow_right_injective hr.two_le he).symm

def GraphImage (f : ℕ → ℕ) : Set ℕ :=
  {x | ∃ a ∈ Primitive, x = a ^ (f a)}

lemma graphImage_notMem (f : ℕ → ℕ) : GraphImage f ∉ p := by
  apply Ultrafilter.eventually_not.mp
  change ∀ᶠ r in (R₀ : Filter ℕ), ∀ᶠ k in (R₁ : Filter ℕ), ¬ r^k ∈ GraphImage f
  filter_upwards [show ∀ᶠ r in (R₀ : Filter ℕ), r ∈ P₀ from R₀_mem] with r hr
  filter_upwards [show ∀ᶠ k in (R₁ : Filter ℕ), k ∈ P₁ from R₁_mem,R₁_gt (f r)] with k hk hgt
  rintro ⟨a,ha,he⟩
  obtain ⟨h,e⟩ := primitive_base_of_primePower (P₀_prime hr) (P₁_prime hk).pos ha he
  rw [h] at e
  omega

/-- The standard pushforward formulation of the same generator obstruction. -/
theorem no_primitive_pushforward (f : ℕ → ℕ) (u : Ultrafilter ℕ)
    (hu : Primitive ∈ u) : Ultrafilter.map (fun a => a^(f a)) u ≠ p := by
  intro h
  have hG : GraphImage f ∈ Ultrafilter.map (fun a => a^(f a)) u := by
    rw [Ultrafilter.mem_map]
    exact mem_of_superset hu fun a ha => ⟨a,ha,rfl⟩
  exact graphImage_notMem f (h ▸ hG)

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

inductive StarFn : ℕ → Type
  | unary (f : ℕ → ℕ) : StarFn 1
  | pow : StarFn 2

inductive StarRel : ℕ → Type
  | mem (s : Set ℕ) : StarRel 1

def starLanguage : Language := ⟨StarFn, StarRel⟩

instance starNat : starLanguage.Structure ℕ where
  funMap f xs := match f with
    | .unary g => g (xs 0)
    | .pow => xs 0 ^ xs 1
  RelMap r xs := match r with
    | .mem s => xs 0 ∈ s

def starMem {X : Type*} [starLanguage.Structure X] (s : Set ℕ) (x : X) : Prop :=
  RelMap (L := starLanguage) (StarRel.mem s) ![x]

def starFun {X : Type*} [starLanguage.Structure X] (f : ℕ → ℕ) (x : X) : X :=
  funMap (L := starLanguage) (StarFn.unary f) ![x]

def starPow {X : Type*} [starLanguage.Structure X] (x y : X) : X :=
  funMap (L := starLanguage) StarFn.pow ![x,y]

def imageSentence (f : ℕ → ℕ) : starLanguage.Sentence :=
  let x : starLanguage.Term (Empty ⊕ Fin 1) := Term.var (.inr 0)
  ((Relations.boundedFormula₁ (StarRel.mem Primitive) x).imp
    (Relations.boundedFormula₁ (StarRel.mem (GraphImage f))
      (Term.func StarFn.pow ![x,Term.func (StarFn.unary f) ![x] ]))).all

def complementSentence (s : Set ℕ) : starLanguage.Sentence :=
  let x : starLanguage.Term (Empty ⊕ Fin 1) := Term.var (.inr 0)
  ((Relations.boundedFormula₁ (StarRel.mem sᶜ) x).imp
    (Relations.boundedFormula₁ (StarRel.mem s) x).not).all

lemma one_tuple_eq {X : Type*} (a : X) : (fun _ : Fin 1 => a) = ![a] := by
  funext i
  fin_cases i
  rfl

lemma realize_imageSentence {X : Type*} [starLanguage.Structure X] (f : ℕ → ℕ) :
    X ⊨ imageSentence f ↔
      ∀ a : X, starMem Primitive a → starMem (GraphImage f) (starPow a (starFun f a)) := by
  simp [imageSentence, Sentence.Realize, Formula.Realize, starMem, starFun, starPow,
    BoundedFormula.Realize, Relations.boundedFormula₁, Relations.boundedFormula,
    Term.realize, Fin.snoc_zero]
  apply forall_congr'
  intro a
  let x : starLanguage.Term (Empty ⊕ Fin 1) := Term.var (.inr 0)
  have hv : (fun j : Fin 2 => Term.realize (L := starLanguage)
      (Sum.elim (default : Empty → X) (fun _ : Fin 1 => a))
      (![x, Term.func (StarFn.unary f) ![x] ] j)) =
      ![a, funMap (L := starLanguage) (StarFn.unary f) ![a] ] := by
    funext j
    fin_cases j <;> simp [x, Term.realize, one_tuple_eq]
  rw [hv]
  simp only [one_tuple_eq]

lemma realize_complementSentence {X : Type*} [starLanguage.Structure X] (s : Set ℕ) :
    X ⊨ complementSentence s ↔ ∀ a : X, starMem sᶜ a → ¬ starMem s a := by
  simp [complementSentence, Sentence.Realize, Formula.Realize, starMem,
    BoundedFormula.Realize, Relations.boundedFormula₁, Relations.boundedFormula,
    Fin.snoc_zero, one_tuple_eq]

lemma nat_imageSentence (f : ℕ → ℕ) : ℕ ⊨ imageSentence f := by
  rw [realize_imageSentence]
  intro a ha
  exact ⟨a,ha,rfl⟩

lemma nat_complementSentence (s : Set ℕ) : ℕ ⊨ complementSentence s := by
  rw [realize_complementSentence]
  intro a ha hs
  exact ha hs

def Generator {X : Type*} [starLanguage.Structure X] (p : Ultrafilter ℕ) (x : X) : Prop :=
  ∀ s : Set ℕ, s ∈ p → starMem s x

/-- This is the literal nonstandard generator obstruction in every elementary
equivalent model of the expanded standard structure. Both transfer steps
are derived from explicit first-order sentences verified in Nat. -/
theorem no_nonstandard_generator {X : Type*} [starLanguage.Structure X]
    (hX : ℕ ≅[starLanguage] X) :
    ∀ (f : ℕ → ℕ) (a : X), starMem Primitive a →
      ¬ Generator p (starPow a (starFun f a)) := by
  intro f a hap hgen
  have himage := (elementarilyEquivalent_iff.mp hX (imageSentence f)).mp (nat_imageSentence f)
  have hG := (realize_imageSentence f).mp himage a hap
  have hc := (elementarilyEquivalent_iff.mp hX (complementSentence (GraphImage f))).mp
    (nat_complementSentence (GraphImage f))
  have hcomp : (GraphImage f)ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr (graphImage_notMem f)
  exact (realize_complementSentence (GraphImage f)).mp hc _ (hgen _ hcomp) hG

/-- One ultrafilter has the required two-marginal cancellation, yet no possible
primitive-base generator in any such elementary extension. -/
theorem problem_6_2 :
    ∃ q : Ultrafilter ℕ,
      (∀ n, q ≠ pure n) ∧ (∀ᶠ a in (q : Filter ℕ), 0 < a) ∧
      Set.InjOn (Ultrafilter.map E) (Fiber q) ∧
      ∀ f : ℕ → ℕ, GraphImage f ∉ q :=
  ⟨p,p_free,p_gt 0,p_cancellative,graphImage_notMem⟩

/-- The generator obstruction is not vacuous: the ultrapower by p contains
the class of the identity function, which generates p in the exact sense
of membership in all its large standard sets. -/
abbrev WitnessUltrapower :=
  (p : Filter ℕ).Product (fun _ => ℕ)

theorem actual_generator :
    Generator p ((id : ℕ → ℕ) : WitnessUltrapower) := by
  intro s hs
  unfold starMem
  rw [← one_tuple_eq]
  exact (relMap_quotient_mk' ((p : Filter ℕ).productSetoid (fun _ => ℕ))
    (L := starLanguage) (StarRel.mem s) (fun _ : Fin 1 => id)).mpr hs

theorem witnessUltrapower_elementaryEquivalent : ℕ ≅[starLanguage] WitnessUltrapower := by
  apply elementarilyEquivalent_iff.mpr
  intro φ
  exact ((Ultraproduct.sentence_realize (u := p) (M := fun _ => ℕ) φ).trans
    Filter.eventually_const).symm

def NoNonstandardForm {X : Type*} [starLanguage.Structure X] (q : Ultrafilter ℕ) :
    Prop :=
  (ℕ ≅[starLanguage] X) →
    ∀ (f : ℕ → ℕ) (a : X), starMem Primitive a →
      ¬ Generator q (starPow a (starFun f a))

/-- A single q works in every nonstandard extension, not only the witness
ultrapower. The theorem quantifies over all carrier universes polymorphically. -/
theorem problem_6_2_full :
    ∃ q : Ultrafilter ℕ,
      (∀ n, q ≠ pure n) ∧ (∀ᶠ a in (q : Filter ℕ), 0 < a) ∧
      Set.InjOn (Ultrafilter.map E) (Fiber q) ∧
      ∀ (X : Type*) (S : starLanguage.Structure X), @NoNonstandardForm X S q := by
  refine ⟨p,p_free,p_gt 0,p_cancellative,?_⟩
  intro X S
  let : starLanguage.Structure X := S
  exact no_nonstandard_generator

#print axioms actual_generator
#print axioms witnessUltrapower_elementaryEquivalent
#print axioms problem_6_2_full

#print axioms problem_6_2
#print axioms no_nonstandard_generator
#print axioms no_primitive_pushforward

end

end UltrafilterExponentiation62

