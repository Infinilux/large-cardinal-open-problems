import MathlibEnv.PegDefs
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic

/-!
# power-equation-gaps §3：dl≤3 族

中央积 `P = (∏_{t∈F_p^r} B) / ⟨z_t z_0⁻¹⟩`（关系子群等于原文的
`{∏ z_t^{lam_t} : Σlam=0}`），`E = F_p^r × F_p` 以平移指标与每拷贝 σ 旋转作用，
`G_r = P ⋊ E`。失败概率恰 `(p-1)^2 / p^(r+2)`。
-/

namespace Peg

attribute [local instance] Classical.propDecidable

open Finset Function

/-- 指数模 p 化简（x^p=1 时）。 -/
lemma peg_pow_mod_eq {G : Type*} [Monoid G] {x : G} {p : ℕ} (hx : x ^ p = 1) (m : ℕ) :
    x ^ (m % p) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m p]
  rw [pow_add, pow_mul, hx, one_pow, mul_one]

/-- ζ(c)=x^(c.val) 对加法乘法化。 -/
lemma peg_pow_val_add {G : Type*} [Group G] {p : ℕ} [NeZero p] {x : G} (hx : x ^ p = 1)
    (a b : ZMod p) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, peg_pow_mod_eq hx, pow_add]

/-- ζ 对有限和乘法化。 -/
lemma peg_pow_val_sum {G ι : Type*} [Group G] {p : ℕ} [NeZero p] {x : G} (hx : x ^ p = 1)
    (s : Finset ι) (f : ι → ZMod p) (comm) :
    x ^ (∑ i ∈ s, f i).val = s.noncommProd (fun i => x ^ (f i).val) comm := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, peg_pow_val_add hx, noncommProd_insert_of_notMem _ _ _ _ ha, ih]

/-- 阶 p 元的 ζ 单射。 -/
lemma peg_pow_val_inj {G : Type*} [Group G] {p : ℕ} [NeZero p] (hp : p.Prime)
    {x : G} (hx1 : x ≠ 1) (hxp : x ^ p = 1) : Injective fun c : ZMod p => x ^ c.val := by
  have hord : orderOf x = p := by
    rcases (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxp)) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hx1
    · exact h
  intro a b h
  change x ^ a.val = x ^ b.val at h
  have h1 : x ^ (a - b).val = 1 := by
    have h2 := peg_pow_val_add hxp (a - b) b
    rw [sub_add_cancel, h] at h2
    exact mul_right_cancel (b := x ^ b.val) (by rw [← h2, one_mul])
  have hdvd : orderOf x ∣ (a - b).val := orderOf_dvd_iff_pow_eq_one.mpr h1
  rw [hord] at hdvd
  have hval : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  have : a - b = 0 := by
    have h3 : ((a - b).val : ZMod p) = 0 := by rw [hval]; simp
    rwa [ZMod.natCast_zmod_val] at h3
  exact sub_eq_zero.mp this

/-- ZMod p 上求和 = range p 上求和（cast）。 -/
lemma peg_sum_zmod {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M] (Φ : ZMod p → M) :
    ∑ c : ZMod p, Φ c = ∑ s ∈ range p, Φ (s : ZMod p) := by
  apply Finset.sum_bij (fun c _ => c.val)
  · intro c _; exact mem_range.mpr (ZMod.val_lt c)
  · intro a _ b _ h
    have : (a.val : ZMod p) = b.val := by rw [h]
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  · intro s hs
    exact ⟨(s : ZMod p), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp hs)⟩
  · intro c _
    rw [ZMod.natCast_zmod_val]

/-- 行乘积 Q(u)=∏u_i。 -/
def peg_Q {p : ℕ} [NeZero p] (u : ZMod p → ZMod p) : ZMod p := ∏ i, u i

/-- 移位迭代公式。 -/
lemma peg_shift_iterate_apply {p : ℕ} (m : ℕ) (u : ZMod p → ZMod p) (i : ZMod p) :
    peg_shift^[m] u i = u (i + m) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [peg_shift]
    congr 1
    push_cast
    abel

/-- 移位迭代只依赖指数模 p。 -/
lemma peg_shift_iterate_eq_of_cast_eq {p : ℕ} {m n : ℕ} (h : (m : ZMod p) = n) :
    (peg_shift (p := p))^[m] = peg_shift^[n] := by
  funext u i
  rw [peg_shift_iterate_apply, peg_shift_iterate_apply, h]

/-- Q 移位不变。 -/
lemma peg_Q_shift_iterate {p : ℕ} [NeZero p] (m : ℕ) (u : ZMod p → ZMod p) :
    peg_Q (peg_shift^[m] u) = peg_Q u := by
  unfold peg_Q
  have h : (fun i => peg_shift^[m] u i) = fun i => u (i + (m : ZMod p)) :=
    funext fun i => peg_shift_iterate_apply m u i
  rw [← Equiv.prod_comp (Equiv.addRight (m : ZMod p)) u]
  apply prod_congr rfl
  intro i _
  rw [peg_shift_iterate_apply]
  rfl

section Base

variable {p k r : ℕ} [NeZero p] {B : Type} [Group B] [Fintype B] (D : PegBase p k B)

/-- σ 迭代旋转剩余坐标。 -/
lemma peg_L_σ_iterate (m : ℕ) (b : B) : D.L (D.σ^[m] b) = peg_shift^[m] (D.L b) := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, D.hσ_L, Function.iterate_succ_apply]

/-- MulAut 幂 = 函数迭代。 -/
lemma peg_σ_pow_apply (m : ℕ) (b : B) : (D.σ ^ m) b = D.σ^[m] b := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

/-- σ^p=1（MulAut 中）。 -/
lemma peg_σ_pow_p : D.σ ^ p = 1 := by
  ext b
  rw [peg_σ_pow_apply, D.hσ_pow]
  rfl

/-- σ 的 ZMod 指数加法。 -/
lemma peg_σ_pow_add (a b : ZMod p) : D.σ ^ (a + b).val = D.σ ^ a.val * D.σ ^ b.val := by
  rw [ZMod.val_add, peg_pow_mod_eq (peg_σ_pow_p D), pow_add]

/-- σ 幂固定 z。 -/
lemma peg_σ_pow_z (m : ℕ) : (D.σ ^ m) D.z = D.z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [peg_σ_pow_apply, Function.iterate_succ_apply, D.hσ_z, ← peg_σ_pow_apply]
    exact ih

/-- L 杀 z 的幂。 -/
lemma peg_L_z_pow (m : ℕ) : D.L (D.z ^ m) = 0 := by
  induction m with
  | zero => simpa using D.hL_one
  | succ m ih => rw [pow_succ, D.hL_mul, ih, D.hL_z, add_zero]

/-- 指标集 F_p^r。 -/
abbrev peg_T (p r : ℕ) := Fin r → ZMod p

/-- 剩余行 (F_p^p)^{F_p^r}。 -/
abbrev peg_Rows (p r : ℕ) := peg_T p r → ZMod p → ZMod p

/-- p≠1（否则 z=1）。 -/
lemma peg_p_ne_one (D : PegBase p k B) : p ≠ 1 := by
  intro h
  subst h
  apply D.hz_ne
  simpa using D.hz_pow

/-- ζ(1)=z。 -/
lemma peg_ζ_one : D.z ^ (1 : ZMod p).val = D.z := by
  rw [ZMod.val_one'' (peg_p_ne_one D), pow_one]

/-- ζ(-1)=z⁻¹。 -/
lemma peg_ζ_neg_one : D.z ^ (-1 : ZMod p).val = D.z⁻¹ := by
  have h := peg_pow_val_add D.hz_pow (-1 : ZMod p) 1
  rw [neg_add_cancel, peg_ζ_one D] at h
  simp only [ZMod.val_zero, pow_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- 中央积关系元 z_0⁻¹z_t。 -/
def peg_rel (t : peg_T p r) : peg_T p r → B :=
  (Pi.mulSingle 0 D.z)⁻¹ * Pi.mulSingle t D.z

/-- 关系子群 N=⟨z_0⁻¹z_t⟩。 -/
def peg_N (r : ℕ) : Subgroup (peg_T p r → B) :=
  Subgroup.closure (Set.range (peg_rel D))

/-- 单点 z_t 中心。 -/
lemma peg_mulSingle_z_central (t : peg_T p r) :
    Pi.mulSingle t D.z ∈ Subgroup.center (peg_T p r → B) := by
  rw [Subgroup.mem_center_iff]
  intro g
  funext s
  by_cases hs : s = t <;> simp [Pi.mul_apply, Pi.mulSingle_apply, hs, D.hz_central]

/-- 关系元中心。 -/
lemma peg_rel_central (t : peg_T p r) :
    peg_rel D t ∈ Subgroup.center (peg_T p r → B) :=
  Subgroup.mul_mem _ (Subgroup.inv_mem _ (peg_mulSingle_z_central D 0))
    (peg_mulSingle_z_central D t)

/-- N 正规（中心子群）。 -/
instance peg_N_normal (r : ℕ) : (peg_N D r).Normal :=
  Subgroup.normal_of_le_center ((Subgroup.closure_le _).mpr
    ((Set.range_subset_iff).mpr fun t => peg_rel_central D t))

/-- 原文描述子群 {∏z_t^{lam_t}:Σlam=0}。 -/
def peg_Dd (D : PegBase p k B) (r : ℕ) : Subgroup (peg_T p r → B) where
  carrier := {f | ∃ lam : peg_T p r → ZMod p,
    (∀ t, f t = D.z ^ (lam t).val) ∧ ∑ t, lam t = 0}
  one_mem' := ⟨0, fun t => by simp, by simp⟩
  mul_mem' := by
    rintro f g ⟨lam, hlam, hsum⟩ ⟨μ, hμ, hsum'⟩
    refine ⟨lam + μ, fun t => ?_, by simp only [Pi.add_apply, Finset.sum_add_distrib, hsum, hsum', add_zero]⟩
    rw [Pi.mul_apply, hlam, hμ, Pi.add_apply, peg_pow_val_add D.hz_pow]
  inv_mem' := by
    rintro f ⟨lam, hlam, hsum⟩
    refine ⟨-lam, fun t => ?_, by simp [Finset.sum_neg_distrib, hsum]⟩
    rw [Pi.inv_apply, hlam, Pi.neg_apply]
    have h := peg_pow_val_add D.hz_pow (-lam t) (lam t)
    rw [neg_add_cancel] at h
    simp only [ZMod.val_zero, pow_zero] at h
    exact (eq_inv_of_mul_eq_one_left h.symm).symm

/-- 关系元在描述子群中。 -/
lemma peg_rel_mem_Dd (t : peg_T p r) : peg_rel D t ∈ peg_Dd D r := by
  refine ⟨Pi.single t 1 - Pi.single 0 1, fun s => ?_, ?_⟩
  · by_cases ht : t = 0
    · subst ht
      simp [peg_rel, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply]
    · have ht' : ¬ (0 : peg_T p r) = t := fun h => ht h.symm
      by_cases hst : s = t <;> by_cases hs0 : s = 0 <;>
        simp [peg_rel, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_apply, Pi.single_apply,
          Pi.sub_apply, hst, hs0, ht, ht', peg_ζ_one D, peg_ζ_neg_one D]
  · have h1 : ∀ u : peg_T p r, ∑ s, Pi.single u (1 : ZMod p) s = 1 := by
      intro u
      simp [Pi.single_apply]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, h1, sub_self]

/-- N ≤ 描述子群。 -/
lemma peg_N_le_Dd (r : ℕ) : peg_N D r ≤ peg_Dd D r :=
  (Subgroup.closure_le _).mpr ((Set.range_subset_iff).mpr fun t => peg_rel_mem_Dd D t)

/-- 中央积 P。 -/
abbrev peg_P (r : ℕ) := (peg_T p r → B) ⧸ peg_N D r

/-- 公共中心元 z（z_0 的像）。 -/
def peg_zP (r : ℕ) : peg_P D r := ↑(Pi.mulSingle (0 : peg_T p r) D.z : peg_T p r → B)

/-- ζ_P(c)=z_P^(c.val)。 -/
def peg_ζP (r : ℕ) (c : ZMod p) : peg_P D r := peg_zP D r ^ c.val

/-- z_P^p=1。 -/
lemma peg_zP_pow_p (r : ℕ) : peg_zP D r ^ p = 1 := by
  have h : (Pi.mulSingle (0 : peg_T p r) D.z : peg_T p r → B) ^ p = 1 := by
    funext s
    by_cases hs : s = 0 <;> simp [Pi.pow_apply, Pi.mulSingle_apply, hs, D.hz_pow]
  show (QuotientGroup.mk' (peg_N D r)
      (Pi.mulSingle (0 : peg_T p r) D.z : peg_T p r → B)) ^ p = 1
  rw [← map_pow, h, map_one]

/-- 各 z_t 在 P 中相等。 -/
lemma peg_mk_mulSingle_z (t : peg_T p r) :
    (↑(Pi.mulSingle t D.z : peg_T p r → B) : peg_P D r) = peg_zP D r := by
  show (↑(Pi.mulSingle t D.z : peg_T p r → B) : peg_P D r) =
    ↑(Pi.mulSingle (0 : peg_T p r) D.z : peg_T p r → B)
  rw [QuotientGroup.eq]
  have h : (Pi.mulSingle t D.z : peg_T p r → B)⁻¹ * Pi.mulSingle (0 : peg_T p r) D.z = (peg_rel D t)⁻¹ := by
    rw [peg_rel, mul_inv_rev, inv_inv]
  rw [h]
  exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨t, rfl⟩)

/-- 单点 ζ 在 P 中的像。 -/
lemma peg_mk_mulSingle_ζ (t : peg_T p r) (c : ZMod p) :
    (↑(Pi.mulSingle t (D.z ^ c.val) : peg_T p r → B) : peg_P D r) = peg_ζP D r c := by
  have h : (Pi.mulSingle t (D.z ^ c.val) : peg_T p r → B) = (Pi.mulSingle t D.z : peg_T p r → B) ^ c.val := by
    funext s
    by_cases hs : s = t <;> simp [Pi.mulSingle_apply, Pi.pow_apply, hs]
  rw [h]
  show (QuotientGroup.mk' (peg_N D r)
      ((Pi.mulSingle t D.z : peg_T p r → B) ^ c.val)) = peg_ζP D r c
  rw [map_pow, QuotientGroup.mk'_apply, peg_mk_mulSingle_z D t]
  rfl

/-- ∏_{t∈s} ζ(lam_t) 在 P 中 = ζ_P(Σ_{t∈s}lam)（归纳）。 -/
lemma peg_mk_prod_ζ_aux (lam : peg_T p r → ZMod p) (s : Finset (peg_T p r)) :
    (↑(fun t => if t ∈ s then D.z ^ (lam t).val else 1) : peg_P D r) =
      peg_ζP D r (∑ t ∈ s, lam t) := by
  induction s using Finset.induction with
  | empty =>
    have h1 : (fun t => if t ∈ (∅ : Finset (peg_T p r)) then D.z ^ (lam t).val else 1) =
        (1 : peg_T p r → B) := funext fun t => by simp
    rw [h1]
    simp [peg_ζP]
  | insert a s ha ih =>
    have hfun : (fun t => if t ∈ insert a s then D.z ^ (lam t).val else 1) =
        (Pi.mulSingle a (D.z ^ (lam a).val) : peg_T p r → B) *
          (fun t => if t ∈ s then D.z ^ (lam t).val else 1) := by
      funext t
      by_cases ht : t = a
      · subst ht
        simp [ha, Pi.mul_apply]
      · by_cases hts : t ∈ s <;>
          simp [ht, hts, Pi.mul_apply, Pi.mulSingle_apply]
    rw [hfun]
    show QuotientGroup.mk' (peg_N D r) _ = _
    rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      peg_mk_mulSingle_ζ D a (lam a), ih, sum_insert ha]
    exact (peg_pow_val_add (peg_zP_pow_p D r) (lam a) (∑ t ∈ s, lam t)).symm

/-- ∏_t ζ(lam_t) 在 P 中 = ζ_P(Σlam)。 -/
lemma peg_mk_prod_ζ (lam : peg_T p r → ZMod p) :
    (↑(fun t => D.z ^ (lam t).val) : peg_P D r) = peg_ζP D r (∑ t, lam t) := by
  have h := peg_mk_prod_ζ_aux D lam univ
  simpa using h

/-- 描述子群 ≤ N。 -/
lemma peg_Dd_le_N (r : ℕ) : peg_Dd D r ≤ peg_N D r := by
  rintro f ⟨lam, hlam, hsum⟩
  have hf : f = fun t => D.z ^ (lam t).val := funext hlam
  rw [hf, ← QuotientGroup.eq_one_iff, peg_mk_prod_ζ D lam, hsum]
  simp [peg_ζP]

/-- N = 描述子群（中央积的两种定义一致）。 -/
lemma peg_N_eq_Dd (r : ℕ) : peg_N D r = peg_Dd D r :=
  le_antisymm (peg_N_le_Dd D r) (peg_Dd_le_N D r)

/-- z_P ≠ 1。 -/
lemma peg_zP_ne_one (hp : p.Prime) (r : ℕ) : peg_zP D r ≠ 1 := by
  intro h
  have hmem : (Pi.mulSingle (0 : peg_T p r) D.z : peg_T p r → B) ∈ peg_N D r :=
    (QuotientGroup.eq_one_iff _).mp h
  rw [peg_N_eq_Dd D r] at hmem
  obtain ⟨lam, hlam, hsum⟩ := hmem
  have hlameq : lam = (Pi.single (0 : peg_T p r) (1 : ZMod p) : peg_T p r → ZMod p) := by
    funext s
    apply peg_pow_val_inj hp D.hz_ne D.hz_pow
    show D.z ^ (lam s).val = D.z ^ ((Pi.single (0 : peg_T p r) (1 : ZMod p) : peg_T p r → ZMod p) s).val
    rw [← hlam s]
    by_cases hs : s = 0 <;>
      simp [Pi.mulSingle_apply, Pi.single_apply, hs, peg_ζ_one D]
  rw [hlameq] at hsum
  simp [Pi.single_apply] at hsum
  haveI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero hsum

/-- ζ_P 单射。 -/
lemma peg_ζP_inj (hp : p.Prime) (r : ℕ) : Injective (peg_ζP D r) :=
  peg_pow_val_inj hp (peg_zP_ne_one D hp r) (peg_zP_pow_p D r)

/-- ζ_P(c)=1 ⟺ c=0。 -/
lemma peg_ζP_eq_one_iff (hp : p.Prime) (r : ℕ) (c : ZMod p) :
    peg_ζP D r c = 1 ↔ c = 0 := by
  constructor
  · intro h
    apply peg_ζP_inj D hp r
    rw [h]
    simp [peg_ζP]
  · intro h
    rw [h]
    simp [peg_ζP]

/-- 直积上的剩余映射。 -/
def peg_LPi (f : peg_T p r → B) : peg_Rows p r := fun t => D.L (f t)

/-- 直积剩余同态（乘法化值域）。 -/
def peg_LhomPi (r : ℕ) : (peg_T p r → B) →* Multiplicative (peg_Rows p r) where
  toFun f := Multiplicative.ofAdd (peg_LPi D f)
  map_one' := by
    show Multiplicative.ofAdd (peg_LPi D 1) = 1
    have : peg_LPi D (1 : peg_T p r → B) = 0 := funext fun t => D.hL_one
    rw [this]
    rfl
  map_mul' f g := by
    show Multiplicative.ofAdd (peg_LPi D (f * g)) =
      Multiplicative.ofAdd (peg_LPi D f) * Multiplicative.ofAdd (peg_LPi D g)
    rw [← ofAdd_add]
    congr 1
    funext t
    show D.L ((f * g) t) = (peg_LPi D f + peg_LPi D g) t
    rw [Pi.mul_apply, D.hL_mul]
    rfl

/-- N 在剩余同态核中。 -/
lemma peg_N_le_ker_Lhom (r : ℕ) : peg_N D r ≤ (peg_LhomPi D r).ker := by
  intro f hf
  rw [peg_N_eq_Dd D r] at hf
  obtain ⟨lam, hlam, -⟩ := hf
  rw [MonoidHom.mem_ker]
  show Multiplicative.ofAdd (peg_LPi D f) = 1
  have : peg_LPi D f = 0 := by
    funext t
    show D.L (f t) = (0 : peg_Rows p r) t
    rw [hlam t, peg_L_z_pow D]
    rfl
  rw [this]
  rfl

/-- P 上的剩余同态 L。 -/
def peg_LP (r : ℕ) : peg_P D r →* Multiplicative (peg_Rows p r) :=
  QuotientGroup.lift (peg_N D r) (peg_LhomPi D r) (peg_N_le_ker_Lhom D r)

/-- L 的加法值。 -/
def peg_LPv (r : ℕ) (v : peg_P D r) : peg_Rows p r := (peg_LP D r v).toAdd

/-- L 在代表元上的值。 -/
lemma peg_LPv_mk (f : peg_T p r → B) : peg_LPv D r ↑f = peg_LPi D f := by
  show (peg_LP D r ↑f).toAdd = peg_LPi D f
  rw [peg_LP, QuotientGroup.lift_mk']
  rfl

/-- L 乘法化（加法值）。 -/
lemma peg_LPv_mul (r : ℕ) (v w : peg_P D r) :
    peg_LPv D r (v * w) = peg_LPv D r v + peg_LPv D r w := by
  show (peg_LP D r (v * w)).toAdd = _
  rw [map_mul, toAdd_mul]
  rfl

/-- L 满射。 -/
lemma peg_LP_surjective (r : ℕ) : Surjective (peg_LP D r) := by
  intro y
  choose f hf using fun t => D.hL_surj (y.toAdd t)
  refine ⟨↑f, ?_⟩
  show peg_LP D r ↑f = y
  rw [peg_LP, QuotientGroup.lift_mk']
  show Multiplicative.ofAdd (peg_LPi D f) = y
  have : peg_LPi D f = y.toAdd := funext hf
  rw [this]; simp

/-- P 的幂公式 v^q=ζ_P(Σ_t Q(Lv_t))。 -/
lemma peg_pow_q_P (r : ℕ) (v : peg_P D r) :
    v ^ (p ^ (k - 1)) = peg_ζP D r (∑ t, peg_Q (peg_LPv D r v t)) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (peg_N D r) v
  rw [← map_pow]
  have hf : f ^ (p ^ (k - 1)) = fun t => D.z ^ (peg_Q (peg_LPi D f t)).val := by
    funext t
    rw [Pi.pow_apply, D.hpow]
    rfl
  rw [hf, QuotientGroup.mk'_apply, peg_mk_prod_ζ D, QuotientGroup.mk'_apply, peg_LPv_mk D f]

/-- E 在直积上的作用：平移指标 + 每拷贝 σ^j 旋转。 -/
def peg_αPi (a : peg_T p r) (j : ZMod p) : MulAut (peg_T p r → B) where
  toFun f := fun t => (D.σ ^ j.val) (f (t - a))
  invFun f := fun t => (D.σ ^ j.val).symm (f (t + a))
  left_inv f := funext fun t => by
    show (D.σ ^ j.val).symm ((D.σ ^ j.val) (f (t + a - a))) = f t
    rw [add_sub_cancel_right]
    exact MulEquiv.symm_apply_apply _ _
  right_inv f := funext fun t => by
    show (D.σ ^ j.val) ((D.σ ^ j.val).symm (f (t - a + a))) = f t
    rw [sub_add_cancel]
    exact MulEquiv.apply_symm_apply _ _
  map_mul' f g := funext fun t => by
    show (D.σ ^ j.val) ((f * g) (t - a)) =
      (D.σ ^ j.val) (f (t - a)) * (D.σ ^ j.val) (g (t - a))
    rw [Pi.mul_apply, map_mul]

/-- αPi 逐点公式。 -/
lemma peg_αPi_apply (a : peg_T p r) (j : ZMod p) (f : peg_T p r → B) (t : peg_T p r) :
    peg_αPi D a j f t = (D.σ ^ j.val) (f (t - a)) := rfl

/-- αPi 保描述子群（λ 平移）。 -/
lemma peg_αPi_mem_Dd (a : peg_T p r) (j : ZMod p) {f : peg_T p r → B}
    (hf : f ∈ peg_Dd D r) : peg_αPi D a j f ∈ peg_Dd D r := by
  obtain ⟨lam, hlam, hsum⟩ := hf
  refine ⟨fun s => lam (s - a), fun s => ?_, ?_⟩
  · show (D.σ ^ j.val) (f (s - a)) = D.z ^ (lam (s - a)).val
    rw [hlam (s - a), map_pow, peg_σ_pow_z D]
  · rw [← hsum]
    exact Equiv.sum_comp (Equiv.subRight a) lam

/-- αPi 保 N。 -/
lemma peg_αPi_mem_N (a : peg_T p r) (j : ZMod p) {f : peg_T p r → B}
    (hf : f ∈ peg_N D r) : peg_αPi D a j f ∈ peg_N D r := by
  rw [peg_N_eq_Dd D r] at hf ⊢
  exact peg_αPi_mem_Dd D a j hf

/-- E 作用下降到 P（同态版）。 -/
def peg_αP_hom (r : ℕ) (a : peg_T p r) (j : ZMod p) : peg_P D r →* peg_P D r :=
  QuotientGroup.lift (peg_N D r)
    ((QuotientGroup.mk' (peg_N D r)).comp (peg_αPi D a j).toMonoidHom)
    (by
      intro f hf
      rw [MonoidHom.mem_ker]
      show QuotientGroup.mk' (peg_N D r) (peg_αPi D a j f) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact peg_αPi_mem_N D a j hf)

/-- αP 在代表元上的值。 -/
lemma peg_αP_hom_mk (a : peg_T p r) (j : ZMod p) (f : peg_T p r → B) :
    peg_αP_hom D r a j ↑f = ↑(peg_αPi D a j f) := by
  show QuotientGroup.lift (peg_N D r) _ _ ↑f = _
  rw [QuotientGroup.lift_mk']
  rfl

/-- E 在 P 上的作用（自同构）。 -/
def peg_αP (r : ℕ) (a : peg_T p r) (j : ZMod p) : MulAut (peg_P D r) where
  toFun := peg_αP_hom D r a j
  invFun := peg_αP_hom D r (-a) (-j)
  left_inv v := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (peg_N D r) v
    rw [QuotientGroup.mk'_apply, peg_αP_hom_mk D a j f, peg_αP_hom_mk D (-a) (-j)]
    congr 1
    funext t
    show (D.σ ^ (-j).val) ((D.σ ^ j.val) (f (t - -a - a))) = f t
    rw [sub_neg_eq_add, add_sub_cancel_right, ← MulAut.mul_apply,
      ← peg_σ_pow_add D (-j) j, neg_add_cancel]
    simp
  right_inv v := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (peg_N D r) v
    rw [QuotientGroup.mk'_apply, peg_αP_hom_mk D (-a) (-j) f, peg_αP_hom_mk D a j]
    congr 1
    funext t
    show (D.σ ^ j.val) ((D.σ ^ (-j).val) (f (t - a - -a))) = f t
    rw [sub_neg_eq_add, sub_add_cancel, ← MulAut.mul_apply,
      ← peg_σ_pow_add D j (-j), add_neg_cancel]
    simp
  map_mul' v w := map_mul (peg_αP_hom D r a j) v w

/-- αP 在代表元上的值。 -/
lemma peg_αP_mk (a : peg_T p r) (j : ZMod p) (f : peg_T p r → B) :
    peg_αP D r a j ↑f = ↑(peg_αPi D a j f) :=
  peg_αP_hom_mk D a j f

/-- αP 加法性。 -/
lemma peg_αP_add (a a' : peg_T p r) (j j' : ZMod p) :
    peg_αP D r (a + a') (j + j') = peg_αP D r a j * peg_αP D r a' j' := by
  ext v
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (peg_N D r) v
  rw [QuotientGroup.mk'_apply, peg_αP_mk D, MulAut.mul_apply, peg_αP_mk D, peg_αP_mk D]
  congr 1
  funext t
  show (D.σ ^ (j + j').val) (f (t - (a + a'))) =
    (D.σ ^ j.val) ((D.σ ^ j'.val) (f (t - a - a')))
  rw [peg_σ_pow_add D, MulAut.mul_apply, sub_add_eq_sub_sub]

/-- αP 零元。 -/
lemma peg_αP_zero (r : ℕ) : peg_αP D r 0 0 = 1 := by
  ext v
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (peg_N D r) v
  rw [QuotientGroup.mk'_apply, peg_αP_mk D]
  congr 1
  funext t
  show (D.σ ^ (0 : ZMod p).val) (f (t - 0)) = f t
  simp

/-- E=F_p^r×F_p 到 Aut(P) 的同态。 -/
def peg_φ (r : ℕ) : Multiplicative (peg_T p r × ZMod p) →* MulAut (peg_P D r) where
  toFun e := peg_αP D r (Multiplicative.toAdd e).1 (Multiplicative.toAdd e).2
  map_one' := peg_αP_zero D r
  map_mul' e e' := by
    show peg_αP D r (Multiplicative.toAdd (e * e')).1 (Multiplicative.toAdd (e * e')).2 = _
    rw [toAdd_mul, Prod.fst_add, Prod.snd_add, peg_αP_add D]

/-- 半直积 G_r=P⋊E。 -/
abbrev peg_G (r : ℕ) :=
  peg_P D r ⋊[peg_φ D r] Multiplicative (peg_T p r × ZMod p)

/-- φ 逐点公式。 -/
lemma peg_φ_apply (r : ℕ) (e : Multiplicative (peg_T p r × ZMod p)) :
    peg_φ D r e = peg_αP D r (Multiplicative.toAdd e).1 (Multiplicative.toAdd e).2 := rfl

/-- 直积 dl≤2。 -/
lemma peg_dl_pi (D : PegBase p k B) (r : ℕ) : peg_dl_le 2 (peg_T p r → B) := by
  unfold peg_dl_le
  rw [Subgroup.eq_bot_iff_forall]
  intro f hf
  funext t
  have hev : Surjective (Pi.evalMonoidHom (fun _ : peg_T p r => B) t) := by
    intro b
    exact ⟨Pi.mulSingle t b, by simp⟩
  have hmap := Subgroup.map_derivedSeries_eq hev 2
  have hdl : Subgroup.derivedSeries B 2 = ⊥ := D.hdl
  rw [hdl] at hmap
  have hmem : f t ∈ (Subgroup.derivedSeries (peg_T p r → B) 2).map
      (Pi.evalMonoidHom (fun _ : peg_T p r => B) t) := ⟨f, hf, rfl⟩
  rw [hmap] at hmem
  have : f t = 1 := Subgroup.mem_bot.mp hmem
  rw [this]
  rfl

/-- P dl≤2（商）。 -/
lemma peg_dl_P (r : ℕ) : peg_dl_le 2 (peg_P D r) := by
  unfold peg_dl_le
  have h := Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (peg_N D r)) 2
  have hpi : Subgroup.derivedSeries (peg_T p r → B) 2 = ⊥ := peg_dl_pi D r
  rw [← h, hpi, Subgroup.map_bot]

/-- 交换群 dl≤1。 -/
lemma peg_dl_comm {G : Type*} [CommGroup G] : peg_dl_le 1 G := by
  unfold peg_dl_le
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
  apply le_antisymm _ bot_le
  rw [Subgroup.commutator_le]
  intro x _ y _
  rw [Subgroup.mem_bot]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y)

/-- G_r dl≤3。 -/
lemma peg_dl_G (r : ℕ) : peg_dl_le 3 (peg_G D r) := by
  have hD1 : Subgroup.derivedSeries (peg_G D r) 1 ≤
      (SemidirectProduct.inl (φ := peg_φ D r)).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    intro x hx
    rw [MonoidHom.mem_ker]
    have hmem : SemidirectProduct.rightHom x ∈
        (Subgroup.derivedSeries (peg_G D r) 1).map SemidirectProduct.rightHom :=
      ⟨x, hx, rfl⟩
    rw [Subgroup.map_derivedSeries_eq SemidirectProduct.rightHom_surjective] at hmem
    have hcomm : Subgroup.derivedSeries (Multiplicative (peg_T p r × ZMod p)) 1 = ⊥ :=
      peg_dl_comm
    rw [hcomm] at hmem
    exact Subgroup.mem_bot.mp hmem
  have hD2 : Subgroup.derivedSeries (peg_G D r) 2 ≤
      (Subgroup.derivedSeries (peg_P D r) 1).map SemidirectProduct.inl := by
    show Subgroup.derivedSeries (peg_G D r) (1 + 1) ≤ _
    rw [Subgroup.derivedSeries_succ]
    calc ⁅Subgroup.derivedSeries (peg_G D r) 1, Subgroup.derivedSeries (peg_G D r) 1⁆
        ≤ ⁅(SemidirectProduct.inl (φ := peg_φ D r)).range,
            (SemidirectProduct.inl (φ := peg_φ D r)).range⁆ :=
          Subgroup.commutator_mono hD1 hD1
      _ = Subgroup.map SemidirectProduct.inl ⁅(⊤ : Subgroup (peg_P D r)), ⊤⁆ := by
          rw [Subgroup.map_commutator, Subgroup.map_top]
      _ = (Subgroup.derivedSeries (peg_P D r) 1).map SemidirectProduct.inl := rfl
  have hD3 : Subgroup.derivedSeries (peg_G D r) 3 ≤ ⊥ := by
    show Subgroup.derivedSeries (peg_G D r) (2 + 1) ≤ ⊥
    rw [Subgroup.derivedSeries_succ]
    calc ⁅Subgroup.derivedSeries (peg_G D r) 2, Subgroup.derivedSeries (peg_G D r) 2⁆
        ≤ ⁅(Subgroup.derivedSeries (peg_P D r) 1).map SemidirectProduct.inl,
            (Subgroup.derivedSeries (peg_P D r) 1).map SemidirectProduct.inl⁆ :=
          Subgroup.commutator_mono hD2 hD2
      _ = Subgroup.map SemidirectProduct.inl ⁅Subgroup.derivedSeries (peg_P D r) 1,
            Subgroup.derivedSeries (peg_P D r) 1⁆ := by
          rw [Subgroup.map_commutator]
      _ = (Subgroup.derivedSeries (peg_P D r) 2).map SemidirectProduct.inl := rfl
      _ = ⊥ := by
          have hP : Subgroup.derivedSeries (peg_P D r) 2 = ⊥ := peg_dl_P D r
          rw [hP, Subgroup.map_bot]
  unfold peg_dl_le
  exact le_antisymm hD3 bot_le

/-- g^p 剩余行 w_t=Σ_c S^{cj}u_{t-ca}。 -/
def peg_w (u : peg_Rows p r) (a : peg_T p r) (j : ZMod p) : peg_Rows p r :=
  fun t => ∑ c : ZMod p, peg_shift^[(c * j).val] (u (t - c • a))

/-- L(αP v) 公式。 -/
lemma peg_LPv_αP (a : peg_T p r) (j : ZMod p) (v : peg_P D r) (t : peg_T p r) :
    peg_LPv D r (peg_αP D r a j v) t =
      peg_shift^[j.val] (peg_LPv D r v (t - a)) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (peg_N D r) v
  rw [QuotientGroup.mk'_apply, peg_αP_mk D, peg_LPv_mk D, peg_LPv_mk D]
  show D.L (peg_αPi D a j f t) = peg_shift^[j.val] (D.L (f (t - a)))
  rw [peg_αPi_apply, peg_σ_pow_apply, peg_L_σ_iterate D]

/-- 有序有限积（range 上，左结合）。 -/
def peg_prodRange {G : Type*} [Monoid G] (f : ℕ → G) : ℕ → G
  | 0 => 1
  | m + 1 => peg_prodRange f m * f m

/-- L(1)=0。 -/
lemma peg_LPv_one (r : ℕ) : peg_LPv D r 1 = 0 := by
  show (peg_LP D r 1).toAdd = 0
  rw [map_one]
  rfl

/-- nsmul 指标 = ZMod 标量乘。 -/
lemma peg_nsmul_T (m : ℕ) (a : peg_T p r) : m • a = (m : ZMod p) • a := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]

/-- L(有序积) = 移位行求和。 -/
lemma peg_LPv_prodRange_apply (a : peg_T p r) (j : ZMod p) (v : peg_P D r)
    (m : ℕ) (t : peg_T p r) :
    peg_LPv D r (peg_prodRange (fun s => peg_αP D r (s • a) (s • j) v) m) t =
      ∑ s ∈ range m, peg_shift^[((s : ZMod p) * j).val]
        (peg_LPv D r v (t - (s : ZMod p) • a)) := by
  induction m with
  | zero => simp [peg_prodRange, peg_LPv_one D]
  | succ m ih =>
    show peg_LPv D r (peg_prodRange (fun s => peg_αP D r (s • a) (s • j) v) m *
      peg_αP D r (m • a) (m • j) v) t = _
    rw [peg_LPv_mul D, Pi.add_apply, ih, sum_range_succ, peg_LPv_αP D]
    congr 1
    rw [nsmul_eq_mul, peg_nsmul_T]

/-- 半直积幂的左右分量。 -/
lemma peg_pow_left (g : peg_G D r) (m : ℕ) :
    (g ^ m).left = peg_prodRange
        (fun s => peg_αP D r (s • (Multiplicative.toAdd g.right).1)
          (s • (Multiplicative.toAdd g.right).2) g.left) m ∧
      Multiplicative.toAdd (g ^ m).right = m • Multiplicative.toAdd g.right := by
  induction m with
  | zero => simp [peg_prodRange]
  | succ m ih =>
    constructor
    · rw [pow_succ, SemidirectProduct.mul_left, ih.1]
      show peg_prodRange _ m * peg_φ D r (g ^ m).right g.left = _
      rw [peg_φ_apply, ih.2, Prod.smul_fst, Prod.smul_snd]
      rfl
    · rw [pow_succ, SemidirectProduct.mul_right, toAdd_mul, ih.2, succ_nsmul, add_comm]

/-- L((g^p).left)=w。 -/
lemma peg_w_eq_LPv_pow (g : peg_G D r) :
    peg_LPv D r (g ^ p).left = peg_w (peg_LPv D r g.left)
      (Multiplicative.toAdd g.right).1 (Multiplicative.toAdd g.right).2 := by
  funext t
  rw [(peg_pow_left D g p).1, peg_LPv_prodRange_apply D]
  show _ = ∑ c : ZMod p, peg_shift^[(c * (Multiplicative.toAdd g.right).2).val]
    (peg_LPv D r g.left (t - c • (Multiplicative.toAdd g.right).1))
  rw [peg_sum_zmod]

/-- w_{t+a}=S^j w_t。 -/
lemma peg_w_add_a (u : peg_Rows p r) (a : peg_T p r) (j : ZMod p) (t : peg_T p r) :
    peg_w u a j (t + a) = peg_shift^[j.val] (peg_w u a j t) := by
  funext i
  show (∑ c : ZMod p, peg_shift^[(c * j).val] (u (t + a - c • a))) i =
    peg_shift^[j.val] (peg_w u a j t) i
  rw [Finset.sum_apply, peg_shift_iterate_apply]
  show (∑ c : ZMod p, peg_shift^[(c * j).val] (u (t + a - c • a)) i) =
    peg_w u a j t (i + (j.val : ZMod p))
  show _ = (∑ c : ZMod p, peg_shift^[(c * j).val] (u (t - c • a))) (i + (j.val : ZMod p))
  rw [Finset.sum_apply]
  simp only [peg_shift_iterate_apply, ZMod.natCast_zmod_val]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
    (fun c => u (t + a - c • a) (i + c * j))]
  apply Finset.sum_congr rfl
  intro c _
  show u (t + a - (c + 1) • a) (i + (c + 1) * j) = u (t - c • a) (i + j + c * j)
  have h1 : t + a - (c + 1) • a = t - c • a := by
    funext s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : i + (c + 1) * j = i + j + c * j := by ring
  rw [h1, h2]

/-- Q(w_t) 平移 a 不变。 -/
lemma peg_Q_w_add (u : peg_Rows p r) (a : peg_T p r) (j : ZMod p) (t : peg_T p r) :
    peg_Q (peg_w u a j (t + a)) = peg_Q (peg_w u a j t) := by
  rw [peg_w_add_a, peg_Q_shift_iterate]

/-- 平移不变函数在 F_p^r 上求和为零（超平面截面）。 -/
lemma peg_sum_eq_zero_of_add_invariant [Fact p.Prime] {F : peg_T p r → ZMod p} {a : peg_T p r}
    (ha : a ≠ 0) (hF : ∀ t, F (t + a) = F t) : ∑ t, F t = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    apply ha
    funext i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩
  have hsmul : ∀ (c : ZMod p) (t : peg_T p r), F (t + c • a) = F t := by
    intro c t
    have hca : c • a = c.val • a := by
      funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hca]
    induction c.val with
    | zero => simp
    | succ n ih =>
      have : t + (n + 1) • a = (t + n • a) + a := by
        rw [succ_nsmul]
        abel
      rw [this, hF, ih]
  let e : peg_T p r ≃ {y : peg_T p r // y i0 = 0} × ZMod p :=
    ⟨fun t => ⟨⟨t - (t i0 / a i0) • a, by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi0, sub_self]⟩, t i0⟩,
     fun x => x.1.1 + (x.2 / a i0) • a,
     fun t => by
      show t - (t i0 / a i0) • a + (t i0 / a i0) • a = t
      rw [sub_add_cancel],
     fun x => by
      obtain ⟨⟨y, hy⟩, c⟩ := x
      apply Prod.ext
      · apply Subtype.ext
        show y + (c / a i0) • a -
            ((y + (c / a i0) • a) i0 / a i0) • a = y
        have hcoord : (y + (c / a i0) • a) i0 = c := by
          rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi0, hy, zero_add]
        rw [hcoord, add_sub_cancel_right]
      · show (y + (c / a i0) • a) i0 = c
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi0, hy, zero_add]⟩
  rw [Fintype.sum_equiv e F (fun x => F (e.symm x))
    (fun t => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro y _
  have : ∀ c : ZMod p, F (e.symm (y, c)) = F y.1 := by
    intro c
    show F (y.1 + (c / a i0) • a) = F y.1
    exact hsmul _ _
  rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_const, Finset.card_univ,
    ZMod.card]
  simp [nsmul_eq_mul]

/-- a=j=0 时 w=0。 -/
lemma peg_w_zero_zero (u : peg_Rows p r) (t : peg_T p r) :
    peg_w u 0 0 t = 0 := by
  funext i
  show (∑ c : ZMod p, peg_shift^[(c * (0 : ZMod p)).val] (u (t - c • (0 : peg_T p r)))) i =
    (0 : ZMod p → ZMod p) i
  rw [Finset.sum_apply]
  have hc : ∀ c : ZMod p, c • (0 : peg_T p r) = 0 :=
    fun c => funext fun s => by simp [Pi.smul_apply, smul_eq_mul]
  simp only [mul_zero, hc, sub_zero, ZMod.val_zero, Function.iterate_zero, id,
    Pi.zero_apply]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  simp [nsmul_eq_mul]

/-- a=0,j≠0 时 w_t 对角。 -/
lemma peg_w_zero_ne [Fact p.Prime] (u : peg_Rows p r) (t : peg_T p r)
    {j : ZMod p} (hj : j ≠ 0) :
    peg_w u 0 j t = fun _ => ∑ i, u t i := by
  funext i
  show (∑ c : ZMod p, peg_shift^[(c * j).val] (u (t - c • (0 : peg_T p r)))) i =
    ∑ i', u t i'
  rw [Finset.sum_apply]
  have hc : ∀ c : ZMod p, c • (0 : peg_T p r) = 0 :=
    fun c => funext fun s => by simp [Pi.smul_apply, smul_eq_mul]
  simp only [hc, sub_zero, peg_shift_iterate_apply, ZMod.natCast_zmod_val]
  exact Equiv.sum_comp ((Equiv.mulRight₀ j hj).trans (Equiv.addLeft i)) (u t)

/-- Q(常行)=常数（Fermat）。 -/
lemma peg_Q_const [Fact p.Prime] (s : ZMod p) : peg_Q (fun _ => s) = s := by
  unfold peg_Q
  rw [Finset.prod_const, Finset.card_univ]
  exact FiniteField.pow_card s

/-- Q(零行)=0。 -/
lemma peg_Q_zero_row : peg_Q (0 : ZMod p → ZMod p) = 0 := by
  unfold peg_Q
  exact Finset.prod_eq_zero (Finset.mem_univ 0) rfl

/-- Σ_t Q(w_t) 分情形。 -/
lemma peg_sum_Q_w [Fact p.Prime] (u : peg_Rows p r) (a : peg_T p r) (j : ZMod p) :
    ∑ t, peg_Q (peg_w u a j t) =
      if a = 0 ∧ j ≠ 0 then ∑ t, ∑ i, u t i else 0 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hj : j = 0
    · subst hj
      rw [if_neg (by simp)]
      apply Finset.sum_eq_zero
      intro t _
      rw [peg_w_zero_zero, peg_Q_zero_row]
    · rw [if_pos ⟨rfl, hj⟩]
      apply Finset.sum_congr rfl
      intro t _
      rw [peg_w_zero_ne u t hj, peg_Q_const]
  · rw [if_neg (fun h => ha h.1)]
    exact peg_sum_eq_zero_of_add_invariant ha (fun t => peg_Q_w_add u a j t)

/-- 线性泛函 Λ(u)=Σ_tΣ_i u_ti（乘法化）。 -/
def peg_Λhom (r : ℕ) : Multiplicative (peg_Rows p r) →* Multiplicative (ZMod p) where
  toFun y := Multiplicative.ofAdd (∑ t, ∑ i, y.toAdd t i)
  map_one' := by simp
  map_mul' y z := by
    show Multiplicative.ofAdd (∑ t, ∑ i, (y * z).toAdd t i) = _
    rw [toAdd_mul, ← ofAdd_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rfl

/-- Λ 满射。 -/
lemma peg_Λhom_surjective (r : ℕ) : Surjective (peg_Λhom (p := p) r) := by
  intro y
  refine ⟨Multiplicative.ofAdd
    (fun (t : peg_T p r) (i : ZMod p) => if t = 0 ∧ i = 0 then y.toAdd else 0), ?_⟩
  show Multiplicative.ofAdd
      (∑ t, ∑ i, (fun (t : peg_T p r) (i : ZMod p) => if t = 0 ∧ i = 0 then y.toAdd else 0) t i) = y
  have hsum : (∑ t, ∑ i, (fun (t : peg_T p r) (i : ZMod p) => if t = 0 ∧ i = 0 then y.toAdd else 0) t i) =
      y.toAdd := by
    have h1 : ∀ t : peg_T p r,
        (∑ i, (fun (t : peg_T p r) (i : ZMod p) => if t = 0 ∧ i = 0 then y.toAdd else 0) t i) =
          if t = 0 then y.toAdd else 0 := by
      intro t
      by_cases ht : t = 0 <;> simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => h1 t)]
    simp
  rw [hsum]
  simp

/-- Ψ=Λ∘L : P→F_p。 -/
def peg_Ψ (r : ℕ) : peg_P D r →* Multiplicative (ZMod p) :=
  (peg_Λhom r).comp (peg_LP D r)

/-- Ψ 逐点公式。 -/
lemma peg_Ψ_apply (r : ℕ) (v : peg_P D r) :
    peg_Ψ D r v = Multiplicative.ofAdd (∑ t, ∑ i, peg_LPv D r v t i) := rfl

/-- Ψ(v)≠1 ⟺ Λ(Lv)≠0。 -/
lemma peg_Ψ_ne_one_iff (r : ℕ) (v : peg_P D r) :
    peg_Ψ D r v ≠ 1 ↔ (∑ t, ∑ i, peg_LPv D r v t i) ≠ 0 := by
  rw [peg_Ψ_apply D]
  constructor
  · intro h hsum
    apply h
    rw [hsum]
    rfl
  · intro h heq
    apply h
    have h2 := congrArg Multiplicative.toAdd heq
    simpa using h2

/-- Ψ 满射。 -/
lemma peg_Ψ_surjective (r : ℕ) : Surjective (peg_Ψ D r) :=
  (peg_Λhom_surjective r).comp (peg_LP_surjective D r)

/-- p•指标=0。 -/
lemma peg_p_smul_T (a : peg_T p r) : p • a = 0 := by
  funext i
  rw [Pi.smul_apply, Pi.zero_apply]
  simp [nsmul_eq_mul]

/-- g^{pq} 公式。 -/
lemma peg_pow_pq (g : peg_G D r) :
    g ^ (p * p ^ (k - 1)) = SemidirectProduct.inl (peg_ζP D r
      (∑ t, peg_Q (peg_w (peg_LPv D r g.left)
        (Multiplicative.toAdd g.right).1 (Multiplicative.toAdd g.right).2 t))) := by
  have hright : (g ^ p).right = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one, (peg_pow_left D g p).2]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
      Prod.snd_zero]
    · exact peg_p_smul_T _
    · simp [nsmul_eq_mul]
  have hgp : g ^ p = SemidirectProduct.inl (g ^ p).left := by
    ext <;> simp [hright]
  calc g ^ (p * p ^ (k - 1)) = (g ^ p) ^ (p ^ (k - 1)) := pow_mul g p _
    _ = (SemidirectProduct.inl (g ^ p).left) ^ (p ^ (k - 1)) := by
          rw [hgp]; simp
    _ = SemidirectProduct.inl ((g ^ p).left ^ (p ^ (k - 1))) := (map_pow _ _ _).symm
    _ = SemidirectProduct.inl (peg_ζP D r
          (∑ t, peg_Q (peg_LPv D r (g ^ p).left t))) := by rw [peg_pow_q_P D]
    _ = SemidirectProduct.inl (peg_ζP D r
          (∑ t, peg_Q (peg_w (peg_LPv D r g.left)
            (Multiplicative.toAdd g.right).1 (Multiplicative.toAdd g.right).2 t))) := by
          rw [peg_w_eq_LPv_pow D]

/-- g^{pq}≠1 刻画。 -/
lemma peg_pow_pq_ne_one_iff (hp : p.Prime) (g : peg_G D r) :
    g ^ (p * p ^ (k - 1)) ≠ 1 ↔
      (Multiplicative.toAdd g.right).1 = 0 ∧ (Multiplicative.toAdd g.right).2 ≠ 0 ∧
        peg_Ψ D r g.left ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [peg_pow_pq D, ← map_one SemidirectProduct.inl, ne_eq, SemidirectProduct.inl_inj,
    peg_ζP_eq_one_iff D hp, peg_sum_Q_w, peg_Ψ_ne_one_iff D]
  split_ifs with h
  · simp [h]
  · constructor
    · intro hne
      exact (hne rfl).elim
    · rintro ⟨h1, h2, -⟩
      exact absurd ⟨h1, h2⟩ h

/-- (g^{pq})^p=1。 -/
lemma peg_pow_pq_pow_p (g : peg_G D r) : (g ^ (p * p ^ (k - 1))) ^ p = 1 := by
  rw [peg_pow_pq D, ← map_pow]
  have h : (peg_ζP D r (∑ t, peg_Q (peg_w (peg_LPv D r g.left)
      (Multiplicative.toAdd g.right).1 (Multiplicative.toAdd g.right).2 t))) ^ p = 1 := by
    show (peg_zP D r ^ _) ^ p = 1
    rw [← pow_mul, mul_comm _ p, pow_mul, peg_zP_pow_p D, one_pow]
  rw [h, map_one]


/-- g^n≠1 刻画（n=p^k·m，p∤m）。 -/
lemma peg_pow_n_ne_one_iff (hp : p.Prime) (hk : 2 ≤ k) {n : ℕ}
    (hpk : p ^ k ∣ n) (hpm : ¬ p ^ (k + 1) ∣ n) (g : peg_G D r) :
    g ^ n ≠ 1 ↔ (Multiplicative.toAdd g.right).1 = 0 ∧
      (Multiplicative.toAdd g.right).2 ≠ 0 ∧ peg_Ψ D r g.left ≠ 1 := by
  obtain ⟨m, hm⟩ := hpk
  have hpm' : ¬ p ∣ m := by
    rintro ⟨t, ht⟩
    apply hpm
    refine ⟨t, ?_⟩
    rw [hm, ht, pow_succ]
    ring
  have hcop : Nat.Coprime m p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm').symm
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
    rw [pow_succ']
  have hgn : g ^ n = (g ^ (p * p ^ (k - 1))) ^ m := by
    rw [hm, hpk_eq, pow_mul]
  rw [hgn, ← peg_pow_pq_ne_one_iff D hp g]
  constructor
  · intro h h1
    apply h
    rw [h1, one_pow]
  · intro h hm1
    apply h
    have hord1 : orderOf (g ^ (p * p ^ (k - 1))) ∣ m :=
      orderOf_dvd_iff_pow_eq_one.mpr hm1
    have hord2 : orderOf (g ^ (p * p ^ (k - 1))) ∣ p :=
      orderOf_dvd_iff_pow_eq_one.mpr (peg_pow_pq_pow_p D g)
    have hgcd : Nat.gcd m p = 1 := hcop
    have horddvd := Nat.dvd_gcd hord1 hord2
    rw [hgcd] at horddvd
    have hord : orderOf (g ^ (p * p ^ (k - 1))) = 1 := Nat.dvd_one.mp horddvd
    exact orderOf_eq_one_iff.mp hord

/-- exp G_r ∤ n（失败元存在）。 -/
lemma peg_exponent_not_dvd (hp : p.Prime) (hk : 2 ≤ k) {n : ℕ}
    (hpk : p ^ k ∣ n) (hpm : ¬ p ^ (k + 1) ∣ n) :
    ¬ Monoid.exponent (peg_G D r) ∣ n := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  push_neg
  obtain ⟨v, hv⟩ := peg_Ψ_surjective D r (Multiplicative.ofAdd 1)
  refine ⟨⟨v, Multiplicative.ofAdd (0, 1)⟩, ?_⟩
  rw [peg_pow_n_ne_one_iff D hp hk hpk hpm]
  refine ⟨rfl, one_ne_zero, ?_⟩
  show peg_Ψ D r v ≠ 1
  rw [hv]
  intro h
  have h2 := congrArg Multiplicative.toAdd h
  simp at h2

/-- 满射同态纤维等大：失败比例=(|H|-1)/|H|。 -/
lemma peg_fiber_ratio {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Surjective f) :
    ((univ.filter fun g => f g ≠ 1).card : ℚ) / Fintype.card G =
      ((Fintype.card H : ℚ) - 1) / Fintype.card H := by
  have hfiber : ∀ h : H, (univ.filter fun g => f g = h).card =
      (univ.filter fun g => f g = 1).card := by
    intro h
    obtain ⟨x0, hx0⟩ := hf h
    apply Finset.card_bij (fun g _ => x0⁻¹ * g)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [map_mul, map_inv, hx0, hg, inv_mul_cancel]
    · intro g1 _ g2 _ h12
      exact mul_left_cancel h12
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      refine ⟨x0 * g, ?_, inv_mul_cancel_left x0 g⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [map_mul, hx0, hg, mul_one]
  have hsum : Fintype.card G =
      Fintype.card H * (univ.filter fun g => f g = 1).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun x _ => mem_univ _)
    rw [Finset.card_univ] at h
    rw [h, Finset.sum_congr rfl (fun h _ => hfiber h), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hfilter : (univ.filter fun g => f g ≠ 1).card +
      (univ.filter fun g => f g = 1).card = Fintype.card G := by
    have h := Finset.card_filter_add_card_filter_not (s := univ) (fun g => f g ≠ 1)
    have hnot : (univ.filter fun g => ¬ f g ≠ 1) =
        (univ.filter fun g => f g = 1) :=
      Finset.filter_congr (fun g _ => by simp)
    rw [hnot, Finset.card_univ] at h
    exact h
  have hC : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hK : (Fintype.card H : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hsumQ : (Fintype.card G : ℚ) =
      Fintype.card H * (univ.filter fun g => f g = 1).card := by
    exact_mod_cast hsum
  have hfilterQ : ((univ.filter fun g => f g ≠ 1).card : ℚ) +
      (univ.filter fun g => f g = 1).card = Fintype.card G := by
    exact_mod_cast hfilter
  rw [div_eq_div_iff hC hK]
  have hA : ((univ.filter fun g => f g ≠ 1).card : ℚ) =
      Fintype.card G - (univ.filter fun g => f g = 1).card := by linarith
  have hB : ((univ.filter fun g => f g = 1).card : ℚ) * Fintype.card H =
      Fintype.card G := by
    rw [hsumQ]; ring
  rw [hA, sub_mul, hB]
  ring

/-- |G_r|=|P|·p^r·p。 -/
lemma peg_card_G [Fintype (peg_P D r)] [Fintype (peg_G D r)] :
    Fintype.card (peg_G D r) = Fintype.card (peg_P D r) * (p ^ r * p) := by
  rw [Fintype.card_congr SemidirectProduct.equivProd, Fintype.card_prod]
  congr 1
  simp [Fintype.card_prod, Fintype.card_fun]

/-- 失败计数 = Ψ 失败数 × (p-1)。 -/
lemma peg_fail_eq (hp : p.Prime) (hk : 2 ≤ k) {n : ℕ}
    (hpk : p ^ k ∣ n) (hpm : ¬ p ^ (k + 1) ∣ n)
    [Fintype (peg_P D r)] [Fintype (peg_G D r)] :
    peg_fail n (peg_G D r) =
      (univ.filter fun v => peg_Ψ D r v ≠ 1).card * (p - 1) := by
  have hcond : peg_fail n (peg_G D r) =
      (univ.filter fun g : peg_G D r =>
        (Multiplicative.toAdd g.right).1 = 0 ∧
          (Multiplicative.toAdd g.right).2 ≠ 0 ∧ peg_Ψ D r g.left ≠ 1).card := by
    unfold peg_fail
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    exact peg_pow_n_ne_one_iff D hp hk hpk hpm g
  rw [hcond, ← Fintype.card_subtype]
  have hequiv : {g : peg_G D r // (Multiplicative.toAdd g.right).1 = 0 ∧
        (Multiplicative.toAdd g.right).2 ≠ 0 ∧ peg_Ψ D r g.left ≠ 1} ≃
      {v : peg_P D r // peg_Ψ D r v ≠ 1} ×
        {e : peg_T p r × ZMod p // e.1 = 0 ∧ e.2 ≠ 0} :=
    { toFun := fun g => ⟨⟨g.1.left, g.2.2.2⟩,
        ⟨Multiplicative.toAdd g.1.right, g.2.1, g.2.2.1⟩⟩
      invFun := fun x => ⟨⟨x.1.1, Multiplicative.ofAdd x.2.1⟩, x.2.2.1, x.2.2.2, x.1.2⟩
      left_inv := fun g => by
        apply Subtype.ext
        ext <;> simp
      right_inv := fun x => by
        apply Prod.ext <;> simp }
  rw [Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_subtype]
  congr 1
  have hequiv2 : {e : peg_T p r × ZMod p // e.1 = 0 ∧ e.2 ≠ 0} ≃
      {j : ZMod p // j ≠ 0} :=
    { toFun := fun e => ⟨e.1.2, e.2.2⟩
      invFun := fun j => ⟨(0, j.1), rfl, j.2⟩
      left_inv := fun e => by
        apply Subtype.ext
        exact Prod.ext e.2.1.symm rfl
      right_inv := fun j => rfl }
  rw [Fintype.card_congr hequiv2, Fintype.card_subtype]
  simp [Finset.filter_ne']

end Base

/-- §3 主定理：dl≤3 族，失败概率恰 (p-1)^2/p^(r+2)。 -/
theorem peg_family {p k n : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpk : p ^ k ∣ n) (hpm : ¬ p ^ (k + 1) ∣ n)
    {B : Type} [Group B] [Fintype B] [NeZero p] (D : PegBase p k B) (r : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      peg_dl_le 3 G ∧ ¬ Monoid.exponent G ∣ n ∧
      (peg_fail n G : ℚ) / Fintype.card G = ((p : ℚ) - 1) ^ 2 / p ^ (r + 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (peg_P D r) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective (peg_N D r))
  haveI : Finite (peg_G D r) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  letI : Fintype (peg_P D r) := Fintype.ofFinite _
  letI : Fintype (peg_G D r) := Fintype.ofFinite _
  refine ⟨peg_G D r, inferInstance, inferInstance, peg_dl_G D r,
    peg_exponent_not_dvd D hp hk hpk hpm, ?_⟩
  have hratio := peg_fiber_ratio (peg_Ψ D r) (peg_Ψ_surjective D r)
  simp only [Fintype.card_multiplicative, ZMod.card] at hratio
  rw [peg_fail_eq D hp hk hpk hpm, peg_card_G D]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hcardP : (Fintype.card (peg_P D r) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hcast : (((univ.filter fun v => peg_Ψ D r v ≠ 1).card * (p - 1) : ℕ) : ℚ) =
      (univ.filter fun v => peg_Ψ D r v ≠ 1).card * ((p : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hcast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc ((univ.filter fun v => peg_Ψ D r v ≠ 1).card : ℚ) * ((p : ℚ) - 1) /
        ((Fintype.card (peg_P D r) : ℚ) * ((p : ℚ) ^ r * p))
      = (((univ.filter fun v => peg_Ψ D r v ≠ 1).card : ℚ) /
          Fintype.card (peg_P D r)) * (((p : ℚ) - 1) / ((p : ℚ) ^ r * p)) := by
        field_simp
    _ = (((p : ℚ) - 1) / p) * (((p : ℚ) - 1) / ((p : ℚ) ^ r * p)) := by
        congr 1
        have hfilter : (univ.filter fun v : peg_P D r => peg_Ψ D r v ≠ 1) =
            @Finset.filter (peg_P D r) (fun v => peg_Ψ D r v ≠ 1)
              (fun v => @instDecidableNot _ (Classical.propDecidable _)) univ :=
          (Finset.filter_congr_decidable univ _ _).symm
        rw [hfilter]
        exact hratio
    _ = ((p : ℚ) - 1) ^ 2 / p ^ (r + 2) := by
        rw [pow_add]
        field_simp

end Peg
