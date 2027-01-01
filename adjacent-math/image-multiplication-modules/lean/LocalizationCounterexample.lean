module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Tactic.Ring

/-! Leoreanu-Fotea–Cumpăratu 问题 9.2：局部化不保持像乘法模性质。
纸面证明见 `../paper/LocalizationCounterexample.md`。 -/

public section
open Set Submodule
namespace IMM

abbrev K := ZMod 2

/-- 像乘法模的原始定义。 -/
@[expose] def imm_prop (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] M, ∃ I : Ideal R, f.range = I • ⊤

/-- 最终常值序列环，把唯一的最终值作为第二坐标记录（两个截止点的最大值处比较即可见唯一性）。 -/
@[expose] def imm_R : Subring ((ℕ → K) × K) where
  carrier := {x | ∃ n : ℕ, ∀ i ≥ n, x.1 i = x.2}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun i hi => ?_⟩
    change a.1 i + b.1 i = a.2 + b.2
    rw [hn i (by omega), hm i (by omega)]
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun i hi => ?_⟩
    change a.1 i * b.1 i = a.2 * b.2
    rw [hn i (by omega), hm i (by omega)]
  neg_mem' := by
    rintro a ⟨n, hn⟩
    refine ⟨n, fun i hi => ?_⟩
    change -(a.1 i) = -a.2
    rw [hn i hi]

abbrev R := ↥imm_R
abbrev V := R × R

@[expose] def imm_at (i : ℕ) : R →+* K where
  toFun r := r.val.1 i
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[expose] def imm_lim : R →+* K where
  toFun r := r.val.2
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem imm_eventual (r : R) : ∃ n, ∀ i ≥ n, imm_at i r = imm_lim r := r.property

@[expose] def imm_const (c : K) : R := ⟨(fun _ => c, c), ⟨0, fun _ _ => rfl⟩⟩
@[expose] def imm_e (i : ℕ) : R := ⟨(fun j => if j = i then 1 else 0, 0),
  ⟨i+1, fun j hj => by exact ite_eq_right (by omega)⟩⟩
@[expose] def imm_cut (n : ℕ) : R := ⟨(fun j => if n ≤ j then 1 else 0, 1),
  ⟨n, fun j hj => by exact ite_eq_left hj⟩⟩

@[simp] theorem imm_at_const (i : ℕ) (c : K) : imm_at i (imm_const c) = c := rfl
@[simp] theorem imm_lim_const (c : K) : imm_lim (imm_const c) = c := rfl
@[simp] theorem imm_at_e (i j : ℕ) : imm_at j (imm_e i) = if j = i then 1 else 0 := rfl
@[simp] theorem imm_lim_e (i : ℕ) : imm_lim (imm_e i) = 0 := rfl
@[simp] theorem imm_at_cut (n i : ℕ) : imm_at i (imm_cut n) = if n ≤ i then 1 else 0 := rfl
@[simp] theorem imm_lim_cut (n : ℕ) : imm_lim (imm_cut n) = 1 := rfl

private theorem imm_K_neg : ∀ x : K, -x = x := by decide
private theorem imm_K_cases : ∀ x : K, x = 0 ∨ x = 1 := by decide

/-- 三种线的线性方程按 i mod 3 周期出现。 -/
@[expose] def imm_line (i : ℕ) (x y : K) : K :=
  if i % 3 = 0 then x else if i % 3 = 1 then y else x+y

private theorem imm_line_zero (i : ℕ) : imm_line i 0 0 = 0 := by
  unfold imm_line; split_ifs <;> simp

private theorem imm_line_add (i : ℕ) (x y u v : K) :
    imm_line i (x+u) (y+v) = imm_line i x y + imm_line i u v := by
  unfold imm_line
  split_ifs <;> ring

private theorem imm_line_mul (i : ℕ) (r x y : K) :
    imm_line i (r * x) (r * y) = r * imm_line i x y := by
  unfold imm_line
  split_ifs <;> ring

private theorem imm_line_sub (i : ℕ) (x y u v : K) :
    imm_line i (x-u) (y-v) = imm_line i x y - imm_line i u v := by
  unfold imm_line
  split_ifs <;> ring

/-- 有限支撑、每一坐标均处于相应直线的子模。 -/
@[expose] def imm_N : Submodule R V where
  carrier := {z | imm_lim z.1 = 0 ∧ imm_lim z.2 = 0 ∧
    ∀ i, imm_line i (imm_at i z.1) (imm_at i z.2) = 0}
  zero_mem' := by
    exact ⟨map_zero _, map_zero _, fun i => by simp [imm_line_zero]⟩
  add_mem' := by
    rintro x y ⟨hx₁,hx₂,hx⟩ ⟨hy₁,hy₂,hy⟩
    refine ⟨by simp [hx₁,hy₁], by simp [hx₂,hy₂], fun i => ?_⟩
    change imm_line i (imm_at i (x.1+y.1)) (imm_at i (x.2+y.2)) = 0
    simp [imm_line_add,hx,hy]
  smul_mem' := by
    rintro r x ⟨hx₁,hx₂,hx⟩
    refine ⟨?_,?_,fun i => ?_⟩
    · change imm_lim (r * x.1) = 0; simp [hx₁]
    · change imm_lim (r * x.2) = 0; simp [hx₂]
    · change imm_line i (imm_at i (r * x.1)) (imm_at i (r * x.2)) = 0
      simp [imm_line_mul,hx]

abbrev M := V ⧸ imm_N
local notation "Q" => imm_N.mkQ

private theorem imm_Q_zero (v : V) : Q v = 0 ↔ v ∈ imm_N := by
  exact (show v ∈ LinearMap.ker Q ↔ Q v = 0 from LinearMap.mem_ker).symm.trans
    (by rw [imm_N.ker_mkQ])

private theorem imm_delta_mem (i : ℕ) (x y : K) (h : imm_line i x y = 0) :
    (imm_e i * imm_const x, imm_e i * imm_const y) ∈ imm_N := by
  refine ⟨by simp, by simp,fun j => ?_⟩
  change imm_line j (imm_at j (imm_e i * imm_const x)) (imm_at j (imm_e i * imm_const y)) = 0
  by_cases hji : j = i
  · subst j; simpa using h
  · simp [hji,imm_line_zero]

/-- 商模的任意自同态可提升为自由二生成模上的线性映射。 -/
theorem imm_end_scalar (f : M →ₗ[R] M) : ∃ r : R, ∀ m : M, f m = r • m := by
  obtain ⟨a, ha⟩ := imm_N.mkQ_surjective (f (Q (1,0)))
  obtain ⟨b, hb⟩ := imm_N.mkQ_surjective (f (Q (0,1)))
  let A (v : V) : V := v.1 • a + v.2 • b
  have hA (v : V) : Q (A v) = f (Q v) := by
    have hv : v.1 • ((1,0):V) + v.2 • ((0,1):V) = v := by ext <;> simp
    change Q (v.1 • a + v.2 • b) = f (Q v)
    calc
      _ = v.1 • f (Q (1,0)) + v.2 • f (Q (0,1)) := by
        rw [map_add,map_smul,map_smul,ha,hb]
      _ = f (Q (v.1 • ((1,0):V) + v.2 • ((0,1):V))) := by simp only [map_add,map_smul]
      _ = _ := by rw [hv]
  have hN (v : V) (hv : v ∈ imm_N) : A v ∈ imm_N := by
    apply (imm_Q_zero _).mp
    rw [hA,show Q v = 0 from (imm_Q_zero _).mpr hv,map_zero]
  have hline (i : ℕ) (x y : K) (h : imm_line i x y = 0) :
      imm_line i (x * imm_at i a.1 + y * imm_at i b.1)
        (x * imm_at i a.2+y * imm_at i b.2) = 0 := by
    have H := (hN _ (imm_delta_mem i x y h)).2.2 i
    change imm_line i
      (imm_at i ((imm_e i * imm_const x) * a.1+(imm_e i * imm_const y) * b.1))
      (imm_at i ((imm_e i * imm_const x) * a.2+(imm_e i * imm_const y) * b.2)) = 0 at H
    simpa using H
  -- 三种直线的保持条件。
  have h₀ (i : ℕ) (h : i % 3 = 0) : imm_at i b.1 = 0 := by
    simpa [imm_line,h] using hline i 0 1 (by simp [imm_line,h])
  have h₁ (i : ℕ) (h : i % 3 = 1) : imm_at i a.2 = 0 := by
    have hn : i % 3 ≠ 0 := by omega
    simpa [imm_line,hn,h] using hline i 1 0 (by simp [imm_line,h])
  have h₂ (i : ℕ) (h : i % 3 ≠ 0) (h' : i % 3 ≠ 1) :
      imm_at i b.1 + imm_at i b.2 = imm_at i a.1 + imm_at i a.2 := by
    have H := hline i 1 1 (by simp [imm_line,h,h']; decide)
    simp only [imm_line,h,h',ite_false,one_mul] at H
    have H' : (imm_at i a.1 + imm_at i a.2) + (imm_at i b.1 + imm_at i b.2) = 0 := by
      convert H using 1; ring
    simpa only [imm_K_neg] using eq_neg_of_add_eq_zero_right H'
  obtain ⟨n₁, hn₁⟩ := imm_eventual a.1
  obtain ⟨n₂, hn₂⟩ := imm_eventual a.2
  obtain ⟨n₃, hn₃⟩ := imm_eventual b.1
  obtain ⟨n₄, hn₄⟩ := imm_eventual b.2
  let n := max (max n₁ n₂) (max n₃ n₄)
  have he (i : ℕ) (hi : n ≤ i) :
      imm_at i a.1 = imm_lim a.1 ∧ imm_at i a.2 = imm_lim a.2 ∧
      imm_at i b.1 = imm_lim b.1 ∧ imm_at i b.2 = imm_lim b.2 := by
    dsimp [n] at hi
    exact ⟨hn₁ i (by omega),hn₂ i (by omega),hn₃ i (by omega),hn₄ i (by omega)⟩
  have hlim₀ : imm_lim b.1 = 0 := (he (3 * n) (by omega)).2.2.1.symm.trans (h₀ _ (by omega))
  have hlim₁ : imm_lim a.2 = 0 := (he (3 * n+1) (by omega)).2.1.symm.trans (h₁ _ (by omega))
  have hlim₂ : imm_lim b.2 = imm_lim a.1 := by
    obtain ⟨H₁,H₂,H₃,H₄⟩ := he (3 * n+2) (by omega)
    simpa [H₁,H₂,H₃,H₄,hlim₀,hlim₁] using h₂ (3 * n+2) (by omega) (by omega)
  -- 每个一维坐标商的标量拼成最终常值的 r。
  let s (i : ℕ) := if i % 3 = 0 then imm_at i a.1 else if i % 3 = 1 then imm_at i b.2
    else imm_at i a.1+imm_at i a.2
  let r : R := ⟨(s,imm_lim a.1),⟨n,fun i hi => by
    obtain ⟨H₁,H₂,H₃,H₄⟩ := he i hi
    simp [s,H₁,H₂,H₄,hlim₁,hlim₂]⟩⟩
  have hr (i : ℕ) (x y : K) :
      imm_line i (x * imm_at i a.1+y * imm_at i b.1) (x * imm_at i a.2+y * imm_at i b.2)
      = s i * imm_line i x y := by
    by_cases h : i % 3 = 0
    · simp [s,imm_line,h,h₀ i h,mul_comm]
    · by_cases h' : i % 3 = 1
      · simp [s,imm_line,h',h₁ i h',mul_comm]
      · simp only [s,imm_line,h,h',ite_false]
        calc
          _ = x * (imm_at i a.1+imm_at i a.2)+y * (imm_at i b.1+imm_at i b.2) := by ring
          _ = _ := by rw [h₂ i h h']; ring
  have hdiff (v : V) : A v-r • v ∈ imm_N := by
    refine ⟨?_,?_,fun i => ?_⟩
    · change imm_lim (v.1 * a.1+v.2 * b.1-r * v.1) = 0
      simp [show imm_lim r = imm_lim a.1 from rfl,hlim₀,mul_comm]
    · change imm_lim (v.1 * a.2+v.2 * b.2-r * v.2) = 0
      simp [show imm_lim r = imm_lim a.1 from rfl,hlim₁,hlim₂,mul_comm]
    · change imm_line i (imm_at i (v.1 * a.1+v.2 * b.1-r * v.1))
        (imm_at i (v.1 * a.2+v.2 * b.2-r * v.2)) = 0
      simp only [map_add,map_mul,map_sub,imm_line_sub,imm_line_mul,show imm_at i r = s i from rfl,hr,sub_self]
  refine ⟨r,fun m => ?_⟩
  obtain ⟨v,rfl⟩ := imm_N.mkQ_surjective m
  have H : Q (A v-r • v) = 0 := (imm_Q_zero _).mpr (hdiff v)
  rw [map_sub,map_smul,hA,sub_eq_zero] at H
  exact H

theorem imm_global : imm_prop R M := by
  intro f
  obtain ⟨r,hr⟩ := imm_end_scalar f
  refine ⟨Ideal.span {r},?_⟩
  rw [Submodule.ideal_span_singleton_smul]
  ext m
  simp only [LinearMap.mem_range,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
  simp [hr]

/-- 序列环是布尔环；商模忠实且恰可由两个指定向量生成。 -/
theorem imm_boolean (r : R) : r * r = r := by
  have hk : ∀ x : K, x * x = x := by decide
  apply Subtype.ext
  apply Prod.ext
  · funext i; exact hk _
  · exact hk _

theorem imm_faithful : FaithfulSMul R M := by
  constructor
  intro a b h
  let r := a-b
  have hr (m : M) : r • m = 0 := by dsimp [r]; rw [sub_smul,h m,sub_self]
  have h₁ : ((r,0):V) ∈ imm_N := (imm_Q_zero _).mp (by
    calc
      Q (r,0) = Q (r • ((1,0):V)) := congrArg Q (by ext <;> simp)
      _ = 0 := by rw [map_smul,hr])
  have h₂ : ((0,r):V) ∈ imm_N := (imm_Q_zero _).mp (by
    calc
      Q (0,r) = Q (r • ((0,1):V)) := congrArg Q (by ext <;> simp)
      _ = 0 := by rw [map_smul,hr])
  apply sub_eq_zero.mp
  change r = 0
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change imm_at i r = 0
    have H₁ := h₁.2.2 i
    have H₂ := h₂.2.2 i
    by_cases h₀ : i % 3 = 0
    · simpa [imm_line,h₀] using H₁
    · by_cases h' : i % 3 = 1
      · simpa [imm_line,h₀,h'] using H₂
      · simpa [imm_line,h₀,h'] using H₁
  · exact h₁.1

theorem imm_two_generated : Submodule.span R ({Q (1,0), Q (0,1)} : Set M)=⊤ := by
  let T := Submodule.span R ({Q (1,0), Q (0,1)} : Set M)
  have h₁ : Q (1,0) ∈ T := subset_span (by simp)
  have h₂ : Q (0,1) ∈ T := subset_span (by simp)
  apply top_unique
  intro m _
  obtain ⟨v,rfl⟩ := imm_N.mkQ_surjective m
  have hv : v = v.1 • ((1,0):V)+v.2 • ((0,1):V) := by ext <;> simp
  rw [hv,map_add,map_smul,map_smul]
  exact T.add_mem (T.smul_mem _ h₁) (T.smul_mem _ h₂)

/-- 任意有限组核元素共同支撑有界，而核在所有坐标都含非零向量。 -/
theorem imm_kernel_not_fg : ¬ imm_N.FG := by
  classical
  rintro ⟨S,hS⟩
  have hb (v : V) (hv : v ∈ imm_N) : ∃ n, ∀ i ≥ n, imm_at i v.1 = 0 ∧ imm_at i v.2 = 0 := by
    obtain ⟨n,hn⟩ := imm_eventual v.1
    obtain ⟨m,hm⟩ := imm_eventual v.2
    exact ⟨max n m,fun i hi => ⟨(hn i (by omega)).trans hv.1,(hm i (by omega)).trans hv.2.1⟩⟩
  have hbound (s : Finset V) : (∀ v ∈ s, v ∈ imm_N) →
      ∃ n, ∀ v ∈ s, ∀ i ≥ n, imm_at i v.1 = 0 ∧ imm_at i v.2 = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0,by simp⟩
    | insert x s hx ih =>
      intro h
      obtain ⟨n,hn⟩ := ih fun v hv => h v (Finset.mem_insert_of_mem hv)
      obtain ⟨m,hm⟩ := hb x (h x (Finset.mem_insert_self _ _))
      refine ⟨max n m,fun v hv i hi => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hm i (by omega)
      · exact hn v hv i (by omega)
  obtain ⟨n,hn⟩ := hbound S fun v hv => hS ▸ subset_span hv
  let T : Submodule R V :=
    { carrier := {v | imm_at n v.1 = 0 ∧ imm_at n v.2 = 0}
      zero_mem' := by simp
      add_mem' := by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩; simp [hx,hx',hy,hy']
      smul_mem' := by rintro r v ⟨hv,hv'⟩; change imm_at n (r * v.1) = 0 ∧ imm_at n (r * v.2) = 0; simp [hv,hv'] }
  have hNT : imm_N ≤ T := by
    rw [← hS]
    exact span_le.mpr fun v hv => hn v hv n le_rfl
  have hv : ∃ x y : K, imm_line n x y = 0 ∧ (x ≠ 0 ∨ y ≠ 0) := by
    by_cases h₀ : n % 3 = 0
    · exact ⟨0,1,by simp [imm_line,h₀],Or.inr one_ne_zero⟩
    · by_cases h₁ : n % 3 = 1
      · exact ⟨1,0,by simp [imm_line,h₁],Or.inl one_ne_zero⟩
      · exact ⟨1,1,by simp [imm_line,h₀,h₁]; decide,Or.inl one_ne_zero⟩
  obtain ⟨x, y, hxy, hne⟩ := hv
  have H : imm_at n (imm_e n * imm_const x) = 0 ∧ imm_at n (imm_e n * imm_const y) = 0 :=
    hNT (imm_delta_mem n x y hxy)
  have : x = 0 ∧ y = 0 := by simpa using H
  exact hne.elim (fun h => h this.1) (fun h => h this.2)

theorem imm_not_finite_presentation : ¬ Module.FinitePresentation R M := by
  intro H
  have h := Module.FinitePresentation.fg_ker Q imm_N.mkQ_surjective
  rw [imm_N.ker_mkQ] at h
  exact imm_kernel_not_fg h

/-- 最终值的核为极大理想，所有局部化分母的最终值为 1。 -/
@[expose] def imm_p : Ideal R := RingHom.ker imm_lim
instance imm_p_max : imm_p.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨imm_const c,rfl⟩)
instance imm_p_prime : imm_p.IsPrime := imm_p_max.isPrime
instance imm_R_algebra : Algebra R K := imm_lim.toAlgebra

private theorem imm_den (c : imm_p.primeCompl) : imm_lim c = 1 := by
  have h : imm_lim c ≠ 0 := c.property
  exact (imm_K_cases _).resolve_left h

private theorem imm_annihilate {x y : R} (h : imm_lim x = imm_lim y) :
    ∃ c : imm_p.primeCompl, (c:R) * x = c * y := by
  obtain ⟨n,hn⟩ := imm_eventual x
  obtain ⟨m,hm⟩ := imm_eventual y
  refine ⟨⟨imm_cut (max n m),by change imm_lim (imm_cut _) ≠ 0; simp⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · funext i
    change imm_at i (imm_cut (max n m) * x) = imm_at i (imm_cut (max n m) * y)
    by_cases hi : max n m ≤ i
    · simp [hi,hn i (by omega),hm i (by omega),h]
    · simp [hi]
  · change imm_lim (imm_cut (max n m) * x) = imm_lim (imm_cut (max n m) * y)
    simp [h]

theorem imm_ring_loc : IsLocalization imm_p.primeCompl K := by
  rw [isLocalization_iff]
  refine ⟨fun c => ?_,fun z => ⟨(imm_const z,1),?_⟩,fun h => imm_annihilate h⟩
  · change IsUnit (imm_lim c); rw [imm_den]; exact isUnit_one
  · change z * imm_lim 1 = imm_lim (imm_const z); simp

/-- 在最终值点，模的局部化映射是两个分量的最终值。 -/
def imm_tailV : V →ₗ[R] (K × K) where
  toFun v := (imm_lim v.1,imm_lim v.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def imm_tailM : M →ₗ[R] (K × K) :=
  imm_N.liftQ imm_tailV (fun _ hx => by
    exact Prod.ext hx.1 hx.2.1)

theorem imm_module_loc : IsLocalizedModule imm_p.primeCompl imm_tailM := by
  constructor
  · intro c
    have h : algebraMap R (Module.End R (K × K)) c = 1 := by
      apply LinearMap.ext
      intro v
      change imm_lim c • v = v
      rw [imm_den,one_smul]
    rw [h]; exact isUnit_one
  · rintro ⟨u,v⟩
    exact ⟨(Q (imm_const u,imm_const v),1),by rw [one_smul]; rfl⟩
  · intro a b hab
    obtain ⟨x,rfl⟩ := imm_N.mkQ_surjective a
    obtain ⟨y,rfl⟩ := imm_N.mkQ_surjective b
    have h : (imm_lim x.1,imm_lim x.2) = (imm_lim y.1,imm_lim y.2) := hab
    obtain ⟨c,hc⟩ := imm_annihilate (congrArg (fun w : K × K => w.1) h)
    obtain ⟨d,hd⟩ := imm_annihilate (congrArg (fun w : K × K => w.2) h)
    refine ⟨c * d,?_⟩
    change ((c:R) * (d:R)) • Q x = ((c:R) * (d:R)) • Q y
    rw [←map_smul,←map_smul]
    congr 1
    apply Prod.ext
    · change ((c:R) * (d:R)) * x.1 = ((c:R) * (d:R)) * y.1
      rw [mul_comm (c:R) (d:R),mul_assoc,mul_assoc,hc]
    · change ((c:R) * (d:R)) * x.2 = ((c:R) * (d:R)) * y.2
      rw [mul_assoc,mul_assoc,hd]

/-- 体上二维自由模的首坐标投影给出非零真像。 -/
theorem imm_local_fails : ¬ imm_prop K (K × K) := by
  intro H
  let f : K × K →ₗ[K] K × K := (LinearMap.inl K K K).comp (LinearMap.fst K K K)
  obtain ⟨I,hI⟩ := H f
  rcases Ideal.eq_bot_or_top I with h | h
  · rw [h,bot_smul] at hI
    have h : (1,0) ∈ f.range := ⟨(1,0),rfl⟩
    rw [hI,Submodule.mem_bot] at h
    exact one_ne_zero (congrArg (fun w : K × K => w.1) h)
  · rw [h,top_smul] at hI
    have h : (0,1) ∈ f.range := hI.symm ▸ Submodule.mem_top
    obtain ⟨x,hx⟩ := h
    exact zero_ne_one (congrArg (fun w : K × K => w.2) hx)

/-- 问题 9.2 的否定答案：真实的像乘法模局部化后不再满足定义。 -/
theorem imm_localization_counterexample :
    (∀ r : R, r * r = r) ∧ FaithfulSMul R M ∧
    Submodule.span R ({Q (1,0), Q (0,1)} : Set M)=⊤ ∧
    ¬ Module.FinitePresentation R M ∧
    imm_prop R M ∧ IsLocalization imm_p.primeCompl K ∧
    IsScalarTower R K (K × K) ∧ IsLocalizedModule imm_p.primeCompl imm_tailM ∧
    ¬ imm_prop K (K × K) :=
  ⟨imm_boolean,imm_faithful,imm_two_generated,imm_not_finite_presentation,
    imm_global,imm_ring_loc,inferInstance,imm_module_loc,imm_local_fails⟩

end IMM
