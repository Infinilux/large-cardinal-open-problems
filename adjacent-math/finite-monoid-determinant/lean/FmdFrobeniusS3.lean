import MathlibEnv.FmdFrobenius

namespace Fmd

/-! ## §3：18 元强版（轨道商良定义） -/

namespace S3

/-- 元素：零、单位 (p,q) ∈ C₂×C₂、A_i、B_i、C_i、D_i、h、k、u、v、t。 -/
inductive E where
  | z | unit (p q : Bool) | a (i : Bool) | b (i : Bool)
  | c (i : Bool) | d (i : Bool) | h | k | u | v | t
  deriving DecidableEq

open E

instance : Fintype E where
  elems := {.z, .unit false false, .unit false true, .unit true false,
    .unit true true, .a false, .a true, .b false, .b true, .c false, .c true,
    .d false, .d true, .h, .k, .u, .v, .t}
  complete x := by
    cases x <;> simp_all
    · rename_i p q; cases p <;> cases q <;> simp
    all_goals rename_i i <;> cases i <;> simp

/-- 原文乘法：A 左 p 右 q，B 左 q 右 p，C 两侧 q，D 两侧 p；
N 内非零积如原文所列。 -/
def mul : E → E → E
  | .z, _ => .z
  | _, .z => .z
  | .unit p q, .unit p' q' => .unit (p != p') (q != q')
  | .unit p _, .a i => .a (i != p)
  | .unit _ q, .b i => .b (i != q)
  | .unit _ q, .c i => .c (i != q)
  | .unit p _, .d i => .d (i != p)
  | .unit _ _, x => x
  | .a i, .unit _ q => .a (i != q)
  | .b i, .unit p _ => .b (i != p)
  | .c i, .unit _ q => .c (i != q)
  | .d i, .unit p _ => .d (i != p)
  | x, .unit _ _ => x
  | .b i, .a j => .c (i != j)
  | .a i, .b j => .d (i != j)
  | .a _, .h => .u
  | .k, .a _ => .u
  | .h, .b _ => .v
  | .b _, .k => .v
  | .c _, .h => .t
  | .h, .c _ => .t
  | .d _, .k => .t
  | .k, .d _ => .t
  | .u, .b _ => .t
  | .b _, .u => .t
  | .v, .a _ => .t
  | .a _, .v => .t
  | _, _ => .z

instance : MonoidWithZero E where
  one := .unit false false
  zero := .z
  mul := mul
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide

def fmd_unit (x : E) : Prop := ∃ y : E, x * y = 1 ∧ y * x = 1

def fmd_nil (x : E) : Prop := ∀ p q : Bool, x ≠ .unit p q

theorem fmd_units : ∀ x, fmd_unit x ↔ ∃ p q, x = .unit p q := by
  unfold fmd_unit; decide

theorem fmd_units_comm : ∀ x y, fmd_unit x → fmd_unit y → x * y = y * x := by
  intro x y hx hy
  obtain ⟨px, qx, rfl⟩ := (fmd_units x).1 hx
  obtain ⟨py, qy, rfl⟩ := (fmd_units y).1 hy
  cases px <;> cases qx <;> cases py <;> cases qy <;> rfl

theorem fmd_nil_ideal : (∀ x y, fmd_nil y → fmd_nil (x * y)) ∧
    (∀ x y, fmd_nil x → fmd_nil (x * y)) := by
  unfold fmd_nil; decide

theorem fmd_nil_pow : (∀ x y z : E, fmd_nil x → fmd_nil y → fmd_nil z →
      (x * y) * z = .z ∨ (x * y) * z = .t) ∧
    (∃ x y z : E, fmd_nil x ∧ fmd_nil y ∧ fmd_nil z ∧ (x * y) * z = .t) ∧
    (∀ x y z s : E, fmd_nil x → fmd_nil y → fmd_nil z → fmd_nil s →
      ((x * y) * z) * s = 0) := by
  refine ⟨by unfold fmd_nil; decide, by unfold fmd_nil; decide, ?_⟩
  intro x y z s hx hy hz hs
  have h3 : (x * y) * z = .z ∨ (x * y) * z = .t := by
    have := (show ∀ x y z : E, fmd_nil x → fmd_nil y → fmd_nil z →
        (x * y) * z = .z ∨ (x * y) * z = .t from by unfold fmd_nil; decide)
    exact this x y z hx hy hz
  rcases h3 with h | h <;> rw [h]
  · rfl
  · cases s with
    | unit p q => exact absurd rfl (hs p q)
    | _ => rfl

theorem fmd_idem : ∀ x : E, x * x = x → (x = 0 ∨ x = 1) ∧ ∀ y, x * y = y * x := by
  decide

/-- Ga = aG：左轨道等于右轨道（逐元双向）。 -/
theorem fmd_orbit : ∀ (g a : E), fmd_unit g →
    (∃ g' : E, fmd_unit g' ∧ g * a = a * g') ∧
    (∃ g' : E, fmd_unit g' ∧ a * g = g' * a) := by
  unfold fmd_unit; decide

/-- 轨道商乘法良定义：GaGb = Gab（逐元双向）。 -/
theorem fmd_orbit_mul : ∀ (g g' a b : E), fmd_unit g → fmd_unit g' →
    (∃ g'' : E, fmd_unit g'' ∧ (g * a) * (g' * b) = g'' * (a * b)) ∧
    (∀ g'' : E, fmd_unit g'' →
      ∃ g₁ g₂ : E, fmd_unit g₁ ∧ fmd_unit g₂ ∧
        g'' * (a * b) = (g₁ * a) * (g₂ * b)) := by
  intro g g' a b hg hg'
  constructor
  · obtain ⟨h, hh, hga⟩ := (fmd_orbit g' b hg').1
    -- (g*a)*(g'*b) = g*a*(b*h) = (g*(a*b))*h，再用轨道交换把 h 挪到左边
    obtain ⟨h₂, hh₂, hh₂e⟩ := (fmd_orbit h (a * b) hh).2
    refine ⟨g * h₂, ?_, ?_⟩
    · obtain ⟨x, hx1, hx2⟩ := hg; obtain ⟨y, hy1, hy2⟩ := hh₂
      exact ⟨y * x,
        by simp only [mul_assoc]; rw [← mul_assoc h₂ y x, hy1, one_mul, hx1],
        by simp only [mul_assoc]; rw [← mul_assoc x g h₂, hx2, one_mul, hy2]⟩
    · calc (g * a) * (g' * b) = g * ((a * b) * h) := by
            rw [hga]; simp only [mul_assoc]
        _ = (g * h₂) * (a * b) := by rw [hh₂e]; simp only [mul_assoc]
  · intro g'' hg''
    exact ⟨g'', 1, hg'', ⟨1, by simp, by simp⟩, by simp [mul_assoc]⟩

/-- 特征 χ(g) = (-1)^{q(g)}。 -/
def fmd_chi (x : E) : ℂ :=
  match x with
  | .unit _ true => -1
  | _ => 1

theorem fmd_chi_char : fmd_chi 1 = 1 ∧ fmd_chi (.unit false true) ≠ 1 ∧
    (∀ x y, fmd_unit x → fmd_unit y → fmd_chi (x * y) = fmd_chi x * fmd_chi y) := by
  refine ⟨by norm_num [fmd_chi], by norm_num [fmd_chi], ?_⟩
  intro x y hx hy
  obtain ⟨px, qx, rfl⟩ := (fmd_units x).1 hx
  obtain ⟨py, qy, rfl⟩ := (fmd_units y).1 hy
  have hmul : ∀ p q p' q' : Bool,
      (.unit p q : E) * .unit p' q' = .unit (p != p') (q != q') :=
    fun _ _ _ _ => rfl
  rw [hmul]
  cases px <;> cases qx <;> cases py <;> cases qy <;> norm_num [fmd_chi]

def fmd_I (x : E) : Prop :=
  ∃ y : E, fmd_unit y ∧ y * x = x ∧ fmd_chi y ≠ 1

/-- A₀ 的左稳定子为 ker p ⊄ ker q，B₀A₀ = C₀ 的为 ker q：
I_χ 不是左理想。 -/
theorem fmd_nonideal : ∃ x y : E, fmd_I x ∧ ¬ fmd_I (y * x) := by
  refine ⟨.a false, .b false,
    ⟨.unit false true, ?_, by decide, by norm_num [fmd_chi]⟩, ?_⟩
  · rw [fmd_units]; exact ⟨false, true, rfl⟩
  · rintro ⟨y, hy, hfix, hker⟩
    obtain ⟨p, q, rfl⟩ := (fmd_units y).1 hy
    cases p <;> cases q
    · exact hker (by norm_num [fmd_chi])
    · exact absurd hfix (by decide)
    · exact hker (by norm_num [fmd_chi])
    · exact absurd hfix (by decide)

/-- 收缩代数基（17 个非零元）；λ(t)=λ(C₀)=λ(D₀)=λ(e_{p+q})=1，
故 λ 在单位 (p,q) 上为 (-1)^{p+q}，其余非单位基为零。 -/
def fmd_basis : Fin 17 → E :=
  ![.unit false false, .unit false true, .unit true false, .unit true true,
    .a false, .a true, .b false, .b true, .c false, .c true,
    .d false, .d true, .h, .k, .u, .v, .t]

def fmd_w : E → ℤ
  | .unit p q => if p = q then 1 else -1
  | .c false => 1
  | .d false => 1
  | .t => 1
  | _ => 0

theorem fmd_basis_exact : Function.Injective fmd_basis ∧
    (∀ x : E, x ≠ 0 ↔ ∃ i, fmd_basis i = x) := by
  constructor
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [fmd_basis]
  · decide

/-- Gram 证书：gram * W = 16 • 1。 -/
def fmd_cert : Matrix (Fin 17) (Fin 17) ℤ := ![
  ![1,-1,-1,1,0,0,0,0,4,-4,4,-4,0,0,0,0,4],
  ![-1,1,1,-1,0,0,0,0,-4,4,4,-4,0,0,0,0,4],
  ![-1,1,1,-1,0,0,0,0,4,-4,-4,4,0,0,0,0,4],
  ![1,-1,-1,1,0,0,0,0,-4,4,-4,4,0,0,0,0,4],
  ![0,0,0,0,0,0,8,-8,0,0,0,0,0,0,0,8,0],
  ![0,0,0,0,0,0,-8,8,0,0,0,0,0,0,0,8,0],
  ![0,0,0,0,8,-8,0,0,0,0,0,0,0,0,8,0,0],
  ![0,0,0,0,-8,8,0,0,0,0,0,0,0,0,8,0,0],
  ![4,-4,4,-4,0,0,0,0,0,0,0,0,8,0,0,0,0],
  ![-4,4,-4,4,0,0,0,0,0,0,0,0,8,0,0,0,0],
  ![4,4,-4,-4,0,0,0,0,0,0,0,0,0,8,0,0,0],
  ![-4,-4,4,4,0,0,0,0,0,0,0,0,0,8,0,0,0],
  ![0,0,0,0,0,0,0,0,8,8,0,0,0,0,0,0,-8],
  ![0,0,0,0,0,0,0,0,0,0,8,8,0,0,0,0,-8],
  ![0,0,0,0,0,0,8,8,0,0,0,0,0,0,0,-8,0],
  ![0,0,0,0,8,8,0,0,0,0,0,0,0,0,-8,0,0],
  ![4,4,4,4,0,0,0,0,0,0,0,0,-8,-8,0,0,0]
]

theorem fmd_gram_det : (fmd_gram fmd_basis fmd_w).det ≠ 0 :=
  fmd_det_of_cert (c := 16) fmd_basis fmd_w (by norm_num) fmd_cert (by
    ext i j; revert i j; decide)

/-- §3 主结论打包。 -/
theorem fmd_main :
    (∀ x, fmd_unit x ↔ ∃ p q, x = .unit p q) ∧
    (∀ x y, fmd_unit x → fmd_unit y → x * y = y * x) ∧
    (∀ x y, fmd_nil y → fmd_nil (x * y)) ∧
    (∀ x y, fmd_nil x → fmd_nil (x * y)) ∧
    (∀ x y z s : E, fmd_nil x → fmd_nil y → fmd_nil z → fmd_nil s →
      ((x * y) * z) * s = 0) ∧
    (∀ x : E, x * x = x → (x = 0 ∨ x = 1) ∧ ∀ y, x * y = y * x) ∧
    (∀ (g a : E), fmd_unit g →
      (∃ g' : E, fmd_unit g' ∧ g * a = a * g') ∧
      (∃ g' : E, fmd_unit g' ∧ a * g = g' * a)) ∧
    (∀ x : Fin 17 → ℂ,
      (∀ y, fmd_lam fmd_basis fmd_w (fmd_mul fmd_basis x y) = 0) → x = 0) ∧
    (∀ y : Fin 17 → ℂ,
      (∀ x, fmd_lam fmd_basis fmd_w (fmd_mul fmd_basis x y) = 0) → y = 0) ∧
    (∃ x y : E, fmd_I x ∧ ¬ fmd_I (y * x)) :=
  ⟨fmd_units, fmd_units_comm, fmd_nil_ideal.1, fmd_nil_ideal.2,
   fmd_nil_pow.2.2, fmd_idem, fmd_orbit,
   (fmd_frobenius fmd_basis fmd_w fmd_basis_exact.1 fmd_basis_exact.2
     (by decide) fmd_gram_det).1,
   (fmd_frobenius fmd_basis fmd_w fmd_basis_exact.1 fmd_basis_exact.2
     (by decide) fmd_gram_det).2,
   fmd_nonideal⟩

end S3

end Fmd
