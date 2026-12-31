import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# 投影型自然变换不生成对角型自然变换

形式化范围：原文 `ProjectionTransformationsDoNotGenerate.md` 全文主结果。
对象为交换环 `R` 上模连同四个指定子模 `A B C D`，态射为保持四子模的线性映射；
表达式 `X W P₁ L P₂ V` 按原文由和与交递归定义，源函子 `F = X`，
目标函子 `G = (V + W) / W` 编码为 `M ⧸ W` 中取值落在 `V` 的像内的线性映射。
主定理 `pnt_main`：对角系数 `(2,0,1,0)` 的变换 `τ` 生成
`Nat(F,G) ≅ R`（特别地 `R = ℚ`、`R = ℤ`，见 `pnt_main_rat`、`pnt_main_int`），
`τ ≠ 0`；当 `2 ≠ 0` 时每个投影型（系数在 `{0,1}` 内）变换为零、
且系数本身全为零，故投影型变换张成的子模为零，不生成 `τ`
（不交投影生成元的更强要求亦不可能，`pnt_tau_not_mem_span_proj`）。
整题覆盖：表达式函子性、见证空间 `U` 与 `σ` 满射、一般系数对角型判据
（值在 `V+W` 内且 `ker σ` 映入 `W` ⟺ 诱导对角型变换，`pnt_diag_iff`）、
泛型对象六个等式 `X_E=Rx`、`W_E=0`、`(P₁)_E=R(x-a-c)`、`L_E=R(a+c)`、
`(P₂)_E=R(x-2a-c)`、`V_E=R(2a+c)` 及 `V_E` 自由秩一、泛型映射与
`2a₀+c₀ ∈ V`、`τ` 对角型与公式、`Nat(F,G) ≅ R`、一切变换皆对角型
（`pnt_every_diag`，对角型张成全模）、投影型全零。
证明完全按原文路线：泛型对象 `E = R³` 系数比较，自然性沿泛型映射
迫使任意变换为 `λτ`，投影系数在泛型见证上无非零解。
原文明确不主张的部分（源问题的一般对角型定理、自然等价、
第二同构定理链）不在本文件范围，原文亦未证明。
-/

/-- 对象：模 `M` 连同四个指定子模。 -/
structure Pnt_Obj (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] where
  A : Submodule R M
  B : Submodule R M
  C : Submodule R M
  D : Submodule R M

section

variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- 原文表达式 `X = (A+B) ∩ (C+D)`，源函子。 -/
def pnt_X (O : Pnt_Obj R M) : Submodule R M := (O.A ⊔ O.B) ⊓ (O.C ⊔ O.D)

/-- 原文表达式 `W = (A∩B) + (C∩D)`。 -/
def pnt_W (O : Pnt_Obj R M) : Submodule R M := (O.A ⊓ O.B) ⊔ (O.C ⊓ O.D)

/-- 原文表达式 `P₁ = (B+C) ∩ (D+A)`。 -/
def pnt_P1 (O : Pnt_Obj R M) : Submodule R M := (O.B ⊔ O.C) ⊓ (O.D ⊔ O.A)

/-- 原文表达式 `L = (X+P₁) ∩ (A+C)`。 -/
def pnt_L (O : Pnt_Obj R M) : Submodule R M := (pnt_X O ⊔ pnt_P1 O) ⊓ (O.A ⊔ O.C)

/-- 原文表达式 `P₂ = (B+L) ∩ (D+A)`。 -/
def pnt_P2 (O : Pnt_Obj R M) : Submodule R M := (O.B ⊔ pnt_L O) ⊓ (O.D ⊔ O.A)

/-- 原文表达式 `V = (X+P₂) ∩ (A+C)`，目标函子为 `(V+W)/W`。 -/
def pnt_V (O : Pnt_Obj R M) : Submodule R M := (pnt_X O ⊔ pnt_P2 O) ⊓ (O.A ⊔ O.C)

/-- 态射条件：线性映射保持四个指定子模。 -/
structure Pnt_Mor (O : Pnt_Obj R M) (O' : Pnt_Obj R M') (h : M →ₗ[R] M') : Prop where
  hA : ∀ v ∈ O.A, h v ∈ O'.A
  hB : ∀ v ∈ O.B, h v ∈ O'.B
  hC : ∀ v ∈ O.C, h v ∈ O'.C
  hD : ∀ v ∈ O.D, h v ∈ O'.D

/-- 和的函子性：保持两部分则保持和。 -/
lemma pnt_map_sup {S T : Submodule R M} {S' T' : Submodule R M'} {h : M →ₗ[R] M'}
    (hS : ∀ v ∈ S, h v ∈ S') (hT : ∀ v ∈ T, h v ∈ T') :
    ∀ v ∈ S ⊔ T, h v ∈ S' ⊔ T' := by
  intro v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨h y, hS y hy, h z, hT z hz, by rw [map_add]⟩

/-- 交的函子性：保持两部分则保持交。 -/
lemma pnt_map_inf {S T : Submodule R M} {S' T' : Submodule R M'} {h : M →ₗ[R] M'}
    (hS : ∀ v ∈ S, h v ∈ S') (hT : ∀ v ∈ T, h v ∈ T') :
    ∀ v ∈ S ⊓ T, h v ∈ S' ⊓ T' :=
  fun v hv => ⟨hS v hv.1, hT v hv.2⟩

variable {O : Pnt_Obj R M} {O' : Pnt_Obj R M'} {h : M →ₗ[R] M'}

lemma pnt_map_X (hh : Pnt_Mor O O' h) : ∀ v ∈ pnt_X O, h v ∈ pnt_X O' :=
  pnt_map_inf (pnt_map_sup hh.hA hh.hB) (pnt_map_sup hh.hC hh.hD)

lemma pnt_map_W (hh : Pnt_Mor O O' h) : ∀ v ∈ pnt_W O, h v ∈ pnt_W O' :=
  pnt_map_sup (pnt_map_inf hh.hA hh.hB) (pnt_map_inf hh.hC hh.hD)

lemma pnt_map_P1 (hh : Pnt_Mor O O' h) : ∀ v ∈ pnt_P1 O, h v ∈ pnt_P1 O' :=
  pnt_map_inf (pnt_map_sup hh.hB hh.hC) (pnt_map_sup hh.hD hh.hA)

lemma pnt_map_L (hh : Pnt_Mor O O' h) : ∀ v ∈ pnt_L O, h v ∈ pnt_L O' :=
  pnt_map_inf (pnt_map_sup (pnt_map_X hh) (pnt_map_P1 hh)) (pnt_map_sup hh.hA hh.hC)

lemma pnt_map_P2 (hh : Pnt_Mor O O' h) : ∀ v ∈ pnt_P2 O, h v ∈ pnt_P2 O' :=
  pnt_map_inf (pnt_map_sup hh.hB (pnt_map_L hh)) (pnt_map_sup hh.hD hh.hA)

lemma pnt_map_V (hh : Pnt_Mor O O' h) : ∀ v ∈ pnt_V O, h v ∈ pnt_V O' :=
  pnt_map_inf (pnt_map_sup (pnt_map_X hh) (pnt_map_P2 hh)) (pnt_map_sup hh.hA hh.hC)

/-- `W` 的像含于目标 `W`，供商映射使用。 -/
lemma pnt_map_W_le (hh : Pnt_Mor O O' h) : pnt_W O ≤ (pnt_W O').comap h :=
  fun v hv => pnt_map_W hh v hv

/-- `x ∈ X` 的分解：`x = a₀+b₀ = c₀+d₀`。 -/
lemma pnt_decomp (x : ↥(pnt_X O)) :
    ∃ a0 ∈ O.A, ∃ b0 ∈ O.B, ∃ c0 ∈ O.C, ∃ d0 ∈ O.D,
      x.1 = a0 + b0 ∧ x.1 = c0 + d0 := by
  obtain ⟨a0, ha, b0, hb, hab⟩ := Submodule.mem_sup.mp x.2.1
  obtain ⟨c0, hc, d0, hd, hcd⟩ := Submodule.mem_sup.mp x.2.2
  exact ⟨a0, ha, b0, hb, c0, hc, d0, hd, hab.symm, hcd.symm⟩

end

/-- 自然变换 `F → G`：每对象上 `X → M ⧸ W` 线性映射，取值落在 `V` 的像内
（即 `(V+W)/W`），且对保持四子模的态射自然。 -/
structure Pnt_Nat (R : Type) [CommRing R] where
  app : ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M),
    ↥(pnt_X O) →ₗ[R] M ⧸ pnt_W O
  range_mem : ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M)
    (x : ↥(pnt_X O)), ∃ v ∈ pnt_V O, app M O x = Submodule.mkQ (pnt_W O) v
  natural : ∀ {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] {O : Pnt_Obj R M} {O' : Pnt_Obj R M'} (h : M →ₗ[R] M')
    (hh : Pnt_Mor O O' h) (x : ↥(pnt_X O)),
    Submodule.mapQ (pnt_W O) (pnt_W O') h (pnt_map_W_le hh) (app M O x)
      = app M' O' ⟨h x.1, pnt_map_X hh x.1 x.2⟩

variable {R : Type} [CommRing R]

instance : Zero (Pnt_Nat R) where
  zero :=
    { app := fun _ _ _ _ => 0
      range_mem := fun _ _ _ _ _ => ⟨0, Submodule.zero_mem _, by simp⟩
      natural := fun _ _ _ => by simp }

instance : Add (Pnt_Nat R) where
  add η θ :=
    { app := fun M _ _ O => η.app M O + θ.app M O
      range_mem := by
        intro M _ _ O x
        obtain ⟨v, hv, hve⟩ := η.range_mem M O x
        obtain ⟨w, hw, hwe⟩ := θ.range_mem M O x
        exact ⟨v + w, Submodule.add_mem _ hv hw, by simp [hve, hwe]⟩
      natural := by
        intro M M' _ _ _ _ O O' h hh x
        simp [map_add, η.natural h hh x, θ.natural h hh x] }

instance : Neg (Pnt_Nat R) where
  neg η :=
    { app := fun M _ _ O => -η.app M O
      range_mem := by
        intro M _ _ O x
        obtain ⟨v, hv, hve⟩ := η.range_mem M O x
        exact ⟨-v, Submodule.neg_mem _ hv, by simp [hve]⟩
      natural := by
        intro M M' _ _ _ _ O O' h hh x
        simp [map_neg, η.natural h hh x] }

instance : SMul R (Pnt_Nat R) where
  smul r η :=
    { app := fun M _ _ O => r • η.app M O
      range_mem := by
        intro M _ _ O x
        obtain ⟨v, hv, hve⟩ := η.range_mem M O x
        exact ⟨r • v, Submodule.smul_mem _ r hv, by simp [hve]⟩
      natural := by
        intro M M' _ _ _ _ O O' h hh x
        simp [map_smul, η.natural h hh x] }

@[simp] lemma pnt_zero_app (M : Type) [AddCommGroup M] [Module R M]
    (O : Pnt_Obj R M) (x : ↥(pnt_X O)) : (0 : Pnt_Nat R).app M O x = 0 := rfl

@[simp] lemma pnt_add_app (η θ : Pnt_Nat R) (M : Type) [AddCommGroup M]
    [Module R M] (O : Pnt_Obj R M) (x : ↥(pnt_X O)) :
    (η + θ).app M O x = η.app M O x + θ.app M O x := rfl

@[simp] lemma pnt_neg_app (η : Pnt_Nat R) (M : Type) [AddCommGroup M]
    [Module R M] (O : Pnt_Obj R M) (x : ↥(pnt_X O)) :
    (-η).app M O x = -η.app M O x := rfl

@[simp] lemma pnt_smul_app (r : R) (η : Pnt_Nat R) (M : Type) [AddCommGroup M]
    [Module R M] (O : Pnt_Obj R M) (x : ↥(pnt_X O)) :
    (r • η).app M O x = r • η.app M O x := rfl

/-- 自然变换由各分量决定。 -/
lemma pnt_nat_ext {η θ : Pnt_Nat R}
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M)
      (x : ↥(pnt_X O)), η.app M O x = θ.app M O x) : η = θ := by
  cases η; cases θ; congr 1
  funext M _ _ O
  ext x
  exact h M O x

instance : AddCommGroup (Pnt_Nat R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub η θ := η + -θ
  add_assoc _η _θ _ξ := pnt_nat_ext fun _M _ _ _O _x => add_assoc _ _ _
  zero_add _η := pnt_nat_ext fun _M _ _ _O _x => zero_add _
  add_zero _η := pnt_nat_ext fun _M _ _ _O _x => add_zero _
  neg_add_cancel _η := pnt_nat_ext fun _M _ _ _O _x => neg_add_cancel _
  add_comm _η _θ := pnt_nat_ext fun _M _ _ _O _x => add_comm _ _

instance : Module R (Pnt_Nat R) where
  one_smul _η := pnt_nat_ext fun _M _ _ _O _x => one_smul R _
  mul_smul r s _η := pnt_nat_ext fun _M _ _ _O _x => mul_smul r s _
  smul_zero r := pnt_nat_ext fun _M _ _ _O _x => smul_zero r
  smul_add r _η _θ := pnt_nat_ext fun _M _ _ _O _x => smul_add r _ _
  add_smul r s _η := pnt_nat_ext fun _M _ _ _O _x => add_smul r s _
  zero_smul _η := pnt_nat_ext fun _M _ _ _O _x => zero_smul R _

/-- 对角型变换：系数 `(a,b,c,d)`，在分解 `x = a₀+b₀ = c₀+d₀` 上取
`[a•a₀ + b•b₀ + c•c₀ + d•d₀]`。 -/
def Pnt_Diag (a b c d : R) (η : Pnt_Nat R) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M)
    (x : ↥(pnt_X O)) (a0 b0 c0 d0 : M),
    a0 ∈ O.A → b0 ∈ O.B → c0 ∈ O.C → d0 ∈ O.D →
    x.1 = a0 + b0 → x.1 = c0 + d0 →
    η.app M O x = Submodule.mkQ (pnt_W O) (a • a0 + b • b0 + c • c0 + d • d0)

/-- 投影型变换：对角系数全在 `{0,1}` 内。 -/
def Pnt_Proj (η : Pnt_Nat R) : Prop :=
  ∃ a b c d : R, (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1)
    ∧ (d = 0 ∨ d = 1) ∧ Pnt_Diag a b c d η

/-- 泛型对象 `E = R³`，坐标 `(x,a,c)`：
`A = Ra`，`B = R(x-a)`，`C = Rc`，`D = R(x-c)`。 -/
def pnt_Eobj (R : Type) [CommRing R] : Pnt_Obj R (R × R × R) where
  A := Submodule.span R {(0, 1, 0)}
  B := Submodule.span R {(1, -1, 0)}
  C := Submodule.span R {(0, 0, 1)}
  D := Submodule.span R {(1, 0, -1)}

section Generic

variable {v : R × R × R}

/-- 和上保持坐标关系。 -/
lemma pnt_sup_rel {S T : Submodule R (R × R × R)} {P : (R × R × R) → Prop}
    (hS : ∀ v ∈ S, P v) (hT : ∀ v ∈ T, P v)
    (hadd : ∀ v w, P v → P w → P (v + w)) : ∀ v ∈ S ⊔ T, P v := by
  intro v hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  exact hadd y z (hS y hy) (hT z hz)

lemma pnt_mem_AE (hv : v ∈ (pnt_Eobj R).A) : v.1 = 0 ∧ v.2.2 = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp

lemma pnt_mem_BE (hv : v ∈ (pnt_Eobj R).B) : v.2.2 = 0 ∧ v.1 + v.2.1 = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp

lemma pnt_mem_CE (hv : v ∈ (pnt_Eobj R).C) : v.1 = 0 ∧ v.2.1 = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp

lemma pnt_mem_DE (hv : v ∈ (pnt_Eobj R).D) : v.2.1 = 0 ∧ v.1 + v.2.2 = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp

/-- `X_E` 的坐标关系：第二、三坐标为零（即 `X_E ⊆ Rx`）。 -/
lemma pnt_XE_rel (hv : v ∈ pnt_X (pnt_Eobj R)) : v.2.1 = 0 ∧ v.2.2 = 0 := by
  constructor
  · exact pnt_sup_rel (fun v hv => (pnt_mem_CE hv).2) (fun v hv => (pnt_mem_DE hv).1)
      (fun v w hv hw => by simp [hv, hw]) v hv.2
  · exact pnt_sup_rel (fun v hv => (pnt_mem_AE hv).2) (fun v hv => (pnt_mem_BE hv).1)
      (fun v w hv hw => by simp [hv, hw]) v hv.1

/-- `W_E = 0`：`A∩B` 与 `C∩D` 皆零。 -/
lemma pnt_WE_zero (hv : v ∈ pnt_W (pnt_Eobj R)) : v = 0 := by
  refine pnt_sup_rel (P := fun v => v = 0) ?_ ?_ (fun v w hv hw => by simp [hv, hw]) v hv
  · intro v hv
    have hA := pnt_mem_AE hv.1
    have hB := pnt_mem_BE hv.2
    have h21 : v.2.1 = 0 := by linear_combination hB.2 - hA.1
    simp [Prod.ext_iff, hA.1, h21, hA.2]
  · intro v hv
    have hC := pnt_mem_CE hv.1
    have hD := pnt_mem_DE hv.2
    have h22 : v.2.2 = 0 := by linear_combination hD.2 - hC.1
    simp [Prod.ext_iff, hC.1, hC.2, h22]

/-- `P₁` 的坐标关系：`v₁+v₂ = 0` 且 `v₁+v₃ = 0`（下标按坐标序）。 -/
lemma pnt_P1E_rel (hv : v ∈ pnt_P1 (pnt_Eobj R)) :
    v.1 + v.2.1 = 0 ∧ v.1 + v.2.2 = 0 := by
  constructor
  · exact pnt_sup_rel (fun v hv => (pnt_mem_BE hv).2)
      (fun v hv => by have := pnt_mem_CE hv; linear_combination this.1 + this.2)
      (fun v w hv hw => by simp only [Prod.fst_add, Prod.snd_add]; linear_combination hv + hw) v hv.1
  · exact pnt_sup_rel (fun v hv => (pnt_mem_DE hv).2)
      (fun v hv => by have := pnt_mem_AE hv; linear_combination this.1 + this.2)
      (fun v w hv hw => by simp only [Prod.fst_add, Prod.snd_add]; linear_combination hv + hw) v hv.2

/-- `L_E` 的坐标关系：`v₁ = 0` 且 `v₂ = v₃`（即 `L_E ⊆ R(a+c)`）。 -/
lemma pnt_LE_rel (hv : v ∈ pnt_L (pnt_Eobj R)) : v.1 = 0 ∧ v.2.1 = v.2.2 := by
  constructor
  · exact pnt_sup_rel (fun v hv => (pnt_mem_AE hv).1) (fun v hv => (pnt_mem_CE hv).1)
      (fun v w hv hw => by simp [hv, hw]) v hv.2
  · refine pnt_sup_rel (P := fun v => v.2.1 = v.2.2)
      (fun v hv => by have := pnt_XE_rel hv; linear_combination this.1 - this.2)
      (fun v hv => by have := pnt_P1E_rel hv; linear_combination this.1 - this.2) ?_ v hv.1
    intro v w hv hw
    simp only [Prod.snd_add, Prod.fst_add]
    linear_combination hv + hw

/-- `P₂` 的坐标关系：`v₁+v₂ = v₃` 且 `v₁+v₃ = 0`。 -/
lemma pnt_P2E_rel (hv : v ∈ pnt_P2 (pnt_Eobj R)) :
    v.1 + v.2.1 = v.2.2 ∧ v.1 + v.2.2 = 0 := by
  constructor
  · refine pnt_sup_rel (P := fun v => v.1 + v.2.1 = v.2.2)
      (fun v hv => by have := pnt_mem_BE hv; linear_combination this.2 - this.1)
      (fun v hv => by have := pnt_LE_rel hv; linear_combination this.1 + this.2) ?_ v hv.1
    intro v w hv hw
    simp only [Prod.fst_add, Prod.snd_add]
    linear_combination hv + hw
  · exact pnt_sup_rel (fun v hv => (pnt_mem_DE hv).2)
      (fun v hv => by have := pnt_mem_AE hv; linear_combination this.1 + this.2)
      (fun v w hv hw => by simp only [Prod.fst_add, Prod.snd_add]; linear_combination hv + hw) v hv.2

/-- `V_E` 的坐标关系：`v₁ = 0` 且 `v₂ = 2v₃`，斜率 `2` 由此出现。 -/
lemma pnt_VE_rel (hv : v ∈ pnt_V (pnt_Eobj R)) : v.1 = 0 ∧ v.2.1 = 2 * v.2.2 := by
  constructor
  · exact pnt_sup_rel (fun v hv => (pnt_mem_AE hv).1) (fun v hv => (pnt_mem_CE hv).1)
      (fun v w hv hw => by simp [hv, hw]) v hv.2
  · refine pnt_sup_rel (P := fun v => v.2.1 = 2 * v.2.2)
      (fun v hv => by have := pnt_XE_rel hv; linear_combination this.1 - 2 * this.2)
      (fun v hv => by have := pnt_P2E_rel hv; linear_combination this.1 - this.2) ?_ v hv.1
    intro v w hv hw
    simp only [Prod.snd_add, Prod.fst_add]
    linear_combination hv + hw

/-- `V_E ⊆ R(2a+c)`：每元为 `(0,2,1)` 的倍数。 -/
lemma pnt_VE_span (hv : v ∈ pnt_V (pnt_Eobj R)) : ∃ l : R, v = l • (0, 2, 1) := by
  have h := pnt_VE_rel hv
  refine ⟨v.2.2, ?_⟩
  simp [Prod.ext_iff, h.1, h.2, mul_comm]

/-- 泛型元 `x = (1,0,0) ∈ X_E`。 -/
lemma pnt_xE_mem : (1, 0, 0) ∈ pnt_X (pnt_Eobj R) := by
  constructor
  · exact Submodule.mem_sup.mpr ⟨(0, 1, 0), Submodule.subset_span rfl,
      (1, -1, 0), Submodule.subset_span rfl, by simp [Prod.ext_iff]⟩
  · exact Submodule.mem_sup.mpr ⟨(0, 0, 1), Submodule.subset_span rfl,
      (1, 0, -1), Submodule.subset_span rfl, by simp [Prod.ext_iff]⟩

/-- `(1,-1,-1) ∈ (P₁)_E`。 -/
lemma pnt_q1_mem : (1, -1, -1) ∈ pnt_P1 (pnt_Eobj R) := by
  constructor
  · refine Submodule.mem_sup.mpr ⟨(1, -1, 0), Submodule.subset_span rfl,
      (0, 0, -1), ?_, by simp [Prod.ext_iff]⟩
    have hC : (0, 0, 1) ∈ (pnt_Eobj R).C := Submodule.subset_span rfl
    have h := Submodule.neg_mem _ hC
    convert h using 1
    simp [Prod.ext_iff]
  · refine Submodule.mem_sup.mpr ⟨(1, 0, -1), Submodule.subset_span rfl,
      (0, -1, 0), ?_, by simp [Prod.ext_iff]⟩
    have hA : (0, 1, 0) ∈ (pnt_Eobj R).A := Submodule.subset_span rfl
    have h := Submodule.neg_mem _ hA
    convert h using 1
    simp [Prod.ext_iff]

/-- `a + c = (0,1,1) ∈ L_E`。 -/
lemma pnt_l_mem : (0, 1, 1) ∈ pnt_L (pnt_Eobj R) := by
  constructor
  · refine Submodule.mem_sup.mpr ⟨(1, 0, 0), pnt_xE_mem, (-1, 1, 1), ?_,
      by simp [Prod.ext_iff]⟩
    have h := Submodule.neg_mem _ (pnt_q1_mem (R := R))
    convert h using 1
    simp [Prod.ext_iff]
  · exact Submodule.mem_sup.mpr ⟨(0, 1, 0), Submodule.subset_span rfl,
      (0, 0, 1), Submodule.subset_span rfl, by simp [Prod.ext_iff]⟩

/-- `(1,-2,-1) ∈ (P₂)_E`。 -/
lemma pnt_q2_mem : (1, -2, -1) ∈ pnt_P2 (pnt_Eobj R) := by
  constructor
  · refine Submodule.mem_sup.mpr ⟨(1, -1, 0), Submodule.subset_span rfl,
      (0, -1, -1), ?_, by simp [Prod.ext_iff]; ring⟩
    have h := Submodule.neg_mem _ (pnt_l_mem (R := R))
    convert h using 1
    simp [Prod.ext_iff]
  · exact Submodule.mem_sup.mpr ⟨(1, 0, -1), Submodule.subset_span rfl,
      (0, -2, 0), by
        have hA : (0, 1, 0) ∈ (pnt_Eobj R).A := Submodule.subset_span rfl
        have h := Submodule.smul_mem _ (-2 : R) hA
        convert h using 1
        simp [Prod.ext_iff],
      by simp [Prod.ext_iff]⟩

/-- `2a + c = (0,2,1) ∈ V_E`。 -/
lemma pnt_gE_mem : (0, 2, 1) ∈ pnt_V (pnt_Eobj R) := by
  constructor
  · refine Submodule.mem_sup.mpr ⟨(1, 0, 0), pnt_xE_mem, (-1, 2, 1), ?_,
      by simp [Prod.ext_iff]⟩
    have h := Submodule.neg_mem _ (pnt_q2_mem (R := R))
    convert h using 1
    simp [Prod.ext_iff]
  · exact Submodule.mem_sup.mpr ⟨(0, 2, 0), by
        have hA : (0, 1, 0) ∈ (pnt_Eobj R).A := Submodule.subset_span rfl
        have h := Submodule.smul_mem _ (2 : R) hA
        convert h using 1
        simp [Prod.ext_iff],
      (0, 0, 1), Submodule.subset_span rfl, by simp [Prod.ext_iff]⟩

/-- 子模等于单生成元张成：坐标关系给出倍数表示，生成元在子模内。 -/
lemma pnt_eq_span_singleton {S : Submodule R (R × R × R)} {g : R × R × R}
    (hg : g ∈ S) (hspan : ∀ v ∈ S, ∃ l : R, v = l • g) :
    S = Submodule.span R {g} :=
  le_antisymm (fun v hv => by
    obtain ⟨l, rfl⟩ := hspan v hv
    exact Submodule.smul_mem _ l (Submodule.subset_span rfl))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg))

/-- 原文泛型等式 `X_E = Rx`。 -/
lemma pnt_XE_eq : pnt_X (pnt_Eobj R) = Submodule.span R {(1, 0, 0)} :=
  pnt_eq_span_singleton pnt_xE_mem fun v hv => by
    have h := pnt_XE_rel hv
    exact ⟨v.1, by simp [Prod.ext_iff, h.1, h.2]⟩

/-- 原文泛型等式 `W_E = 0`。 -/
lemma pnt_WE_eq : pnt_W (pnt_Eobj R) = ⊥ :=
  le_antisymm (fun v hv => by rw [pnt_WE_zero hv]; exact Submodule.zero_mem _) bot_le

/-- 原文泛型等式 `(P₁)_E = R(x-a-c)`。 -/
lemma pnt_P1E_eq : pnt_P1 (pnt_Eobj R) = Submodule.span R {(1, -1, -1)} :=
  pnt_eq_span_singleton pnt_q1_mem fun v hv => by
    have h := pnt_P1E_rel hv
    have e2 : v.2.1 = -v.1 := by linear_combination h.1
    have e3 : v.2.2 = -v.1 := by linear_combination h.2
    exact ⟨v.1, by simp [Prod.ext_iff, e2, e3]⟩

/-- 原文泛型等式 `L_E = R(a+c)`。 -/
lemma pnt_LE_eq : pnt_L (pnt_Eobj R) = Submodule.span R {(0, 1, 1)} :=
  pnt_eq_span_singleton pnt_l_mem fun v hv => by
    have h := pnt_LE_rel hv
    exact ⟨v.2.1, by simp [Prod.ext_iff, h.1, h.2]⟩

/-- 原文泛型等式 `(P₂)_E = R(x-2a-c)`。 -/
lemma pnt_P2E_eq : pnt_P2 (pnt_Eobj R) = Submodule.span R {(1, -2, -1)} :=
  pnt_eq_span_singleton pnt_q2_mem fun v hv => by
    have h := pnt_P2E_rel hv
    have e2 : v.2.1 = -2 * v.1 := by linear_combination h.1 + h.2
    have e3 : v.2.2 = -v.1 := by linear_combination h.2
    exact ⟨v.1, by ext <;> simp [e2, e3] <;> ring⟩

/-- 原文泛型等式 `V_E = R(2a+c)`。 -/
lemma pnt_VE_eq : pnt_V (pnt_Eobj R) = Submodule.span R {(0, 2, 1)} :=
  pnt_eq_span_singleton pnt_gE_mem fun v hv => pnt_VE_span hv

/-- `V_E` 自由秩一：生成元 `c` 坐标为 `1`，倍数表示唯一，
即使 `R` 有零因子。 -/
lemma pnt_VE_free : Function.Injective (fun l : R => l • ((0, 2, 1) : R × R × R)) := by
  intro l μ h
  have hcoord := congrArg (fun v : R × R × R => v.2.2) h
  simpa using hcoord

end Generic

/-- 泛型映射 `h : E → M`，`x ↦ x₀`，`a ↦ a₀`，`c ↦ c₀`。 -/
def pnt_gen_h {M : Type} [AddCommGroup M] [Module R M] (x0 a0 c0 : M) :
    (R × R × R) →ₗ[R] M :=
  (LinearMap.toSpanSingleton R M x0).comp (LinearMap.fst R R (R × R))
    + (LinearMap.toSpanSingleton R M a0).comp
        ((LinearMap.fst R R R).comp (LinearMap.snd R R (R × R)))
    + (LinearMap.toSpanSingleton R M c0).comp
        ((LinearMap.snd R R R).comp (LinearMap.snd R R (R × R)))

lemma pnt_gen_h_apply {M : Type} [AddCommGroup M] [Module R M]
    (x0 a0 c0 : M) (v : R × R × R) :
    pnt_gen_h x0 a0 c0 v = v.1 • x0 + v.2.1 • a0 + v.2.2 • c0 := by
  simp [pnt_gen_h]

/-- 分解 `x₀ = a₀+b₀ = c₀+d₀` 给出的泛型映射是态射：
`x-a ↦ b₀`，`x-c ↦ d₀`。 -/
lemma pnt_gen_mor {M : Type} [AddCommGroup M] [Module R M] {O : Pnt_Obj R M}
    {x0 a0 b0 c0 d0 : M} (ha : a0 ∈ O.A) (hb : b0 ∈ O.B) (hc : c0 ∈ O.C)
    (hd : d0 ∈ O.D) (h1 : x0 = a0 + b0) (h2 : x0 = c0 + d0) :
    Pnt_Mor (pnt_Eobj R) O (pnt_gen_h x0 a0 c0) := by
  have key : ∀ (w : R × R × R) (S : Submodule R M),
      pnt_gen_h x0 a0 c0 w ∈ S →
      ∀ v ∈ Submodule.span R {w}, pnt_gen_h x0 a0 c0 v ∈ S := by
    intro w S hw v hv
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul]
    exact Submodule.smul_mem _ α hw
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩
  · rw [pnt_gen_h_apply]; simpa using ha
  · rw [pnt_gen_h_apply]
    simp only [one_smul, neg_smul, zero_smul, add_zero]
    rw [h1]; simpa using hb
  · rw [pnt_gen_h_apply]; simpa using hc
  · rw [pnt_gen_h_apply]
    simp only [one_smul, neg_smul, zero_smul, add_zero]
    rw [h2]; simpa using hd

section Witness

variable {M : Type} [AddCommGroup M] [Module R M] {O : Pnt_Obj R M}

/-- 见证空间 `A × B × C × D` 的四个分量投影（取到 `M`）。 -/
def pnt_pA : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M :=
  O.A.subtype.comp (LinearMap.fst R _ _)

def pnt_pB : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M :=
  O.B.subtype.comp ((LinearMap.fst R _ _).comp (LinearMap.snd R _ _))

def pnt_pC : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M :=
  O.C.subtype.comp ((LinearMap.fst R _ _).comp
    ((LinearMap.snd R _ _).comp (LinearMap.snd R _ _)))

def pnt_pD : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M :=
  O.D.subtype.comp ((LinearMap.snd R _ _).comp
    ((LinearMap.snd R _ _).comp (LinearMap.snd R _ _)))

@[simp] lemma pnt_pA_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) : pnt_pA u = u.1.1 := rfl
@[simp] lemma pnt_pB_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) : pnt_pB u = u.2.1.1 := rfl
@[simp] lemma pnt_pC_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) : pnt_pC u = u.2.2.1.1 := rfl
@[simp] lemma pnt_pD_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) : pnt_pD u = u.2.2.2.1 := rfl

/-- 约束映射 `(a,b,c,d) ↦ (a+b) - (c+d)`，其核即原文见证空间 `U`。 -/
def pnt_phi : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M :=
  (pnt_pA + pnt_pB) - (pnt_pC + pnt_pD)

@[simp] lemma pnt_phi_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) :
    pnt_phi u = (u.1.1 + u.2.1.1) - (u.2.2.1.1 + u.2.2.2.1) := by
  simp [pnt_phi]

/-- 和映射 `σ(a,b,c,d) = a+b`。 -/
def pnt_sigP : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M := pnt_pA + pnt_pB

@[simp] lemma pnt_sigP_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) :
    pnt_sigP u = u.1.1 + u.2.1.1 := by simp [pnt_sigP]

/-- 对角映射 `(a,b,c,d) ↦ [2a + c]`，系数 `(2,0,1,0)`。 -/
def pnt_delP : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M ⧸ pnt_W O :=
  (Submodule.mkQ (pnt_W O)).comp ((2 : R) • pnt_pA + pnt_pC)

@[simp] lemma pnt_delP_apply (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) :
    pnt_delP u = Submodule.mkQ (pnt_W O) ((2 : R) • u.1.1 + u.2.2.1.1) := by
  simp only [pnt_delP, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, pnt_pA_apply, pnt_pC_apply]

/-- `σ` 限制到 `U = ker φ`，值域为 `X`。 -/
def pnt_sigU : ↥(LinearMap.ker (pnt_phi (O := O))) →ₗ[R] ↥(pnt_X O) :=
  LinearMap.codRestrict _ (pnt_sigP.comp (LinearMap.ker (pnt_phi (O := O))).subtype)
    (by
      intro u
      have hφ : pnt_phi u.1 = 0 := u.2
      simp only [pnt_phi_apply, sub_eq_zero] at hφ
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, pnt_sigP_apply]
      constructor
      · exact Submodule.mem_sup.mpr ⟨u.1.1.1, u.1.1.2, u.1.2.1.1, u.1.2.1.2, rfl⟩
      · rw [hφ]
        exact Submodule.mem_sup.mpr ⟨u.1.2.2.1.1, u.1.2.2.1.2,
          u.1.2.2.2.1, u.1.2.2.2.2, rfl⟩)

/-- 对角映射限制到 `U`。 -/
def pnt_delU : ↥(LinearMap.ker (pnt_phi (O := O))) →ₗ[R] M ⧸ pnt_W O :=
  pnt_delP.comp (LinearMap.ker (pnt_phi (O := O))).subtype

@[simp] lemma pnt_delU_apply (u : ↥(LinearMap.ker (pnt_phi (O := O)))) :
    pnt_delU u = Submodule.mkQ (pnt_W O) ((2 : R) • u.1.1.1 + u.1.2.2.1.1) := by
  simp [pnt_delU]

lemma pnt_sigU_coe (u : ↥(LinearMap.ker (pnt_phi (O := O)))) :
    (pnt_sigU u).1 = u.1.1.1 + u.1.2.1.1 := rfl

/-- `σ : U → X` 满射：`X` 的分解给出见证。 -/
lemma pnt_sigU_surj : Function.Surjective (pnt_sigU (O := O)) := by
  intro x
  obtain ⟨a0, ha, b0, hb, c0, hc, d0, hd, h1, h2⟩ := pnt_decomp x
  refine ⟨⟨(⟨a0, ha⟩, ⟨b0, hb⟩, ⟨c0, hc⟩, ⟨d0, hd⟩), ?_⟩, ?_⟩
  · simp only [LinearMap.mem_ker, pnt_phi_apply]
    rw [← h1, ← h2, sub_self]
  · apply Subtype.ext
    rw [pnt_sigU_coe]
    exact h1.symm

/-- `ker σ ⊆ ker δ`：`a+b = 0` 时 `a ∈ A∩B`，`c ∈ C∩D`，
故 `2a + c ∈ W`，对角映射可下降到 `X`。 -/
lemma pnt_ker_le : LinearMap.ker (pnt_sigU (O := O)) ≤ LinearMap.ker pnt_delU := by
  intro u hu
  have hσ : pnt_sigU u = 0 := hu
  have hab : u.1.1.1 + u.1.2.1.1 = 0 := by
    have h := congrArg Subtype.val hσ
    rwa [pnt_sigU_coe] at h
  have hφ : pnt_phi u.1 = 0 := u.2
  simp only [pnt_phi_apply, sub_eq_zero] at hφ
  have hcd : u.1.2.2.1.1 + u.1.2.2.2.1 = 0 := by rw [← hφ]; exact hab
  have haB : u.1.1.1 ∈ O.B := by
    rw [eq_neg_of_add_eq_zero_left hab]
    exact Submodule.neg_mem _ u.1.2.1.2
  have hcD : u.1.2.2.1.1 ∈ O.D := by
    rw [eq_neg_of_add_eq_zero_left hcd]
    exact Submodule.neg_mem _ u.1.2.2.2.2
  have haAB : u.1.1.1 ∈ O.A ⊓ O.B := ⟨u.1.1.2, haB⟩
  have hcCD : u.1.2.2.1.1 ∈ O.C ⊓ O.D := ⟨u.1.2.2.1.2, hcD⟩
  have hW : (2 : R) • u.1.1.1 + u.1.2.2.1.1 ∈ pnt_W O :=
    Submodule.mem_sup.mpr ⟨(2 : R) • u.1.1.1, Submodule.smul_mem _ (2 : R) haAB,
      u.1.2.2.1.1, hcCD, rfl⟩
  show pnt_delU u = 0
  rw [pnt_delU_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hW

/-- 单对象上系数 `(2,0,1,0)` 的对角映射：由 `U` 下降得到，
在分解上取 `[2a₀ + c₀]`。 -/
lemma pnt_exists_diag_map :
    ∃ f : ↥(pnt_X O) →ₗ[R] M ⧸ pnt_W O,
      ∀ (x : ↥(pnt_X O)) (a0 b0 c0 d0 : M),
        a0 ∈ O.A → b0 ∈ O.B → c0 ∈ O.C → d0 ∈ O.D →
        x.1 = a0 + b0 → x.1 = c0 + d0 →
        f x = Submodule.mkQ (pnt_W O) ((2 : R) • a0 + c0) := by
  refine ⟨(Submodule.liftQ _ pnt_delU pnt_ker_le).comp
    (LinearMap.quotKerEquivOfSurjective pnt_sigU pnt_sigU_surj).symm.toLinearMap, ?_⟩
  intro x a0 b0 c0 d0 ha hb hc hd h1 h2
  set u : ↥(LinearMap.ker (pnt_phi (O := O))) :=
    ⟨(⟨a0, ha⟩, ⟨b0, hb⟩, ⟨c0, hc⟩, ⟨d0, hd⟩), by
      simp only [LinearMap.mem_ker, pnt_phi_apply]
      rw [← h1, ← h2, sub_self]⟩ with hu
  have hσ : pnt_sigU u = x := by
    apply Subtype.ext
    rw [pnt_sigU_coe]
    exact h1.symm
  have hsymm : (LinearMap.quotKerEquivOfSurjective pnt_sigU pnt_sigU_surj).symm x
      = Submodule.mkQ _ u := by
    rw [LinearEquiv.symm_apply_eq]
    simp [hσ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hsymm]
  simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, pnt_delU_apply]
  rfl

end Witness

/-- 系数 `(2,0,1,0)` 的对角自然变换 `τ` 存在。
自然性与取值范围由泛型映射给出：`2a₀+c₀ = h(2a+c) ∈ V`。 -/
lemma pnt_exists_tau : ∃ τ : Pnt_Nat R, Pnt_Diag 2 0 1 0 τ := by
  have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M),
      ∃ f : ↥(pnt_X O) →ₗ[R] M ⧸ pnt_W O,
        ∀ (x : ↥(pnt_X O)) (a0 b0 c0 d0 : M),
          a0 ∈ O.A → b0 ∈ O.B → c0 ∈ O.C → d0 ∈ O.D →
          x.1 = a0 + b0 → x.1 = c0 + d0 →
          f x = Submodule.mkQ (pnt_W O) ((2 : R) • a0 + c0) := by
    intro M _ _ O
    exact pnt_exists_diag_map
  choose f hf using key
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · intro M _ _ O x
    obtain ⟨a0, ha, b0, hb, c0, hc, d0, hd, h1, h2⟩ := pnt_decomp x
    refine ⟨(2 : R) • a0 + c0, ?_, hf M O x a0 b0 c0 d0 ha hb hc hd h1 h2⟩
    have hh := pnt_gen_mor ha hb hc hd h1 h2
    have hV := pnt_map_V hh (0, 2, 1) (pnt_gE_mem (R := R))
    simpa [pnt_gen_h_apply] using hV
  · intro M M' _ _ _ _ O O' h hh x
    obtain ⟨a0, ha, b0, hb, c0, hc, d0, hd, h1, h2⟩ := pnt_decomp x
    rw [hf M O x a0 b0 c0 d0 ha hb hc hd h1 h2,
      hf M' O' ⟨h x.1, pnt_map_X hh x.1 x.2⟩ (h a0) (h b0) (h c0) (h d0)
        (hh.hA a0 ha) (hh.hB b0 hb) (hh.hC c0 hc) (hh.hD d0 hd)
        (by show h x.1 = h a0 + h b0; rw [h1, map_add])
        (by show h x.1 = h c0 + h d0; rw [h2, map_add])]
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, map_add, map_smul]
  · intro M _ _ O x a0 b0 c0 d0 ha hb hc hd h1 h2
    rw [hf M O x a0 b0 c0 d0 ha hb hc hd h1 h2]
    simp

/-- 一般系数 `(a,b,c,d)` 的对角映射，定义在见证空间 `A×B×C×D` 上。 -/
def pnt_delP_gen {M : Type} [AddCommGroup M] [Module R M] (O : Pnt_Obj R M)
    (a b c d : R) : (↥O.A × ↥O.B × ↥O.C × ↥O.D) →ₗ[R] M :=
  a • pnt_pA + b • pnt_pB + c • pnt_pC + d • pnt_pD

@[simp] lemma pnt_delP_gen_apply {M : Type} [AddCommGroup M] [Module R M]
    (O : Pnt_Obj R M) (a b c d : R) (u : ↥O.A × ↥O.B × ↥O.C × ↥O.D) :
    pnt_delP_gen O a b c d u
      = a • u.1.1 + b • u.2.1.1 + c • u.2.2.1.1 + d • u.2.2.2.1 := by
  simp [pnt_delP_gen]

/-- 原文对角型定义：系数 `(a,b,c,d)` 在每对象上，
`U = ker φ` 上的值属于 `V+W`，且 `ker σ` 上的值属于 `W`。 -/
def Pnt_DiagCoeffs (a b c d : R) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M),
    (∀ u ∈ LinearMap.ker (pnt_phi (O := O)),
      pnt_delP_gen O a b c d u ∈ pnt_V O ⊔ pnt_W O)
    ∧ (∀ u ∈ LinearMap.ker (pnt_phi (O := O)), pnt_sigP u = 0 →
      pnt_delP_gen O a b c d u ∈ pnt_W O)

/-- 对角型判据：系数满足原文两条件 ⟺ 诱导一个对角型自然变换。
正向即原文下降论证：`ker σ ⊆ ker δ` 使映射经 `U ⧸ ker σ ≅ X` 下降。 -/
theorem pnt_diag_iff (a b c d : R) :
    Pnt_DiagCoeffs a b c d ↔ ∃ η : Pnt_Nat R, Pnt_Diag a b c d η := by
  constructor
  · intro hcoeff
    have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (O : Pnt_Obj R M),
        ∃ f : ↥(pnt_X O) →ₗ[R] M ⧸ pnt_W O,
          ∀ (x : ↥(pnt_X O)) (a0 b0 c0 d0 : M),
            a0 ∈ O.A → b0 ∈ O.B → c0 ∈ O.C → d0 ∈ O.D →
            x.1 = a0 + b0 → x.1 = c0 + d0 →
            f x = Submodule.mkQ (pnt_W O) (a • a0 + b • b0 + c • c0 + d • d0) := by
      intro M _ _ O
      obtain ⟨hVW, hker⟩ := hcoeff M O
      set δ : ↥(LinearMap.ker (pnt_phi (O := O))) →ₗ[R] M ⧸ pnt_W O :=
        (Submodule.mkQ (pnt_W O)).comp
          ((pnt_delP_gen O a b c d).comp
            (LinearMap.ker (pnt_phi (O := O))).subtype) with hδ
      have hle : LinearMap.ker (pnt_sigU (O := O)) ≤ LinearMap.ker δ := by
        intro u hu
        have hσ : pnt_sigU u = 0 := hu
        have hsig : pnt_sigP u.1 = 0 := by
          have h := congrArg Subtype.val hσ
          rw [pnt_sigU_coe] at h
          simpa using h
        show δ u = 0
        simp only [hδ, LinearMap.comp_apply, Submodule.coe_subtype]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hker u.1 u.2 hsig)
      refine ⟨(Submodule.liftQ _ δ hle).comp
        (LinearMap.quotKerEquivOfSurjective pnt_sigU
          pnt_sigU_surj).symm.toLinearMap, ?_⟩
      intro x a0 b0 c0 d0 ha hb hc hd h1 h2
      set u : ↥(LinearMap.ker (pnt_phi (O := O))) :=
        ⟨(⟨a0, ha⟩, ⟨b0, hb⟩, ⟨c0, hc⟩, ⟨d0, hd⟩), by
          simp only [LinearMap.mem_ker, pnt_phi_apply]
          rw [← h1, ← h2, sub_self]⟩ with hu
      have hσ : pnt_sigU u = x := by
        apply Subtype.ext
        rw [pnt_sigU_coe]
        exact h1.symm
      have hsymm : (LinearMap.quotKerEquivOfSurjective pnt_sigU
            pnt_sigU_surj).symm x = Submodule.mkQ _ u := by
        rw [LinearEquiv.symm_apply_eq]
        simp [hσ]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hsymm]
      simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, hδ,
        LinearMap.comp_apply, Submodule.coe_subtype, pnt_delP_gen_apply]
      rfl
    choose f hf using key
    refine ⟨⟨f, ?_, ?_⟩, ?_⟩
    · intro M _ _ O x
      obtain ⟨a0, ha, b0, hb, c0, hc, d0, hd, h1, h2⟩ := pnt_decomp x
      obtain ⟨hVW, -⟩ := hcoeff M O
      have hu : (⟨a0, ha⟩, ⟨b0, hb⟩, ⟨c0, hc⟩, ⟨d0, hd⟩)
          ∈ LinearMap.ker (pnt_phi (O := O)) := by
        simp only [LinearMap.mem_ker, pnt_phi_apply]
        rw [← h1, ← h2, sub_self]
      have hval := hVW _ hu
      rw [pnt_delP_gen_apply] at hval
      obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp hval
      refine ⟨v, hv, ?_⟩
      rw [hf M O x a0 b0 c0 d0 ha hb hc hd h1 h2, ← hvw]
      simp [map_add, (Submodule.Quotient.mk_eq_zero _).mpr hw]
    · intro M M' _ _ _ _ O O' h hh x
      obtain ⟨a0, ha, b0, hb, c0, hc, d0, hd, h1, h2⟩ := pnt_decomp x
      rw [hf M O x a0 b0 c0 d0 ha hb hc hd h1 h2,
        hf M' O' ⟨h x.1, pnt_map_X hh x.1 x.2⟩ (h a0) (h b0) (h c0) (h d0)
          (hh.hA a0 ha) (hh.hB b0 hb) (hh.hC c0 hc) (hh.hD d0 hd)
          (by show h x.1 = h a0 + h b0; rw [h1, map_add])
          (by show h x.1 = h c0 + h d0; rw [h2, map_add])]
      simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, map_add, map_smul]
    · intro M _ _ O x a0 b0 c0 d0 ha hb hc hd h1 h2
      exact hf M O x a0 b0 c0 d0 ha hb hc hd h1 h2
  · rintro ⟨η, hη⟩ M _ _ O
    constructor
    · intro u hu
      have hφ : pnt_phi u = 0 := hu
      simp only [pnt_phi_apply, sub_eq_zero] at hφ
      have hval : η.app M O (pnt_sigU ⟨u, hu⟩)
          = Submodule.mkQ (pnt_W O) (pnt_delP_gen O a b c d u) := by
        rw [pnt_delP_gen_apply]
        exact hη M O _ u.1.1 u.2.1.1 u.2.2.1.1 u.2.2.2.1
          u.1.2 u.2.1.2 u.2.2.1.2 u.2.2.2.2 rfl hφ
      obtain ⟨v, hv, hve⟩ := η.range_mem M O (pnt_sigU ⟨u, hu⟩)
      rw [hval] at hve
      have hdiff : pnt_delP_gen O a b c d u - v ∈ pnt_W O :=
        (Submodule.Quotient.eq _).mp hve
      exact Submodule.mem_sup.mpr ⟨v, hv, pnt_delP_gen O a b c d u - v,
        hdiff, by abel⟩
    · intro u hu hsig
      have hφ : pnt_phi u = 0 := hu
      simp only [pnt_phi_apply, sub_eq_zero] at hφ
      have hx0 : pnt_sigU ⟨u, hu⟩ = 0 := by
        apply Subtype.ext
        rw [pnt_sigU_coe]
        simpa using hsig
      have hval : η.app M O (pnt_sigU ⟨u, hu⟩)
          = Submodule.mkQ (pnt_W O) (pnt_delP_gen O a b c d u) := by
        rw [pnt_delP_gen_apply]
        exact hη M O _ u.1.1 u.2.1.1 u.2.2.1.1 u.2.2.2.1
          u.1.2 u.2.1.2 u.2.2.1.2 u.2.2.2.2 rfl hφ
      rw [hx0] at hval
      simp only [map_zero] at hval
      exact (Submodule.Quotient.mk_eq_zero _).mp hval.symm

/-- `2a₀ + c₀ ∈ V`：泛型映射把 `2a+c ∈ V_E` 送到 `V`。 -/
lemma pnt_two_mem_V {M : Type} [AddCommGroup M] [Module R M] {O : Pnt_Obj R M}
    {x0 a0 b0 c0 d0 : M} (ha : a0 ∈ O.A) (hb : b0 ∈ O.B) (hc : c0 ∈ O.C)
    (hd : d0 ∈ O.D) (h1 : x0 = a0 + b0) (h2 : x0 = c0 + d0) :
    (2 : R) • a0 + c0 ∈ pnt_V O := by
  have hh := pnt_gen_mor ha hb hc hd h1 h2
  have hV := pnt_map_V hh (0, 2, 1) (pnt_gE_mem (R := R))
  simpa [pnt_gen_h_apply] using hV

/-- `τ` 在泛型对象上的值：`τ_E(x) = [2a+c] ≠ 0` 的来源。 -/
lemma pnt_tau_E {τ : Pnt_Nat R} (hτ : Pnt_Diag 2 0 1 0 τ) :
    τ.app (R × R × R) (pnt_Eobj R) ⟨(1, 0, 0), pnt_xE_mem⟩
      = Submodule.mkQ (pnt_W (pnt_Eobj R)) (0, 2, 1) := by
  rw [hτ _ _ _ (0, 1, 0) (1, -1, 0) (0, 0, 1) (1, 0, -1)
    (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])]
  congr 1
  simp [Prod.ext_iff]

/-- 分类：任意自然变换唯一地为 `λτ`。泛型对象上取值定 `λ`，
自然性沿泛型映射把公式传到任意对象。 -/
lemma pnt_eq_smul_tau {τ : Pnt_Nat R} (hτ : Pnt_Diag 2 0 1 0 τ) (η : Pnt_Nat R) :
    ∃! l : R, η = l • τ := by
  obtain ⟨v, hv, hve⟩ := η.range_mem (R × R × R) (pnt_Eobj R)
    ⟨(1, 0, 0), pnt_xE_mem⟩
  obtain ⟨l, rfl⟩ := pnt_VE_span hv
  rw [map_smul] at hve
  refine ⟨l, ?_, ?_⟩
  · apply pnt_nat_ext
    intro M _ _ O x
    obtain ⟨a0, ha, b0, hb, c0, hc, d0, hd, h1, h2⟩ := pnt_decomp x
    have hh := pnt_gen_mor ha hb hc hd h1 h2
    have hη := η.natural (pnt_gen_h x.1 a0 c0) hh ⟨(1, 0, 0), pnt_xE_mem⟩
    rw [hve, map_smul] at hη
    have hsub : (⟨pnt_gen_h x.1 a0 c0 (1, 0, 0),
        pnt_map_X hh (1, 0, 0) pnt_xE_mem⟩ : ↥(pnt_X O)) = x := by
      apply Subtype.ext
      simp [pnt_gen_h_apply]
    rw [hsub] at hη
    rw [← hη]
    simp only [pnt_smul_app]
    rw [hτ M O x a0 b0 c0 d0 ha hb hc hd h1 h2]
    congr 1
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    simp [pnt_gen_h_apply]
  · intro μ hμ
    have hEval : l • Submodule.mkQ (pnt_W (pnt_Eobj R)) (0, 2, 1)
        = μ • Submodule.mkQ (pnt_W (pnt_Eobj R)) (0, 2, 1) := by
      rw [← hve, hμ]
      simp [pnt_tau_E hτ]
    have hmem : (l - μ) • (0, 2, 1) ∈ pnt_W (pnt_Eobj R) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      show Submodule.mkQ (pnt_W (pnt_Eobj R)) ((l - μ) • (0, 2, 1)) = 0
      rw [map_smul, sub_smul, hEval, sub_self]
    have hzero := pnt_WE_zero hmem
    have hcoord := congrArg (fun v : R × R × R => v.2.2) hzero
    simp at hcoord
    exact (eq_of_sub_eq_zero hcoord).symm

/-- 对角型对标量乘封闭：系数同步缩放。 -/
lemma pnt_diag_smul {a b c d : R} {η : Pnt_Nat R}
    (hη : Pnt_Diag a b c d η) (l : R) :
    Pnt_Diag (l * a) (l * b) (l * c) (l * d) (l • η) := by
  intro M _ _ O x a0 b0 c0 d0 ha hb hc hd h1 h2
  rw [pnt_smul_app, hη M O x a0 b0 c0 d0 ha hb hc hd h1 h2, ← map_smul]
  congr 1
  simp [smul_add, mul_smul]

/-- 一切自然变换皆对角型：`η = λτ`，系数 `(2λ, 0, λ, 0)`。
故对角型变换的模即 `Nat(F,G) ≅ R` 本身。 -/
theorem pnt_every_diag (η : Pnt_Nat R) :
    ∃ a b c d : R, Pnt_Diag a b c d η := by
  obtain ⟨τ, hτ⟩ := pnt_exists_tau (R := R)
  obtain ⟨l, hl, -⟩ := pnt_eq_smul_tau hτ η
  refine ⟨l * 2, 0, l, 0, ?_⟩
  have h := pnt_diag_smul hτ l
  rw [hl]
  simpa using h

/-- 对角型变换张成全模。 -/
theorem pnt_span_diag :
    Submodule.span R {η : Pnt_Nat R | ∃ a b c d : R, Pnt_Diag a b c d η} = ⊤ :=
  Submodule.eq_top_iff'.mpr fun η =>
    Submodule.subset_span (pnt_every_diag η)

/-- 投影系数全零（`2 ≠ 0`）：原文泛型见证论证。投影型值须落在
`V_E + W_E = R(2a+c)` 内，坐标比较迫使 `b = d = 0`，
再由 `a = 2λ`、`c = λ` 与 `a, c ∈ {0,1}` 得 `λ = a = c = 0`。
即只有零系数向量能诱导自然变换。 -/
lemma pnt_proj_coeffs_zero [Nontrivial R] (h2 : (2 : R) ≠ 0)
    {a b c d : R} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    {η : Pnt_Nat R} (hdiag : Pnt_Diag a b c d η) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨v, hv, hve⟩ := η.range_mem (R × R × R) (pnt_Eobj R)
    ⟨(1, 0, 0), pnt_xE_mem⟩
  obtain ⟨l, rfl⟩ := pnt_VE_span hv
  rw [map_smul] at hve
  rw [hdiag _ _ ⟨(1, 0, 0), pnt_xE_mem⟩ (0, 1, 0) (1, -1, 0) (0, 0, 1) (1, 0, -1)
    (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])] at hve
  rw [← map_smul] at hve
  have hmem : (a • (0, 1, 0) + b • (1, -1, 0) + c • (0, 0, 1) + d • (1, 0, -1))
      - l • (0, 2, 1) ∈ pnt_W (pnt_Eobj R) :=
    (Submodule.Quotient.eq _).mp hve
  have heq := sub_eq_zero.mp (pnt_WE_zero hmem)
  have h0 : b + d = 0 := by
    have h := congrArg Prod.fst heq
    simpa using h
  have h1 : a - b = 2 * l := by
    have h := congrArg (fun v : R × R × R => v.2.1) heq
    simp at h
    linear_combination h
  have h2c : c - d = l := by
    have h := congrArg (fun v : R × R × R => v.2.2) heq
    simp at h
    linear_combination h
  have hb0 : b = 0 := by
    rcases hb with rfl | rfl
    · rfl
    · rcases hd with rfl | rfl
      · simp at h0
      · rw [show (1 : R) + 1 = 2 by ring] at h0
        exact absurd h0 h2
  have hd0 : d = 0 := by
    rcases hd with rfl | rfl
    · rfl
    · simp [hb0] at h0
  rw [hb0, sub_zero] at h1
  rw [hd0, sub_zero] at h2c
  have hl0 : l = 0 := by
    rcases hc with rfl | rfl
    · exact h2c.symm
    · have ha2 : a = 2 := by rw [h1, ← h2c, mul_one]
      rcases ha with rfl | rfl
      · exact absurd ha2.symm h2
      · have h10 : (1 : R) = 0 := by linear_combination -ha2
        exact absurd h10 one_ne_zero
  exact ⟨by rw [h1, hl0, mul_zero], hb0, by rw [h2c, hl0], hd0⟩

/-- 投影型变换为零（`2 ≠ 0`）：系数全零，故公式恒为 `[0]`。 -/
lemma pnt_proj_eq_zero [Nontrivial R] (h2 : (2 : R) ≠ 0)
    {η : Pnt_Nat R} (hη : Pnt_Proj η) : η = 0 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hdiag⟩ := hη
  obtain ⟨rfl, rfl, rfl, rfl⟩ := pnt_proj_coeffs_zero h2 ha hb hc hd hdiag
  apply pnt_nat_ext
  intro M _ _ O x
  obtain ⟨a0, ha0, b0, hb0, c0, hc0, d0, hd0, h1, h2'⟩ := pnt_decomp x
  rw [hdiag M O x a0 b0 c0 d0 ha0 hb0 hc0 hd0 h1 h2']
  simp

/-- 主定理：`Nat(F,G) ≅ R` 由系数 `(2,0,1,0)` 的对角变换 `τ` 生成，
`τ ≠ 0`，而投影型变换全为零、张成零子模，故不生成。 -/
theorem pnt_main [Nontrivial R] (h2 : (2 : R) ≠ 0) :
    ∃ τ : Pnt_Nat R, Pnt_Diag 2 0 1 0 τ
      ∧ (∃ e : R ≃ₗ[R] Pnt_Nat R, ∀ l : R, e l = l • τ)
      ∧ τ ≠ 0
      ∧ (∀ η : Pnt_Nat R, Pnt_Proj η → η = 0)
      ∧ Submodule.span R {η : Pnt_Nat R | Pnt_Proj η} = ⊥ := by
  obtain ⟨τ, hτ⟩ := pnt_exists_tau (R := R)
  have hproj : ∀ η : Pnt_Nat R, Pnt_Proj η → η = 0 :=
    fun η hη => pnt_proj_eq_zero h2 hη
  refine ⟨τ, hτ, ?_, ?_, hproj, ?_⟩
  · refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (Pnt_Nat R) τ)
      ⟨?_, ?_⟩, fun l => ?_⟩
    · intro l μ h
      obtain ⟨ν, -, huniq⟩ := pnt_eq_smul_tau hτ (l • τ)
      have e1 := huniq l rfl
      have e2 := huniq μ (by simpa [LinearMap.toSpanSingleton_apply] using h)
      rw [e1, e2]
    · intro η
      obtain ⟨l, hl, -⟩ := pnt_eq_smul_tau hτ η
      exact ⟨l, by simpa [LinearMap.toSpanSingleton_apply] using hl.symm⟩
    · show LinearMap.toSpanSingleton R (Pnt_Nat R) τ l = l • τ
      rw [LinearMap.toSpanSingleton_apply]
  · intro hzero
    have hE := pnt_tau_E hτ
    rw [hzero] at hE
    simp only [pnt_zero_app] at hE
    have hmem : (0, 2, 1) ∈ pnt_W (pnt_Eobj R) :=
      (Submodule.Quotient.mk_eq_zero _).mp hE.symm
    have hcoord := congrArg (fun v : R × R × R => v.2.2) (pnt_WE_zero hmem)
    simp at hcoord
  · apply le_antisymm _ bot_le
    rw [Submodule.span_le]
    intro η hη
    rw [hproj η hη]
    exact Submodule.zero_mem _

/-- `R = ℚ` 版主结果：`Nat(F,G) ≅ ℚ`，投影型变换不生成。 -/
theorem pnt_main_rat :
    ∃ τ : Pnt_Nat ℚ, Pnt_Diag 2 0 1 0 τ
      ∧ (∃ e : ℚ ≃ₗ[ℚ] Pnt_Nat ℚ, ∀ l : ℚ, e l = l • τ)
      ∧ τ ≠ 0
      ∧ (∀ η : Pnt_Nat ℚ, Pnt_Proj η → η = 0)
      ∧ Submodule.span ℚ {η : Pnt_Nat ℚ | Pnt_Proj η} = ⊥ :=
  pnt_main (by norm_num)

/-- `R = ℤ` 版主结果：`τ` 对角型、非零，投影型全零且张成零子模
（`Nat(F,G) ≅ ℤ` 的同构即 `pnt_main` 在 `R = ℤ` 的实例；
字面 `ℤ` 模实例与一般 `R` 实例不同，故此处只述与实例无关的结论）。 -/
theorem pnt_main_int :
    ∃ τ : Pnt_Nat ℤ, Pnt_Diag 2 0 1 0 τ ∧ τ ≠ 0
      ∧ (∀ η : Pnt_Nat ℤ, Pnt_Proj η → η = 0)
      ∧ Submodule.span ℤ {η : Pnt_Nat ℤ | Pnt_Proj η} = ⊥ := by
  obtain ⟨τ, hτ, -, hτ0, hproj, -⟩ := pnt_main (R := ℤ) (by norm_num)
  refine ⟨τ, hτ, hτ0, hproj, le_antisymm ?_ bot_le⟩
  rw [Submodule.span_le]
  intro η hη
  rw [hproj η hη]
  exact Submodule.zero_mem _

/-- 不交投影生成元的更强要求亦不可能：`τ` 不在投影型张成的
（零）子模内，任何投影型生成集都生成不了 `τ`。 -/
theorem pnt_tau_not_mem_span_proj [Nontrivial R] (h2 : (2 : R) ≠ 0)
    {τ : Pnt_Nat R} (hτ : Pnt_Diag 2 0 1 0 τ) :
    τ ∉ Submodule.span R {η : Pnt_Nat R | Pnt_Proj η} := by
  obtain ⟨-, -, -, -, -, hspan⟩ := pnt_main h2
  rw [hspan]
  intro hmem
  have hzero : τ = 0 := by simpa using hmem
  have hE := pnt_tau_E hτ
  rw [hzero] at hE
  simp only [pnt_zero_app] at hE
  have hmemW : (0, 2, 1) ∈ pnt_W (pnt_Eobj R) :=
    (Submodule.Quotient.mk_eq_zero _).mp hE.symm
  have hcoord := congrArg (fun v : R × R × R => v.2.2) (pnt_WE_zero hmemW)
  simp at hcoord
