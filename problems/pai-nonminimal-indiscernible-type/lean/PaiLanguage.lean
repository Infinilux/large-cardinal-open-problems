import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.Tactic.Common

/-!
# PAI 非极小不可分辨型：语言与句子构造

原文 `PaperProof.md` §1、§3 的编码：
- `pai_LA`：算术语言 `0, 1, +, ·, <`；
- `pai_L0`：再加一元谓词 `I`；
- `pai_L`：再加四个常元 `a, b, c, d`（`Fin 4` 索引）。

PAI 公理（归纳模式、无界性、不可分辨模式）与 `Γ` 的各句
在此构造并给出任意结构中的 realize 刻画。
-/

open FirstOrder FirstOrder.Language

namespace Pai

/-- 算术函数符号。 -/
inductive paiFunc : ℕ → Type
  | zero : paiFunc 0
  | one : paiFunc 0
  | add : paiFunc 2
  | mul : paiFunc 2

/-- 算术关系符号：只有 `<`。 -/
inductive paiRel : ℕ → Type
  | lt : paiRel 2

/-- 加 `I` 后的关系符号。 -/
inductive paiRelI : ℕ → Type
  | lt : paiRelI 2
  | I : paiRelI 1

/-- 算术语言 `L_A`。 -/
abbrev pai_LA : Language := ⟨paiFunc, paiRel⟩

/-- `L_A(I)`。 -/
abbrev pai_L0 : Language := ⟨paiFunc, paiRelI⟩

/-- `L_A(I)` 加常元 `a, b, c, d`。 -/
abbrev pai_L : Language := pai_L0[[Fin 4]]

/-- `L_A → L_A(I)` 的语言嵌入。 -/
def pai_e0 : pai_LA →ᴸ pai_L0 where
  onFunction := fun {n} f => f
  onRelation := fun {n} R => match R with | .lt => .lt

/-- `L_A → L_A(I)(a,b,c,d)` 的语言嵌入。 -/
def pai_e : pai_LA →ᴸ pai_L :=
  (pai_L0.lhomWithConstants (Fin 4)).comp pai_e0

/-- `L_A(I) → L_A(I)(a,b,c,d)`。 -/
def pai_eI : pai_L0 →ᴸ pai_L := pai_L0.lhomWithConstants (Fin 4)

/-- 任意载体上的算术函数解释（由载体的 `0,1,+,·` 给出时用）。 -/
def pai_funMap (M : Type*) [Zero M] [One M] [Add M] [Mul M] :
    ∀ {n}, paiFunc n → (Fin n → M) → M
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .add, x => x 0 + x 1
  | _, .mul, x => x 0 * x 1

/-- `ℕ` 的算术结构。 -/
instance : pai_LA.Structure ℕ where
  funMap := pai_funMap ℕ
  RelMap := fun {n} R x => match R with | .lt => x 0 < x 1

/-- `ℕ` 上 `I` 解释为 `J` 的 `L_A(I)` 结构。 -/
def pai_natL0 (J : Set ℕ) : pai_L0.Structure ℕ where
  funMap := pai_funMap ℕ
  RelMap := fun {n} R x => match R with
    | .lt => x 0 < x 1
    | .I => x 0 ∈ J

/-- `ℕ` 上 `I := J`、常元取 `vals` 的全语言结构。 -/
def pai_natL (J : Set ℕ) (vals : Fin 4 → ℕ) : pai_L.Structure ℕ :=
  letI := pai_natL0 J
  letI := constantsOn.structure vals
  inferInstanceAs (pai_L.Structure ℕ)


/-- 全语言结构约化到 `L_A(I)`（Mathlib 的 `LHom.reduct`）。 -/
abbrev pai_red0 (M : Type*) [pai_L.Structure M] : pai_L0.Structure M :=
  pai_eI.reduct M

/-- 全语言结构约化到 `L_A`。 -/
abbrev pai_redA (M : Type*) [pai_L.Structure M] : pai_LA.Structure M :=
  pai_e.reduct M

/-- `L_A(I)` 结构约化到 `L_A`。 -/
abbrev pai_red0A (M : Type*) [pai_L0.Structure M] : pai_LA.Structure M :=
  pai_e0.reduct M

/-- 结构中 `I` 的解释（集合形式）。 -/
def pai_Iset (M : Type*) [pai_L.Structure M] : Set M :=
  {x | @Structure.RelMap pai_L M _ 1 (Sum.inl paiRelI.I) (fun _ => x)}

/-- 常元 `i` 在结构中的值。 -/
def pai_cval (M : Type*) [pai_L.Structure M] (i : Fin 4) : M :=
  ((pai_L0.con i : pai_L.Constants) : M)

/-- `ℕ` 上 `pai_e0` 像公式的 realize 与原公式一致（`I := J`）。 -/
theorem pai_realize_e0_nat (J : Set ℕ) {α : Type*} {n : ℕ}
    (φ : pai_LA.BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ) :
    letI := pai_natL0 J
    (pai_e0.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  letI := pai_natL0 J
  haveI : pai_e0.IsExpansionOn ℕ :=
    ⟨fun {n} f _ => by cases f <;> rfl, fun {n} R _ => by cases R; rfl⟩
  exact pai_e0.realize_onBoundedFormula φ

/-- `ℕ` 上 `pai_eI` 像公式的 realize 与原公式一致。 -/
theorem pai_realize_eI_nat (J : Set ℕ) (vals : Fin 4 → ℕ) {α : Type*} {n : ℕ}
    (φ : pai_L0.BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ) :
    letI := pai_natL0 J
    letI := pai_natL J vals
    (pai_eI.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  letI := pai_natL0 J
  letI := pai_natL J vals
  haveI : pai_eI.IsExpansionOn ℕ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact pai_eI.realize_onBoundedFormula φ

/-- `ℕ` 上 `pai_e` 像公式的 realize 与原公式一致。 -/
theorem pai_realize_e_nat (J : Set ℕ) (vals : Fin 4 → ℕ) {α : Type*} {n : ℕ}
    (φ : pai_LA.BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ) :
    letI := pai_natL J vals
    (pai_e.onBoundedFormula φ).Realize v xs ↔ φ.Realize v xs := by
  letI := pai_natL J vals
  haveI : pai_e.IsExpansionOn ℕ :=
    ⟨fun {n} f _ => by cases f <;> rfl, fun {n} R _ => by cases R; rfl⟩
  exact pai_e.realize_onBoundedFormula φ

/-- 任意全语言结构上 `pai_eI` 像公式的 realize（对约化结构）。 -/
theorem pai_realize_eI (M : Type*) [pai_L.Structure M] {α : Type*} {n : ℕ}
    (φ : pai_L0.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (pai_eI.onBoundedFormula φ).Realize v xs ↔
      @BoundedFormula.Realize pai_L0 M (pai_red0 M) α n φ v xs := by
  letI := pai_red0 M
  exact pai_eI.realize_onBoundedFormula φ

/-- 任意全语言结构上 `pai_e` 像公式的 realize（对算术约化）。 -/
theorem pai_realize_e (M : Type*) [pai_L.Structure M] {α : Type*} {n : ℕ}
    (φ : pai_LA.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (pai_e.onBoundedFormula φ).Realize v xs ↔
      @BoundedFormula.Realize pai_LA M (pai_redA M) α n φ v xs := by
  letI := pai_redA M
  exact pai_e.realize_onBoundedFormula φ


/-- 全语言结构中的 `0`。 -/
def pai_zeroM (M : Type*) [pai_L.Structure M] : M :=
  @Structure.funMap pai_L M _ 0 (Sum.inl paiFunc.zero) default

/-- 全语言结构中的 `1`。 -/
def pai_oneM (M : Type*) [pai_L.Structure M] : M :=
  @Structure.funMap pai_L M _ 0 (Sum.inl paiFunc.one) default

/-- 全语言结构中的加法。 -/
def pai_addM (M : Type*) [pai_L.Structure M] (x y : M) : M :=
  @Structure.funMap pai_L M _ 2 (Sum.inl paiFunc.add) ![x, y]

/-- 全语言结构中的 `<`。 -/
def pai_ltM (M : Type*) [pai_L.Structure M] (x y : M) : Prop :=
  @Structure.RelMap pai_L M _ 2 (Sum.inl paiRelI.lt) ![x, y]

/-- `L_A(I)` 结构中的 `0`。 -/
def pai_zero0 (M : Type*) [pai_L0.Structure M] : M :=
  @Structure.funMap pai_L0 M _ 0 paiFunc.zero default

/-- `L_A(I)` 结构中的 `1`。 -/
def pai_one0 (M : Type*) [pai_L0.Structure M] : M :=
  @Structure.funMap pai_L0 M _ 0 paiFunc.one default

/-- `L_A(I)` 结构中的加法。 -/
def pai_add0 (M : Type*) [pai_L0.Structure M] (x y : M) : M :=
  @Structure.funMap pai_L0 M _ 2 paiFunc.add ![x, y]

/-- `L_A(I)` 结构中的 `<`。 -/
def pai_lt0 (M : Type*) [pai_L0.Structure M] (x y : M) : Prop :=
  @Structure.RelMap pai_L0 M _ 2 paiRelI.lt ![x, y]

/-- `L_A(I)` 结构中 `I` 的解释。 -/
def pai_I0 (M : Type*) [pai_L0.Structure M] : Set M :=
  {x | @Structure.RelMap pai_L0 M _ 1 paiRelI.I (fun _ => x)}

/-- 数词项：`n` 个 `1` 相加（`0` 为零常元）。 -/
def pai_numTerm {α : Type*} : ℕ → pai_LA.Term α
  | 0 => .func .zero default
  | n + 1 => .func .add ![pai_numTerm n, .func .one default]

/-- 公式 `x₀ < x₁`。 -/
def pai_ltForm : pai_LA.Formula (Fin 2) :=
  .rel .lt ![.var (Sum.inl 0), .var (Sum.inl 1)]

/-- 公式 `x₁ < x₀ + x₀`（close pair 的判别公式）。 -/
def pai_closeForm : pai_LA.Formula (Fin 2) :=
  .rel .lt ![.var (Sum.inl 1), .func .add ![.var (Sum.inl 0), .var (Sum.inl 0)] ]

/-- 公式 `n̄ < x`。 -/
def pai_gtNumForm (n : ℕ) : pai_LA.Formula (Fin 1) :=
  .rel .lt ![pai_numTerm n, .var (Sum.inl 0)]

/-- 公式 `x < t`（`t` 闭项）：无常元上界用。 -/
def pai_ltClosedForm (t : pai_LA.Term Empty) : pai_LA.Formula (Fin 1) :=
  .rel .lt ![.var (Sum.inl 0), t.relabel default]

/-- 数词项在 `ℕ` 中实现为自身。 -/
theorem pai_numTerm_realize_nat {α : Type*} (v : α → ℕ) (n : ℕ) :
    (pai_numTerm n : pai_LA.Term α).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (pai_numTerm n).realize v + 1 = n + 1
    rw [ih]

/-- `pai_gtNumForm n` 在 `ℕ` 中的实现集是 `{m | n < m}`。 -/
theorem pai_gtNumForm_realize_nat (n m : ℕ) :
    (pai_gtNumForm n).Realize (fun _ => m) ↔ n < m := by
  show (pai_numTerm n).realize (Sum.elim (fun _ => m) (fun i : Fin 0 => i.elim0)) < m ↔ n < m
  rw [pai_numTerm_realize_nat]

/-- `pai_closeForm` 在 `ℕ` 中的实现即 `y < x + x`。 -/
theorem pai_closeForm_realize_nat (x y : ℕ) :
    pai_closeForm.Realize ![x, y] ↔ y < x + x := by show y < x + x ↔ y < x + x; exact Iff.rfl


/-- 把公式 `φ(x, params)` 的自由变量重标为约束变量：
`x`（指标 0）成为最后一个约束变量，参数依次在前。 -/
def pai_bnd {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1))) :
    pai_L0.BoundedFormula Empty (k + 1) :=
  BoundedFormula.relabel (fun i => Sum.inr
    (if i = 0 then Fin.last k else ⟨i.val - 1, by have hi := i.2; omega⟩)) φ

/-- `pai_bnd φ` 在 `snoc params x` 处的实现即 `φ` 在 `cons x params` 处。 -/
theorem pai_bnd_realize {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1)))
    (M : Type*) [pai_L0.Structure M] (params : Fin k → M) (x : M) :
    (pai_bnd φ).Realize default (Fin.snoc params x) ↔
      φ.Realize (Fin.cons x params) := by
  rw [pai_bnd, BoundedFormula.realize_relabel]
  have hassign : (Sum.elim (default : Empty → M)
        (Fin.snoc params x ∘ Fin.castAdd 0) ∘
        fun i => Sum.inr (if i = 0 then Fin.last k
          else ⟨i.val - 1, by have hi := i.2; omega⟩))
      = Fin.cons x params := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [Fin.snoc_last]
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp only [Function.comp_apply, Sum.elim_inr, hi, ↓reduceIte, Fin.cons_succ]
      exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1) => M) x params j
  rw [hassign]
  have hbound : (Fin.snoc params x ∘ Fin.natAdd (k + 1)) =
      (default : Fin 0 → M) := funext fun i => i.elim0
  rw [hbound]
  exact Iff.rfl

/-- `φ(0, params)` 作为约束参数的公式。 -/
def pai_bndZero {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1))) :
    pai_L0.BoundedFormula Empty k :=
  BoundedFormula.relabel (fun i => Sum.inr i)
    (BoundedFormula.subst φ (fun i : Fin (k + 1) => if h : i = 0 then (.func .zero default : pai_L0.Term (Fin k))
      else .var ⟨i.val - 1, by have hi := i.2; omega⟩))

/-- `φ(x+1, params)`，约束变量为 `snoc params x`。 -/
def pai_bndSucc {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1))) :
    pai_L0.BoundedFormula Empty (k + 1) :=
  BoundedFormula.relabel (fun i : Fin (k + 1) => Sum.inr i : Fin (k + 1) → Empty ⊕ Fin (k + 1))
    ((BoundedFormula.subst φ ((fun i : Fin (k + 1) => if i = 0 then
        (.func .add ![.var (Fin.last k), .func .one default] : pai_L0.Term (Fin (k + 1)))
      else (.var ⟨i.val - 1, by have hi := i.2; omega⟩ : pai_L0.Term (Fin (k + 1)))) : Fin (k + 1) → pai_L0.Term (Fin (k + 1)))) : pai_L0.Formula (Fin (k + 1)))


/-- `pai_bndZero φ` 的实现即 `φ(0, params)`。 -/
theorem pai_bndZero_realize {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1)))
    (M : Type*) [pai_L0.Structure M] (params : Fin k → M) :
    (pai_bndZero φ).Realize default params ↔
      φ.Realize (Fin.cons (pai_zero0 M) params) := by
  rw [pai_bndZero, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
  have hassign : (fun a => Term.realize
        (Sum.elim (default : Empty → M) (params ∘ Fin.castAdd 0) ∘
          fun i => Sum.inr i)
        (if h : a = 0 then (Term.func paiFunc.zero default : pai_L0.Term (Fin k))
        else Term.var ⟨a.val - 1, by have hi := a.2; omega⟩))
      = Fin.cons (pai_zero0 M) params := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [pai_zero0, Fin.cons_zero, ↓reduceDIte, Term.realize]
      congr 1
      funext i; exact i.elim0
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp
  rw [hassign]
  have hbound : (params ∘ Fin.natAdd k) = (default : Fin 0 → M) :=
    funext fun i => i.elim0
  rw [hbound]
  exact Iff.rfl

/-- `pai_bndSucc φ` 的实现即 `φ(x+1, params)`。 -/
theorem pai_bndSucc_realize {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1)))
    (M : Type*) [pai_L0.Structure M] (params : Fin k → M) (x : M) :
    (pai_bndSucc φ).Realize default (Fin.snoc params x) ↔
      φ.Realize (Fin.cons (pai_add0 M x (pai_one0 M)) params) := by
  rw [pai_bndSucc, BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
  have hassign : (fun a => Term.realize
        (Sum.elim (default : Empty → M)
          (Fin.snoc params x ∘ Fin.castAdd 0) ∘ fun i => Sum.inr i)
        (if a = 0 then (Term.func paiFunc.add ![Term.var (Fin.last k),
            Term.func paiFunc.one default] : pai_L0.Term (Fin (k + 1)))
        else Term.var ⟨a.val - 1, by have hi := a.2; omega⟩))
      = Fin.cons (pai_add0 M x (pai_one0 M)) params := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [pai_add0, pai_one0, Fin.cons_zero, ↓reduceIte, Term.realize]
      congr 1
      funext j
      match j with
      | ⟨0, _⟩ => simp [Fin.snoc_last]
      | ⟨1, _⟩ =>
        change Term.realize _ (@Term.func pai_L0 _ 0 paiFunc.one default) =
          @Structure.funMap pai_L0 M _ 0 paiFunc.one default
        simp only [Term.realize]
        congr 1
        funext i; exact i.elim0
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp only [Fin.succ_ne_zero, ↓reduceIte, Term.realize, Fin.cons_succ,
        Function.comp_apply, Sum.elim_inr]
      exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1) => M) x params j
  rw [hassign]
  have hbound : (Fin.snoc params x ∘ Fin.natAdd (k + 1)) =
      (default : Fin 0 → M) := funext fun i => i.elim0
  rw [hbound]
  exact Iff.rfl

/-- `φ(0, params)` 作为约束参数的公式。 -/
def pai_indSentence {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1))) : pai_L0.Sentence :=
  (((pai_bndZero φ).imp ((pai_bnd φ).imp (pai_bndSucc φ)).all.not).not.imp
    (pai_bnd φ).all).alls

/-- 归纳公理句的实现刻画。 -/
theorem pai_indSentence_realize {k : ℕ} (φ : pai_L0.Formula (Fin (k + 1)))
    (M : Type*) [pai_L0.Structure M] :
    M ⊨ pai_indSentence φ ↔ ∀ params : Fin k → M,
      φ.Realize (Fin.cons (pai_zero0 M) params) →
      (∀ x : M, φ.Realize (Fin.cons x params) →
        φ.Realize (Fin.cons (pai_add0 M x (pai_one0 M)) params)) →
      ∀ x : M, φ.Realize (Fin.cons x params) := by
  simp only [pai_indSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_all]
  constructor
  · intro h params h0 hstep x
    have hpre : ¬((pai_bndZero φ).Realize default params →
        ¬∀ y : M, (pai_bnd φ).Realize default (Fin.snoc params y) →
          (pai_bndSucc φ).Realize default (Fin.snoc params y)) := by
      intro hcon
      apply hcon ((pai_bndZero_realize φ M params).mpr h0)
      intro y hy
      rw [pai_bndSucc_realize]
      exact hstep y ((pai_bnd_realize φ M params y).mp hy)
    exact (pai_bnd_realize φ M params x).mp (h params hpre x)
  · intro h params hpre x
    by_contra hx
    apply hpre
    intro h0 hstep
    apply hx
    rw [pai_bnd_realize]
    exact h params ((pai_bndZero_realize φ M params).mp h0)
      (fun y hy => (pai_bndSucc_realize φ M params y).mp
        (hstep y ((pai_bnd_realize φ M params y).mpr hy))) x


/-- 有限合取：`∀ i : Fin r, f i` 的公式版。 -/
def pai_allFin {L : Language} {n : ℕ} :
    ∀ (r : ℕ), (Fin r → L.BoundedFormula Empty n) → L.BoundedFormula Empty n
  | 0, _ => ⊤
  | r + 1, f => f 0 ⊓ pai_allFin r (f ∘ Fin.succ)

/-- `pai_allFin` 的实现即逐点成立。 -/
theorem pai_allFin_realize {L : Language} {n r : ℕ} (M : Type*) [L.Structure M]
    (f : Fin r → L.BoundedFormula Empty n) (xs : Fin n → M) :
    (pai_allFin r f).Realize default xs ↔ ∀ i, (f i).Realize default xs := by
  induction r with
  | zero => simp [pai_allFin]
  | succ r ih =>
    simp only [pai_allFin, BoundedFormula.realize_inf, ih]
    constructor
    · rintro ⟨h0, hr⟩ i
      by_cases hi : i = 0
      · subst hi; exact h0
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        exact hr j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

/-- 不可分辨公理句：`I` 中任意两个增序 `r` 元组对 `ψ` 同真值。 -/
def pai_indiscSentence (r : ℕ) (ψ : pai_LA.Formula (Fin r)) : pai_L0.Sentence :=
  let ψ0 := pai_e0.onBoundedFormula ψ
  ((pai_allFin r (fun i => BoundedFormula.rel paiRelI.I
        ![Term.var (Sum.inr (Fin.castAdd r i))]) ⊓
    pai_allFin r (fun i => BoundedFormula.rel paiRelI.I
        ![Term.var (Sum.inr (Fin.natAdd r i))]) ⊓
    pai_allFin (r - 1) (fun i => BoundedFormula.rel paiRelI.lt
        ![Term.var (Sum.inr (Fin.castAdd r ⟨i.val, by have hi := i.2; omega⟩)),
          Term.var (Sum.inr (Fin.castAdd r ⟨i.val + 1, by have hi := i.2; omega⟩))]) ⊓
    pai_allFin (r - 1) (fun i => BoundedFormula.rel paiRelI.lt
        ![Term.var (Sum.inr (Fin.natAdd r ⟨i.val, by have hi := i.2; omega⟩)),
          Term.var (Sum.inr (Fin.natAdd r ⟨i.val + 1, by have hi := i.2; omega⟩))])).imp
    ((BoundedFormula.relabel (fun i => Sum.inr (Fin.castAdd r i)) ψ0).iff
      (BoundedFormula.relabel (fun i => Sum.inr (Fin.natAdd r i)) ψ0))).alls


/-- 任意 `L_A(I)` 结构上 `pai_e0` 像公式的 realize（对算术约化）。 -/
theorem pai_realize_e0 (M : Type*) [pai_L0.Structure M] {α : Type*} {n : ℕ}
    (φ : pai_LA.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (pai_e0.onBoundedFormula φ).Realize v xs ↔
      @BoundedFormula.Realize pai_LA M (pai_red0A M) α n φ v xs := by
  letI := pai_red0A M
  exact pai_e0.realize_onBoundedFormula φ

/-- 不可分辨公理句的实现刻画（相邻 `<` 版）。 -/
theorem pai_indiscSentence_realize (r : ℕ) (ψ : pai_LA.Formula (Fin r))
    (M : Type*) [pai_L0.Structure M] :
    M ⊨ pai_indiscSentence r ψ ↔ ∀ x y : Fin r → M,
      (∀ i, x i ∈ pai_I0 M) → (∀ i, y i ∈ pai_I0 M) →
      (∀ i : Fin (r - 1), pai_lt0 M (x ⟨i.val, by have hi := i.2; omega⟩)
        (x ⟨i.val + 1, by have hi := i.2; omega⟩)) →
      (∀ i : Fin (r - 1), pai_lt0 M (y ⟨i.val, by have hi := i.2; omega⟩)
        (y ⟨i.val + 1, by have hi := i.2; omega⟩)) →
      (@Formula.Realize pai_LA M (pai_red0A M) (Fin r) ψ x ↔
        @Formula.Realize pai_LA M (pai_red0A M) (Fin r) ψ y) := by
  have hI : ∀ (xs : Fin (r + r) → M) (i : Fin (r + r)),
      (BoundedFormula.rel paiRelI.I ![Term.var (Sum.inr i)] :
        pai_L0.BoundedFormula Empty (r + r)).Realize default xs ↔
        xs i ∈ pai_I0 M := fun xs i => by
    change (@FirstOrder.Language.Relations.boundedFormula pai_L0 Empty 1 (r + r) paiRelI.I ![Term.var (Sum.inr i)]).Realize default xs ↔ _
    rw [BoundedFormula.realize_rel]
    refine iff_of_eq (congr rfl ?_)
    funext j
    match j with | ⟨0, _⟩ => rfl
  have hlt : ∀ (xs : Fin (r + r) → M) (i j : Fin (r + r)),
      (BoundedFormula.rel paiRelI.lt
        ![Term.var (Sum.inr i), Term.var (Sum.inr j)] :
        pai_L0.BoundedFormula Empty (r + r)).Realize default xs ↔
        pai_lt0 M (xs i) (xs j) := fun xs i j => by
    change (@FirstOrder.Language.Relations.boundedFormula pai_L0 Empty 2 (r + r) paiRelI.lt
      ![Term.var (Sum.inr i), Term.var (Sum.inr j)]).Realize default xs ↔ _
    rw [BoundedFormula.realize_rel]
    refine iff_of_eq (congr rfl ?_)
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hψ : ∀ (xs : Fin (r + r) → M) (g : Fin r → Fin (r + r)),
      (BoundedFormula.relabel (fun i => Sum.inr (g i))
        (pai_e0.onBoundedFormula ψ)).Realize (default : Empty → M) xs ↔
        @Formula.Realize pai_LA M (pai_red0A M) (Fin r) ψ (xs ∘ g) := by
    intro xs g
    rw [BoundedFormula.realize_relabel]
    have hassign : (Sum.elim (default : Empty → M) (xs ∘ Fin.castAdd 0) ∘
        fun i => Sum.inr (g i)) = xs ∘ g := rfl
    rw [hassign]
    have hbound : (xs ∘ Fin.natAdd (r + r)) = (default : Fin 0 → M) :=
      funext fun i => i.elim0
    rw [hbound]
    exact pai_realize_e0 M ψ (xs ∘ g) default
  simp only [pai_indiscSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_iff, pai_allFin_realize, hI, hlt, hψ]
  constructor
  · intro h x y hxI hyI hxlt hylt
    have hpre : (((∀ i, Fin.append x y (Fin.castAdd r i) ∈ pai_I0 M) ∧
        (∀ i, Fin.append x y (Fin.natAdd r i) ∈ pai_I0 M)) ∧
        (∀ i : Fin (r - 1), pai_lt0 M
          (Fin.append x y (Fin.castAdd r ⟨i.val, by have hi := i.2; omega⟩))
          (Fin.append x y (Fin.castAdd r ⟨i.val + 1, by have hi := i.2; omega⟩)))) ∧
        (∀ i : Fin (r - 1), pai_lt0 M
          (Fin.append x y (Fin.natAdd r ⟨i.val, by have hi := i.2; omega⟩))
          (Fin.append x y (Fin.natAdd r ⟨i.val + 1, by have hi := i.2; omega⟩))) := by
      refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩, fun i => ?_⟩
      · rw [Fin.append_left]; exact hxI i
      · rw [Fin.append_right]; exact hyI i
      · rw [Fin.append_left, Fin.append_left]; exact hxlt i
      · rw [Fin.append_right, Fin.append_right]; exact hylt i
    have hcon := h (Fin.append x y) hpre
    have e1 : Fin.append x y ∘ Fin.castAdd r = x :=
      funext fun i => Fin.append_left x y i
    have e2 : Fin.append x y ∘ Fin.natAdd r = y :=
      funext fun i => Fin.append_right x y i
    rwa [e1, e2] at hcon
  · intro h xs hpre
    obtain ⟨⟨⟨hxI, hyI⟩, hxlt⟩, hylt⟩ := hpre
    exact h (xs ∘ Fin.castAdd r) (xs ∘ Fin.natAdd r) hxI hyI hxlt hylt



/-- `I (var i)` 的实现即 `xs i ∈ I`。 -/
theorem pai_relI_realize {n : ℕ} (M : Type*) [pai_L0.Structure M]
    (xs : Fin n → M) (i : Fin n) :
    (BoundedFormula.rel paiRelI.I ![Term.var (Sum.inr i)] :
      pai_L0.BoundedFormula Empty n).Realize default xs ↔ xs i ∈ pai_I0 M := by
  change (@FirstOrder.Language.Relations.boundedFormula pai_L0 Empty 1 n paiRelI.I
    ![Term.var (Sum.inr i)]).Realize default xs ↔ _
  rw [BoundedFormula.realize_rel]
  refine iff_of_eq (congr rfl ?_)
  funext j
  match j with | ⟨0, _⟩ => rfl

/-- `var i < var j` 的实现即 `xs i < xs j`。 -/
theorem pai_relLt_realize {n : ℕ} (M : Type*) [pai_L0.Structure M]
    (xs : Fin n → M) (i j : Fin n) :
    (BoundedFormula.rel paiRelI.lt ![Term.var (Sum.inr i), Term.var (Sum.inr j)] :
      pai_L0.BoundedFormula Empty n).Realize default xs ↔ pai_lt0 M (xs i) (xs j) := by
  change (@FirstOrder.Language.Relations.boundedFormula pai_L0 Empty 2 n paiRelI.lt
    ![Term.var (Sum.inr i), Term.var (Sum.inr j)]).Realize default xs ↔ _
  rw [BoundedFormula.realize_rel]
  refine iff_of_eq (congr rfl ?_)
  funext k
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- 全语言中 `I (var i)` 的实现。 -/
theorem pai_relI_realize_L {n : ℕ} (M : Type*) [pai_L.Structure M]
    (xs : Fin n → M) (i : Fin n) :
    (BoundedFormula.rel (Sum.inl paiRelI.I) ![Term.var (Sum.inr i)] :
      pai_L.BoundedFormula Empty n).Realize default xs ↔ xs i ∈ pai_Iset M := by
  show @Structure.RelMap pai_L M _ 1 (Sum.inl paiRelI.I)
      (fun j => Term.realize (Sum.elim default xs) (![Term.var (Sum.inr i)] j)) ↔ _
  refine iff_of_eq (congr rfl ?_)
  funext j
  match j with | ⟨0, _⟩ => rfl

/-- 无界句：`∀x ∃y, I y ∧ x < y`。 -/
def pai_unboundedSentence : pai_L0.Sentence :=
  (BoundedFormula.all (BoundedFormula.ex
    (BoundedFormula.rel paiRelI.I ![Term.var (Sum.inr 1)] ⊓
      BoundedFormula.rel paiRelI.lt
        ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)])))

/-- 无界句的实现刻画。 -/
theorem pai_unboundedSentence_realize (M : Type*) [pai_L0.Structure M] :
    M ⊨ pai_unboundedSentence ↔
      ∀ x : M, ∃ y ∈ pai_I0 M, pai_lt0 M x y := by
  simp only [pai_unboundedSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, pai_relI_realize, pai_relLt_realize]
  constructor
  · intro h x
    obtain ⟨y, hyI, hylt⟩ := h x
    exact ⟨y, by exact hyI, by exact hylt⟩
  · intro h x
    obtain ⟨y, hyI, hylt⟩ := h x
    exact ⟨y, by exact hyI, by exact hylt⟩

/-- 句 `∀x (I x → φ(x))`（全语言）。 -/
def pai_IpSentence (φ : pai_LA.Formula (Fin 1)) : pai_L.Sentence :=
  (BoundedFormula.rel (Sum.inl paiRelI.I) ![Term.var (Sum.inr 0)] |>.imp
    (BoundedFormula.relabel (fun _ => Sum.inr 0)
      (pai_e.onBoundedFormula φ))).all

/-- `pai_IpSentence` 的实现刻画。 -/
theorem pai_IpSentence_realize (φ : pai_LA.Formula (Fin 1))
    (M : Type*) [pai_L.Structure M] :
    M ⊨ pai_IpSentence φ ↔ ∀ x ∈ pai_Iset M,
      @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ (fun _ => x) := by
  simp only [pai_IpSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp]
  constructor
  · intro h x hxI
    have h1 := h x (by
      rw [pai_relI_realize_L]
      exact hxI)
    rw [BoundedFormula.realize_relabel] at h1
    have hassign : (Sum.elim (default : Empty → M)
        (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘
        fun _ : Fin 1 => Sum.inr 0) = (fun _ : Fin 1 => x) := funext fun _ => by simp [Fin.snoc]
    rw [hassign] at h1
    have hbound : (Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1) =
        (default : Fin 0 → M) := funext fun i => i.elim0
    rw [hbound] at h1
    exact (pai_realize_e M φ (fun _ => x) default).mp h1
  · intro h x hxI
    rw [BoundedFormula.realize_relabel]
    have hassign : (Sum.elim (default : Empty → M)
        (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘
        fun _ : Fin 1 => Sum.inr 0) = (fun _ : Fin 1 => x) := funext fun _ => by simp [Fin.snoc]
    rw [hassign]
    have hbound : (Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1) =
        (default : Fin 0 → M) := funext fun i => i.elim0
    rw [hbound]
    exact (pai_realize_e M φ (fun _ => x) default).mpr
      (h x (by
        rw [pai_relI_realize_L] at hxI
        exact hxI))

/-- 句 `φ(c_i)`（全语言）。 -/
def pai_constSentence (φ : pai_LA.Formula (Fin 1)) (i : Fin 4) : pai_L.Sentence :=
  BoundedFormula.subst (pai_e.onBoundedFormula φ)
    (fun _ => (pai_L0.con i).term)

/-- `pai_constSentence` 的实现刻画。 -/
theorem pai_constSentence_realize (φ : pai_LA.Formula (Fin 1)) (i : Fin 4)
    (M : Type*) [pai_L.Structure M] :
    M ⊨ pai_constSentence φ i ↔
      @Formula.Realize pai_LA M (pai_redA M) (Fin 1) φ (fun _ => pai_cval M i) := by
  simp only [pai_constSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_subst]
  have hassign : (fun _ : Fin 1 => ((pai_L0.con i).term).realize (default : Empty → M))
      = (fun _ : Fin 1 => pai_cval M i) := funext fun _ => Term.realize_constants
  rw [hassign]
  exact pai_realize_e M φ (fun _ => pai_cval M i) default


/-- 全语言中 `t₁ < t₂`（闭项）的实现。 -/
theorem pai_ltTerm_realize (t₁ t₂ : pai_L.Term (Empty ⊕ Fin 0))
    (M : Type*) [pai_L.Structure M] :
    M ⊨ BoundedFormula.rel (Sum.inl paiRelI.lt) ![t₁, t₂] ↔
      pai_ltM M (t₁.realize (Sum.elim default default)) (t₂.realize (Sum.elim default default)) := by
  show @Structure.RelMap pai_L M _ 2 (Sum.inl paiRelI.lt)
      (fun j => Term.realize (Sum.elim (default : Empty → M) (default : Fin 0 → M))
        (![t₁, t₂] j)) ↔ _
  refine iff_of_eq (congr rfl ?_)
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- 句 `c_i < c_j`。 -/
def pai_ltConstSentence (i j : Fin 4) : pai_L.Sentence :=
  BoundedFormula.rel (Sum.inl paiRelI.lt)
    ![(pai_L0.con i).term, (pai_L0.con j).term]

/-- 句 `c_i < c_j + c_j`。 -/
def pai_ltAddConstSentence (i j : Fin 4) : pai_L.Sentence :=
  BoundedFormula.rel (Sum.inl paiRelI.lt)
    ![(pai_L0.con i).term,
      Term.func (Sum.inl paiFunc.add)
        ![(pai_L0.con j).term, (pai_L0.con j).term] ]

/-- 句 `0 < c_i`。 -/
def pai_posConstSentence (i : Fin 4) : pai_L.Sentence :=
  BoundedFormula.rel (Sum.inl paiRelI.lt)
    ![Term.func (Sum.inl paiFunc.zero) default, (pai_L0.con i).term]

theorem pai_ltConstSentence_realize (i j : Fin 4)
    (M : Type*) [pai_L.Structure M] :
    M ⊨ pai_ltConstSentence i j ↔ pai_ltM M (pai_cval M i) (pai_cval M j) := by
  rw [pai_ltConstSentence, pai_ltTerm_realize]
  simp [pai_cval, Term.realize_constants]

theorem pai_ltAddConstSentence_realize (i j : Fin 4)
    (M : Type*) [pai_L.Structure M] :
    M ⊨ pai_ltAddConstSentence i j ↔
      pai_ltM M (pai_cval M i) (pai_addM M (pai_cval M j) (pai_cval M j)) := by
  rw [pai_ltAddConstSentence, pai_ltTerm_realize]
  simp only [pai_cval, pai_addM, Term.realize_constants, Term.realize]
  have ht : (fun k => Term.realize (Sum.elim (default : Empty → M) (default : Fin 0 → M))
        (![(pai_L0.con j).term, (pai_L0.con j).term] k)) =
      ![((pai_L0.con j : pai_L.Constants) : M),
        ((pai_L0.con j : pai_L.Constants) : M)] := by
    funext k
    match k with
    | ⟨0, _⟩ => simp [Term.realize_constants]
    | ⟨1, _⟩ => simp [Term.realize_constants]
  rw [ht]

theorem pai_posConstSentence_realize (i : Fin 4)
    (M : Type*) [pai_L.Structure M] :
    M ⊨ pai_posConstSentence i ↔ pai_ltM M (pai_zeroM M) (pai_cval M i) := by
  rw [pai_posConstSentence, pai_ltTerm_realize]
  simp only [pai_cval, pai_zeroM, Term.realize_constants, Term.realize]
  have ht : (fun k => Term.realize (Sum.elim (default : Empty → M) (default : Fin 0 → M))
        ((default : Fin 0 → pai_L.Term (Empty ⊕ Fin 0)) k)) =
      (default : Fin 0 → M) := funext fun k => k.elim0
  rw [ht]

/-- `ℕ` 全语言结构中常元值、加法、`<`、`I` 的具体化。 -/
theorem pai_cval_nat (J : Set ℕ) (vals : Fin 4 → ℕ) (i : Fin 4) :
    letI := pai_natL J vals
    pai_cval ℕ i = vals i := rfl

theorem pai_addM_nat (J : Set ℕ) (vals : Fin 4 → ℕ) (x y : ℕ) :
    letI := pai_natL J vals
    pai_addM ℕ x y = x + y := rfl

theorem pai_ltM_nat (J : Set ℕ) (vals : Fin 4 → ℕ) (x y : ℕ) :
    letI := pai_natL J vals
    pai_ltM ℕ x y ↔ x < y := Iff.rfl

theorem pai_zeroM_nat (J : Set ℕ) (vals : Fin 4 → ℕ) :
    letI := pai_natL J vals
    pai_zeroM ℕ = 0 := rfl

theorem pai_Iset_nat (J : Set ℕ) (vals : Fin 4 → ℕ) :
    letI := pai_natL J vals
    pai_Iset ℕ = J := rfl

/-- `pai_ltClosedForm t` 在 `ℕ` 中的实现即 `m < t` 的值。 -/
theorem pai_ltClosedForm_realize_nat (t : pai_LA.Term Empty) (m : ℕ) :
    (pai_ltClosedForm t).Realize (fun _ => m) ↔
      m < t.realize (fun e => e.elim) := by
  simp only [pai_ltClosedForm, Formula.Realize, BoundedFormula.Realize]
  show _ ↔ @Structure.RelMap pai_LA ℕ _ 2 paiRel.lt
    ![m, t.realize (fun e => e.elim)]
  refine iff_of_eq (congr rfl ?_)
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rfl
  · simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Term.realize_relabel]
    exact congrArg (fun v : Empty → ℕ => Term.realize v t)
      (funext fun e => e.elim)


/-- 句 `c_i + c_i < c_j`。 -/
def pai_addLtConstSentence (i j : Fin 4) : pai_L.Sentence :=
  BoundedFormula.rel (Sum.inl paiRelI.lt)
    ![Term.func (Sum.inl paiFunc.add)
        ![(pai_L0.con i).term, (pai_L0.con i).term],
      (pai_L0.con j).term]

theorem pai_addLtConstSentence_realize (i j : Fin 4)
    (M : Type*) [pai_L.Structure M] :
    M ⊨ pai_addLtConstSentence i j ↔
      pai_ltM M (pai_addM M (pai_cval M i) (pai_cval M i)) (pai_cval M j) := by
  rw [pai_addLtConstSentence, pai_ltTerm_realize]
  simp only [pai_cval, pai_addM, Term.realize_constants, Term.realize]
  have ht : (fun k => Term.realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M))
        (![(pai_L0.con i).term, (pai_L0.con i).term] k)) =
      ![((pai_L0.con i : pai_L.Constants) : M),
        ((pai_L0.con i : pai_L.Constants) : M)] := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [Term.realize_constants]
    · simp [Term.realize_constants]
  rw [ht]

/-- `pai_closeForm` 在算术约化中的实现：`v 1 < v 0 + v 0`。 -/
theorem pai_closeForm_realize (M : Type*) [pai_L.Structure M] (v : Fin 2 → M) :
    @Formula.Realize pai_LA M (pai_redA M) (Fin 2) pai_closeForm v ↔
      pai_ltM M (v 1) (pai_addM M (v 0) (v 0)) := by
  simp only [pai_closeForm, Formula.Realize, BoundedFormula.Realize,
    pai_ltM, pai_addM]
  refine iff_of_eq (congr rfl ?_)
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rfl
  · simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, Term.realize]
    congr 1
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> rfl

end Pai
