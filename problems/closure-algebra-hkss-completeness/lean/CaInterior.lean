/-
小题狂做 problems/closure-algebra-hkss-completeness §1 interior 算子形式化。

原文 ComputableBooleanEnvelope.md §1：Heyting 代数 H 嵌入其 Boolean 包络
B(H)，B(H) 由 H 生成；x 以合取范式 ∧ᵢ(¬aᵢ∨bᵢ) 表示时
I(x) = ∧ᵢ(aᵢ→bᵢ) 是 H 中位于 x 之下的最大元，与表示无关；由此得
I 单调、I(x)≤x、I(I(x))=I(x)、I(1)=1、I(x∧y)=I(x)∧I(y)；
C(x)=¬I(¬x) 满足 C(0)=0、保二元并、x≤C(x)、C(C(x))=C(x)，
即 (B(H),C) 是闭包代数（McKinsey–Tarski 核心）。

本文件按原文路线形式化代数核心：包络以数据 Ca_Env 给出——有界格嵌入
ι : H → B（保 ∧∨01 且单射）加生成性（每 x 是有限个子句 ¬ιa∨ιb 的交，
即原文的 CNF 表示）。关键步是子句引理 ιk ≤ ¬ιa∨ιb ↔ k ≤ a⇨b，
由此 I(x) 以「H 中 x 之下最大元」的刻画存在唯一；interior 与 closure
的全部律只从该刻画推出，如原文所述。开元刻画与 h→k=I(¬h∨k)
（原文 §2 的一句情形）一并给出。参数有现成实例：H=B、ι=id 时生成性
由单子句 ¬⊤∨x=x 给出（ca_env_id）。

未做：素滤子嵌入的构造、CNF 等价可判定性与可计算性、§2 有效双解释、
§3 HKSS 不变量转移——均属可计算性论证，不在本文件范围。
-/
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Ca

variable {H B : Type*} [HeytingAlgebra H] [BooleanAlgebra B]

/-- Boolean 包络数据：有界格嵌入 ι 加 CNF 生成性（原文 §1）。 -/
structure Ca_Env where
  ι : H → B
  inj : Function.Injective ι
  map_inf : ∀ a b, ι (a ⊓ b) = ι a ⊓ ι b
  map_sup : ∀ a b, ι (a ⊔ b) = ι a ⊔ ι b
  map_bot : ι ⊥ = ⊥
  map_top : ι ⊤ = ⊤
  gen : ∀ x : B, ∃ n, ∃ a b : Fin n → H,
    x = univ.inf fun i => (ι (a i))ᶜ ⊔ ι (b i)

variable (E : Ca_Env (H := H) (B := B))

theorem ca_ι_mono : Monotone E.ι := fun a b h => by
  have : E.ι a = E.ι a ⊓ E.ι b := by rw [← E.map_inf, inf_eq_left.2 h]
  rw [this]; exact inf_le_right

theorem ca_ι_reflect {a b : H} (h : E.ι a ≤ E.ι b) : a ≤ b := by
  have : E.ι (a ⊓ b) = E.ι a := by rw [E.map_inf, inf_eq_left.2 h]
  exact inf_eq_left.1 (E.inj this)

/-- 子句引理（原文 §1 核心步）：h∧a≤b 的包络形式。 -/
theorem ca_clause_le {k a b : H} : E.ι k ≤ (E.ι a)ᶜ ⊔ E.ι b ↔ k ≤ a ⇨ b := by
  constructor
  · intro h
    rw [le_himp_iff]
    apply ca_ι_reflect E
    rw [E.map_inf]
    calc E.ι k ⊓ E.ι a ≤ ((E.ι a)ᶜ ⊔ E.ι b) ⊓ E.ι a := inf_le_inf_right _ h
      _ = E.ι b ⊓ E.ι a := by
          rw [inf_sup_right, compl_inf_self, bot_sup_eq]
      _ ≤ E.ι b := inf_le_left
  · intro h
    have h1 : E.ι k ⊓ E.ι a ≤ E.ι b := by
      rw [← E.map_inf]; exact ca_ι_mono E (le_himp_iff.1 h)
    calc E.ι k = E.ι k ⊓ ((E.ι a)ᶜ ⊔ E.ι a) := by
            rw [compl_sup_eq_top, inf_top_eq]
      _ = (E.ι k ⊓ (E.ι a)ᶜ) ⊔ (E.ι k ⊓ E.ι a) := inf_sup_left _ _ _
      _ ≤ (E.ι a)ᶜ ⊔ E.ι b := sup_le_sup inf_le_right h1

/-- I(x) 存在唯一：H 中位于 x 之下的最大元（原文 I(x)=∧ᵢ(aᵢ→bᵢ)）。 -/
theorem ca_exists_unique_I (x : B) : ∃! h, ∀ k, E.ι k ≤ x ↔ k ≤ h := by
  obtain ⟨n, a, b, rfl⟩ := E.gen x
  have hs : ∀ k, E.ι k ≤ univ.inf (fun i => (E.ι (a i))ᶜ ⊔ E.ι (b i)) ↔
      k ≤ univ.inf fun i => a i ⇨ b i := fun k => by
    constructor
    · intro h
      exact Finset.le_inf fun i _ => (ca_clause_le E).1
        (h.trans (Finset.inf_le (mem_univ i)))
    · intro h
      exact Finset.le_inf fun i _ => (ca_clause_le E).2
        (h.trans (Finset.inf_le (mem_univ i)))
  refine ⟨_, hs, fun h hh => le_antisymm ?_ ?_⟩
  · exact (hs h).1 ((hh h).2 le_rfl)
  · exact (hh _).1 ((hs _).2 le_rfl)

/-- interior 算子存在：每点取最大元刻画的见证。 -/
theorem ca_exists_I : ∃ I : B → H, ∀ x k, E.ι k ≤ x ↔ k ≤ I x := by
  choose I hI using fun x => (ca_exists_unique_I E x).exists
  exact ⟨I, hI⟩

section Interior

variable {I : B → H} (hI : ∀ x k, E.ι k ≤ x ↔ k ≤ I x)
include E hI

theorem ca_I_le (x : B) : E.ι (I x) ≤ x := (hI x (I x)).2 le_rfl

theorem ca_le_I {k : H} {x : B} (h : E.ι k ≤ x) : k ≤ I x := (hI x k).1 h

theorem ca_I_mono : Monotone I := fun x y h =>
  ca_le_I E hI ((ca_I_le E hI x).trans h)

/-- 开元上 I 为恒等：I(ιh)=h（原文 I(h)=h）。 -/
theorem ca_I_ι (h : H) : I (E.ι h) = h :=
  le_antisymm (ca_ι_reflect E (ca_I_le E hI _)) (ca_le_I E hI le_rfl)

theorem ca_I_idem (x : B) : I (E.ι (I x)) = I x := ca_I_ι E hI _

theorem ca_I_top : I ⊤ = ⊤ := by
  rw [← E.map_top]; exact ca_I_ι E hI ⊤

/-- I 保二元交（原文由最大元性质得）。 -/
theorem ca_I_inf (x y : B) : I (x ⊓ y) = I x ⊓ I y :=
  le_antisymm (le_inf (ca_I_mono E hI inf_le_left) (ca_I_mono E hI inf_le_right))
    (ca_le_I E hI (by
      rw [E.map_inf]
      exact inf_le_inf (ca_I_le E hI x) (ca_I_le E hI y)))

/-- 开元恰为 ι 的像（原文 §2：O={x:I(x)=x} 即嵌入的 H）。 -/
theorem ca_open_iff (x : B) : E.ι (I x) = x ↔ ∃ h, E.ι h = x :=
  ⟨fun h => ⟨I x, h⟩, fun ⟨h, hh⟩ => by rw [← hh, ca_I_ι E hI]⟩

/-- Heyting 蕴涵的包络公式 h→k = I(¬h∨k)（原文 §2，一子句情形）。 -/
theorem ca_I_himp (h k : H) : I ((E.ι h)ᶜ ⊔ E.ι k) = h ⇨ k :=
  le_antisymm ((ca_clause_le E).1 (ca_I_le E hI _))
    (ca_le_I E hI ((ca_clause_le E).2 le_rfl))

/-- 对偶闭包算子 C(x) = ¬I(¬x)（原文 §1）。 -/
def ca_C (I : B → H) (x : B) : B := (E.ι (I xᶜ))ᶜ

theorem ca_C_bot : ca_C E I ⊥ = ⊥ := by
  simp [ca_C, ca_I_top E hI, E.map_top]

theorem ca_le_C (x : B) : x ≤ ca_C E I x := by
  have h := compl_le_compl (ca_I_le E hI xᶜ)
  rwa [compl_compl] at h

theorem ca_C_mono : Monotone (ca_C E I) := fun x y h =>
  compl_le_compl (ca_ι_mono E (ca_I_mono E hI (compl_le_compl h)))

/-- C 保二元并（原文 §1，由 I 保交对偶）。 -/
theorem ca_C_sup (x y : B) : ca_C E I (x ⊔ y) = ca_C E I x ⊔ ca_C E I y := by
  simp only [ca_C, compl_sup, ca_I_inf E hI, E.map_inf, compl_inf]

theorem ca_C_idem (x : B) : ca_C E I (ca_C E I x) = ca_C E I x := by
  simp only [ca_C, compl_compl, ca_I_ι E hI]

end Interior

/-- 参数实例：H=B、ι=id，生成性由单子句 ¬⊤∨x=x 给出。 -/
def ca_env_id (B : Type*) [BooleanAlgebra B] : Ca_Env (H := B) (B := B) where
  ι := id
  inj := Function.injective_id
  map_inf := fun _ _ => rfl
  map_sup := fun _ _ => rfl
  map_bot := rfl
  map_top := rfl
  gen x := ⟨1, fun _ => ⊤, fun _ => x, by simp⟩

end Ca
