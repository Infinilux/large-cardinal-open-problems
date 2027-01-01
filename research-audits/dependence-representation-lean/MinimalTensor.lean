module
public import DependenceFiniteCompleteness
public import Mathlib.Data.Set.BooleanAlgebra
@[expose] public section

/-! # 只修正 Mon 而不加入全局交换律的反例
核心取两点幂集的四元布尔代数，张量左参数先取全部元素的并。 -/
namespace DependenceRepresentation

/-- 原文误印的 Mon 等式迫使核心乃至整个代数退化为单点。 -/
theorem printed_mon_trivial (A : MinimalAlg)
    (h : ∀ x y z w,(x⇨z)⊓(y⇨w) = A.ten x y⇨A.ten z w) :
    Subsingleton A.H ∧ Subsingleton A.D := by
  have e (a : A.H) : a=⊥ := by
    have t := h (A.core a) (A.core ⊤) (A.core a) (A.core ⊥)
    rw [← A.ten_map,← A.ten_map,sup_top_eq,sup_bot_eq,A.top_map,A.bot_map] at t
    have k : (⊥ : A.D)=A.core a := by simpa using t
    exact A.core.injective (k.symm.trans A.bot_map.symm)
  refine ⟨⟨fun a b => by rw [e a,e b]⟩,subsingleton_of_top_le_bot ?_⟩
  simpa only [A.top_map,A.bot_map] using A.core.monotone (e ⊤).le

def hull (x : FG (Set Bool)) : Set Bool := {i | ∃ a∈x.val,i∈a}

theorem hull_principal (a : Set Bool) : hull (principal a) = a := by
  ext i
  change (∃ b∈(principal a).val,i∈b) ↔ i∈a
  simp only [principal_mem]
  exact ⟨fun ⟨b,h,k⟩ => h k,fun h => ⟨a,le_rfl,h⟩⟩

def min_ten (x y : FG (Set Bool)) := tensor (principal (hull x)) y

theorem min_ten_mon (a b c d : FG (Set Bool)) :
    (a⇨c)⊓(b⇨d) ≤ min_ten a b⇨min_ten c d := by
  intro z h
  have e : z∈(principal (hull a)⇨principal (hull c)).val := by
    change ∀ u∈(principal (hull a)).val,z⊓u∈(principal (hull c)).val
    intro u hu
    rw [principal_mem] at hu ⊢
    intro i hi
    obtain ⟨v,hv,hvi⟩ := hu hi.2
    exact ⟨z⊓v,h.1 v hv,⟨hi.1,hvi⟩⟩
  exact tensor_mon (principal (hull a)) b (principal (hull c)) d ⟨e,h.2⟩

abbrev min_alg : MinimalAlg :=
  { (canonical (Set Bool)).toMinimalAlg with
    ten := min_ten
    ten_map := fun a b => by
      change principal (a⊔b) = tensor (principal (hull (principal a))) (principal b)
      rw [hull_principal,principal_tensor]
    dist := fun a b c => tensor_dist (principal (hull a)) b c
    mon := min_ten_mon }

theorem min_gen (x : min_alg.D) : Gen (fun a => min_alg.core a) min_alg.ten x := by
  obtain ⟨s,l,hn,rfl⟩ := x
  rw [← join_principal l hn]
  exact gen_principal min_ten l

theorem tensor_bot_left (x : FG (Set Bool)) : tensor (principal ⊥) x = x := by
  apply Subtype.ext
  ext z
  change (∃ a∈(principal (⊥ : Set Bool)).val,∃ b∈x.val,z≤a⊔b) ↔ z∈x.val
  simp only [principal_mem,le_bot_iff]
  constructor
  · rintro ⟨_,rfl,b,h,k⟩
    exact fg_lower x (by simpa using k) h
  · intro h; exact ⟨⊥,rfl,z,h,by simp⟩

def min_x : FG (Set Bool) := principal {true} ⊔ principal {false}

theorem hull_x : hull min_x = ⊤ := by
  apply top_unique
  intro i _
  cases i
  · exact ⟨{false},Or.inr ((principal_mem _ _).mpr le_rfl),by simp⟩
  · exact ⟨{true},Or.inl ((principal_mem _ _).mpr le_rfl),by simp⟩

theorem min_x_ne_top : min_x ≠ ⊤ := by
  intro e
  have h : (⊤ : Set Bool)∈min_x.val := by rw [e]; exact (principal_mem _ _).mpr le_rfl
  change (⊤ : Set Bool)∈(principal {true}).val ∨ (⊤ : Set Bool)∈(principal {false}).val at h
  simp only [principal_mem] at h
  rcases h with h|h
  · have k := h (show false∈(⊤ : Set Bool) from trivial)
    simp at k
  · have k := h (show true∈(⊤ : Set Bool) from trivial)
    simp at k

theorem min_left : min_ten min_x ⊥ = ⊤ := by
  change tensor (principal (hull min_x)) (principal ⊥) = principal ⊤
  rw [hull_x,principal_tensor,top_sup_eq]

theorem min_right : min_ten ⊥ min_x = min_x := by
  change tensor (principal (hull (principal ⊥))) min_x = min_x
  rw [hull_principal,tensor_bot_left]

def comm_instance : DepF :=
  let p := DepF.disj (.var 0) (.var 1)
  let a := DepF.ten p .bot
  let b := DepF.ten .bot p
  .inf (.imp a b) (.imp b a)

/-- 所有对称代数验证交换公式；最小修复的有限依赖代数却反驳它。
Mon、右 Dist、Split 和核心运算由实际结构字段给出，生成和良连接亦逐一证明。 -/
theorem min_counterexample :
    (∀ A : SymAlg,∀ v : Nat→A.H,comm_instance.eval A.toMinimalAlg v=⊤) ∧
    ∃ A : MinimalAlg, Finite A.D ∧
      (∀ x y : A.D,x⊔y=⊤ → x=⊤ ∨ y=⊤) ∧
      (∀ x,Gen (fun a => A.core a) A.ten x) ∧
      ∃ v : Nat→A.H,comm_instance.eval A v≠⊤ := by
  constructor
  · intro A v
    simp [comm_instance,DepF.eval,A.comm (A.core (v 0)⊔A.core (v 1)) ⊥]
  · refine ⟨min_alg,inferInstance,connected,min_gen,fun n => if n=0 then {true} else {false},?_⟩
    change (min_ten min_x ⊥⇨min_ten ⊥ min_x) ⊓ (min_ten ⊥ min_x⇨min_ten min_x ⊥) ≠ ⊤
    rw [min_left,min_right,top_himp,himp_top,inf_top_eq]
    exact min_x_ne_top

end DependenceRepresentation
