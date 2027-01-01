module
public import DependenceRepresentation
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Basic.Finite.Prod
@[expose] public section

/-! # 对称团队张量的有限模型完备性判据
任意标准公理集；普通 Heyting 语义与依赖代数语义均量化于实际代数和赋值。 -/
namespace DependenceRepresentation

inductive StdF where
  | var : Nat → StdF
  | bot | top
  | inf : StdF → StdF → StdF
  | sup : StdF → StdF → StdF
  | imp : StdF → StdF → StdF

inductive DepF where
  | var : Nat → DepF
  | bot | top
  | inf : DepF → DepF → DepF
  | disj : DepF → DepF → DepF
  | ten : DepF → DepF → DepF
  | imp : DepF → DepF → DepF

variable {H K : Type} [HeytingAlgebra H] [HeytingAlgebra K]

def StdF.eval (v : Nat → H) : StdF → H
  | .var n => v n
  | .bot => ⊥
  | .top => ⊤
  | .inf a b => a.eval v ⊓ b.eval v
  | .sup a b => a.eval v ⊔ b.eval v
  | .imp a b => a.eval v ⇨ b.eval v

def StdF.dep : StdF → DepF
  | .var n => .var n
  | .bot => .bot
  | .top => .top
  | .inf a b => .inf a.dep b.dep
  | .sup a b => .ten a.dep b.dep
  | .imp a b => .imp a.dep b.dep

def DepF.eval (A : MinimalAlg) (v : Nat → A.H) : DepF → A.D
  | .var n => A.core (v n)
  | .bot => ⊥
  | .top => ⊤
  | .inf a b => a.eval A v ⊓ b.eval A v
  | .disj a b => a.eval A v ⊔ b.eval A v
  | .ten a b => A.ten (a.eval A v) (b.eval A v)
  | .imp a b => a.eval A v ⇨ b.eval A v

theorem std_core (A : MinimalAlg) (v : Nat→A.H) (p : StdF) :
    p.dep.eval A v = A.core (p.eval v) := by
  induction p <;> simp [StdF.dep,StdF.eval,DepF.eval, *, A.bot_map,A.top_map,
    A.inf_map,A.ten_map,A.imp_map]

-- 蕴涵的解析：每个前件解析选一个后件解析，再取有限合取。
def res_imp : List StdF → List StdF → List StdF
  | [],_ => [.top]
  | a::l,m => cross StdF.inf (m.map (StdF.imp a)) (res_imp l m)

def res : DepF → List StdF
  | .var n => [.var n]
  | .bot => [.bot]
  | .top => [.top]
  | .inf a b => cross StdF.inf (res a) (res b)
  | .disj a b => res a ++ res b
  | .ten a b => cross StdF.sup (res a) (res b)
  | .imp a b => res_imp (res a) (res b)

theorem res_imp_ne (l m : List StdF) (h : m≠[]) : res_imp l m≠[] := by
  induction l with
  | nil => simp [res_imp]
  | cons a l ih => exact cross_ne _ (by simpa) ih

theorem res_ne_all (p : DepF) : res p≠[] := by
  induction p with
  | var | bot | top => simp [res]
  | inf a b h k | ten a b h k => exact cross_ne _ h k
  | disj a b h k => simp [res,h]
  | imp a b h k => exact res_imp_ne _ _ k

theorem eval_res_imp (v : Nat→H) (l m : List StdF) :
    (res_imp l m).map (StdF.eval v) = resGen (l.map (StdF.eval v)) (m.map (StdF.eval v)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [res_imp,resGen,List.map_cons]
    rw [map_cross (StdF.eval v) StdF.inf (·⊓·) (fun _ _ => rfl),ih]
    simp [List.map_map,Function.comp_def,StdF.eval]

/-- 同一组标准解析在任意对称依赖代数中给出完全相同的有限析取范式。 -/
theorem res_eval (A : SymAlg) (v : Nat→A.H) (p : DepF) :
    p.eval A.toMinimalAlg v = jCore A ((res p).map (StdF.eval v)) := by
  induction p with
  | var | bot | top => simp [res,StdF.eval,DepF.eval,jCore,A.bot_map,A.top_map]
  | inf a b h k =>
    rw [res,DepF.eval,h,k,map_cross (StdF.eval v) StdF.inf (·⊓·) (fun _ _ => rfl)]
    exact (jInf A _ _ (by simpa using res_ne_all a) (by simpa using res_ne_all b)).symm
  | disj a b h k =>
    rw [res,DepF.eval,h,k]; simp [jCore,join_append]
  | ten a b h k =>
    rw [res,DepF.eval,h,k,map_cross (StdF.eval v) StdF.sup (·⊔·) (fun _ _ => rfl)]
    exact (jTen A _ _ (by simpa using res_ne_all a) (by simpa using res_ne_all b)).symm
  | imp a b h k =>
    rw [res,DepF.eval,h,k,eval_res_imp]
    exact (jRes A _ _ (by simpa using res_ne_all b)).symm

def models (Λ : Set StdF) (H : Type) [HeytingAlgebra H] : Prop :=
  ∀ p∈Λ,∀ v : Nat→H,p.eval v = ⊤

def d_models (Λ : Set StdF) (A : MinimalAlg) : Prop :=
  ∀ p∈Λ,∀ v : Nat→A.H,p.dep.eval A v = ⊤

theorem models_iff (Λ : Set StdF) (A : MinimalAlg) : d_models Λ A ↔ models Λ A.H := by
  simp only [d_models,models,std_core,← A.top_map,A.core.injective.eq_iff]

structure HModel where
  H : Type
  [ha : HeytingAlgebra H]
attribute [instance] HModel.ha

-- b=true 限制为有限模型；b=false 不限制基数。
def s_valid (b : Bool) (Λ : Set StdF) (p : StdF) : Prop :=
  ∀ M : HModel, (b=true → Finite M.H) → models Λ M.H → ∀ v : Nat→M.H,p.eval v=⊤

def valid (b : Bool) (Λ : Set StdF) (p : DepF) : Prop :=
  ∀ A : SymAlg, (b=true → Finite A.D) → d_models Λ A.toMinimalAlg → ∀ v : Nat→A.H,p.eval A.toMinimalAlg v=⊤

def valid_core (b : Bool) (Λ : Set StdF) (p : DepF) : Prop :=
  ∀ A : Alg, (b=true → Finite A.D) → d_models Λ A.toMinimalAlg →
    ∀ v : Nat→A.H,p.eval A.toMinimalAlg v=⊤

theorem eval_pair (v : Nat→H×K) (p : StdF) :
    p.eval v = (p.eval (fun n => (v n).1),p.eval (fun n => (v n).2)) := by
  induction p <;> simp [StdF.eval, *] <;> rfl

theorem models_pair (Λ : Set StdF) (h : models Λ H) (k : models Λ K) : models Λ (H×K) := by
  intro p hp v
  rw [eval_pair,h p hp,k p hp]; rfl

/-- 有限个各自可反驳的普通公式可在同一个实际 L-代数的同一赋值下反驳。
递归取积，有限性在每一步都保留。 -/
theorem refute_list (b : Bool) (Λ : Set StdF) (l : List StdF)
    (h : ∀ p∈l, ¬s_valid b Λ p) :
    ∃ M : HModel,(b=true → Finite M.H) ∧ models Λ M.H ∧
      ∃ v : Nat→M.H,∀ p∈l,p.eval v≠⊤ := by
  classical
  induction l with
  | nil =>
    exact ⟨⟨PUnit⟩,fun _ => inferInstance,fun _ _ _ => Subsingleton.elim _ _,
      fun _ => PUnit.unit,by simp⟩
  | cons p l ih =>
    have e := h p (by simp)
    unfold s_valid at e; push Not at e
    obtain ⟨A,ha,ma,v,hv⟩ := e
    obtain ⟨B,hb,mb,w,hw⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨⟨A.H×B.H⟩,?_,models_pair Λ ma mb,fun n => (v n,w n),?_⟩
    · intro e; let := ha e; let := hb e; infer_instance
    · intro q hq eq
      rw [eval_pair] at eq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hv (congrArg Prod.fst eq)
      · exact hw q hq (congrArg Prod.snd eq)

private theorem jCore_top (A : SymAlg) (l : List A.H) (h : ∃ a∈l,a=⊤) :
    jCore A l=⊤ := by
  obtain ⟨a,h,rfl⟩ := h
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [jCore,A.top_map]
    · change A.core a ⊔ jCore A l = ⊤
      rw [ih h,sup_top_eq]

private theorem jCore_top_iff (A : Alg) (l : List A.H) (h : l≠[]) :
    jCore A.toSymAlg l=⊤ ↔ ∃ a∈l,a=⊤ := by
  rw [← top_le_iff,← A.top_map,below_join A _ _ h]
  simp [down,top_le_iff]

-- 不限核心生成性或良连接性：某个普通解析有效，足以推出依赖公式有效。
theorem valid_of_resolution (b : Bool) (Λ : Set StdF) (p : DepF)
    (h : ∃ q∈res p,s_valid b Λ q) : valid b Λ p := by
  obtain ⟨q,hq,h⟩ := h
  intro A ha m v
  have f : b=true → Finite A.H := fun e => by
    let := ha e; exact Finite.of_injective A.core A.core.injective
  have k := h ⟨A.H⟩ f ((models_iff Λ A.toMinimalAlg).mp m) v
  rw [res_eval]
  exact jCore_top A _ ⟨q.eval v,List.mem_map_of_mem hq,k⟩

/-- 核心生成良连接代数上的（有限或任意）有效性恰为某个标准解析有效。 -/
theorem valid_core_iff (b : Bool) (Λ : Set StdF) (p : DepF) :
    valid_core b Λ p ↔ ∃ q∈res p,s_valid b Λ q := by
  classical
  refine ⟨?_,fun h A => valid_of_resolution b Λ p h A.toSymAlg⟩
  intro h; by_contra e
  push Not at e
  obtain ⟨M,hm,m,v,k⟩ := refute_list b Λ (res p) e
  let A := canonical M.H
  have f : b=true → Finite A.D := fun z => (canonical_finite M.H).mpr (hm z)
  have t := h A f ((models_iff Λ A.toMinimalAlg).mpr m) v
  rw [res_eval,jCore_top_iff A _ (by simpa using res_ne_all p)] at t
  obtain ⟨_,h,rfl⟩ := t
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  exact k q hq e

theorem valid_iff (b : Bool) (Λ : Set StdF) (p : DepF) :
    valid b Λ p ↔ ∃ q∈res p,s_valid b Λ q :=
  ⟨fun h => (valid_core_iff b Λ p).mp (fun A => h A.toSymAlg),valid_of_resolution b Λ p⟩

theorem standard_valid (b : Bool) (Λ : Set StdF) (p : StdF) :
    valid_core b Λ p.dep ↔ s_valid b Λ p := by
  constructor
  · intro h M hm m v
    let A := canonical M.H
    have e := h A (fun z => (canonical_finite M.H).mpr (hm z)) ((models_iff Λ A.toMinimalAlg).mpr m) v
    rw [std_core,← A.top_map] at e
    exact A.core.injective e
  · intro h A ha m v
    have f : b=true → Finite A.H := fun e => by
      let := ha e; exact Finite.of_injective A.core A.core.injective
    rw [std_core,h ⟨A.H⟩ f ((models_iff Λ A.toMinimalAlg).mp m) v,A.top_map]

/-- Quadrellaro §5：有限核心生成良连接依赖代数确定全体对称依赖代数的逻辑，
当且仅当标准公理集所决定的普通 Heyting 逻辑有有限模型性质。 -/
theorem finite_completeness (Λ : Set StdF) :
    (∀ p : DepF,valid_core true Λ p ↔ valid false Λ p) ↔
    (∀ q : StdF,s_valid true Λ q ↔ s_valid false Λ q) := by
  constructor
  · intro h q
    have e : valid false Λ q.dep ↔ valid_core false Λ q.dep := by
      rw [valid_iff,valid_core_iff]
    rw [← standard_valid true Λ q,← standard_valid false Λ q,← e]
    exact h q.dep
  · intro h p
    rw [valid_core_iff,valid_iff]
    simp only [h]

end DependenceRepresentation
