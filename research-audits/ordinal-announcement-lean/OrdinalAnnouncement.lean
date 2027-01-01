import Cores.PolarityFragment
import Mathlib.SetTheory.Ordinal.Arithmetic

set_option warningAsError true

/-! # 双主体初始 S5 的任意超限公告稳定秩
沿用原多主体模态语法；仅删除边的目标，保持全部原始世界与命题赋值。 -/
namespace OrdinalAnnouncement
open Ordinal Order
universe u v w
variable {W : Type v} {I : Type w}
abbrev F := PF.F Bool

def dual : F → F
  | .lit i b => .lit i (!b)
  | .conj p q => .disj (dual p) (dual q)
  | .disj p q => .conj (dual p) (dual q)
  | .box i p => .dia i (dual p)
  | .dia i p => .box i (dual p)

theorem dual_ev (R : Bool→W→W→Prop) (V : Nat→W→Prop) (p : F) (x : W) :
    PF.ev R V (dual p) x ↔ ¬PF.ev R V p x := by
  classical
  induction p generalizing x with
  | lit i b => cases b <;> simp [dual,PF.ev]
  | conj p q h k => simp [dual,PF.ev,h,k]; tauto
  | disj p q h k => simp [dual,PF.ev,h,k]
  | box i p h | dia i p h => simp [dual,PF.ev,h]

def cut (R : I→W→W→Prop) (S : W→Prop) (i : I) (x y : W) :=
  R i x y ∧ S y

def stage (R : I→W→W→Prop) (V : Nat→W→Prop) (p : PF.F I) (α : Ordinal.{u}) : W→Prop :=
  Ordinal.limitRecOn α (fun _ => True)
    (fun _ S x => S x ∧ PF.ev (cut R S) V p x)
    (fun α _ S x => ∀ β (h : β<α), S β h x)

@[simp] theorem stage_zero (R : I→W→W→Prop) (V : Nat→W→Prop) (p : PF.F I) :
    stage R V p (0 : Ordinal.{u}) = fun _ => True := by simp [stage]

theorem stage_succ (R : I→W→W→Prop) (V : Nat→W→Prop) (p : PF.F I) (α : Ordinal.{u}) :
    stage R V p (α+1) = fun x => stage R V p α x ∧ PF.ev (cut R (stage R V p α)) V p x := by
  simp [stage]

theorem stage_limit (R : I→W→W→Prop) (V : Nat→W→Prop) (p : PF.F I) (α : Ordinal.{u})
    (h : IsSuccLimit α) : stage R V p α = fun x => ∀ β<α, stage R V p β x := by
  simp [stage,h]

def ann : F := .disj (.conj (.lit 0 true) (.dia true (.lit 0 false)))
    (.conj (.lit 0 false) (.dia false (.lit 0 true)))

-- 下降序列的归纳表示：索引就是末项，根可取 γ 以下任意序数。
inductive Tree (γ : Ordinal.{u}) : Ordinal.{u} → Type (u+1) where
  | root {a : Ordinal.{u}} : a<γ → Tree γ a
  | child {a b : Ordinal.{u}} : Tree γ a → b<a → Tree γ b

abbrev Node (γ : Ordinal.{u}) := Σ a : Ordinal.{u}, Tree γ a
variable {γ : Ordinal.{u}}

def tcolor {α : Ordinal.{u}} : Tree γ α → Bool
  | .root _ => true
  | .child t _ => !(tcolor t)

def ncolor (x : Node γ) := tcolor x.2

theorem rank_lt (x : Node γ) : x.1<γ := by
  obtain ⟨a,t⟩ := x
  induction t with
  | root h => exact h
  | child t h ih => exact h.trans ih

inductive Anchor where | r | s | t | u
abbrev World (γ : Ordinal.{u}) := Node γ ⊕ Anchor

def color : World γ → Bool
  | .inl x => ncolor x
  | .inr .r | .inr .t => true
  | .inr .s | .inr .u => false

-- 每个世界在自己颜色对应的主体中担任其子节点等价块的中心，
-- 在相反主体中属于父节点块；根的相反主体块接到永久观测点。
def key (i : Bool) : World γ → World γ
  | .inl ⟨α,.root h⟩ => if i then .inl ⟨α,.root h⟩ else .inr .r
  | .inl ⟨β,.child t h⟩ =>
      if i = tcolor (.child t h) then .inl ⟨β,.child t h⟩ else .inl ⟨_,t⟩
  | .inr a => .inr (match i,a with
      | true,.r | true,.s => .r
      | true,.t | true,.u => .t
      | false,.r | false,.u => .r
      | false,.s | false,.t => .s)

def rel (i : Bool) (x y : World γ) := key i x = key i y
theorem s5 (i : Bool) : Equivalence (rel (γ:=γ) i) :=
  ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

theorem own_key (x : Node γ) : key (ncolor x) (.inl x) = .inl x := by
  obtain ⟨a,t⟩ := x
  cases t <;> simp [key,ncolor,tcolor]

theorem lower_rank (x y : Node γ) (h : ncolor y≠ncolor x)
    (k : rel (ncolor x) (.inl x) (.inl y)) : y.1<x.1 := by
  unfold rel at k; rw [own_key] at k
  obtain ⟨b,t⟩ := y
  cases t with
  | root hb =>
    have h₀ : (true : Bool) ≠ ncolor x := h
    have e : ncolor x=false := by
      cases z : ncolor x
      · rfl
      · exact (h₀ z.symm).elim
    simp [key,e] at k
  | child t hb =>
    have e : ncolor x≠tcolor (.child t hb) := Ne.symm h
    simp only [key,ite_eq_right e,Sum.inl.injEq] at k
    rw [k]; exact hb

theorem child_color (x : Node γ) {a : Ordinal.{u}} (h : a<x.1) :
    ncolor ⟨a,.child x.2 h⟩ ≠ ncolor x := by
  change (!tcolor x.2) ≠ tcolor x.2
  cases tcolor x.2 <;> decide

theorem child_edge (x : Node γ) {a : Ordinal.{u}} (h : a<x.1) :
    rel (ncolor x) (.inl x) (.inl ⟨a,.child x.2 h⟩) := by
  obtain ⟨b,t⟩ := x
  unfold rel
  rw [own_key]
  cases e : tcolor t <;> simp [key,ncolor,tcolor,e]

theorem no_anchor (x : Node γ) (a : Anchor) : ¬ rel (ncolor x) (.inl x) (.inr a) := by
  unfold rel; rw [own_key]
  cases e : ncolor x <;> cases a <;> simp [key]

def keep (α : Ordinal.{u}) : World γ→Prop
  | .inl x => α≤x.1
  | .inr _ => True

def valu (e : {a : Ordinal.{u} // a<γ} → Bool) (ε : Bool) (i : Nat) (x : World γ) : Prop :=
  (i=0 ∧ color x=true) ∨ (i=1 ∧ match x with
    | .inl ⟨a,.root h⟩ => e ⟨a,h⟩≠ε
    | .inl ⟨_,.child ..⟩ => False
    | .inr .u => ε=true
    | .inr _ => False)

variable (e : {a : Ordinal.{u} // a<γ} → Bool) (ε : Bool)

theorem ann_ev (S : World γ→Prop) (x : World γ) :
    PF.ev (cut rel S) (valu e ε) ann x ↔
      ∃ y,rel (color x) x y ∧ S y ∧ color y≠color x := by
  cases h : color x <;> simp [ann,PF.ev,cut,valu,h,and_assoc]

theorem anchor_ev (α : Ordinal.{u}) (a : Anchor) :
    PF.ev (cut rel (keep α)) (valu e ε) ann (.inr a) := by
  apply (ann_ev e ε _ _).mpr
  cases a
  · exact ⟨.inr .s,rfl,trivial,by simp [color]⟩
  · exact ⟨.inr .t,rfl,trivial,by simp [color]⟩
  · exact ⟨.inr .u,rfl,trivial,by simp [color]⟩
  · exact ⟨.inr .r,rfl,trivial,by simp [color]⟩

theorem node_ev (α : Ordinal.{u}) (x : Node γ) :
    PF.ev (cut rel (keep α)) (valu e ε) ann (.inl x) ↔ α<x.1 := by
  rw [ann_ev]
  constructor
  · rintro ⟨y,h,k,c⟩
    cases y with
    | inl z => exact k.trans_lt (lower_rank x z c h)
    | inr a => exact False.elim (no_anchor x a h)
  · intro h
    exact ⟨.inl ⟨α,.child x.2 h⟩,child_edge x h,le_rfl,child_color x h⟩

/-- 精确超限递归，亦覆盖已经失去所有入边的原世界。 -/
theorem stage_keep (α : Ordinal.{u}) :
    stage rel (valu e ε) ann α = keep α := by
  induction α using Ordinal.limitRecOn with
  | zero => funext x; cases x <;> simp [keep]
  | add_one α ih =>
    rw [stage_succ,ih]
    funext x; apply propext
    cases x with
    | inl x => simp only [keep,node_ev,add_one_le_iff]; exact ⟨And.right,fun h => ⟨h.le,h⟩⟩
    | inr a => simp [keep,anchor_ev]
  | limit α h ih =>
    rw [stage_limit _ _ _ _ h]
    funext x; apply propext
    have k : (∀ β<α,stage rel (valu e ε) ann β x) ↔ ∀ β<α,keep β x :=
      ⟨fun H β hb => ih β hb ▸ H β hb,fun H β hb => (ih β hb).symm ▸ H β hb⟩
    rw [k]
    cases x with
    | inr a => simp [keep]
    | inl x =>
      change (∀ β<α,β≤x.1) ↔ α≤x.1
      refine ⟨fun h' => ?_,fun h' β hb => hb.le.trans h'⟩
      by_contra k
      have hh := h.succ_lt (lt_of_not_ge k)
      exact (not_le_of_gt (lt_succ x.1)) (h' _ hh)

def stable (R : I→W→W→Prop) (V : Nat→W→Prop) (p : PF.F I) (α : Ordinal.{u}) : Prop :=
  cut R (stage R V p α) = cut R (stage R V p (α+1))

/-- 每一个严格早于 γ 的阶段确实删除边，γ 及其后所有阶段固定。 -/
theorem exact_rank (α : Ordinal.{u}) :
    stable rel (valu e ε) ann α ↔ γ≤α := by
  unfold stable; rw [stage_keep,stage_keep]
  constructor
  · intro h
    by_contra hn
    let x : World γ := .inl ⟨α,.root (lt_of_not_ge hn)⟩
    have a : cut rel (keep α) true x x := ⟨rfl,le_rfl⟩
    rw [h] at a
    exact (not_le_of_gt (lt_add_one α)) a.2
  · intro h
    funext i x y; apply propext
    cases y with
    | inr a => rfl
    | inl y =>
      have k := (rank_lt y).trans_le h
      simp [cut,keep,not_le_of_gt k,not_le_of_gt (k.trans (lt_add_one α))]


-- 固定的两字母观测式是两个 b-菱形的异或。
def watch_a : F := .dia false (.conj (.lit 0 true) (.conj (.lit 1 true) (dual ann)))
def watch_b : F := .dia false (.conj (.lit 0 false) (.lit 1 true))
def obs : F := .disj (.conj watch_a (dual watch_b)) (.conj (dual watch_a) watch_b)

abbrev origin : World γ := .inr .r

theorem root_visible (x : Node γ) : rel false origin (.inl x) ↔ ∃ h : x.1<γ,x.2=Tree.root h := by
  obtain ⟨a,t⟩ := x
  cases t with
  | root h => exact ⟨fun _ => ⟨h,rfl⟩,fun _ => rfl⟩
  | child t h => simp [rel,key]; split <;> simp

/-- 观测式第一项精确读取本阶段刚失败、但尚未删除的根。 -/
theorem watch_a_ev (α : Ordinal.{u}) :
    PF.ev (cut rel (keep α)) (valu e ε) watch_a origin ↔ ∃ h : α<γ,e ⟨α,h⟩≠ε := by
  change (∃ y,(rel false origin y ∧ keep α y) ∧
    valu e ε 0 y ∧ valu e ε 1 y ∧ PF.ev (cut rel (keep α)) (valu e ε) (dual ann) y) ↔ _
  simp only [dual_ev]
  constructor
  · rintro ⟨y,⟨h,s⟩,p,q,k⟩
    cases y with
    | inr a => exact False.elim (k (anchor_ev e ε α a))
    | inl x =>
      have h' := (root_visible x).mp h
      obtain ⟨a,t⟩ := x
      obtain ⟨ha,ht⟩ := h'
      change a<γ at ha
      change t=Tree.root ha at ht
      subst t
      have he : a=α := le_antisymm (le_of_not_gt (fun h => k ((node_ev e ε α ⟨a,.root ha⟩).mpr h))) s
      subst a
      exact ⟨ha,by simpa [valu] using q⟩
  · rintro ⟨h,k⟩
    refine ⟨.inl ⟨α,.root h⟩,⟨rfl,le_rfl⟩,?_,?_,?_⟩
    · simp [valu,color,ncolor,tcolor]
    · simpa [valu] using k
    · rw [node_ev]; exact lt_irrefl _

/-- 第二项读取永久点 u，给出指定尾值。 -/
theorem watch_b_ev (α : Ordinal.{u}) :
    PF.ev (cut rel (keep α)) (valu e ε) watch_b origin ↔ ε=true := by
  change (∃ y,(rel false origin y ∧ keep α y) ∧ ¬ valu e ε 0 y ∧ valu e ε 1 y) ↔ _
  constructor
  · rintro ⟨y,⟨h,_⟩,p,q⟩
    cases y with
    | inr a => cases a <;> simp [valu,color] at p q ⊢; exact q
    | inl x =>
      obtain ⟨a,t⟩ := x
      obtain ⟨ha,ht⟩ := (root_visible ⟨a,t⟩).mp h
      change a<γ at ha
      change t=Tree.root ha at ht
      subst t
      exact False.elim (p (by simp [valu,color,ncolor,tcolor]))
  · intro h; exact ⟨.inr .u,⟨rfl,trivial⟩,by simp [valu,color],by simp [valu,h]⟩

def target (α : Ordinal.{u}) : Prop :=
  (∃ h : α<γ,e ⟨α,h⟩=true) ∨ (γ≤α ∧ ε=true)

theorem obs_ev (α : Ordinal.{u}) :
    PF.ev (cut rel (keep α)) (valu e ε) obs origin ↔ target e ε α := by
  classical
  simp only [obs,PF.ev,dual_ev,watch_a_ev,watch_b_ev,target]
  by_cases h : α<γ
  · cases ε <;> cases k : e ⟨α,h⟩ <;> simp [h,k,not_le_of_gt h]
  · simp [h,le_of_not_gt h]

theorem dia_row (S : World γ→Prop) (p : F) (x y : World γ) (h : rel false x y) :
    PF.ev (cut rel S) (valu e ε) (.dia false p) x ↔
      PF.ev (cut rel S) (valu e ε) (.dia false p) y := by
  constructor
  · rintro ⟨z,⟨k,s⟩,p⟩; exact ⟨z,⟨h.symm.trans k,s⟩,p⟩
  · rintro ⟨z,⟨k,s⟩,p⟩; exact ⟨z,⟨h.trans k,s⟩,p⟩

theorem obs_row (S : World γ→Prop) (x y : World γ) (h : rel false x y) :
    PF.ev (cut rel S) (valu e ε) obs x ↔ PF.ev (cut rel S) (valu e ε) obs y := by
  simp only [obs,PF.ev,dual_ev]
  have ha : PF.ev (cut rel S) (valu e ε) watch_a x ↔ PF.ev (cut rel S) (valu e ε) watch_a y :=
    dia_row e ε S (.conj (.lit 0 true) (.conj (.lit 1 true) (dual ann))) x y h
  have hb : PF.ev (cut rel S) (valu e ε) watch_b x ↔ PF.ev (cut rel S) (valu e ε) watch_b y :=
    dia_row e ε S (.conj (.lit 0 false) (.lit 1 true)) x y h
  rw [ha,hb]

-- b 的原等价块在每一阶段仍含永久点，且各点有完全相同的 b 后继。
theorem simultaneous (α : Ordinal.{u}) :
    let R := cut rel (stage rel (valu e ε) ann α)
    let V := valu e ε
    (PF.ev R V obs origin ↔ target e ε α) ∧
    (PF.ev R V (.box false obs) origin ↔ target e ε α) ∧
    (PF.ev R V (.dia false obs) origin ↔ target e ε α) ∧
    (PF.ev R V (.conj obs (.box false obs)) origin ↔ target e ε α) := by
  dsimp only
  rw [stage_keep]
  have h := obs_ev e ε α
  have self : cut rel (keep α) false origin (origin (γ:=γ)) := ⟨rfl,trivial⟩
  have row (y : World γ) (k : cut rel (keep α) false origin y) :
      PF.ev (cut rel (keep α)) (valu e ε) obs y ↔ target e ε α :=
    (obs_row e ε _ _ _ k.1).symm.trans h
  have box_h : PF.ev (cut rel (keep α)) (valu e ε) (.box false obs) origin ↔ target e ε α :=
    ⟨fun H => h.mp (H origin self),fun H y hy => (row y hy).mpr H⟩
  have dia_h : PF.ev (cut rel (keep α)) (valu e ε) (.dia false obs) origin ↔ target e ε α :=
    ⟨fun ⟨y,hy,H⟩ => (row y hy).mp H,fun H => ⟨origin,self,h.mpr H⟩⟩
  refine ⟨h,box_h,dia_h,?_⟩
  change (PF.ev (cut rel (keep α)) (valu e ε) obs origin ∧
    PF.ev (cut rel (keep α)) (valu e ε) (.box false obs) origin) ↔ _
  rw [h,box_h,and_self]

/-- Yamada §5：同一个一字母公告在双主体初始 S5 上取得任意序数的首个相等阶段；
同一个两字母观测在同一永久点同时实现真值、信念、可能性与真信念的任意轨迹。 -/
theorem ordinal_trajectories (γ : Ordinal.{u}) (e : {a : Ordinal.{u} // a<γ}→Bool) (ε : Bool) :
    ∃ (W : Type (u+1)) (R : Bool→W→W→Prop) (V : Nat→W→Prop) (r : W),
      (∀ i,Equivalence (R i)) ∧ (∀ α,stable R V ann α ↔ γ≤α) ∧
      ∀ α : Ordinal.{u},
        let Q := cut R (stage R V ann α)
        (PF.ev Q V obs r ↔ target e ε α) ∧
        (PF.ev Q V (.box false obs) r ↔ target e ε α) ∧
        (PF.ev Q V (.dia false obs) r ↔ target e ε α) ∧
        (PF.ev Q V (.conj obs (.box false obs)) r ↔ target e ε α) :=
  ⟨World γ,rel,valu e ε,origin,s5,exact_rank e ε,simultaneous e ε⟩


-- 单主体初始 S4：真正的自反后代关系，允许跨过任意有限层。
inductive Child : Node γ → Node γ → Prop where
  | step (x : Node γ) {a : Ordinal.{u}} (h : a<x.1) : Child x ⟨a,.child x.2 h⟩

theorem child_lt {x y : Node γ} (h : Child x y) : y.1<x.1 := by
  cases h with | step h => exact h

inductive Desc : Node γ → Node γ → Prop where
  | step {x y} : Child x y → Desc x y
  | trans {x y z} : Desc x y → Desc y z → Desc x z

theorem desc_lt {x y : Node γ} (h : Desc x y) : y.1<x.1 := by
  induction h with
  | step h => exact child_lt h
  | trans _ _ h k => exact k.trans h

def s4_rel (_ : Unit) (x y : Node γ) : Prop := x=y ∨ Desc x y

theorem s4_frame : (∀ x : Node γ,s4_rel () x x) ∧
    (∀ x y z : Node γ,s4_rel () x y → s4_rel () y z → s4_rel () x z) := by
  refine ⟨fun _ => .inl rfl,?_⟩
  intro x y z h k
  rcases h with rfl|h
  · exact k
  rcases k with rfl|k
  · exact .inr h
  · exact .inr (.trans h k)

def ann_one : PF.F Unit := .disj (.conj (.lit 0 true) (.dia () (.lit 0 false)))
    (.conj (.lit 0 false) (.dia () (.lit 0 true)))
def v_one (i : Nat) (x : Node γ) := i=0 ∧ ncolor x=true
def keep_one (α : Ordinal.{u}) (x : Node γ) := α≤x.1

theorem ann_one_ev (α : Ordinal.{u}) (x : Node γ) :
    PF.ev (cut s4_rel (keep_one α)) v_one ann_one x ↔ α<x.1 := by
  have e : PF.ev (cut s4_rel (keep_one α)) v_one ann_one x ↔
      ∃ y,s4_rel () x y ∧ keep_one α y ∧ ncolor y≠ncolor x := by
    cases h : ncolor x <;> simp [ann_one,PF.ev,cut,v_one,h,and_assoc]
  rw [e]
  constructor
  · rintro ⟨y,h,k,c⟩
    rcases h with rfl|h
    · exact (c rfl).elim
    · exact k.trans_lt (desc_lt h)
  · intro h
    exact ⟨⟨α,.child x.2 h⟩,.inr (.step (.step x h)),le_rfl,child_color x h⟩

-- 对真实森林的局部剥离公式统一证明完整超限递归和模型首相等阶段。
theorem stage_node_keep (R : Unit→Node γ→Node γ→Prop) (V : Nat→Node γ→Prop) (p : PF.F Unit)
    (ev : ∀ α x,PF.ev (cut R (keep_one α)) V p x ↔ α<x.1) (α : Ordinal.{u}) :
    stage R V p α = keep_one α := by
  induction α using Ordinal.limitRecOn with
  | zero => funext x; simp [keep_one]
  | add_one α ih =>
    rw [stage_succ,ih]; funext x; apply propext
    simp only [keep_one,ev,add_one_le_iff]
    exact ⟨And.right,fun h => ⟨h.le,h⟩⟩
  | limit α h ih =>
    rw [stage_limit _ _ _ _ h]; funext x; apply propext
    change (∀ β<α,stage R V p β x) ↔ α≤x.1
    refine ⟨fun H => ?_,fun H β k => (ih β k).symm ▸ k.le.trans H⟩
    by_contra k
    have t := h.succ_lt (lt_of_not_ge k)
    have H' : keep_one (succ x.1) x := ih _ t ▸ H _ t
    exact (not_le_of_gt (lt_succ x.1)) H'

theorem exact_node_rank (R : Unit→Node γ→Node γ→Prop) (V : Nat→Node γ→Prop) (p : PF.F Unit)
    (refl : ∀ x,R () x x) (ev : ∀ α x,PF.ev (cut R (keep_one α)) V p x ↔ α<x.1)
    (α : Ordinal.{u}) : stable R V p α ↔ γ≤α := by
  unfold stable
  rw [stage_node_keep R V p ev,stage_node_keep R V p ev]
  constructor
  · intro h
    by_contra k
    let x : Node γ := ⟨α,.root (lt_of_not_ge k)⟩
    have t : cut R (keep_one α) () x x := ⟨refl x,le_rfl⟩
    rw [h] at t
    exact (not_le_of_gt (lt_add_one α)) t.2
  · intro h
    funext i x y; apply propext
    have k := (rank_lt y).trans_le h
    simp [cut,keep_one,not_le_of_gt k,not_le_of_gt (k.trans (lt_add_one α))]

theorem s4_exact_rank (α : Ordinal.{u}) :
    stable s4_rel (@v_one γ) ann_one α ↔ γ≤α :=
  exact_node_rank s4_rel v_one ann_one s4_frame.1 ann_one_ev α

-- 零秩的一点模型；反身、对称、传递同时成立。
def zero_rel (_ : Unit) (_ _ : PUnit.{u+2}) := True
def zero_val (_ : Nat) (_ : PUnit.{u+2}) := True
def zero_ann : PF.F Unit := .lit 0 true

theorem zero_rank (α : Ordinal.{u}) :
    stable zero_rel.{u} zero_val.{u} zero_ann α := by
  have e (α : Ordinal.{u}) : stage zero_rel.{u} zero_val.{u} zero_ann α = fun _ => True := by
    induction α using Ordinal.limitRecOn with
    | zero => simp
    | add_one α ih => rw [stage_succ,ih]; simp [PF.ev,zero_ann,zero_val]
    | limit α h ih =>
      rw [stage_limit _ _ _ _ h]; funext x; apply propext
      exact ⟨fun _ => trivial,fun _ β k => (ih β k).symm ▸ trivial⟩
  simp [stable,e]

/-- 单主体反身传递框架的每个正序数秩由同一一字母公式实现；零秩用恒真公告。 -/
theorem s4_rank_spectrum (γ : Ordinal.{u}) :
    ∃ (W : Type (u+1)) (R : Unit→W→W→Prop) (V : Nat→W→Prop) (p : PF.F Unit),
      Nonempty W ∧ (∀ x,R () x x) ∧ (∀ x y z,R () x y → R () y z → R () x z) ∧
      ∀ α,stable R V p α ↔ γ≤α := by
  by_cases h : γ=0
  · subst γ
    exact ⟨PUnit,zero_rel,zero_val,zero_ann,⟨PUnit.unit⟩,fun _ => trivial,fun _ _ _ _ _ => trivial,
      fun α => ⟨fun _ => zero_le,fun _ => zero_rank α⟩⟩
  · exact ⟨Node γ,s4_rel,v_one,ann_one,⟨⟨0,.root (pos_iff_ne_zero.mpr h)⟩⟩,
      s4_frame.1,s4_frame.2,s4_exact_rank⟩


-- 单主体初始 TB：仅父子间双向连边和自环。
def tb_rel (_ : Unit) (x y : Node γ) : Prop := x=y ∨ Child x y ∨ Child y x

theorem tb_frame : (∀ x : Node γ,tb_rel () x x) ∧ (∀ x y : Node γ,tb_rel () x y → tb_rel () y x) := by
  refine ⟨fun _ => .inl rfl,?_⟩
  rintro x y (rfl|h|h)
  · exact .inl rfl
  · exact .inr (.inr h)
  · exact .inr (.inl h)

def phase_t {a : Ordinal.{u}} : Tree γ a→Nat
  | .root _ => 0
  | .child t _ => (phase_t t+1)%3
def phase (x : Node γ) := phase_t x.2

theorem phase_lt (x : Node γ) : phase x<3 := by
  obtain ⟨a,t⟩ := x
  cases t <;> simp [phase,phase_t]; omega

theorem phase_child {x y : Node γ} (h : Child x y) : phase y=(phase x+1)%3 := by
  cases h; rfl

def v_tb (i : Nat) (x : Node γ) : Prop := (i=0 ∧ phase x=1) ∨ (i=1 ∧ phase x=2)
def tag (j : Nat) : PF.F Unit := .conj (.lit 0 (j==1)) (.lit 1 (j==2))
def ann_tb : PF.F Unit :=
  .disj (.conj (tag 0) (.dia () (tag 1)))
    (.disj (.conj (tag 1) (.dia () (tag 2))) (.conj (tag 2) (.dia () (tag 0))))

theorem tag_ev (R : Unit→Node γ→Node γ→Prop) (x : Node γ) (j : Nat) (h : j<3) :
    PF.ev R v_tb (tag j) x ↔ phase x=j := by
  have h' := phase_lt x
  have k : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases k with rfl|rfl|rfl
  · simp [tag,PF.ev,v_tb]; omega
  · simp [tag,PF.ev,v_tb]; omega
  · simp [tag,PF.ev,v_tb]; omega

/-- 三色循环使父亲及自环无法通过公告测试，只读实际子节点。 -/
theorem ann_tb_ev (α : Ordinal.{u}) (x : Node γ) :
    PF.ev (cut tb_rel (keep_one α)) v_tb ann_tb x ↔ α<x.1 := by
  have h (j k : Nat) (hj : j<3) (hk : k<3) :
      PF.ev (cut tb_rel (keep_one α)) v_tb (.conj (tag j) (.dia () (tag k))) x ↔
        phase x=j ∧ ∃ y,tb_rel () x y ∧ keep_one α y ∧ phase y=k := by
    simp only [PF.ev,tag_ev _ _ _ hj,tag_ev _ _ _ hk,cut,and_assoc]
  have hx := phase_lt x
  have a : phase x=0 ∨ phase x=1 ∨ phase x=2 := by omega
  have e : PF.ev (cut tb_rel (keep_one α)) v_tb ann_tb x ↔
      ∃ y,tb_rel () x y ∧ keep_one α y ∧ phase y=(phase x+1)%3 := by
    let E : PF.F Unit→Node γ→Prop := PF.ev (cut tb_rel (keep_one α)) v_tb
    change (E (.conj (tag 0) (.dia () (tag 1))) x ∨
      E (.conj (tag 1) (.dia () (tag 2))) x ∨ E (.conj (tag 2) (.dia () (tag 0))) x) ↔ _
    dsimp only [E]
    rw [h 0 1 (by decide) (by decide),h 1 2 (by decide) (by decide),h 2 0 (by decide) (by decide)]
    rcases a with a|a|a <;> simp [a]
  rw [e]
  constructor
  · rintro ⟨y,r,k,c⟩
    rcases r with rfl|h|h
    · omega
    · exact k.trans_lt (child_lt h)
    · have h' := phase_child h
      have hy := phase_lt y
      omega
  · intro h
    let y : Node γ := ⟨α,.child x.2 h⟩
    have k : Child x y := .step x h
    exact ⟨y,.inr (.inl k),le_rfl,phase_child k⟩

theorem tb_exact_rank (α : Ordinal.{u}) :
    stable tb_rel (@v_tb γ) ann_tb α ↔ γ≤α :=
  exact_node_rank tb_rel v_tb ann_tb tb_frame.1 ann_tb_ev α

/-- Yamada §5：单主体初始反身对称框架的任意序数秩。 -/
theorem tb_rank_spectrum (γ : Ordinal.{u}) :
    ∃ (W : Type (u+1)) (R : Unit→W→W→Prop) (V : Nat→W→Prop) (p : PF.F Unit),
      Nonempty W ∧ (∀ x,R () x x) ∧ (∀ x y,R () x y → R () y x) ∧ ∀ α,stable R V p α ↔ γ≤α := by
  by_cases h : γ=0
  · subst γ
    exact ⟨PUnit,zero_rel,zero_val,zero_ann,⟨PUnit.unit⟩,fun _ => trivial,fun _ _ _ => trivial,
      fun α => ⟨fun _ => zero_le,fun _ => zero_rank α⟩⟩
  · exact ⟨Node γ,tb_rel,v_tb,ann_tb,⟨⟨0,.root (pos_iff_ne_zero.mpr h)⟩⟩,
      tb_frame.1,tb_frame.2,tb_exact_rank⟩

end OrdinalAnnouncement
