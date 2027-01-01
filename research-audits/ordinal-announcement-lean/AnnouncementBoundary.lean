import OrdinalAnnouncement
import Cores.AnnouncementBound

set_option warningAsError true

/-! # 单主体初始 T/D/4/5/B 框架的精确秩谱分界
欧氏一侧复用真实有限型计数上界，非欧氏一侧使用两种已构造的序数森林。 -/
namespace OrdinalAnnouncement
open Ordinal
universe u v
variable {W : Type v}

-- 两个现有语法的逐构造翻译，语义处仍是同一世界及同一条目标受限关系。
def to_modal : PF.F Unit → Modal.Form
  | .lit i true => .atom i
  | .lit i false => .neg (.atom i)
  | .conj p q => .conj (to_modal p) (to_modal q)
  | .disj p q => Modal.disj (to_modal p) (to_modal q)
  | .box _ p => .box (to_modal p)
  | .dia _ p => Modal.dia (to_modal p)

def atom_bound : PF.F Unit → Nat
  | .lit i _ => i+1
  | .conj p q | .disj p q => max (atom_bound p) (atom_bound q)
  | .box _ p | .dia _ p => atom_bound p

noncomputable def vec_val (n : Nat) (V : Nat→W→Prop) : W→AB.Vec n := by
  classical exact fun x i => decide (V i.val x)

theorem atom_ev (R : Unit→W→W→Prop) (V : Nat→W→Prop) (S : W→Prop)
    (n i : Nat) (h : i<n) (x : W) :
    AB.ev (R ()) S (vec_val n V) (.atom i) x ↔ V i x := by
  change (∃ j : Fin n,j.val=i ∧ vec_val n V x j=true) ↔ V i x
  constructor
  · rintro ⟨j,rfl,hj⟩
    simpa [vec_val] using hj
  · intro k
    exact ⟨⟨i,h⟩,rfl,by simpa [vec_val] using k⟩

theorem modal_ev (R : Unit→W→W→Prop) (V : Nat→W→Prop) (S : W→Prop)
    (p : PF.F Unit) (n : Nat) (h : atom_bound p≤n) (x : W) :
    PF.ev (cut R S) V p x ↔ AB.ev (R ()) S (vec_val n V) (to_modal p) x := by
  classical
  induction p generalizing x with
  | lit i b =>
    have k : i<n := by simpa [atom_bound,Nat.succ_le_iff] using h
    cases b
    · exact not_congr (atom_ev R V S n i k x).symm
    · exact (atom_ev R V S n i k x).symm
  | conj p q hp hq =>
    have h₁ := hp (le_trans (Nat.le_max_left _ _) h) x
    have h₂ := hq (le_trans (Nat.le_max_right _ _) h) x
    exact and_congr h₁ h₂
  | disj p q hp hq =>
    have h₁ := hp (le_trans (Nat.le_max_left _ _) h) x
    have h₂ := hq (le_trans (Nat.le_max_right _ _) h) x
    simp [PF.ev,to_modal,Modal.disj,AB.ev,← h₁,← h₂]; tauto
  | box i p hp =>
    cases i
    change (∀ y,(R () x y ∧ S y) → PF.ev (cut R S) V p y) ↔
      ∀ y,R () x y → S y → AB.ev (R ()) S (vec_val n V) (to_modal p) y
    simp only [and_imp,hp h]
  | dia i p hp =>
    cases i
    simp only [PF.ev,to_modal,Modal.dia,AB.ev,cut,Classical.not_forall,not_not]
    simp only [hp h,and_assoc]
    constructor <;> rintro ⟨y,a,b,c⟩ <;> exact ⟨y,a,b,c⟩

theorem stage_nat (R : Unit→W→W→Prop) (V : Nat→W→Prop) (p : PF.F Unit) (k : Nat) :
    stage R V p (k : Ordinal.{u}) = AB.step (R ()) (vec_val (atom_bound p) V) (to_modal p) k := by
  induction k with
  | zero => simp [AB.step]
  | succ k ih =>
    rw [Nat.cast_succ,stage_succ,ih]
    funext x; apply propext
    exact and_congr Iff.rfl (modal_ev R V _ p _ le_rfl x)

theorem euclidean_rank_finite (R : Unit→W→W→Prop) (V : Nat→W→Prop) (p : PF.F Unit)
    (h : AB.Eucl (R ())) : stable R V p ((2^(atom_bound p) : Nat) : Ordinal.{u}) := by
  unfold stable
  rw [← Nat.cast_succ,stage_nat,stage_nat]
  funext i x y; apply propext
  cases i
  exact AB.eucl_bound (V:=vec_val (atom_bound p) V) h (to_modal p) x y

inductive Law where | t | d | four | five | b

def satisfies (R : Unit→W→W→Prop) : Law→Prop
  | .t => ∀ x,R () x x
  | .d => ∀ x,∃ y,R () x y
  | .four => ∀ x y z,R () x y → R () y z → R () x z
  | .five => AB.Eucl (R ())
  | .b => ∀ x y,R () x y → R () y x

def all_ranks (C : Set Law) : Prop :=
  ∀ γ : Ordinal.{u},∃ (W : Type (u+1)) (R : Unit→W→W→Prop) (V : Nat→W→Prop) (p : PF.F Unit),
    Nonempty W ∧ (∀ l∈C,satisfies R l) ∧ ∀ α,stable R V p α ↔ γ≤α

theorem trans_sym_eucl (R : Unit→W→W→Prop) (h : satisfies R .four) (k : satisfies R .b) :
    satisfies R .five := fun x y z hx hz => h y x z (k x y hx) hz

/-- 精确分界：只要所选公理没有强制欧氏性质，所有序数都能成为首个稳定阶段；
5 或 4+B 则强制每一有限公式在有限阶段稳定。 -/
theorem single_agent_boundary (C : Set Law) :
    all_ranks.{u} C ↔ Law.five∉C ∧ ¬(Law.four∈C ∧ Law.b∈C) := by
  classical
  constructor
  · intro h
    obtain ⟨W,R,V,p,_,m,k⟩ := h omega0
    have ne : ¬satisfies R .five := by
      intro e
      have t := (k _).mp (euclidean_rank_finite R V p e)
      exact (not_le_of_gt (natCast_lt_omega0 (2^(atom_bound p)))) t
    exact ⟨fun z => ne (m .five z),fun z => ne (trans_sym_eucl R (m .four z.1) (m .b z.2))⟩
  · rintro ⟨h,k⟩ γ
    by_cases b : Law.b∈C
    · obtain ⟨W,R,V,p,hn,hr,hs,he⟩ := tb_rank_spectrum γ
      refine ⟨W,R,V,p,hn,?_,he⟩
      intro l hl
      cases l with
      | t => exact hr
      | d => exact fun x => ⟨x,hr x⟩
      | b => exact hs
      | four => exact (k ⟨hl,b⟩).elim
      | five => exact (h hl).elim
    · obtain ⟨W,R,V,p,hn,hr,ht,he⟩ := s4_rank_spectrum γ
      refine ⟨W,R,V,p,hn,?_,he⟩
      intro l hl
      cases l with
      | t => exact hr
      | d => exact fun x => ⟨x,hr x⟩
      | four => exact ht
      | b => exact (b hl).elim
      | five => exact (h hl).elim

end OrdinalAnnouncement
