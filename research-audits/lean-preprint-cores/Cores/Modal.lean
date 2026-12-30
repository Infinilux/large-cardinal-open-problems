import Std

/-! # Finite GL and Grz models, subformulas and types

The parameter r is False for strict GL frames and True for reflexive
Grz frames. A common Boolean basis is used throughout.
-/
namespace Modal
open Classical

inductive Form where
  | bot
  | atom (p : Nat)
  | neg (a : Form)
  | conj (a b : Form)
  | box (a : Form)
  deriving DecidableEq, Repr

open Form
def top := neg bot
def dia (a : Form) := neg (box (neg a))
def disj (a b : Form) := neg (conj (neg a) (neg b))
def allF {α : Type} (l : List α) (f : α → Form) := l.foldr (fun i t => conj (f i) t) top
def someF {α : Type} (l : List α) (f : α → Form) := neg (allF l (fun i => neg (f i)))

def parts : Form → List Form
  | bot => [bot]
  | atom p => [atom p]
  | neg a => neg a :: parts a
  | conj a b => conj a b :: (parts a ++ parts b)
  | box a => box a :: parts a

theorem self_part (a : Form) : a ∈ parts a := by cases a <;> simp [parts]

theorem nested {a b c : Form} (h : a ∈ parts b) (hb : b ∈ parts c) : a ∈ parts c := by
  induction c with
  | bot | atom => simp only [parts,List.mem_singleton] at hb; rwa [← hb]
  | neg x ih | box x ih =>
    rw [parts,List.mem_cons] at hb ⊢
    rcases hb with rfl|he
    · simpa only [parts,List.mem_cons] using h
    · exact .inr (ih he)
  | conj x y ih₁ ih₂ =>
    rw [parts,List.mem_cons,List.mem_append] at hb ⊢
    rcases hb with rfl|he|he
    · simpa only [parts,List.mem_cons,List.mem_append] using h
    · exact .inr (.inl (ih₁ he))
    · exact .inr (.inr (ih₂ he))

def Sig (a : Form) (p : Nat) := atom p ∈ parts a

structure Model (r : Prop) where
  W : Type
  worlds : List W
  full : ∀ x, x ∈ worlds
  R : W → W → Prop
  trans : ∀ {x y z}, R x y → R y z → R x z
  anti : ∀ {x y}, R x y → R y x → x = y
  self : ∀ x, R x x ↔ r
  val : W → Nat → Prop

variable {r : Prop} (M : Model r)
def holds : Form → M.W → Prop
  | bot, _ => False
  | atom p, x => M.val x p
  | neg a, x => ¬ holds a x
  | conj a b, x => holds a x ∧ holds b x
  | box a, x => ∀ y, M.R x y → holds a y

theorem all_iff {α : Type} (l : List α) (f : α → Form) (x : M.W) :
    holds M (allF l f) x ↔ ∀ i, i ∈ l → holds M (f i) x := by
  induction l with
  | nil => simp [allF,top,holds]
  | cons i l ih =>
    change holds M (f i) x ∧ holds M (allF l f) x ↔ _
    simp [ih]

theorem some_iff {α : Type} (l : List α) (f : α → Form) (x : M.W) :
    holds M (someF l f) x ↔ ∃ i, i ∈ l ∧ holds M (f i) x := by
  simp only [someF,holds,all_iff]
  grind

theorem dia_iff (a) (x : M.W) :
    holds M (dia a) x ↔ ∃ y, M.R x y ∧ holds M a y := by
  simp only [dia,holds]
  grind

theorem disj_iff (a b) (x : M.W) :
    holds M (disj a b) x ↔ holds M a x ∨ holds M b x := by
  simp only [disj,holds]
  grind

theorem maximal (P : M.W → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, M.R x y → P y → y = x := by
  have aux (l : List M.W) (z) (hz : P z) :
      ∃ x, P x ∧ (z = x ∨ M.R z x) ∧ ∀ y, y ∈ l → M.R x y → P y → y = x := by
    induction l generalizing z with
    | nil => exact ⟨z,hz,.inl rfl,by simp⟩
    | cons a l ih =>
      obtain ⟨x,hx,path,hm⟩ := ih z hz
      by_cases hax : M.R x a ∧ P a
      · refine ⟨a,hax.2,.inr ?_,?_⟩
        · exact path.elim (fun e => e.symm ▸ hax.1) (fun he => M.trans he hax.1)
        intro y hy e hp
        rcases List.mem_cons.mp hy with rfl|hy
        · rfl
        have eq := hm y hy (M.trans hax.1 e) hp
        subst y
        exact M.anti hax.1 e
      · refine ⟨x,hx,path,?_⟩
        intro y hy e hp
        rcases List.mem_cons.mp hy with rfl|hy
        · exact False.elim (hax ⟨e,hp⟩)
        · exact hm y hy e hp
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,_,hm⟩ := aux M.worlds _ hx
  exact ⟨z,hz,fun y => hm y (M.full y)⟩

def Entails (r : Prop) (a b : Form) := ∀ M : Model r, ∀ x, holds M a x → holds M b x

def Uniform (r : Prop) (a : Form) (keep : List Nat) (I : Form) :=
  (∀ p, Sig I p ↔ p ∈ keep) ∧ Entails r a I ∧
  ∀ ψ, (∀ p, Sig ψ p → Sig a p → p ∈ keep) → Entails r a ψ → Entails r I ψ

/-- A subformula list, each box represented by its operand. -/
structure Input where
  goal : Form
  S : List Form
  exactS : ∀ a, a ∈ S ↔ a ∈ parts goal
  B : List Form
  exactB : ∀ a, a ∈ B ↔ box a ∈ S
  sizeB : B.length ≤ S.length
  keep : List Nat
  sizeK : keep.length ≤ S.length
  kept : ∀ p, p ∈ keep → Sig goal p

variable (A : Input)
theorem Input.down {a b} (h : a ∈ parts b) (hb : b ∈ A.S) : a ∈ A.S :=
  (A.exactS _).mpr (nested h ((A.exactS _).mp hb))

theorem Input.operand {a} (h : a ∈ A.B) : a ∈ A.S :=
  A.down (b := box a) (by simp only [parts,List.mem_cons,self_part,or_true]) ((A.exactB _).mp h)

structure Bits where
  t : Form → Prop
  d : Form → Prop

def Good (r : Prop) (t : Bits) :=
  (∀ a, t.t a → a ∈ A.S) ∧ (∀ a, t.d a → a ∈ A.B) ∧
  ¬ t.t bot ∧
  (∀ a, neg a ∈ A.S → (t.t (neg a) ↔ ¬t.t a)) ∧
  (∀ a b, conj a b ∈ A.S → (t.t (conj a b) ↔ t.t a ∧ t.t b)) ∧
  (∀ a, a ∈ A.B → r → t.t (box a) → t.t a) ∧
  (∀ a, a ∈ A.B → t.d a → t.t a → t.t (box a))

abbrev Ty (r : Prop) := {t : Bits // Good A r t}

def actual (x : M.W) : Ty A r :=
  ⟨⟨fun a => a ∈ A.S ∧ holds M a x,
      fun a => a ∈ A.B ∧ r ∧ ∀ y, M.R x y → holds M a y → holds M (box a) y⟩, by
    refine ⟨fun _ h => h.1,fun _ h => h.1,fun h => h.2,?_,?_,?_,?_⟩
    · intro a h
      have ha := A.down (a := a) (by simp [parts,self_part]) h
      simp only [h,ha,holds,true_and]
    · intro a b h
      have ha := A.down (a := a) (by simp [parts,self_part]) h
      have hb := A.down (a := b) (by simp [parts,self_part]) h
      simp only [h,ha,hb,holds,true_and]
    · intro a ha hr hb
      exact ⟨A.operand ha,hb.2 x ((M.self x).mpr hr)⟩
    · intro a ha hd hv
      exact ⟨(A.exactB _).mp ha,hd.2.2 x ((M.self x).mpr hd.2.1) hv.2⟩⟩
end Modal
