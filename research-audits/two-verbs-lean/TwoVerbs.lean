module
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.List.Basic
@[expose] public section
namespace TV
open Set
universe u v w
variable {N : Type u} {R : Type v} {W : Type w}

/-- 原 L4/L4.5 词项语言，不增加交、并或额外模态。 -/
inductive Term (N : Type u) (R : Type v) : Type (max u v)
  | noun (p : N) | neg (t : Term N R) | rall (r : R) (t : Term N R)

inductive Sent (N : Type u) (R : Type v)
  | all (a b : Term N R) | some (a b : Term N R)

structure Model (N : Type u) (R : Type v) (W : Type w) where
  val : N → Set W
  verb : R → W → W → Prop

def ev (M : Model N R W) : Term N R → Set W
  | .noun p => M.val p
  | .neg t => (ev M t)ᶜ
  | .rall r t => {x | ∀ y ∈ ev M t, M.verb r x y}

def sat (M : Model N R W) : Sent N R → Prop
  | .all a b => ev M a ⊆ ev M b
  | .some a b => (ev M a ∩ ev M b).Nonempty

def Holds (M : Model N R W) (Γ : List (Sent N R)) : Prop := ∀ s ∈ Γ, sat M s

def edge (M : Model N R W) (r : R) (x y : W) : Prop := ¬ M.verb r x y
def box (r : R) (t : Term N R) : Term N R := .rall r (.neg t)
def words (l : List R) (t : Term N R) : Term N R := l.foldr box t
def path (M : Model N R W) : List R → W → W → Prop
  | [] , x, y => x = y
  | r :: l, x, y => ∃ z, edge M r x z ∧ path M l z y

theorem ev_box (M : Model N R W) (r : R) (t : Term N R) (x : W) :
    x ∈ ev M (box r t) ↔ ∀ y, edge M r x y → y ∈ ev M t := by
  classical
  simp [box,ev,edge]; grind
theorem ev_words (M : Model N R W) (l : List R) (t : Term N R) (x : W) :
    x ∈ ev M (words l t) ↔ ∀ y, path M l x y → y ∈ ev M t := by
  induction l generalizing x with
  | nil => simp [words,path]
  | cons r l ih =>
    change x ∈ ev M (box r (words l t)) ↔ _
    simp [path,ev_box,ih]; grind
theorem path_append (M : Model N R W) (l k : List R) (x y : W) :
    path M (l ++ k) x y ↔ ∃ z, path M l x z ∧ path M k z y := by
  induction l generalizing x with
  | nil => simp [path]
  | cons r l ih => simp [path,ih]; grind

variable {m : ℕ}
def code (i : Fin m) : List Bool :=
  List.replicate m false ++ [true] ++ List.replicate i.val false ++ [true]

def tr : Term N (Fin m) → Term N Bool
  | .noun p => .noun p
  | .neg t => .neg (tr t)
  | .rall i t => words (code i) (.neg (tr t))
def trans : Sent N (Fin m) → Sent N Bool
  | .all a b => .all (tr a) (tr b)
  | .some a b => .some (tr a) (tr b)

/-- 逆向解释：任何双动词模型中的字路径均能定义旧动词。 -/
def decode (M : Model N Bool W) : Model N (Fin m) W where
  val := M.val
  verb i x y := ¬ path M (code i) x y

theorem ev_decode (M : Model N Bool W) (t : Term N (Fin m)) :
    ev (decode M) t = ev M (tr t) := by
  induction t with
  | noun p => rfl
  | neg t ih => rw [tr,ev,ev,ih]
  | rall i t ih =>
    ext x
    classical
    simp only [tr, ev_words, ev, mem_ofPred_eq, mem_compl_iff, ih]
    change (∀ y ∈ ev M (tr t), ¬ path M (code i) x y) ↔ _
    grind

abbrev Level (m : ℕ) := Fin (m+1)
def down (k : Level m) (n : ℕ) : Level m := ⟨k.val-n, by omega⟩
def high : Level m := ⟨m,by omega⟩

/-- 正向模型：Q 是倒计数；P 从零进入最高层，再从指定层读旧关系。 -/
def E (M : Model N (Fin m) W) : Bool → W × Level m → W × Level m → Prop
  | false, (x,k), y => y = (x,down k 1)
  | true, (x,k), y => (k.val = 0 ∧ y = (x,high)) ∨
    ∃ i : Fin m, k.val = m-i.val ∧ y.2.val = 0 ∧ edge M i x y.1

def encode (M : Model N (Fin m) W) : Model N Bool (W × Level m) where
  val p := Prod.fst ⁻¹' M.val p
  verb b x y := ¬ E M b x y
theorem e_encode (M : Model N (Fin m) W) (b : Bool) (x y : W × Level m) :
    edge (encode M) b x y ↔ E M b x y := by classical simp [edge,encode]
theorem q_path (M : Model N (Fin m) W) (n : ℕ) (x : W) (k : Level m)
    (y : W × Level m) :
    path (encode M) (List.replicate n false) (x,k) y ↔ y = (x,down k n) := by
  induction n generalizing k with
  | zero =>
    have h : down k 0 = k := Fin.ext (by simp [down])
    simp [path,h,eq_comm]
  | succ n ih =>
    have h : down (down k 1) n = down k (n+1) := Fin.ext (by simp [down]; omega)
    simp [List.replicate_succ,path,e_encode,E,ih,h]
theorem word_path (M : Model N (Fin m) W) (i : Fin m) (x : W) (k : Level m)
    (y : W × Level m) :
    path (encode M) (code i) (x,k) y ↔ y.2.val = 0 ∧ edge M i x y.1 := by
  have h₀ : down k m = 0 := Fin.ext (by simp [down]; omega)
  have h₁ : (down (high : Level m) i.val).val = m-i.val := rfl
  have hm : ∀ j : Fin m, 0 < m-j.val := fun j => by omega
  have e₀ (z : W × Level m) : E M true (x,0) z ↔ z = (x,high) := by
    simp [E, show ∀ j : Fin m, 0 ≠ m-j.val from fun j h => by have := hm j; omega]
  have e₁ : E M true (x, down high i.val) y ↔ y.2.val = 0 ∧ edge M i x y.1 := by
    simp only [E, h₁]
    constructor
    · rintro (⟨h,_⟩ | ⟨j,h,hz,he⟩)
      · have := hm i; omega
      · have ij : i = j := Fin.ext (by omega)
        subst j
        exact ⟨hz,he⟩
    · rintro ⟨hz,he⟩
      exact Or.inr ⟨i,rfl,hz,he⟩
  simp only [code, List.append_assoc, path_append, q_path, h₀, exists_eq_left, path,
    e_encode, e₀]
  constructor
  · rintro ⟨_,rfl,z,h,_,e,rfl⟩
    rw [q_path] at h
    subst z
    exact e₁.1 e
  · intro h
    exact ⟨_,rfl,_,(q_path M i.val x high _).2 rfl, _,e₁.2 h,rfl⟩
theorem ev_encode (M : Model N (Fin m) W) (t : Term N (Fin m)) :
    ev (encode M) (tr t) = Prod.fst ⁻¹' ev M t := by
  induction t with
  | noun p => rfl
  | neg t ih => simp [tr,ev,ih]
  | rall i t ih =>
    ext ⟨x,k⟩
    classical
    simp only [tr,ev_words,word_path,ev,ih,mem_compl_iff,mem_preimage,
      mem_ofPred_eq]
    constructor
    · intro h y hy
      by_contra hn
      exact h (y,0) ⟨rfl,hn⟩ hy
    · rintro h ⟨y,l⟩ ⟨_,he⟩ hy
      exact he (h y hy)
theorem sat_decode (M : Model N Bool W) (s : Sent N (Fin m)) :
    sat (decode M) s ↔ sat M (trans s) := by
  cases s <;> simp [sat,trans,ev_decode]
theorem sat_encode (M : Model N (Fin m) W) (s : Sent N (Fin m)) :
    sat (encode M) (trans s) ↔ sat M s := by
  cases s with
  | all a b =>
    simp only [trans,sat,ev_encode,subset_def,mem_preimage]
    exact ⟨fun h x hx => h (x,0) hx, fun h x hx => h x.1 hx⟩
  | some a b =>
    simp only [trans,sat,ev_encode,Set.Nonempty,mem_inter_iff,mem_preimage]
    exact ⟨fun ⟨x,h⟩ => ⟨x.1,h⟩, fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩

/-- 子词项本身充当无冲突的新名；原名对应原子词项。 -/
def name (t : Term N Bool) : Term (Term N Bool) Bool := .noun t
def rhs : Term N Bool → Term (Term N Bool) Bool
  | .noun p => name (.noun p)
  | .neg t => .neg (name t)
  | .rall r t => .rall r (name t)

def defs : Term N Bool → List (Sent (Term N Bool) Bool)
  | .noun _ => []
  | .neg t => [.all (name (.neg t)) (rhs (.neg t)), .all (rhs (.neg t)) (name (.neg t))] ++ defs t
  | .rall r t => [.all (name (.rall r t)) (rhs (.rall r t)), .all (rhs (.rall r t)) (name (.rall r t))] ++ defs t

def sdefs : Sent N Bool → List (Sent (Term N Bool) Bool)
  | .all a b | .some a b => defs a ++ defs b

def named : Sent N Bool → Sent (Term N Bool) Bool
  | .all a b => .all (name a) (name b)
  | .some a b => .some (name a) (name b)

def expand (M : Model N Bool W) : Model (Term N Bool) Bool W where
  val := ev M
  verb := M.verb
def restrict (M : Model (Term N Bool) Bool W) : Model N Bool W where
  val p := M.val (.noun p)
  verb := M.verb

theorem expand_defs (M : Model N Bool W) (t : Term N Bool) : Holds (expand M) (defs t) := by
  induction t with
  | noun p => simp [Holds,defs]
  | neg t ih => simpa [Holds,defs,sat,ev,name,rhs,expand] using ih
  | rall r t ih => simpa [Holds,defs,sat,ev,name,rhs,expand] using ih
theorem named_expand (M : Model N Bool W) (s : Sent N Bool) :
    sat (expand M) (named s) ↔ sat M s := by cases s <;> rfl
theorem names_correct (M : Model (Term N Bool) Bool W) (t : Term N Bool)
    (h : Holds M (defs t)) : ev (restrict M) t = M.val t := by
  induction t with
  | noun p => rfl
  | neg t ih =>
    have ht := ih (fun s hs => h s (by simp [defs,hs]))
    have h₁ := h (.all (name (.neg t)) (rhs (.neg t))) (by simp [defs])
    have h₂ := h (.all (rhs (.neg t)) (name (.neg t))) (by simp [defs])
    change M.val (.neg t) ⊆ (M.val t)ᶜ at h₁
    change (M.val t)ᶜ ⊆ M.val (.neg t) at h₂
    rw [ev,ht]
    exact Subset.antisymm h₂ h₁
  | rall r t ih =>
    have ht := ih (fun s hs => h s (by simp [defs,hs]))
    have h₁ := h (.all (name (.rall r t)) (rhs (.rall r t))) (by simp [defs])
    have h₂ := h (.all (rhs (.rall r t)) (name (.rall r t))) (by simp [defs])
    change M.val (.rall r t) ⊆ {x | ∀ y ∈ M.val t, M.verb r x y} at h₁
    change {x | ∀ y ∈ M.val t, M.verb r x y} ⊆ M.val (.rall r t) at h₂
    rw [ev,ht]
    exact Subset.antisymm h₂ h₁
theorem sat_named (M : Model (Term N Bool) Bool W) (s : Sent N Bool)
    (h : Holds M (sdefs s)) : sat M (named s) ↔ sat (restrict M) s := by
  cases s <;> rename_i a b
  all_goals
    have ha := names_correct M a (fun x hx => h x (List.mem_append_left _ hx))
    have hb := names_correct M b (fun x hx => h x (List.mem_append_right _ hx))
    simp [named,sat,name,ev,ha,hb]

def flat (Γ : List (Sent N Bool)) (q : Sent N Bool) : List (Sent (Term N Bool) Bool) :=
  Γ.map named ++ (q :: Γ).flatMap sdefs
theorem expand_flat (M : Model N Bool W) (Γ : List (Sent N Bool)) (q : Sent N Bool)
    (h : Holds M Γ) : Holds (expand M) (flat Γ q) := by
  intro s hs
  simp only [flat,List.mem_append,List.mem_map,List.mem_flatMap] at hs
  rcases hs with ⟨t,ht,rfl⟩ | ⟨t,_,ht⟩
  · exact (named_expand M t).2 (h t ht)
  · cases t with
    | all a b | some a b =>
      rcases List.mem_append.1 ht with ha | hb
      · exact expand_defs M a s ha
      · exact expand_defs M b s hb
theorem flat_decode (M : Model (Term N Bool) Bool W) (Γ : List (Sent N Bool)) (q : Sent N Bool)
    (h : Holds M (flat Γ q)) : Holds (restrict M) Γ ∧
      (sat M (named q) ↔ sat (restrict M) q) := by
  have hp (t : Sent N Bool) (ht : t ∈ q :: Γ) : Holds M (sdefs t) :=
    fun s hs => h s (List.mem_append_right _ (List.mem_flatMap.2 ⟨t,ht,hs⟩))
  refine ⟨fun s hs => (sat_named M s (hp s (List.mem_cons_of_mem _ hs))).1 ?_,
    sat_named M q (hp q (by simp))⟩
  exact h (named s) (List.mem_append_left _ (List.mem_map.2 ⟨s,hs,rfl⟩))

def reduce (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m)) :
    List (Sent (Term N Bool) Bool) := flat (Γ.map trans) (trans q)
theorem reduce_forward (M : Model N (Fin m) W) (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m))
    (h : Holds M Γ) : Holds (expand (encode M)) (reduce Γ q) ∧
      (sat (expand (encode M)) (named (trans q)) ↔ sat M q) := by
  refine ⟨expand_flat _ _ _ ?_, (named_expand _ _).trans (sat_encode M q)⟩
  intro s hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.1 hs
  exact (sat_encode M t).2 (h t ht)
theorem reduce_backward (M : Model (Term N Bool) Bool W) (Γ : List (Sent N (Fin m)))
    (q : Sent N (Fin m)) (h : Holds M (reduce Γ q)) :
    Holds (decode (restrict M)) Γ ∧
      (sat M (named (trans q)) ↔ sat (decode (restrict M)) q) := by
  obtain ⟨h₁,h₂⟩ := flat_decode M (Γ.map trans) (trans q) h
  exact ⟨fun s hs => (sat_decode _ s).2 (h₁ _ (List.mem_map.2 ⟨s,hs,rfl⟩)),
    h₂.trans (sat_decode _ q).symm⟩

/-- 一般后承与有限后承都保持，空域亦无需额外约定。 -/
def Entails (Γ : List (Sent N R)) (q : Sent N R) : Prop :=
  ∀ (X : Type w) (M : Model N R X), Holds M Γ → sat M q
def FinEntails (Γ : List (Sent N R)) (q : Sent N R) : Prop :=
  ∀ (X : Type w) [Finite X] (M : Model N R X), Holds M Γ → sat M q
theorem reduce_entails (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m)) :
    Entails.{u,0,w} Γ q ↔ Entails.{u,0,w} (reduce Γ q) (named (trans q)) := by
  constructor
  · intro h X M hm
    obtain ⟨h₁,h₂⟩ := reduce_backward M Γ q hm
    exact h₂.2 (h X _ h₁)
  · intro h X M hm
    obtain ⟨h₁,h₂⟩ := reduce_forward M Γ q hm
    exact h₂.1 (h _ _ h₁)
theorem reduce_finite (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m)) :
    FinEntails.{u,0,w} Γ q ↔ FinEntails.{u,0,w} (reduce Γ q) (named (trans q)) := by
  constructor
  · intro h X _ M hm
    obtain ⟨h₁,h₂⟩ := reduce_backward M Γ q hm
    exact h₂.2 (h X _ h₁)
  · intro h X _ M hm
    obtain ⟨h₁,h₂⟩ := reduce_forward M Γ q hm
    exact h₂.1 (h _ _ h₁)

/-- 负原子查询原样保留，无需额外命名补词项。 -/
def negQuery (p : N) : Sent N R := .all (.noun p) (.neg (.noun p))
theorem query_preserved (Γ : List (Sent N (Fin m))) (p : N) :
    (Entails.{u,0,w} Γ (negQuery p) ↔
      Entails.{u,0,w} (reduce Γ (negQuery p)) (negQuery (.noun p))) ∧
    (FinEntails.{u,0,w} Γ (negQuery p) ↔
      FinEntails.{u,0,w} (reduce Γ (negQuery p)) (negQuery (.noun p))) := by
  have h (X : Type w) (M : Model (Term N Bool) Bool X)
      (hm : Holds M (reduce Γ (negQuery p))) :
      sat M (named (trans (negQuery p : Sent N (Fin m)))) ↔ sat M (negQuery (.noun p)) := by
    have e := (flat_decode M (Γ.map trans) (trans (negQuery p)) hm).2
    exact e
  constructor
  · rw [reduce_entails]
    exact ⟨fun a X M hm => (h X M hm).1 (a X M hm),
      fun a X M hm => (h X M hm).2 (a X M hm)⟩
  · rw [reduce_finite]
    exact ⟨fun a X _ M hm => (h X M hm).1 (a X M hm),
      fun a X _ M hm => (h X M hm).2 (a X M hm)⟩

def depth : Term N R → ℕ
  | .noun _ => 0
  | .neg t => depth t
  | .rall _ t => depth t+1
def sdepth : Sent N R → ℕ
  | .all a b | .some a b => max (depth a) (depth b)
def univ : Sent N R → Prop
  | .all _ _ => True
  | .some _ _ => False

theorem defs_shallow (t : Term N Bool) (s : Sent (Term N Bool) Bool) (h : s ∈ defs t) :
    sdepth s ≤ 1 ∧ univ s := by
  induction t with
  | noun p => simp [defs] at h
  | neg t ih | rall r t ih =>
    simp only [defs,List.cons_append,List.nil_append,List.mem_cons] at h
    rcases h with rfl | rfl | h
    · simp [sdepth,depth,name,rhs,univ]
    · simp [sdepth,depth,name,rhs,univ]
    · exact ih h
theorem reduce_univ (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m)) :
    (∀ s ∈ Γ, univ s) → (∀ s ∈ reduce Γ q, univ s) := by
  intro hu s hs
  simp only [reduce,flat,List.mem_append,List.mem_map,List.mem_flatMap] at hs
  rcases hs with ⟨t,⟨a,ha,rfl⟩,rfl⟩ | ⟨t,_,ht⟩
  · cases a <;> exact hu _ ha
  · cases t <;> rcases List.mem_append.1 ht with ha | hb
    all_goals exact (defs_shallow _ s (by assumption)).2
theorem reduced_depth (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m)) :
    ∀ s ∈ reduce Γ q, sdepth s ≤ 1 := by
  intro s hs
  simp only [reduce,flat,List.mem_append,List.mem_map,List.mem_flatMap] at hs
  rcases hs with ⟨t,_,rfl⟩ | ⟨t,_,ht⟩
  · cases t <;> simp [sdepth,named,name,depth]
  · cases t <;> rcases List.mem_append.1 ht with ha | hb
    all_goals exact (defs_shallow _ s (by assumption)).1

/-- 大小计入新名实际携带的词项编码，而不将任意长名字视作一个字符。 -/
def size (f : N → ℕ) : Term N R → ℕ
  | .noun p => f p
  | .neg t | .rall _ t => size f t + 1
def ssize (f : N → ℕ) : Sent N R → ℕ
  | .all a b | .some a b => size f a + size f b + 1
def cost (f : N → ℕ) (Γ : List (Sent N R)) : ℕ := (Γ.map (ssize f)).sum

theorem size_words (f : N → ℕ) (l : List R) (t : Term N R) :
    size f (words l t) = size f t + 2*l.length := by
  induction l with
  | nil => simp [words]
  | cons r l ih =>
    change size f (box r (words l t)) = _
    simp [box,size,ih]; omega

def const (m : ℕ) : ℕ := 4*m+5
theorem size_tr (f : N → ℕ) (t : Term N (Fin m)) :
    size f (tr t) ≤ const m * size f t := by
  induction t with
  | noun p => exact Nat.le_mul_of_pos_left _ (by simp [const])
  | neg t ih =>
    simp [tr,size,Nat.mul_add]
    have : 1 ≤ const m := by simp [const]
    omega
  | rall i t ih =>
    simp [tr,size_words,size,code,Nat.mul_add]
    have hi := i.isLt
    unfold const at *
    omega
theorem size_trans (f : N → ℕ) (s : Sent N (Fin m)) :
    ssize f (trans s) ≤ const m * ssize f s := by
  cases s <;> rename_i a b <;>
    have ha := size_tr f a <;> have hb := size_tr f b <;>
    simp [ssize,trans,Nat.mul_add] <;> have : 1 ≤ const m := by simp [const]
  all_goals omega
theorem cost_defs (f : N → ℕ) (t : Term N Bool) :
    cost (size f) (defs t) ≤ 6 * (size f t * size f t) := by
  induction t with
  | noun p => simp [cost,defs]
  | neg t ih =>
    simp [cost,defs,ssize,name,rhs,size, Nat.add_mul,Nat.mul_add] at ih ⊢
    omega
  | rall r t ih =>
    simp [cost,defs,ssize,name,rhs,size,Nat.add_mul,Nat.mul_add] at ih ⊢
    omega
theorem cost_flat (f : N → ℕ) (Γ : List (Sent N Bool)) (q : Sent N Bool) :
    cost (size f) (flat Γ q) ≤ cost f (q :: Γ) + 6 * (cost f (q :: Γ) * cost f (q :: Γ)) := by
  have hs (s : Sent N Bool) : cost (size f) (sdefs s) ≤ 6 * (ssize f s * ssize f s) := by
    cases s <;> rename_i a b <;>
      have ha := cost_defs f a <;> have hb := cost_defs f b
    all_goals simp [cost,sdefs,ssize,List.map_append,List.sum_append,Nat.add_mul,Nat.mul_add] at ha hb ⊢
    all_goals omega
  have hsum (l : List (Sent N Bool)) :
      cost (size f) (l.flatMap sdefs) ≤ 6 * (cost f l * cost f l) := by
    induction l with
    | nil => simp [cost]
    | cons s l ih =>
      have h := hs s
      simp only [cost,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        Nat.add_mul,Nat.mul_add] at h ih ⊢
      omega
  have hn : cost (size f) (Γ.map named) = cost f Γ := by
    induction Γ with
    | nil => rfl
    | cons s l ih =>
      cases s <;> simp [cost,ssize,named,name,size] at ih ⊢ <;> omega
  have h := hsum (q :: Γ)
  simp only [flat,cost,List.map_append,List.sum_append] at hn h ⊢
  rw [hn]
  simp only [List.map_cons,List.sum_cons] at h ⊢
  omega
theorem cost_reduce (f : N → ℕ) (Γ : List (Sent N (Fin m))) (q : Sent N (Fin m)) :
    let n := const m * cost f (q :: Γ)
    cost (size f) (reduce Γ q) + ssize (size f) (named (trans q)) ≤ n + 6 * (n*n) + n := by
  have h (l : List (Sent N (Fin m))) : cost f (l.map trans) ≤ const m * cost f l := by
    induction l with
    | nil => simp [cost]
    | cons s l ih =>
      have hs := size_trans f s
      simp only [cost,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
      omega
  have hn := h (q :: Γ)
  have hc := cost_flat f (Γ.map trans) (trans q)
  change cost f (trans q :: Γ.map trans) ≤ _ at hn
  have hq : ssize (size f) (named (trans q)) ≤ const m * cost f (q :: Γ) := by
    have e : ssize (size f) (named (trans q)) = ssize f (trans q) := by cases q <;> rfl
    rw [e]
    exact (size_trans f q).trans (Nat.mul_le_mul_left _ (by simp [cost]))
  exact Nat.add_le_add (hc.trans (Nat.add_le_add hn (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn)))) hq

end TV
