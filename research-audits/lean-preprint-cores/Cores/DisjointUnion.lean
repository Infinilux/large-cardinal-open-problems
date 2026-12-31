import Std

/-! 单二元关系、无等号的一阶语言：Van Benthem–ten Cate–Yang §3.4 注11 的反例。 -/
namespace DU
universe u v
variable {n : Nat} {X : Type u} {Y : Type v}

inductive F : Nat → Type where
  | rel : {n : Nat} → Fin n → Fin n → F n
  | neg : {n : Nat} → F n → F n
  | conj : {n : Nat} → F n → F n → F n
  | disj : {n : Nat} → F n → F n → F n
  | ex : {n : Nat} → F (n+1) → F n
  | all : {n : Nat} → F (n+1) → F n

def ev (R : X → X → Prop) : {n : Nat} → (Fin n → X) → F n → Prop
  | _, s, .rel i j => R (s i) (s j)
  | _, s, .neg p => ¬ ev R s p
  | _, s, .conj p q => ev R s p ∧ ev R s q
  | _, s, .disj p q => ev R s p ∨ ev R s q
  | _, s, .ex p => ∃ x, ev R (Fin.cases x s) p
  | _, s, .all p => ∀ x, ev R (Fin.cases x s) p

def sat (R : X → X → Prop) (p : F 0) : Prop := ev R Fin.elim0 p

/-- 原文的限制全称语法：守卫必须使用已绑定的另一变量。 -/
inductive G : {n : Nat} → F n → Prop where
  | pos {n : Nat} (i j : Fin n) : G (.rel i j)
  | neg {n : Nat} (i j : Fin n) : G (.neg (.rel i j))
  | conj {n : Nat} {p q : F n} : G p → G q → G (.conj p q)
  | disj {n : Nat} {p q : F n} : G p → G q → G (.disj p q)
  | ex {n : Nat} {p : F (n+1)} : G p → G (.ex p)
  | forth {n : Nat} (i : Fin n) {p : F (n+1)} :
      G p → G (.all (.disj (.neg (.rel i.succ 0)) p))
  | back {n : Nat} (i : Fin n) {p : F (n+1)} :
      G p → G (.all (.disj (.neg (.rel 0 i.succ)) p))

/-- 保持诱导关系且像在两个方向均封闭的映射，保持限制公式。 -/
theorem g_pres {R : X → X → Prop} {S : Y → Y → Prop} (f : X → Y)
    (h : ∀ x y, S (f x) (f y) ↔ R x y)
    (hf : ∀ x y, S (f x) y → ∃ z, f z = y)
    (hb : ∀ x y, S y (f x) → ∃ z, f z = y)
    {p : F n} (hp : G p) (s : Fin n → X) :
    ev R s p → ev S (f ∘ s) p := by
  classical
  have H (k : Nat) (t : Fin k → X) (x : X) :
      f ∘ Fin.cases x t = Fin.cases (f x) (f ∘ t) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
  induction hp with
  | pos i j => exact (h _ _).2
  | neg i j => exact fun hn hs => hn ((h _ _).1 hs)
  | conj _ _ ip iq => exact fun ⟨a,b⟩ => ⟨ip s a, iq s b⟩
  | disj _ _ ip iq => exact fun a => a.elim (fun b => .inl (ip s b)) (fun b => .inr (iq s b))
  | ex _ ip =>
    intro ⟨x,hx⟩
    exact ⟨f x, H _ s x ▸ ip (Fin.cases x s) hx⟩
  | forth i _ ip =>
    intro a y
    simp only [ev, Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at a ⊢
    by_cases b : S (f (s i)) y
    · obtain ⟨z,rfl⟩ := hf _ _ b
      exact .inr (H _ s z ▸ ip (Fin.cases z s) ((a z).resolve_left (fun hn => hn ((h _ _).1 b))))
    · exact .inl b
  | back i _ ip =>
    intro a y
    simp only [ev, Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at a ⊢
    by_cases b : S y (f (s i))
    · obtain ⟨z,rfl⟩ := hb _ _ b
      exact .inr (H _ s z ▸ ip (Fin.cases z s) ((a z).resolve_left (fun hn => hn ((h _ _).1 b))))
    · exact .inl b

/-- ∃x Rxx ∧（任意两无环点有公共后继，或有两环点之间无边）。 -/
def psi : F 0 :=
  .conj (.ex (.rel 0 0))
    (.disj (.all (.all (.disj (.rel (Fin.succ 0) (Fin.succ 0))
      (.disj (.rel 0 0)
        (.ex (.conj (.rel (Fin.succ (Fin.succ 0)) 0) (.rel (Fin.succ 0) 0)))))))
      (.ex (.ex (.conj (.conj (.rel (Fin.succ 0) (Fin.succ 0)) (.rel 0 0))
        (.neg (.rel (Fin.succ 0) 0))))))

def P (R : X → X → Prop) : Prop :=
  (∃ x, R x x) ∧
    ((∀ x y, R x x ∨ R y y ∨ ∃ z, R x z ∧ R y z) ∨
     ∃ x y, (R x x ∧ R y y) ∧ ¬ R x y)

theorem psi_sem (R : X → X → Prop) : sat R psi ↔ P R := by
  simp only [sat, psi, ev, P, Fin.cases_zero, Fin.cases_succ]

/-- 任意非空指标族的不交并。 -/
def sumR {I : Type u} {D : I → Type v} (R : ∀ i, D i → D i → Prop)
    (x y : Sigma D) : Prop :=
  ∃ h : x.1 = y.1, R y.1 (h ▸ x.2) y.2

theorem psi_sum {I : Type u} [Nonempty I] {D : I → Type v}
    (R : ∀ i, D i → D i → Prop) (h : ∀ i, sat (R i) psi) :
    sat (sumR R) psi := by
  classical
  simp only [psi_sem] at h ⊢
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x,hx⟩ := (h i).1
  refine ⟨⟨⟨i,x⟩,rfl,hx⟩,?_⟩
  by_cases he : ∃ j, j ≠ i
  · obtain ⟨j,hj⟩ := he
    obtain ⟨y,hy⟩ := (h j).1
    exact .inr ⟨⟨i,x⟩,⟨j,y⟩,⟨⟨rfl,hx⟩,⟨rfl,hy⟩⟩,fun ⟨e,_⟩ => hj e.symm⟩
  · have hi (j : I) : j = i := by
      exact Classical.byContradiction (fun hj => he ⟨j,hj⟩)
    rcases (h i).2 with a|⟨x,y,hxy,hn⟩
    · left
      rintro ⟨j,x⟩ ⟨k,y⟩
      have ej := hi j
      subst j
      have ek := hi k
      subst k
      rcases a x y with hx|hy|⟨z,hxz,hyz⟩
      · exact .inl ⟨rfl,hx⟩
      · exact .inr (.inl ⟨rfl,hy⟩)
      · exact .inr (.inr ⟨⟨i,z⟩,⟨rfl,hxz⟩,⟨rfl,hyz⟩⟩)
    · exact .inr ⟨⟨i,x⟩,⟨i,y⟩,⟨⟨rfl,hxy.1⟩,⟨rfl,hxy.2⟩⟩,fun ⟨e,hh⟩ => hn hh⟩

/-- A = 孤立环点 + 一个无环完全三角形，B = 孤立环点 + 两个三角形。 -/
def A (x y : Fin 4) : Prop := (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y)
def B (x y : Fin 7) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (x.val ≤ 3 ↔ y.val ≤ 3))

def emb (i : Fin 2) (x : Fin 4) : Fin 7 :=
  if x = 0 then 0 else ⟨x.val + 3*i.val, by omega⟩

theorem A_psi : sat A psi := by
  rw [psi_sem]
  refine ⟨⟨0, by simp [A]⟩, .inl ?_⟩
  intro x y
  by_cases hx : x = 0
  · exact .inl (hx ▸ (show A 0 0 by simp [A]))
  by_cases hy : y = 0
  · exact .inr (.inl (hy ▸ (show A 0 0 by simp [A])))
  have t : ∀ (x y : Fin 4), x ≠ 0 → y ≠ 0 → ∃ z, A x z ∧ A y z := by
    unfold A
    decide
  exact .inr (.inr (t x y hx hy))

theorem B_not_psi : ¬ sat B psi := by
  rw [psi_sem]
  intro h
  rcases h.2 with h|⟨x,y,⟨hx,hy⟩,hn⟩
  · have t : ¬ (B 1 1 ∨ B 4 4 ∨ ∃ z, B 1 z ∧ B 4 z) := by
      unfold B
      decide
    exact t (h 1 4)
  · have e (x : Fin 7) : B x x → x = 0 := by simp [B]
    have ex := e x hx
    have ey := e y hy
    subst x
    subst y
    exact hn hx

/-- 各三角形分别给出双向封闭的诱导嵌入；七点上的有限检查由内核计算。 -/
theorem emb_rel : ∀ (i : Fin 2) (x y : Fin 4), B (emb i x) (emb i y) ↔ A x y := by
  unfold A B emb
  decide

theorem emb_forth : ∀ (i : Fin 2) (x : Fin 4) (y : Fin 7),
    B (emb i x) y → ∃ z, emb i z = y := by
  unfold B emb
  decide

theorem emb_back : ∀ (i : Fin 2) (x : Fin 4) (y : Fin 7),
    B y (emb i x) → ∃ z, emb i z = y := by
  unfold B emb
  decide

theorem emb_cover : ∀ y : Fin 7, ∃ (i : Fin 2) (x : Fin 4), emb i x = y := by
  unfold emb
  decide

/-- 有限反模型已经排除任意形如 ∀x α(x) 的限制全称句。 -/
theorem no_equiv (p : F 1) (hp : G p) :
    ¬ (∀ (m : Nat) (R : Fin (m+1) → Fin (m+1) → Prop),
      sat R psi ↔ sat R (.all p)) := by
  intro h
  have a := (h 3 A).1 A_psi
  apply B_not_psi
  apply (h 6 B).2
  intro y
  obtain ⟨i,x,rfl⟩ := emb_cover y
  have e : emb i ∘ (Fin.cases x Fin.elim0 : Fin 1 → Fin 4) =
      Fin.cases (emb i x) Fin.elim0 := by
    funext j
    refine Fin.cases rfl (fun k => Fin.elim0 k) j
  exact e ▸ g_pres (emb i) (emb_rel i) (emb_forth i) (emb_back i) hp _ (a x)

/-- 注11 的完整否定答案：不交并保持性不足以推出该语法刻画，即使仅看有限框架。 -/
theorem du_counterexample : ∃ p : F 0,
    (∀ (I : Type u) [Nonempty I] (D : I → Type v)
      (R : ∀ i, D i → D i → Prop), (∀ i, sat (R i) p) → sat (sumR R) p) ∧
    (∀ q : F 1, G q → ¬ (∀ (m : Nat) (R : Fin (m+1) → Fin (m+1) → Prop),
      sat R p ↔ sat R (.all q))) :=
  ⟨psi, fun _ _ _ R h => psi_sum R h, no_equiv⟩

end DU
