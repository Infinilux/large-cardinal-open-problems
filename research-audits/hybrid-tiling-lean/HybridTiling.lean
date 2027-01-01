module
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Countable.Basic
@[expose] public section
namespace HT
open Set
universe u v

/-- 单关系混合 μ 语言；绑定变量使用自然数编号。 -/
inductive F (T : Type u) : Type u
  | bot | atom (t : T) | nom | var (n : ℕ) | neg (a : F T)
  | and (a b : F T) | or (a b : F T) | dia (a : F T) | box (a : F T)
  | mu (n : ℕ) (a : F T) | nu (n : ℕ) (a : F T)

variable {T : Type u} {W : Type v}
def ev (R : W → W → Prop) (V : T → Set W) (i : W) (E : ℕ → Set W) :
    F T → Set W
  | .bot => ∅
  | .atom t => V t
  | .nom => {i}
  | .var n => E n
  | .neg a => (ev R V i E a)ᶜ
  | .and a b => ev R V i E a ∩ ev R V i E b
  | .or a b => ev R V i E a ∪ ev R V i E b
  | .dia a => {x | ∃ y, R x y ∧ y ∈ ev R V i E a}
  | .box a => {x | ∀ y, R x y → y ∈ ev R V i E a}
  | .mu n a => ⋂₀ {S | ev R V i (Function.update E n S) a ⊆ S}
  | .nu n a => ⋃₀ {S | S ⊆ ev R V i (Function.update E n S) a}

def top : F T := .neg .bot
def imp (a b : F T) : F T := .or (.neg a) b
def d : F T := .box .bot
def j : F T := .and (.dia top) (.box d)
def q : F T := .dia (.dia (.dia top))
def core : F T := .and q (.and (.neg (.dia d)) (.neg (.dia j)))
def hor : F T := .and q (.and (.dia d) (.neg (.dia j)))
def ver : F T := .and q (.and (.neg (.dia d)) (.dia j))

def gd (a b : F T) : F T := .dia (.and a (.dia (.and core b)))
def gb (a b : F T) : F T := .box (imp a (.box (imp core b)))

/-- 原文标记的关系性解释。 -/
def D (R : W → W → Prop) (x : W) : Prop := ¬ ∃ y, R x y
def J (R : W → W → Prop) (x : W) : Prop :=
  (∃ y, R x y) ∧ ∀ y, R x y → D R y
def Q (R : W → W → Prop) (x : W) : Prop := ∃ y z w, R x y ∧ R y z ∧ R z w
def C (R : W → W → Prop) (x : W) : Prop :=
  Q R x ∧ (¬ ∃ y, R x y ∧ D R y) ∧ (¬ ∃ y, R x y ∧ J R y)
def H (R : W → W → Prop) (x : W) : Prop :=
  Q R x ∧ (∃ y, R x y ∧ D R y) ∧ (¬ ∃ y, R x y ∧ J R y)
def Vt (R : W → W → Prop) (x : W) : Prop :=
  Q R x ∧ (¬ ∃ y, R x y ∧ D R y) ∧ (∃ y, R x y ∧ J R y)
def G (R : W → W → Prop) (M : W → Prop) (x y : W) : Prop :=
  ∃ z, R x z ∧ M z ∧ R z y ∧ C R y

variable (R : W → W → Prop) (V : T → Set W) (i : W) (E : ℕ → Set W)
theorem ev_d (x : W) : x ∈ ev R V i E d ↔ D R x := by simp [d, ev,D]
theorem ev_j (x : W) : x ∈ ev R V i E j ↔ J R x := by simp [j,ev,top,ev_d,J]
theorem ev_q (x : W) : x ∈ ev R V i E q ↔ Q R x := by
  simp [q,ev,top,Q]
theorem ev_c (x : W) : x ∈ ev R V i E core ↔ C R x := by
  simp [core,ev,ev_d,ev_j,ev_q,C]
theorem ev_h (x : W) : x ∈ ev R V i E hor ↔ H R x := by
  simp [hor,ev,ev_d,ev_j,ev_q,H]
theorem ev_v (x : W) : x ∈ ev R V i E ver ↔ Vt R x := by
  simp [ver,ev,ev_d,ev_j,ev_q,Vt]
theorem ev_gd (a b : F T) (M : W → Prop)
    (h : ∀ x, x ∈ ev R V i E a ↔ M x) (x : W) :
    x ∈ ev R V i E (gd a b) ↔ ∃ y, G R M x y ∧ y ∈ ev R V i E b := by
  simp [gd, ev, G, ev_c,h]; aesop
theorem ev_gb (a b : F T) (M : W → Prop)
    (h : ∀ x, x ∈ ev R V i E a ↔ M x) (x : W) :
    x ∈ ev R V i E (gb a b) ↔ ∀ y, G R M x y → y ∈ ev R V i E b := by
  simp [gb, imp,ev,G,ev_c,h]; grind

/-- 固定的一条纯公理；不含命题字母或固定点。 -/
def alpha : F T :=
  .and (imp core (.and (gd hor top) (gd ver top)))
    (.and (imp (.and core (gd hor .nom)) (gb hor .nom))
      (.and (imp (.and core (gd ver .nom)) (gb ver .nom))
        (imp (.and core (gd hor (gd ver .nom))) (gd ver (gd hor .nom)))))

def Valid (R : W → W → Prop) : Prop :=
  ∀ i x : W, x ∈ ev R (fun _ : Unit => ∅) i (fun _ => ∅) alpha

/-- 两个守卫关系在 core 上是交换全函数。 -/
structure Func (R : W → W → Prop) where
  h : Subtype (C R) → Subtype (C R)
  v : Subtype (C R) → Subtype (C R)
  hh : ∀ x y, G R (H R) x.1 y ↔ y = (h x).1
  hv : ∀ x y, G R (Vt R) x.1 y ↔ y = (v x).1
  comm : Function.Commute h v


theorem ev_imp (a b : F T) (x : W) :
    x ∈ ev R V i E (imp a b) ↔ (x ∈ ev R V i E a → x ∈ ev R V i E b) := by
  classical
  simp [imp, ev]; tauto

theorem ev_hd (b : F T) (x : W) :
    x ∈ ev R V i E (gd hor b) ↔ ∃ y, G R (H R) x y ∧ y ∈ ev R V i E b :=
  ev_gd R V i E _ _ _ (ev_h R V i E) x
theorem ev_vd (b : F T) (x : W) :
    x ∈ ev R V i E (gd ver b) ↔ ∃ y, G R (Vt R) x y ∧ y ∈ ev R V i E b :=
  ev_gd R V i E _ _ _ (ev_v R V i E) x
theorem ev_hb (b : F T) (x : W) :
    x ∈ ev R V i E (gb hor b) ↔ ∀ y, G R (H R) x y → y ∈ ev R V i E b :=
  ev_gb R V i E _ _ _ (ev_h R V i E) x
theorem ev_vb (b : F T) (x : W) :
    x ∈ ev R V i E (gb ver b) ↔ ∀ y, G R (Vt R) x y → y ∈ ev R V i E b :=
  ev_gb R V i E _ _ _ (ev_v R V i E) x

theorem valid_iff : Valid R ↔ Nonempty (Func R) := by
  classical
  simp only [Valid, alpha, ev_imp, ev, mem_inter_iff, ev_c, ev_hd, ev_vd, ev_hb, ev_vb,
    mem_singleton_iff, top, compl_empty, mem_univ, and_true, exists_eq_right]
  constructor
  · intro a
    have ht (x : Subtype (C R)) : ∃ y, G R (H R) x.1 y := (a x.1 x.1).1 x.2 |>.1
    have vt (x : Subtype (C R)) : ∃ y, G R (Vt R) x.1 y := (a x.1 x.1).1 x.2 |>.2
    choose h hh using ht
    choose v hv using vt
    let f (x : Subtype (C R)) : Subtype (C R) :=
      ⟨h x, (hh x).choose_spec.2.2.2⟩
    let g (x : Subtype (C R)) : Subtype (C R) :=
      ⟨v x, (hv x).choose_spec.2.2.2⟩
    have hf (x : Subtype (C R)) (y : W) : G R (H R) x.1 y ↔ y = (f x).1 := by
      constructor
      · exact (a (h x) x.1).2.1 ⟨x.2, hh x⟩ y
      · rintro rfl
        exact hh x
    have hg (x : Subtype (C R)) (y : W) : G R (Vt R) x.1 y ↔ y = (g x).1 := by
      constructor
      · exact (a (v x) x.1).2.2.1 ⟨x.2, hv x⟩ y
      · rintro rfl
        exact hv x
    refine ⟨⟨f,g,hf,hg,?_⟩⟩
    intro x
    obtain ⟨y, hy, hz⟩ := (a (g (f x)).1 x.1).2.2.2 ⟨x.2, f x, hh x, hv (f x)⟩
    have e := (hg x y).1 hy
    subst y
    exact Subtype.ext ((hf (g x) (g (f x)).1).1 hz).symm
  · rintro ⟨f⟩ i x
    refine ⟨fun c => ⟨⟨(f.h ⟨x,c⟩).1, (f.hh ⟨x,c⟩ _).2 rfl⟩,
      ⟨(f.v ⟨x,c⟩).1, (f.hv ⟨x,c⟩ _).2 rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro ⟨c,hi⟩ y hy
      exact ((f.hh ⟨x,c⟩ y).1 hy).trans ((f.hh ⟨x,c⟩ i).1 hi).symm
    · rintro ⟨c,hi⟩ y hy
      exact ((f.hv ⟨x,c⟩ y).1 hy).trans ((f.hv ⟨x,c⟩ i).1 hi).symm
    · rintro ⟨c,y,hy,hi⟩
      have e := (f.hh ⟨x,c⟩ y).1 hy
      subst y
      refine ⟨(f.v ⟨x,c⟩).1, (f.hv ⟨x,c⟩ _).2 rfl, (f.hh (f.v ⟨x,c⟩) i).2 ?_⟩
      rw [(f.hv (f.h ⟨x,c⟩) i).1 hi, f.comm ⟨x,c⟩]

def alls : List (F T) → F T
  | [] => top
  | a :: l => .and a (alls l)
def anys : List (F T) → F T
  | [] => .bot
  | a :: l => .or a (anys l)

theorem ev_alls (l : List (F T)) (x : W) :
    x ∈ ev R V i E (alls l) ↔ ∀ a ∈ l, x ∈ ev R V i E a := by
  induction l with
  | nil => simp [alls,ev,top]
  | cons a l ih => simp [alls,ev,ih]

theorem ev_anys (l : List (F T)) (x : W) :
    x ∈ ev R V i E (anys l) ↔ ∃ a ∈ l, x ∈ ev R V i E a := by
  induction l with
  | nil => simp [anys,ev]
  | cons a l ih => simp [anys,ev,ih]

variable {k : ℕ} (A B : Fin k → Fin k → Bool) (t₀ : Fin k)
def localTile : F (Fin k) :=
  .and (anys ((List.finRange k).map F.atom))
    (alls ((List.finRange k).map fun t =>
      imp (.atom t) (.and
        (alls (((List.finRange k).filter (· != t)).map fun u => .neg (.atom u)))
        (.and (gb hor (anys (((List.finRange k).filter (A t)).map F.atom)))
          (gb ver (anys (((List.finRange k).filter (B t)).map F.atom)))))))

def Good (V : Fin k → Set W) (x : W) : Prop :=
  ∃ t, (∀ u, x ∈ V u ↔ u = t) ∧
    (∀ y, G R (H R) x y → ∃ u, A t u = true ∧ y ∈ V u) ∧
    (∀ y, G R (Vt R) x y → ∃ u, B t u = true ∧ y ∈ V u)

theorem ev_tile (V : Fin k → Set W) (x : W) :
    x ∈ ev R V i E (localTile A B) ↔ Good R A B V x := by
  classical
  simp [localTile, ev, ev_anys, ev_alls, ev_imp, ev_hb, ev_vb, Good]
  constructor
  · rintro ⟨⟨t,ht⟩,p⟩
    obtain ⟨u,h,v⟩ := p t ht
    exact ⟨t, fun a => ⟨fun ha => by by_contra e; exact u a e ha,
      fun e => e ▸ ht⟩, h, v⟩
  · rintro ⟨t,ht,h,v⟩
    refine ⟨⟨t,(ht t).2 rfl⟩, fun a ha => ?_⟩
    rw [(ht a).1 ha]
    exact ⟨fun b e hb => e ((ht b).1 hb), h, v⟩

/-- 公式 (2)：内部最小固定点与外部最大固定点无变量依赖循环。 -/
def eventually (t : Fin k) : F (Fin k) := .mu 2 (.or (.atom t) (gd ver (.var 2)))
def psi : F (Fin k) :=
  .and core
    (.and (.nu 0 (.and (localTile A B) (.and (gb hor (.var 0)) (gb ver (.var 0)))))
      (.nu 1 (.and (eventually t₀) (gb ver (.var 1)))))

/-- 三个绑定体确为单调算子；内层 μ 体不依赖外层 ν 变量。 -/
theorem body_mono (V : Fin k → Set W) :
    Monotone (fun S => ev R V i (Function.update E 2 S) (.or (.atom t₀) (gd ver (.var 2)))) ∧
    Monotone (fun S => ev R V i (Function.update E 0 S)
      (.and (localTile A B) (.and (gb hor (.var 0)) (gb ver (.var 0))))) ∧
    Monotone (fun S => ev R V i (Function.update E 1 S) (.and (eventually t₀) (gb ver (.var 1)))) := by
  refine ⟨?_,?_,?_⟩ <;> intro S U h x hx
  · simp only [ev,mem_union,ev_vd,Function.update_self] at hx ⊢
    exact hx.elim Or.inl (fun ⟨y,hy,hs⟩ => Or.inr ⟨y,hy,h hs⟩)
  · simp only [ev,mem_inter_iff,ev_tile,ev_hb,ev_vb,Function.update_self] at hx ⊢
    exact ⟨hx.1, fun y hy => h (hx.2.1 y hy), fun y hy => h (hx.2.2 y hy)⟩
  · simp only [eventually,ev,mem_inter_iff,mem_sInter,mem_ofPred_eq,
      ev_vb,Function.update_self] at hx ⊢
    exact ⟨hx.1, fun y hy => h (hx.2 y hy)⟩

theorem ev_eventually (V : Fin k → Set W) (f : Func R) (x : Subtype (C R)) :
    x.1 ∈ ev R V i E (eventually t₀) ↔ ∃ n, (f.v^[n] x).1 ∈ V t₀ := by
  simp only [eventually, ev, mem_sInter, mem_ofPred_eq, subset_def, mem_union,
    ev_vd, Function.update_self]
  constructor
  · intro h
    let S : Set W := {y | ∀ c : C R y, ∃ n, (f.v^[n] ⟨y,c⟩).1 ∈ V t₀}
    apply h S
    intro y hy c
    rcases hy with h | ⟨z,hz,hs⟩
    · exact ⟨0,h⟩
    · obtain ⟨n, hn⟩ := hs (hz.choose_spec.2.2.2)
      have e := (f.hv ⟨y,c⟩ z).1 hz
      subst z
      exact ⟨n+1, by simpa [Function.iterate_succ_apply] using hn⟩
  · rintro ⟨n, hn⟩ S hs
    induction n generalizing x with
    | zero => exact hs _ (Or.inl hn)
    | succ n ih =>
      exact hs _ (Or.inr ⟨(f.v x).1, (f.hv x _).2 rfl,
        ih (f.v x) (by simpa [Function.iterate_succ_apply] using hn)⟩)

def Tiling : Prop := ∃ l : ℕ → ℕ → Fin k,
  (∀ m n, A (l m n) (l (m+1) n) = true ∧ B (l m n) (l m (n+1)) = true) ∧
    ∀ n, ∃ j, l 0 (n+j) = t₀

/-- 任意满足模型都抽取出复现磁砖铺砌，允许轨道有交叠。 -/
theorem extract (V : Fin k → Set W) (f : Func R) (s : W)
    (hs : s ∈ ev R V i E (psi A B t₀)) : Tiling A B t₀ := by
  classical
  simp only [psi, ev, mem_inter_iff, ev_c, mem_sUnion, mem_ofPred_eq, subset_def,
    ev_tile, ev_hb, ev_vb, Function.update_self] at hs
  obtain ⟨c,⟨S,hS,hs⟩, U,hU,hu⟩ := hs
  let x : Subtype (C R) := ⟨s,c⟩
  let g m n := f.h^[m] (f.v^[n] x)
  have gh m n : g (m+1) n = f.h (g m n) := by simp [g,Function.iterate_succ_apply']
  have gv m n : g m (n+1) = f.v (g m n) := by
    simpa [g,Function.iterate_succ_apply'] using (f.comm.iterate_left m) (f.v^[n] x)
  have hmem m n : (g m n).1 ∈ S := by
    induction m with
    | zero =>
      induction n with
      | zero => exact hs
      | succ n ih => rw [gv]; exact (hS _ ih).2.2 _ ((f.hv (g 0 n) _).2 rfl)
    | succ m ih => rw [gh]; exact (hS _ ih).2.1 _ ((f.hh (g m n) _).2 rfl)
  choose l hl using fun m n => (hS _ (hmem m n)).1
  have hrec n : (g 0 n).1 ∈ U := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [gv]; exact (hU _ ih).2 _ ((f.hv (g 0 n) _).2 rfl)
  refine ⟨l, fun m n => ⟨?_,?_⟩, fun n => ?_⟩
  · obtain ⟨u, hu, hp⟩ := (hl m n).2.1 _ ((f.hh (g m n) _).2 rfl)
    rw [← gh] at hp
    rwa [(hl (m+1) n).1 u |>.1 hp] at hu
  · obtain ⟨u, hu, hp⟩ := (hl m n).2.2 _ ((f.hv (g m n) _).2 rfl)
    rw [← gv] at hp
    rwa [(hl m (n+1)).1 u |>.1 hp] at hu
  · obtain ⟨j,hj⟩ := (ev_eventually R i (Function.update E 1 U) t₀ V f (g 0 n)).1
      (hU _ (hrec n)).1
    refine ⟨j, ((hl 0 (n+j)).1 t₀ |>.1 ?_).symm⟩
    simpa [g, Nat.add_comm n j,Function.iterate_add_apply] using hj

/-- 固定可数象限：0 为核心，1,2 为水平/竖直中介，3,5 为死叶，4 为一层标记。 -/
abbrev Grid := Fin 6 × ℕ × ℕ
def gridR (x y : Grid) : Prop :=
  match x.1.1 with
  | 0 => y = (1,x.2) ∨ y = (2,x.2)
  | 1 => y = (0,x.2.1+1,x.2.2) ∨ y = (3,x.2)
  | 2 => y = (0,x.2.1,x.2.2+1) ∨ y = (4,x.2)
  | 4 => y = (5,x.2)
  | _ => False

theorem grid_d (x : Grid) : D gridR x ↔ x.1 = 3 ∨ x.1 = 5 := by
  rcases x with ⟨r,m,n⟩
  fin_cases r <;> simp [D,gridR]

theorem grid_j (x : Grid) : J gridR x ↔ x.1 = 4 := by
  rcases x with ⟨r,m,n⟩
  fin_cases r
  · have h : ¬ J gridR (0,m,n) := fun h => by
      have e := (grid_d (1,m,n)).1 (h.2 (1,m,n) (Or.inl rfl))
      simp at e
    simpa using h
  · have h : ¬ J gridR (1,m,n) := fun h => by
      have e := (grid_d (0,m+1,n)).1 (h.2 (0,m+1,n) (Or.inl rfl))
      simp at e
    simpa using h
  · have h : ¬ J gridR (2,m,n) := fun h => by
      have e := (grid_d (0,m,n+1)).1 (h.2 (0,m,n+1) (Or.inl rfl))
      simp at e
    simpa using h
  all_goals simp [J,gridR,grid_d]

theorem grid_q (x : Grid) : Q gridR x ↔ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
  rcases x with ⟨r,m,n⟩
  fin_cases r <;> simp [Q,gridR,or_and_right,exists_or]

theorem grid_c (x : Grid) : C gridR x ↔ x.1 = 0 := by
  rcases x with ⟨r,m,n⟩
  fin_cases r <;> simp [C,grid_q,grid_d,grid_j,gridR,or_and_right,exists_or]
theorem grid_h (x : Grid) : H gridR x ↔ x.1 = 1 := by
  rcases x with ⟨r,m,n⟩
  fin_cases r <;> simp [H,grid_q,grid_d,grid_j,gridR,or_and_right,exists_or]
theorem grid_v (x : Grid) : Vt gridR x ↔ x.1 = 2 := by
  rcases x with ⟨r,m,n⟩
  fin_cases r <;> simp [Vt,grid_q,grid_d,grid_j,gridR,or_and_right,exists_or]

theorem grid_gh (m n : ℕ) (y : Grid) :
    G gridR (H gridR) (0,m,n) y ↔ y = (0,m+1,n) := by
  simp [G,grid_h,grid_c,gridR,or_and_right,exists_or]
  grind
theorem grid_gv (m n : ℕ) (y : Grid) :
    G gridR (Vt gridR) (0,m,n) y ↔ y = (0,m,n+1) := by
  simp [G,grid_v,grid_c,gridR,or_and_right,exists_or]
  grind

def gridF : Func gridR where
  h x := ⟨(0,x.1.2.1+1,x.1.2.2), (grid_c _).2 rfl⟩
  v x := ⟨(0,x.1.2.1,x.1.2.2+1), (grid_c _).2 rfl⟩
  hh := by
    rintro ⟨⟨r,m,n⟩,c⟩ y
    obtain rfl := (grid_c _).1 c
    exact grid_gh m n y
  hv := by
    rintro ⟨⟨r,m,n⟩,c⟩ y
    obtain rfl := (grid_c _).1 c
    exact grid_gv m n y
  comm := fun _ => rfl

theorem grid_iter (m n j : ℕ) :
    (gridF.v^[j] ⟨(0,m,n),(grid_c _).2 rfl⟩).1 = (0,m,n+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change (0, ((gridF.v^[j] _).1 : Grid).2.1, ((gridF.v^[j] _).1 : Grid).2.2+1) = _
    rw [ih]
    rfl

/-- 给定复现铺砌，固定象限实现原式两个最大固定点。 -/
theorem realize (h : Tiling A B t₀) :
    ∃ V : Fin k → Set Grid, (0,0,0) ∈ ev gridR V (0,0,0) (fun _ => ∅) (psi A B t₀) := by
  obtain ⟨l,hl,hr⟩ := h
  let V (t : Fin k) : Set Grid := {x | x.1 = 0 ∧ l x.2.1 x.2.2 = t}
  refine ⟨V, ?_⟩
  simp only [psi,ev,mem_inter_iff,ev_c,mem_sUnion,mem_ofPred_eq,subset_def,
    ev_tile,ev_hb,ev_vb,Function.update_self]
  refine ⟨(grid_c _).2 rfl, ⟨{x | x.1 = 0}, ?_, rfl⟩,
    ⟨{x | x.1 = 0 ∧ x.2.1 = 0}, ?_, rfl,rfl⟩⟩
  · rintro ⟨r,m,n⟩ h
    change r = 0 at h
    subst r
    refine ⟨⟨l m n, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro u
      simp [V,eq_comm]
    · intro y hy
      rw [grid_gh] at hy
      subst y
      exact ⟨l (m+1) n,(hl m n).1,rfl,rfl⟩
    · intro y hy
      rw [grid_gv] at hy
      subst y
      exact ⟨l m (n+1),(hl m n).2,rfl,rfl⟩
    · intro y hy
      rw [grid_gh] at hy
      subst y
      rfl
    · intro y hy
      rw [grid_gv] at hy
      subst y
      rfl
  · rintro ⟨r,m,n⟩ ⟨h,e⟩
    change r = 0 at h
    change m = 0 at e
    subst r m
    refine ⟨(ev_eventually gridR _ _ t₀ V gridF ⟨(0,0,n),(grid_c _).2 rfl⟩).2 ?_, ?_⟩
    · obtain ⟨j,hj⟩ := hr n
      exact ⟨j, by rw [grid_iter]; exact ⟨rfl,hj⟩⟩
    · intro y hy
      rw [grid_gv] at hy
      subst y
      exact ⟨rfl,rfl⟩

def Sat : Prop := ∃ (X : Type v) (r : X → X → Prop) (V : Fin k → Set X)
    (i s : X), Valid r ∧ s ∈ ev r V i (fun _ => ∅) (psi A B t₀)
def CountableSat : Prop := ∃ (X : Type) (_ : Countable X) (r : X → X → Prop)
    (V : Fin k → Set X) (i s : X), Valid r ∧ s ∈ ev r V i (fun _ => ∅) (psi A B t₀)

/-- 原文精确归约；无关于 Harel 复杂性定理的假设。 -/
theorem tiling_iff : Tiling A B t₀ ↔ Sat.{0} A B t₀ := by
  constructor
  · intro h
    obtain ⟨V,hs⟩ := realize A B t₀ h
    exact ⟨Grid, gridR, V, (0,0,0), (0,0,0), (valid_iff gridR).2 ⟨gridF⟩, hs⟩
  · rintro ⟨X,r,V,i,s,h,hs⟩
    obtain ⟨f⟩ := (valid_iff r).1 h
    exact extract r i _ A B t₀ V f s hs

theorem tiling_countable_iff : Tiling A B t₀ ↔ CountableSat A B t₀ := by
  constructor
  · intro h
    obtain ⟨V,hs⟩ := realize A B t₀ h
    exact ⟨Grid,inferInstance,gridR,V,(0,0,0),(0,0,0),(valid_iff gridR).2 ⟨gridF⟩,hs⟩
  · rintro ⟨X,_,r,V,i,s,h,hs⟩
    exact (tiling_iff A B t₀).2 ⟨X,r,V,i,s,h,hs⟩

end HT
