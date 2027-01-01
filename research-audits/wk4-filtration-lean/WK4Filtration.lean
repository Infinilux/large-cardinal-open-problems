module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Choose
@[expose] public section

/-! # wK4 的统一可定义过滤
按纸稿以临界集 Q 的有限簇剖面取得统一比较公式。 -/
namespace WK4Filtration
variable {W A : Type}
abbrev Rel (W : Type) := W → W → Prop
def weak (R : Rel W) := ∀ x y z, R x y → R y z → x = z ∨ R x z
abbrev rt (R : Rel W) (x y : W) := x = y ∨ R x y
abbrev cl (R : Rel W) (x y : W) := rt R x y ∧ rt R y x
abbrev st (R : Rel W) (x y : W) := rt R x y ∧ ¬ rt R y x
theorem rt_trans {R : Rel W} (h : weak R) {x y z : W} :
    rt R x y → rt R y z → rt R x z := by
  rintro (rfl|e) f; exact f
  rcases f with rfl|f; exact Or.inr e
  exact h _ _ _ e f
private theorem cl_eq {R : Rel W} (h : weak R) {x y : W} (c : cl R x y) (z : W) :
    cl R x z ↔ cl R y z :=
  ⟨fun d => ⟨rt_trans h c.2 d.1,rt_trans h d.2 c.1⟩,
    fun d => ⟨rt_trans h c.1 d.1,rt_trans h d.2 c.2⟩⟩
private theorem st_eq {R : Rel W} (h : weak R) {x y : W} (c : cl R x y) (z : W) :
    st R x z ↔ st R y z :=
  ⟨fun d => ⟨rt_trans h c.2 d.1,fun e => d.2 (rt_trans h e c.2)⟩,
    fun d => ⟨rt_trans h c.1 d.1,fun e => d.2 (rt_trans h e c.1)⟩⟩
private theorem st_left {R : Rel W} (h : weak R) {x y z : W} (e : st R x y)
    (f : rt R y z) : st R x z := ⟨rt_trans h e.1 f,fun g => e.2 (rt_trans h f g)⟩
private theorem st_edge {R : Rel W} {x y : W} (h : st R x y) : R x y := by
  rcases h.1 with rfl|e; exact False.elim (h.2 (Or.inl rfl))
  exact e

inductive F (A : Type) where
  | bot | var : A → F A | neg : F A → F A
  | conj : F A → F A → F A | dia : F A → F A
  deriving DecidableEq
structure Model (A : Type) where
  W : Type
  R : Rel W
  wk : weak R
  v : A → W → Prop
def sat (M : Model A) (x : M.W) : F A → Prop
  | .bot => False | .var a => M.v a x | .neg p => ¬ sat M x p
  | .conj p q => sat M x p ∧ sat M x q | .dia p => ∃ y, M.R x y ∧ sat M y p

def bd (R : Rel W) : ℕ → W → Prop
  | 0,x => ∀ y, ¬ st R x y
  | n+1,x => ∀ y, st R x y → bd R n y
private theorem bd_cl {R : Rel W} (h : weak R) {x y : W} (c : cl R x y) (n : ℕ) :
    bd R n x ↔ bd R n y := by cases n <;> simp only [bd,st_eq h c]
-- 局部类型包括原子真值及自环，簇中各类型的出现次数只需区分 0、1、≥2。
abbrev Label (A : Type) := Set A × Set Unit
abbrev Data (A : Type) := Set (Label A) × Set (Label A)
def label (M : Model A) (x : M.W) : Label A := ({p | M.v p x},{_u : Unit | M.R x x})
def data (M : Model A) (x : M.W) : Data A :=
  ({t | ∃ y, cl M.R x y ∧ label M y = t},
   {t | ∃ y z, cl M.R x y ∧ cl M.R x z ∧ y ≠ z ∧ label M y = t ∧ label M z = t})
def Prof (A : Type) : ℕ → Type
  | 0 => Label A × Data A
  | n+1 => (Label A × Data A) × Set (Prof A n)
def profile (M : Model A) : (n : ℕ) → M.W → Prof A n
  | 0,x => (label M x,data M x)
  | n+1,x => ((label M x,data M x),{t | ∃ y, st M.R x y ∧ profile M n y = t})
private theorem prof_finite [Finite A] (n : ℕ) : Finite (Prof A n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite (Label A × Data A))
  | succ n ih => exact inferInstanceAs (Finite ((Label A × Data A) × Set (Prof A n)))
private theorem prof_loc {M N : Model A} {x : M.W} {y : N.W} {n : ℕ}
    (h : profile M n x = profile N n y) : label M x = label N y ∧ data M x = data N y := by
  cases n with
  | zero => exact Prod.mk.inj h
  | succ n => exact Prod.mk.inj (Prod.mk.inj h).1
private theorem data_cl {M : Model A} {x z : M.W} (c : cl M.R x z) :
    data M x = data M z := by simp only [data,cl_eq M.wk c]
private theorem cl_match {M N : Model A} {x z : M.W} {y : N.W}
    (hl : label M x = label N y) (hd : data M x = data N y)
    (e : M.R x z) (c : cl M.R x z) :
    ∃ w, N.R y w ∧ cl N.R y w ∧ label M z = label N w := by
  have t : label M z ∈ (data M x).1 := ⟨z,c,rfl⟩
  rw [hd] at t
  obtain ⟨w,d,h⟩ := t
  rcases d.1 with dz|f
  · subst w
    by_cases loop : N.R y y
    · exact ⟨y,loop,d,h.symm⟩
    have loop' : ¬ M.R x x := by
      intro f
      exact loop (show () ∈ (label N y).2 by rw [←hl]; exact f)
    have hne : x ≠ z := fun k => loop' (k ▸ e)
    have u : label M z ∈ (data M x).2 :=
      ⟨x,z,⟨Or.inl rfl,Or.inl rfl⟩,c,hne,hl.trans h,rfl⟩
    rw [hd] at u
    obtain ⟨w₁,w₂,d₁,d₂,ne,h₁,h₂⟩ := u
    by_cases eq : y = w₁
    · have ne' : y ≠ w₂ := fun e => ne (eq.symm.trans e)
      exact ⟨w₂,d₂.1.resolve_left ne',d₂,h₂.symm⟩
    · exact ⟨w₁,d₁.1.resolve_left eq,d₁,h₁.symm⟩
  · exact ⟨w,f,d,h.symm⟩

-- 同一剖面的内部后继保留整层剖面，严格后继将层数减一。
private theorem prof_match {M N : Model A} {n : ℕ} {x z : M.W} {y : N.W}
    (b : bd M.R n x) (b' : bd N.R n y) (h : profile M n x = profile N n y)
    (e : M.R x z) : ∃ w, N.R y w ∧
    ((bd M.R n z ∧ bd N.R n w ∧ profile M n z = profile N n w) ∨
      ∃ k < n, bd M.R k z ∧ bd N.R k w ∧ profile M k z = profile N k w) := by
  obtain ⟨hl,hd⟩ := prof_loc h
  by_cases rev : rt M.R z x
  · have c : cl M.R x z := ⟨Or.inr e,rev⟩
    obtain ⟨w,f,d,t⟩ := cl_match hl hd e c
    have hloc : data M z = data N w := (data_cl c).symm.trans (hd.trans (data_cl d))
    have hz : profile M n z = profile N n w := by
      cases n with
      | zero => exact Prod.ext t hloc
      | succ n =>
        have hh : (profile M (n+1) x).2 = (profile N (n+1) y).2 := congrArg Prod.snd h
        exact Prod.ext (Prod.ext t hloc) (by
          simpa only [profile,st_eq M.wk c,st_eq N.wk d] using hh)
    exact ⟨w,f,Or.inl ⟨(bd_cl M.wk c n).mp b,(bd_cl N.wk d n).mp b',hz⟩⟩
  · have stz : st M.R x z := ⟨Or.inr e,rev⟩
    cases n with
    | zero => exact (b z stz).elim
    | succ n =>
      have t : profile M n z ∈ (profile M (n+1) x).2 := ⟨z,stz,rfl⟩
      rw [h] at t
      obtain ⟨w,k,r⟩ := t
      exact ⟨w,st_edge k,Or.inr ⟨n,Nat.lt_succ_self n,b z stz,b' w k,r.symm⟩⟩

theorem prof_sat (n : ℕ) {M N : Model A} {x : M.W} {y : N.W}
    (b : bd M.R n x) (c : bd N.R n y) (h : profile M n x = profile N n y) (f : F A) :
    sat M x f ↔ sat N y f := by
  induction n using Nat.strong_induction_on generalizing M N x y f with
  | ind n outer =>
    induction f generalizing M N x y with
    | bot => exact Iff.rfl
    | var a =>
      have e := congrArg Prod.fst (prof_loc h).1
      change a ∈ (label M x).1 ↔ a ∈ (label N y).1
      rw [e]
    | neg f ih => exact not_congr (ih b c h)
    | conj f g ih jh => exact and_congr (ih b c h) (jh b c h)
    | dia f ih =>
      have go {M N : Model A} {x : M.W} {y : N.W} (b : bd M.R n x) (c : bd N.R n y)
          (h : profile M n x = profile N n y) : sat M x (.dia f) → sat N y (.dia f) := by
        rintro ⟨z,e,hz⟩
        obtain ⟨w,g,k⟩ := prof_match b c h e
        refine ⟨w,g,?_⟩
        rcases k with ⟨bz,cw,eq⟩ | ⟨k,lt,bz,cw,eq⟩
        · exact (ih bz cw eq).mp hz
        · exact (outer k lt bz cw eq f).mp hz
      exact ⟨go b c h,go c b h.symm⟩

-- 剖面值只取有限多种。每对不同的可实现完整理论选一个区分公式。
private abbrev Pt (A : Type) (n : ℕ) := {p : Σ M : Model A,M.W // bd p.1.R n p.2}
theorem finite_tests [Finite A] (n : ℕ) : ∃ T : Finset (F A), ∀ (M N : Model A)
    (x : M.W) (y : N.W), bd M.R n x → bd N.R n y →
    (∀ f ∈ T, sat M x f ↔ sat N y f) → ∀ f, sat M x f ↔ sat N y f := by
  classical
  let p (x : Pt A n) := profile x.1.1 n x.1.2
  let t (x : Pt A n) : Set (F A) := {f | sat x.1.1 x.1.2 f}
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff (f := p) t).mp
    (fun u v e => Set.ext fun f => prof_sat n u.2 v.2 e f)
  have := prof_finite (A := A) n
  have hf : (Set.range t).Finite := (Set.finite_range g).subset (by
    rintro _ ⟨u,rfl⟩; exact ⟨p u,(congrFun hg u).symm⟩)
  have sep (a b : Set (F A)) : ∃ f, a ≠ b → ¬ (f ∈ a ↔ f ∈ b) := by
    by_cases e : a = b
    · exact ⟨.bot,fun h => (h e).elim⟩
    · by_contra! h; exact e (Set.ext fun f => (h f).2)
  choose s hs using sep
  let T := (hf.toFinset.product hf.toFinset).image fun v => s v.1 v.2
  refine ⟨T,fun M N x y b c he f => ?_⟩
  let u : Pt A n := ⟨⟨M,x⟩,b⟩
  let v : Pt A n := ⟨⟨N,y⟩,c⟩
  have e : t u = t v := by
    by_contra ne
    apply hs (t u) (t v) ne
    exact he _ (Finset.mem_image.mpr ⟨(t u,t v),Finset.mem_product.mpr
      ⟨hf.mem_toFinset.mpr ⟨u,rfl⟩,hf.mem_toFinset.mpr ⟨v,rfl⟩⟩,rfl⟩)
  exact Set.ext_iff.mp e f

abbrev Form := F ℕ
def subs [DecidableEq A] (f : F A) : Finset (F A) := match f with
  | .bot | .var _ => {f}
  | .neg p | .dia p => insert f (subs p)
  | .conj p q => insert f (subs p ∪ subs q)
@[simp] theorem subs_self [DecidableEq A] (f : F A) : f ∈ subs f := by cases f <;> simp [subs]
private theorem subs_sub [DecidableEq A] {f g : F A} (h : g ∈ subs f) : subs g ⊆ subs f := by
  intro w hw
  induction f with
  | bot | var _ =>
    have e := Finset.mem_singleton.mp h; subst g; exact hw
  | neg p ih | dia p ih =>
    rcases Finset.mem_insert.mp h with rfl|e
    · exact hw
    · exact Finset.mem_insert_of_mem (ih e)
  | conj p q ih jh =>
    rcases Finset.mem_insert.mp h with rfl|e
    · exact hw
    · rcases Finset.mem_union.mp e with e|e
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih e))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (jh e))
def closed (Γ : Finset Form) := ∀ f ∈ Γ, subs f ⊆ Γ
def f_or (p q : F A) : F A := .neg (.conj (.neg p) (.neg q))
def f_star (p : F A) : F A := f_or p (.dia p)
def f_B (p : F A) : F A := .conj p (.neg (.dia p))
def f_E (p : F A) : F A := .neg (f_star (.conj p (.dia p)))
private theorem sat_or (M : Model A) (x : M.W) (p q : F A) :
    sat M x (f_or p q) ↔ sat M x p ∨ sat M x q := by
  classical
  change ¬ (¬ sat M x p ∧ ¬ sat M x q) ↔ sat M x p ∨ sat M x q
  grind
private theorem sat_star (M : Model A) (x : M.W) (p : F A) :
    sat M x (f_star p) ↔ ∃ y, rt M.R x y ∧ sat M y p := by
  rw [f_star,sat_or]; constructor
  · rintro (e|⟨y,e,h⟩); exact ⟨x,Or.inl rfl,e⟩; exact ⟨y,Or.inr e,h⟩
  · rintro ⟨_,(rfl|e),h⟩; exact Or.inl h; exact Or.inr ⟨_,e,h⟩
private theorem sat_E (M : Model A) (x : M.W) (p : F A) :
    sat M x (f_E p) ↔ ∀ y, rt M.R x y → sat M y p → ¬ sat M y (.dia p) := by
  simp only [f_E,sat.eq_3,sat.eq_4,sat_star,not_exists,not_and]

def operands (Γ : Finset Form) : Finset Form :=
  Γ.biUnion fun f => match f with | .dia p => {p} | _ => ∅
private theorem mem_operands {Γ : Finset Form} {p : Form} :
    p ∈ operands Γ ↔ F.dia p ∈ Γ := by
  simp only [operands,Finset.mem_biUnion]
  refine ⟨?_,fun h => ⟨.dia p,h,by simp⟩⟩
  rintro ⟨f,h,e⟩; cases f <;> simp_all
def disjs (l : List (F A)) : F A := l.foldr f_or .bot
private theorem sat_disjs (M : Model A) (x : M.W) (l : List (F A)) :
    sat M x (disjs l) ↔ ∃ p ∈ l, sat M x p := by
  induction l with
  | nil => simp [disjs,sat]
  | cons p l ih => change sat M x (f_or p (disjs l)) ↔ _; simp [sat_or,ih]
noncomputable section
def f_Q (Γ : Finset Form) : Form := disjs ((operands Γ).toList.map f_B)
private theorem sat_Q (M : Model ℕ) (Γ : Finset Form) (x : M.W) :
    sat M x (f_Q Γ) ↔ ∃ p ∈ operands Γ, sat M x (f_B p) := by
  simp only [f_Q,sat_disjs,List.mem_map,Finset.mem_toList]; grind
def base (Γ : Finset Form) := Γ ∪ subs (f_Q Γ) ∪ (operands Γ).biUnion (fun p => subs (f_E p))
private theorem base_cl {Γ : Finset Form} (h : closed Γ) : closed (base Γ) := by
  intro f hf g hg
  simp only [base,Finset.mem_union,Finset.mem_biUnion] at hf ⊢
  rcases hf with ((e|e)|⟨p,e,k⟩)
  · exact Or.inl (Or.inl (h _ e hg))
  · exact Or.inl (Or.inr (subs_sub e hg))
  · exact Or.inr ⟨p,e,subs_sub k hg⟩

-- 对 Q 的限制模型，以原始基础公式为有限辅助字母。
abbrev Aux (Γ : Finset Form) := {f // f ∈ base Γ}
abbrev restrict (M : Model ℕ) (Γ : Finset Form) : Model (Aux Γ) where
  W := {x : M.W // sat M x (f_Q Γ)}
  R x y := M.R x y
  wk x y z e f := (M.wk x y z e f).imp Subtype.ext id
  v p x := sat M x p
def translate (Γ : Finset Form) : F (Aux Γ) → Form
  | .bot => .bot | .var a => a | .neg p => .neg (translate Γ p)
  | .conj p q => .conj (translate Γ p) (translate Γ q)
  | .dia p => .dia (.conj (f_Q Γ) (translate Γ p))
private theorem sat_translate (M : Model ℕ) (Γ : Finset Form) (x : (restrict M Γ).W) (p : F (Aux Γ)) :
    sat (restrict M Γ) x p ↔ sat M x (translate Γ p) := by
  induction p generalizing x with
  | dia p ih =>
    constructor
    · rintro ⟨y,e,h⟩; exact ⟨y,e,y.property,(ih y).mp h⟩
    · rintro ⟨y,e,h,k⟩; exact ⟨⟨y,h⟩,e,(ih ⟨y,h⟩).mpr k⟩
  | bot | var _ => rfl
  | neg p ih => exact not_congr (ih x)
  | conj p q ih jh => exact and_congr (ih x) (jh x)
private theorem restrict_st {M : Model ℕ} {Γ : Finset Form} {x y : (restrict M Γ).W} :
    st (restrict M Γ).R x y ↔ st M.R (x : M.W) (y : M.W) := by
  simp only [st,rt,restrict,Subtype.ext_iff]
private theorem restrict_bd (M : Model ℕ) (Γ : Finset Form) (x : (restrict M Γ).W) :
    bd (restrict M Γ).R (Nat.card {p // p ∈ operands Γ}) x := by
  let av (x : (restrict M Γ).W) : Set {p // p ∈ operands Γ} :=
    {p | ∃ y, rt M.R (x : M.W) y ∧ sat M y (f_B p)}
  have dec {x y : (restrict M Γ).W} (e : st (restrict M Γ).R x y) : (av y).ncard < (av x).ncard := by
    have k := restrict_st.mp e
    obtain ⟨p,h,hp⟩ := (sat_Q M Γ x).mp x.property
    apply Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨?_,⟨p,h⟩,?_,?_⟩)
    · rintro q ⟨z,r,hz⟩; exact ⟨z,rt_trans M.wk k.1 r,hz⟩
    · exact ⟨x,Or.inl rfl,hp⟩
    · rintro ⟨z,r,hz⟩
      exact hp.2 ⟨z,st_edge (st_left M.wk k r),hz.1⟩
  have b (n : ℕ) (x : (restrict M Γ).W) (h : (av x).ncard ≤ n) : bd (restrict M Γ).R n x := by
    induction n generalizing x with
    | zero => intro y e; exact (Nat.not_lt_zero _ (lt_of_lt_of_le (dec e) h))
    | succ n ih => intro y e; exact ih y (Nat.lt_succ_iff.mp (lt_of_lt_of_le (dec e) h))
  exact b _ x (Set.ncard_le_card _)

def sign {Γ : Finset Form} (T U : Finset (F (Aux Γ))) : F (Aux Γ) :=
  (T.toList.map fun f => if f ∈ U then f else .neg f).foldr F.conj (.neg .bot)
private theorem sat_sign {Γ : Finset Form} (M : Model (Aux Γ)) (x : M.W) (T U : Finset (F (Aux Γ))) :
    sat M x (sign T U) ↔ ∀ f ∈ T, (sat M x f ↔ f ∈ U) := by
  classical
  have h (l : List (F (Aux Γ))) : sat M x ((l.map fun f => if f ∈ U then f else .neg f).foldr
      F.conj (.neg .bot)) ↔ ∀ f ∈ l, (sat M x f ↔ f ∈ U) := by
    induction l with
    | nil => simp [sat]
    | cons f l ih =>
      simp only [List.map_cons,List.foldr_cons,sat.eq_4,ih,List.forall_mem_cons]
      by_cases e : f ∈ U <;> simp [e,sat]
  simpa only [sign,Finset.mem_toList] using h T.toList
def master (Γ : Finset Form) (T U : Finset (F (Aux Γ))) :=
  f_star (.conj (f_Q Γ) (translate Γ (sign T U)))
def delta (Γ : Finset Form) (T : Finset (F (Aux Γ))) :=
  base Γ ∪ T.powerset.biUnion (fun U => subs (master Γ T U))
private theorem delta_cl {Γ : Finset Form} (h : closed Γ) (T : Finset (F (Aux Γ))) :
    closed (delta Γ T) := by
  intro p hp q hq
  simp only [delta,Finset.mem_union,Finset.mem_biUnion] at hp ⊢
  exact hp.imp (fun h' => base_cl h _ h' hq) (fun ⟨U,e,k⟩ => ⟨U,e,subs_sub k hq⟩)

def agree (M : Model ℕ) (D : Finset Form) (x y : M.W) := ∀ p ∈ D, sat M x p ↔ sat M y p
private theorem sub_neg {M : Model ℕ} {x y : M.W} {p : Form}
    (h : agree M (subs p) x y) : agree M (subs (.neg p)) x y := by
  intro q hq; rcases Finset.mem_insert.mp hq with rfl|e
  · exact not_congr (h _ (subs_self _))
  · exact h q e
private theorem sub_conj {M : Model ℕ} {x y : M.W} {p q : Form}
    (h : agree M (subs p) x y) (k : agree M (subs q) x y) : agree M (subs (.conj p q)) x y := by
  intro r hr; rcases Finset.mem_insert.mp hr with rfl|e
  · exact and_congr (h _ (subs_self _)) (k _ (subs_self _))
  · exact (Finset.mem_union.mp e).elim (h r) (k r)
private theorem agree_aux {Γ : Finset Form} (hc : closed Γ) (M : Model ℕ)
    (x y : (restrict M Γ).W) (T : Finset (F (Aux Γ)))
    (h : ∀ p, sat (restrict M Γ) x p ↔ sat (restrict M Γ) y p) :
    agree M (delta Γ T) x y := by
  have b : agree M (base Γ) x y := fun p hp => h (.var ⟨p,hp⟩)
  have q : agree M (subs (f_Q Γ)) x y := fun p e => b p (by simp [base,e])
  have tr (p) : agree M (subs (translate Γ p)) x y := by
    induction p with
    | bot => intro f hf; have e := Finset.mem_singleton.mp hf; subst f; rfl
    | var p => exact fun f hf => b f (base_cl hc _ p.property hf)
    | neg p ih => exact sub_neg ih
    | conj p r ih jh => exact sub_conj ih jh
    | dia p ih =>
      intro f hf; rcases Finset.mem_insert.mp hf with rfl|e
      · exact (sat_translate M Γ x (.dia p)).symm.trans
          ((h (.dia p)).trans (sat_translate M Γ y (.dia p)))
      · exact sub_conj q ih f e
  intro f hf; rcases Finset.mem_union.mp hf with e|e
  · exact b f e
  · obtain ⟨U,_,e⟩ := Finset.mem_biUnion.mp e
    exact sub_neg (sub_conj (sub_neg (sub_conj q (tr (sign T U))))
      (sub_neg (tr (.dia (sign T U))))) f e

abbrev Cls (M : Model ℕ) (D : Finset Form) :=
  Set.range (fun x : M.W => {p : {p // p ∈ D} | sat M x p})
def tag (M : Model ℕ) (D : Finset Form) (x : M.W) : Cls M D := ⟨_,x,rfl⟩
private theorem tag_eq {M : Model ℕ} {D : Finset Form} {x y : M.W} :
    tag M D x = tag M D y ↔ agree M D x y := by
  rw [Subtype.ext_iff]; exact ⟨fun e p hp => Set.ext_iff.mp e ⟨p,hp⟩,
    fun h => Set.ext fun p => h p p.property⟩
def qS (M : Model ℕ) (D : Finset Form) (a b : Cls M D) :=
  ∃ x y, tag M D x = a ∧ tag M D y = b ∧ M.R x y
abbrev path (M : Model ℕ) (D : Finset Form) := Relation.ReflTransGen (qS M D)
def qR (M : Model ℕ) (D : Finset Form) (a b : Cls M D) := qS M D a b ∨ (a ≠ b ∧ path M D a b)
private theorem qwk (M : Model ℕ) (D : Finset Form) : weak (qR M D) := by
  intro a b c e f
  by_cases h : a = c; exact Or.inl h
  exact Or.inr (Or.inr ⟨h,(e.elim Relation.ReflTransGen.single And.right).trans
    (f.elim Relation.ReflTransGen.single And.right)⟩)

-- 商路径上的反向传播；正向传播对命题的否定应用同一引理。
private theorem propagate {M : Model ℕ} {D : Finset Form} (P : M.W → Prop)
    (inv : ∀ x y, tag M D x = tag M D y → (P x ↔ P y))
    (mono : ∀ x y, M.R x y → P y → P x)
    {x y : M.W} (e : path M D (tag M D x) (tag M D y)) : P y → P x := by
  let C (a : Cls M D) := ∃ x, tag M D x = a ∧ P x
  have step {a b} (e : path M D a b) : C b → C a := by
    induction e with
    | refl => exact id
    | tail _ e ih =>
      rintro ⟨z,hz,h⟩; obtain ⟨u,v,hu,hv,r⟩ := e
      exact ih ⟨u,hu,mono u v r ((inv z v (hz.trans hv.symm)).mp h)⟩
  intro h
  obtain ⟨z,hz,hp⟩ := step e ⟨y,rfl,h⟩
  exact (inv z x hz).mp hp

/-- 关键上界：弱传递闭包不会创造对 Γ 中菱形公式的新见证。 -/
private theorem upper {Γ : Finset Form} (hc : closed Γ) (M : Model ℕ)
    (T : Finset (F (Aux Γ))) (test : ∀ x y : (restrict M Γ).W,
      (∀ f ∈ T, sat (restrict M Γ) x f ↔ sat (restrict M Γ) y f) → ∀ f,
        sat (restrict M Γ) x f ↔ sat (restrict M Γ) y f)
    {x y} {p : Form} (hp : p ∈ operands Γ)
    (e : qR M (delta Γ T) (tag M (delta Γ T) x) (tag M (delta Γ T) y))
    (hy : sat M y p) : sat M x (.dia p) := by
  classical
  have sub : Γ ⊆ delta Γ T := fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
  have hd := mem_operands.mp hp
  have hb : p ∈ delta Γ T := sub (hc _ hd (by simp [subs]))
  have ag {f} (hf : f ∈ delta Γ T) {a b} (e : tag M (delta Γ T) a = tag M (delta Γ T) b) :=
    tag_eq.mp e f hf
  rcases e with ⟨a,b,ha,hb',r⟩|⟨ne,path⟩
  · exact (ag (sub hd) ha).mp ⟨b,r,(ag hb hb').mpr hy⟩
  by_contra h
  have back (f : Form) (inv : ∀ a b, tag M (delta Γ T) a = tag M (delta Γ T) b →
      (sat M a (f_star f) ↔ sat M b (f_star f))) :=
    propagate (fun z => sat M z (f_star f)) inv (fun a b e k =>
      (sat_star M a f).mpr (by
        obtain ⟨c,h,k⟩ := (sat_star M b f).mp k
        exact ⟨c,rt_trans M.wk (Or.inr e) h,k⟩)) path
  have hx := (sat_star M x p).mp (back p (fun a b e => by
    simp only [f_star,sat_or]; exact or_congr (ag hb e) (ag (sub hd) e))
    ((sat_star M y p).mpr ⟨y,Or.inl rfl,hy⟩))
  have uniq (z : M.W) (e : rt M.R x z) (hz : sat M z p) : z = x :=
    e.elim Eq.symm (fun r => (h ⟨z,r,hz⟩).elim)
  obtain ⟨z,r,hz⟩ := hx
  have eqz := uniq z r hz
  subst z
  have xQ := (sat_Q M Γ x).mpr ⟨p,hp,hz,h⟩
  have xE := (sat_E M x p).mpr (fun z e hz' => by rw [uniq z e hz']; exact h)
  have E_mem : f_E p ∈ delta Γ T := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,subs_self _⟩))
  have yE : sat M y (f_E p) := by
    by_contra k
    exact (propagate (fun z => ¬ sat M z (f_E p)) (fun a b e => not_congr (ag E_mem e))
      (fun a b e k h => k ((sat_E M b p).mpr fun z f => (sat_E M a p).mp h z (rt_trans M.wk (Or.inr e) f))) path k) xE
  have yQ := (sat_Q M Γ y).mpr ⟨p,hp,hy,(sat_E M y p).mp yE y (Or.inl rfl) hy⟩
  let U := T.filter (sat (restrict M Γ) ⟨y,yQ⟩)
  have hm : master Γ T U ∈ delta Γ T := by
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U,Finset.mem_powerset.mpr (Finset.filter_subset _ _),subs_self _⟩)
  have s := (sat_sign (restrict M Γ) ⟨y,yQ⟩ T U).mpr (by intro f hf; simp [U,hf])
  obtain ⟨w,r,hw,ht⟩ := (sat_star M x _).mp (back _ (fun a b e => ag hm e)
    ((sat_star M y _).mpr ⟨y,Or.inl rfl,yQ,(sat_translate M Γ ⟨y,yQ⟩ _).mp s⟩))
  have eq := test ⟨w,hw⟩ ⟨y,yQ⟩ (fun f hf =>
    ((sat_sign (restrict M Γ) ⟨w,hw⟩ T U).mp ((sat_translate M Γ ⟨w,hw⟩ _).mpr ht) f hf).trans
      ((sat_sign (restrict M Γ) ⟨y,yQ⟩ T U).mp s f hf).symm)
  have wp : sat M w p := (eq (.var ⟨p,Finset.mem_union_left _ (Finset.mem_union_left _ (hc _ hd (by simp [subs])))⟩)).mpr hy
  exact ne (by rw [←uniq w r wp]; exact tag_eq.mpr (agree_aux hc M ⟨w,hw⟩ ⟨y,yQ⟩ T eq))

/-- 每个有限子公式闭集有一套统一有限比较式；过滤为弱传递并保持 Γ 的真值。 -/
theorem uniform_filtration (Γ : Finset Form) (hc : closed Γ) :
    ∃ D : Finset Form, Γ ⊆ D ∧ closed D ∧ ∀ M : Model ℕ, ∃ N : Model ℕ,
      Finite N.W ∧ ∃ e : M.W → N.W, Function.Surjective e ∧
      (∀ x y, e x = e y ↔ agree M D x y) ∧ (∀ x y,M.R x y → N.R (e x) (e y)) ∧
      (∀ x y p, F.dia p ∈ Γ → N.R (e x) (e y) → sat M y p → sat M x (.dia p)) ∧
      ∀ x p, p ∈ Γ → (sat M x p ↔ sat N (e x) p) := by
  obtain ⟨T,hT⟩ := finite_tests (A := Aux Γ) (Nat.card {p // p ∈ operands Γ})
  let D := delta Γ T
  refine ⟨D,fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp)),
    delta_cl hc T,fun M => ?_⟩
  let N : Model ℕ := ⟨Cls M D,qR M D,qwk M D,fun a c => ∃ x,tag M D x=c ∧ M.v a x⟩
  refine ⟨N,inferInstanceAs (Finite (Cls M D)),tag M D,fun ⟨c,x,h⟩ => ⟨x,Subtype.ext h⟩,
    fun _ _ => tag_eq,fun x y h => Or.inl ⟨x,y,rfl,rfl,h⟩,?_,?_⟩
  · intro x y p hp
    exact upper hc M T (fun a b h => hT _ _ a b (restrict_bd M Γ a) (restrict_bd M Γ b) h)
      (mem_operands.mpr hp)
  intro x p hp
  induction p generalizing x with
  | bot => rfl
  | var a =>
    exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨z,e,h⟩ => (tag_eq.mp e _ (by simp [D,delta,base,hp])).mp h⟩
  | neg p ih => exact not_congr (ih x (hc _ hp (by simp [subs])))
  | conj p q ih jh => exact and_congr (ih x (hc _ hp (by simp [subs]))) (jh x (hc _ hp (by simp [subs])))
  | dia p ih =>
    have ph : p ∈ Γ := hc _ hp (by simp [subs])
    constructor
    · rintro ⟨y,r,h⟩; exact ⟨tag M D y,Or.inl ⟨x,y,rfl,rfl,r⟩,(ih y ph).mp h⟩
    · rintro ⟨⟨c,y,he⟩,r,h⟩
      have eq : tag M D y = (⟨c,y,he⟩ : Cls M D) := Subtype.ext he
      rw [← eq] at r h
      exact upper hc M T (fun a b h => hT _ _ a b (restrict_bd M Γ a) (restrict_bd M Γ b) h)
        (mem_operands.mpr hp) r ((ih y ph).mpr h)
end
end WK4Filtration
