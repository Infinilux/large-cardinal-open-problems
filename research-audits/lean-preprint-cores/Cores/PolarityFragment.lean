import Std

/-! Ding–Holliday–Zhang §6：极性敏感的无界深度片段上 T 与 S5 一致。 -/
namespace PF
universe u v
variable {A : Type u} {X : Type v}

inductive F (A : Type u) where
  | lit : Nat → Bool → F A
  | conj : F A → F A → F A
  | disj : F A → F A → F A
  | box : A → F A → F A
  | dia : A → F A → F A

def names : F A → List A
  | .lit .. => []
  | .conj p q | .disj p q => names p ++ names q
  | .box a p | .dia a p => a :: names p

def nr : F A → Prop
  | .lit .. => True
  | .conj p q | .disj p q => nr p ∧ nr q
  | .box a p | .dia a p => a ∉ names p ∧ nr p

/-- D 为混合极性的主体；其余主体只用指定的一种极性。 -/
def good (D P : A → Prop) : F A → Prop
  | .lit .. => True
  | .conj p q | .disj p q => good D P p ∧ good D P q
  | .box a p => ((D a ∧ a ∉ names p) ∨ (¬D a ∧ P a)) ∧ good D P p
  | .dia a p => ((D a ∧ a ∉ names p) ∨ (¬D a ∧ ¬P a)) ∧ good D P p

def ev (R : A → X → X → Prop) (V : Nat → X → Prop) : F A → X → Prop
  | .lit i true, x => V i x
  | .lit i false, x => ¬ V i x
  | .conj p q, x => ev R V p x ∧ ev R V q x
  | .disj p q, x => ev R V p x ∨ ev R V q x
  | .box a p, x => ∀ y, R a x y → ev R V p y
  | .dia a p, x => ∃ y, R a x y ∧ ev R V p y

def eqcl (r : X → X → Prop) (x y : X) : Prop :=
  ∀ s : X → X → Prop, Equivalence s → (∀ a b, r a b → s a b) → s x y

theorem eqcl_eqv (r : X → X → Prop) : Equivalence (eqcl r) where
  refl x := fun _ h _ => h.refl x
  symm h := fun s hs hr => hs.symm (h s hs hr)
  trans h k := fun s hs hr => hs.trans (h s hs hr) (k s hs hr)

def modR (D P : A → Prop) (R : A → X → X → Prop) (a : A) (x y : X) : Prop :=
  (D a ∧ R a x y) ∨ (¬D a ∧ P a ∧ eqcl (R a) x y) ∨ (¬D a ∧ ¬P a ∧ x = y)

theorem mod_ref (D P : A → Prop) (R : A → X → X → Prop)
    (hr : ∀ a x,R a x x) : ∀ a x,modR D P R a x x := by
  intro a x
  by_cases d : D a
  · exact .inl ⟨d,hr a x⟩
  by_cases p : P a
  · exact .inr (.inl ⟨d,p,(eqcl_eqv _).refl x⟩)
  · exact .inr (.inr ⟨d,p,rfl⟩)

theorem mod_eqv {D P : A → Prop} {R : A → X → X → Prop} {a : A}
    (h : ¬ D a) : Equivalence (modR D P R a) := by
  by_cases p : P a
  · have e : modR D P R a = eqcl (R a) := by
      funext x y; apply propext; simp [modR,h,p]
    rw [e]; exact eqcl_eqv _
  · have e : modR D P R a = Eq := by
      funext x y; apply propext; simp [modR,h,p]
    rw [e]; exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

/-- 极性单一的关系扩张或收缩，只能使整个公式更难满足。 -/
theorem mod_truth {D P : A → Prop} {R : A → X → X → Prop} {V : Nat → X → Prop}
    (hr : ∀ a x,R a x x) {p : F A} (hp : good D P p) (x : X) :
    ev (modR D P R) V p x → ev R V p x := by
  induction p generalizing x with
  | lit i b => cases b <;> exact id
  | conj p q ip iq =>
    exact fun ⟨h,k⟩ => ⟨ip hp.1 x h,iq hp.2 x k⟩
  | disj p q ip iq => exact fun h => h.elim (fun k => .inl (ip hp.1 x k)) (fun k => .inr (iq hp.2 x k))
  | box a p ih =>
    intro h y hy
    apply ih hp.2 y
    apply h y
    rcases hp.1 with ⟨d,_⟩|⟨d,p⟩
    · exact .inl ⟨d,hy⟩
    · exact .inr (.inl ⟨d,p,fun s _ hs => hs _ _ hy⟩)
  | dia a p ih =>
    rintro ⟨y,hy,h⟩
    have hxy : R a x y := by
      rcases hp.1 with ⟨d,_⟩|⟨d,p⟩
      · simpa [modR,d] using hy
      · have e : x = y := by simpa [modR,d,p] using hy
        exact e ▸ hr a x
    exact ⟨y,hxy,ih hp.2 y h⟩

abbrev H (A : Type u) (X : Type v) := List (A × X) × X

/-- 混合主体的等价块：基点与新历史中的全部 a-后继。历史逆序存储。 -/
def memB (r : X → X → Prop) (a : A) (b s : H A X) : Prop :=
  a ∉ b.1.map Prod.fst ∧ (s = b ∨ (s.1 = (a,b.2)::b.1 ∧ r b.2 s.2))

def mixR (r : X → X → Prop) (a : A) (s t : H A X) : Prop :=
  s = t ∨ ∃ b, memB r a b s ∧ memB r a b t

theorem block_unique {r : X → X → Prop} {a : A} {b c s : H A X}
    (h : memB r a b s) (k : memB r a c s) : b = c := by
  rcases h with ⟨hb,h|⟨h,_⟩⟩ <;> rcases k with ⟨hc,k|⟨k,_⟩⟩
  · exact h.symm.trans k
  · subst s
    exact False.elim (hb (by rw [k]; simp))
  · subst s
    exact False.elim (hc (by rw [h]; simp))
  · have e := List.cons.inj (h.symm.trans k)
    exact Prod.ext e.2 (congrArg (fun z : A × X => z.2) e.1)

theorem mix_eqv (r : X → X → Prop) (a : A) : Equivalence (mixR r a) where
  refl _ := .inl rfl
  symm := by
    rintro s t (h|⟨b,h,k⟩)
    · exact .inl h.symm
    · exact .inr ⟨b,k,h⟩
  trans := by
    rintro s t u (h|⟨b,h,k⟩) (l|⟨c,l,m⟩)
    · exact .inl (h.trans l)
    · exact .inr ⟨c,h.symm ▸ l,m⟩
    · exact .inr ⟨b,h,l ▸ k⟩
    · have e := block_unique k l
      exact .inr ⟨b,h,e.symm ▸ m⟩

def liftR (D : A → Prop) (R : A → X → X → Prop) (a : A) (s t : H A X) : Prop :=
  (D a ∧ mixR (R a) a s t) ∨ (¬D a ∧ s.1 = t.1 ∧ R a s.2 t.2)

theorem lift_eqv {D : A → Prop} {R : A → X → X → Prop}
    (h : ∀ a, ¬D a → Equivalence (R a)) : ∀ a,Equivalence (liftR D R a) := by
  intro a
  by_cases d : D a
  · have e : liftR D R a = mixR (R a) a := by
      funext s t; apply propext; simp [liftR,d]
    rw [e]; exact mix_eqv _ _
  · have e : liftR D R a = fun s t => s.1 = t.1 ∧ R a s.2 t.2 := by
      funext s t; apply propext; simp [liftR,d]
    rw [e]
    exact ⟨fun s => ⟨rfl,(h a d).refl _⟩,fun k => ⟨k.1.symm,(h a d).symm k.2⟩,
      fun k l => ⟨k.1.trans l.1,(h a d).trans k.2 l.2⟩⟩

/-- 基点尚未使用 a 时，恰能到达原来的 a-后继；历史只可能增加 a。 -/
theorem lift_step {D : A → Prop} {R : A → X → X → Prop}
    (hr : ∀ a x,R a x x) {a : A} {s t : H A X}
    (hs : D a → a ∉ s.1.map Prod.fst) (h : liftR D R a s t) :
    R a s.2 t.2 ∧ (t.1 = s.1 ∨ t.1 = (a,s.2)::s.1) := by
  rcases h with ⟨d,h|⟨b,h,k⟩⟩|⟨_,e,h⟩
  · subst t; exact ⟨hr a s.2,.inl rfl⟩
  · rcases h.2 with e|⟨e,_⟩
    · subst b
      rcases k.2 with e|⟨e,h⟩
      · subst t; exact ⟨hr a s.2,.inl rfl⟩
      · exact ⟨h,.inr e⟩
    · exact False.elim (hs d (by rw [e]; simp))
  · exact ⟨h,.inl e.symm⟩

theorem lift_back {D : A → Prop} {R : A → X → X → Prop}
    {a : A} {s : H A X} (hs : D a → a ∉ s.1.map Prod.fst)
    {y : X} (hy : R a s.2 y) :
    ∃ t : H A X, liftR D R a s t ∧ t.2 = y ∧
      (t.1 = s.1 ∨ t.1 = (a,s.2)::s.1) := by
  by_cases d : D a
  · exact ⟨((a,s.2)::s.1,y),.inl ⟨d,.inr ⟨s,⟨hs d,.inl rfl⟩,⟨hs d,.inr ⟨rfl,hy⟩⟩⟩⟩,rfl,.inr rfl⟩
  · exact ⟨(s.1,y),.inr ⟨d,rfl,hy⟩,rfl,.inl rfl⟩

theorem lift_truth {D P : A → Prop} {R : A → X → X → Prop} {V : Nat → X → Prop}
    (hr : ∀ a x,R a x x) {p : F A} (hp : good D P p) (s : H A X)
    (hs : ∀ a, D a → a ∈ names p → a ∉ s.1.map Prod.fst) :
    ev (liftR D R) (fun i t => V i t.2) p s ↔ ev R V p s.2 := by
  have step {a : A} {q : F A} (h : (D a ∧ a ∉ names q) ∨ ¬D a)
      (s t : H A X) (hs : ∀ b,D b → b ∈ a::names q → b ∉ s.1.map Prod.fst)
      (ht : t.1 = s.1 ∨ t.1 = (a,s.2)::s.1) :
      ∀ b,D b → b ∈ names q → b ∉ t.1.map Prod.fst := by
    intro b db hb
    rcases ht with e|e
    · rw [e]; exact hs b db (.tail _ hb)
    · rw [e]
      simp only [List.map_cons,List.mem_cons,not_or]
      refine ⟨?_,hs b db (.tail _ hb)⟩
      intro be
      subst b
      rcases h with ⟨_,hn⟩|hn
      · exact hn hb
      · exact hn db
  induction p generalizing s with
  | lit i b => cases b <;> rfl
  | conj p q ip iq =>
    exact and_congr (ip hp.1 s fun a d h => hs a d (List.mem_append_left _ h))
      (iq hp.2 s fun a d h => hs a d (List.mem_append_right _ h))
  | disj p q ip iq =>
    exact or_congr (ip hp.1 s fun a d h => hs a d (List.mem_append_left _ h))
      (iq hp.2 s fun a d h => hs a d (List.mem_append_right _ h))
  | box a p ih =>
    have g : (D a ∧ a ∉ names p) ∨ ¬D a := hp.1.imp id And.left
    have ha : D a → a ∉ s.1.map Prod.fst := fun d => hs a d (.head _)
    constructor
    · intro h y hy
      obtain ⟨t,ht,rfl,he⟩ := lift_back ha hy
      exact (ih hp.2 t (step g s t hs he)).mp (h t ht)
    · intro h t ht
      obtain ⟨hy,he⟩ := lift_step hr ha ht
      exact (ih hp.2 t (step g s t hs he)).mpr (h _ hy)
  | dia a p ih =>
    have g : (D a ∧ a ∉ names p) ∨ ¬D a := hp.1.imp id And.left
    have ha : D a → a ∉ s.1.map Prod.fst := fun d => hs a d (.head _)
    constructor
    · rintro ⟨t,ht,h⟩
      obtain ⟨hy,he⟩ := lift_step hr ha ht
      exact ⟨t.2,hy,(ih hp.2 t (step g s t hs he)).mp h⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨t,ht,rfl,he⟩ := lift_back ha hy
      exact ⟨t,ht,(ih hp.2 t (step g s t hs he)).mpr h⟩

def eligible (p : F A) : Prop := ∃ D P, good D P p

/-- 计算式语法判据：先找出两种极性中出现的主体，再递归检查。 -/
def pol_names (b : Bool) : F A → List A
  | .lit .. => []
  | .conj p q | .disj p q => pol_names b p ++ pol_names b q
  | .box a p => if b then a :: pol_names b p else pol_names b p
  | .dia a p => if b then pol_names b p else a :: pol_names b p

theorem good_occ {D P : A → Prop} {p : F A} (hp : good D P p) (a : A) :
    (a∈pol_names true p → D a ∨ P a) ∧ (a∈pol_names false p → D a ∨ ¬P a) := by
  induction p with
  | lit i b => simp [pol_names]
  | conj p q ip iq | disj p q ip iq =>
    simp only [pol_names,List.mem_append]
    exact ⟨fun h => h.elim (ip hp.1).1 (iq hp.2).1,fun h => h.elim (ip hp.1).2 (iq hp.2).2⟩
  | box c p ih =>
    simp only [pol_names,ite_true, Bool.false_eq_true,ite_false,List.mem_cons]
    refine ⟨?_,(ih hp.2).2⟩
    rintro (rfl|h)
    · exact hp.1.imp And.left And.right
    · exact (ih hp.2).1 h
  | dia c p ih =>
    simp only [pol_names,ite_true,Bool.false_eq_true,ite_false,List.mem_cons]
    refine ⟨(ih hp.2).1,?_⟩
    rintro (rfl|h)
    · exact hp.1.imp And.left And.right
    · exact (ih hp.2).2 h

theorem good_classify {D P B C : A → Prop} {p : F A} (hp : good D P p)
    (hB : ∀ a,a∈pol_names true p → B a)
    (hC : ∀ a,a∈pol_names false p → C a)
    (hD : ∀ a,B a → C a → D a) :
    good (fun a => B a ∧ C a) B p := by
  induction p with
  | lit i b => trivial
  | conj p q ip iq | disj p q ip iq =>
    exact ⟨ip hp.1 (fun a h => hB a (List.mem_append_left _ h))
      (fun a h => hC a (List.mem_append_left _ h)),
      iq hp.2 (fun a h => hB a (List.mem_append_right _ h))
      (fun a h => hC a (List.mem_append_right _ h))⟩
  | box a p ih =>
    simp only [pol_names,ite_true,Bool.false_eq_true,ite_false] at hB hC
    have b := hB a (.head _)
    refine ⟨?_,ih hp.2 (fun c h => hB c (.tail _ h)) hC⟩
    by_cases c : C a
    · have d := hD a b c
      exact .inl ⟨⟨b,c⟩,hp.1.elim And.right (fun h => False.elim (h.1 d))⟩
    · exact .inr ⟨fun h => c h.2,b⟩
  | dia a p ih =>
    simp only [pol_names,ite_true,Bool.false_eq_true,ite_false] at hB hC
    have c := hC a (.head _)
    refine ⟨?_,ih hp.2 hB (fun d h => hC d (.tail _ h))⟩
    by_cases b : B a
    · have d := hD a b c
      exact .inl ⟨⟨b,c⟩,hp.1.elim And.right (fun h => False.elim (h.1 d))⟩
    · exact .inr ⟨fun h => b h.1,b⟩

theorem eligible_iff (p : F A) : eligible p ↔
    good (fun a => a∈pol_names true p ∧ a∈pol_names false p)
      (fun a => a∈pol_names true p) p := by
  constructor
  · rintro ⟨D,P,h⟩
    refine good_classify h (fun _ h => h) (fun _ h => h) ?_
    intro a hb hc
    rcases (good_occ h a).1 hb with d|b
    · exact d
    rcases (good_occ h a).2 hc with d|c
    · exact d
    · exact False.elim (c b)
  · intro h
    exact ⟨_,_,h⟩

def check_aux [DecidableEq A] (B C : List A) : F A → Bool
  | .lit .. => true
  | .conj p q | .disj p q => check_aux B C p && check_aux B C q
  | .box a p =>
    ((decide (a∈B ∧ a∈C) && decide (a∉names p)) ||
      (decide (¬(a∈B ∧ a∈C)) && decide (a∈B))) && check_aux B C p
  | .dia a p =>
    ((decide (a∈B ∧ a∈C) && decide (a∉names p)) ||
      (decide (¬(a∈B ∧ a∈C)) && decide (a∉B))) && check_aux B C p

theorem check_aux_iff [DecidableEq A] (B C : List A) (p : F A) :
    check_aux B C p = true ↔ good (fun a => a∈B ∧ a∈C) (fun a => a∈B) p := by
  induction p <;> simp_all [check_aux,good] <;> grind

def check [DecidableEq A] (p : F A) : Bool :=
  check_aux (pol_names true p) (pol_names false p) p

theorem check_iff [DecidableEq A] (p : F A) : check p = true ↔ eligible p :=
  (check_aux_iff _ _ _).trans (eligible_iff p).symm

/-- T 的反模型提升为 S5 反模型，故该片段上的有效式完全相同。 -/
theorem pf_equiv {p : F A} (hp : eligible p) :
    (∀ (X : Type (max u v)) (R : A → X → X → Prop), (∀ a x,R a x x) →
      ∀ (V : Nat → X → Prop) x, ev R V p x) ↔
    (∀ (X : Type (max u v)) (R : A → X → X → Prop), (∀ a,Equivalence (R a)) →
      ∀ (V : Nat → X → Prop) x, ev R V p x) := by
  obtain ⟨D,P,hp⟩ := hp
  constructor
  · intro h X R hr V x
    exact h X R (fun a x => (hr a).refl x) V x
  · intro h X R hr V x
    let S := modR D P R
    have hh := h (H A X) (liftR D S)
      (lift_eqv (fun a ha => mod_eqv ha)) (fun i t => V i t.2) ([],x)
    apply mod_truth hr hp x
    exact (lift_truth (mod_ref D P R hr) hp ([],x) (by simp)).mp hh

/-- 原有不重复主体片段包含于新片段。 -/
theorem nr_good {p : F A} (h : nr p) : good (fun _ => True) (fun _ => True) p := by
  induction p with
  | lit i t => trivial
  | conj p q ip iq | disj p q ip iq => exact ⟨ip h.1,iq h.2⟩
  | box a p ih | dia a p ih => exact ⟨.inl ⟨trivial,h.1⟩,ih h.2⟩

theorem nr_eligible {p : F A} (h : nr p) : eligible p :=
  ⟨fun _ => True,fun _ => True,nr_good h⟩

/-- 在五点直线上，a 与 b 各自在交替的相邻点对上构成等价类。 -/
def lineR (a b c : A) (x y : Fin 5) : Prop :=
  (c=a ∧ x.val/2=y.val/2) ∨ (c=b ∧ (x.val+1)/2=(y.val+1)/2) ∨
    (c≠a ∧ c≠b ∧ x=y)

theorem line_eqv {a b : A} (h : a≠b) (c : A) : Equivalence (lineR a b c) := by
  by_cases ha : c=a
  · subst c
    have e : lineR a b a = fun x y => x.val/2=y.val/2 := by
      funext x y; apply propext; simp [lineR,h]
    rw [e]; exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  by_cases hb : c=b
  · subst c
    have e : lineR a b b = fun x y => (x.val+1)/2=(y.val+1)/2 := by
      funext x y; apply propext; simp [lineR,h.symm]
    rw [e]; exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  · have e : lineR a b c = Eq := by
      funext x y; apply propext; simp [lineR,ha,hb]
    rw [e]; exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def budget [DecidableEq A] (a b : A) (l : List A) : Nat :=
  (if a∈l then 1 else 0) + (if b∈l then 1 else 0)

theorem budget_mono [DecidableEq A] (a b : A) {l m : List A}
    (h : ∀ x,x∈l → x∈m) : budget a b l ≤ budget a b m := by
  unfold budget
  split <;> split <;> split <;> split <;> simp_all

theorem line_budget [DecidableEq A] {a b c : A} (hab : a≠b) {l : List A}
    (hc : c∉l) {x y : Fin 5} (h : lineR a b c x y) :
    y.val + budget a b l ≤ x.val + budget a b (c::l) := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨ha,hb,rfl⟩
  · simp [budget,hc,hab.symm]
    split <;> omega
  · simp [budget,hc,hab]
    split <;> omega
  · simp [budget,ha.symm,hb.symm]

def val3 (i : Nat) (x : Fin 5) : Prop := i=0 ∧ x=3
def val4 (i : Nat) (x : Fin 5) : Prop := i=0 ∧ x=4

/-- 不重复主体的公式无法越过前两条边，故看不见三、四号点的估值差异。 -/
theorem nr_line [DecidableEq A] {a b : A} (hab : a≠b) {p : F A} (hp : nr p)
    (x : Fin 5) (hx : x.val + budget a b (names p) ≤ 2) :
    ev (lineR a b) val3 p x ↔ ev (lineR a b) val4 p x := by
  induction p generalizing x with
  | lit i t =>
    have h3 : x ≠ (3 : Fin 5) := by
      intro e; have := congrArg Fin.val e
      simp [names,budget] at hx
      omega
    have h4 : x ≠ (4 : Fin 5) := by
      intro e; have := congrArg Fin.val e
      simp [names,budget] at hx
      omega
    cases t <;> simp [ev,val3,val4,h3,h4]
  | conj p q ip iq =>
    have ep := budget_mono a b (fun z (h : z∈names p) => List.mem_append_left (names q) h)
    have eq := budget_mono a b (fun z (h : z∈names q) => List.mem_append_right (names p) h)
    change x.val + budget a b (names p ++ names q) ≤ 2 at hx
    exact and_congr (ip hp.1 x (by omega)) (iq hp.2 x (by omega))
  | disj p q ip iq =>
    have ep := budget_mono a b (fun z (h : z∈names p) => List.mem_append_left (names q) h)
    have eq := budget_mono a b (fun z (h : z∈names q) => List.mem_append_right (names p) h)
    change x.val + budget a b (names p ++ names q) ≤ 2 at hx
    exact or_congr (ip hp.1 x (by omega)) (iq hp.2 x (by omega))
  | box c p ih =>
    change x.val + budget a b (c::names p) ≤ 2 at hx
    constructor <;> intro h y hy
    · have e := line_budget hab hp.1 hy
      exact (ih hp.2 y (by omega)).mp (h y hy)
    · have e := line_budget hab hp.1 hy
      exact (ih hp.2 y (by omega)).mpr (h y hy)
  | dia c p ih =>
    change x.val + budget a b (c::names p) ≤ 2 at hx
    constructor <;> rintro ⟨y,hy,h⟩
    · have e := line_budget hab hp.1 hy
      exact ⟨y,hy,(ih hp.2 y (by omega)).mp h⟩
    · have e := line_budget hab hp.1 hy
      exact ⟨y,hy,(ih hp.2 y (by omega)).mpr h⟩

def deep (a b : A) : F A := .dia a (.dia b (.dia a (.lit 0 true)))

theorem deep_good (a b : A) : eligible (deep a b) := by
  refine ⟨fun _ => False,fun _ => False,?_⟩
  simp [deep,good]

theorem deep_3 {a b : A} : ev (lineR a b) val3 (deep a b) 0 := by
  exact ⟨1,.inl ⟨rfl,by decide⟩,2,.inr (.inl ⟨rfl,by decide⟩),
    3,.inl ⟨rfl,by decide⟩,rfl,rfl⟩

theorem line_step {a b c : A} {x y : Fin 5} (h : lineR a b c x y) :
    y.val ≤ x.val+1 := by
  rcases h with ⟨_,h⟩|⟨_,h⟩|⟨_,_,rfl⟩ <;> omega

theorem deep_4 {a b : A} : ¬ ev (lineR a b) val4 (deep a b) 0 := by
  rintro ⟨x,hx,y,hy,z,hz,_,e⟩
  have e1 := line_step hx
  have e2 := line_step hy
  have e3 := line_step hz
  have e4 := congrArg Fin.val e
  omega

/-- 严格表达力扩张：即使只看五点 S5 模型也没有不重复主体的等价式。 -/
theorem pf_strict {a b : A} (hab : a≠b) :
    eligible (deep a b) ∧
      ¬ ∃ q : F A, nr q ∧
        ∀ (R : A → Fin 5 → Fin 5 → Prop), (∀ c,Equivalence (R c)) →
          ∀ (V : Nat → Fin 5 → Prop) x,ev R V (deep a b) x ↔ ev R V q x := by
  classical
  refine ⟨deep_good a b,?_⟩
  rintro ⟨q,hq,h⟩
  have e : (0 : Fin 5).val + budget a b (names q) ≤ 2 := by
    unfold budget
    split <;> split <;> decide
  have h3 := (h _ (line_eqv hab) val3 0).mp (deep_3 (a := a) (b := b))
  have h4 := (nr_line hab hq 0 e).mp h3
  exact deep_4 ((h _ (line_eqv hab) val4 0).mpr h4)

end PF
