import Cores.Modal

/-! Yamada §5：初始欧几里得单主体模型的精确稳定化上界 2^n。 -/
namespace AB
open Modal (Form)
universe u
variable {X : Type u} {n : Nat}

abbrev Vec (n : Nat) := Fin n → Bool

/-- 枚举 n 位真值型，无重复且长度恰为 2^n。 -/
def cons (b : Bool) (v : Vec n) : Vec (n+1) := fun i => Fin.cases b v i

def types : (n : Nat) → List (Vec n)
  | 0 => [Fin.elim0]
  | n+1 => (types n).map (cons false) ++ (types n).map (cons true)

theorem types_len (n : Nat) : (types n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [types,ih,Nat.pow_succ]; omega

theorem cons_inj (b : Bool) {p q : Vec n} (h : cons b p=cons b q) : p=q := by
  funext i
  have e := congrFun h i.succ
  simpa [cons] using e

theorem types_mem (n : Nat) (v : Vec n) : v∈types n := by
  induction n with
  | zero =>
    have e : v=Fin.elim0 := funext fun i => Fin.elim0 i
    simp [types,e]
  | succ n ih =>
    let w : Vec n := fun i => v i.succ
    have e : cons (v 0) w=v := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [cons,w]
    rw [← e]
    cases h : v 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,ih w,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨w,ih w,rfl⟩)

theorem nodup_map {A B : Type} {l : List A} (h : l.Nodup) (f : A → B)
    (hi : ∀ a b,f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (List.nodup_cons.mp h).2⟩
    intro he
    obtain ⟨b,hb,e⟩ := List.mem_map.mp he
    exact (List.nodup_cons.mp h).1 (hi b a e ▸ hb)

theorem types_nodup (n : Nat) : (types n).Nodup := by
  induction n with
  | zero => simp [types]
  | succ n ih =>
    rw [types,List.nodup_append]
    refine ⟨nodup_map ih _ (fun _ _ => cons_inj false),nodup_map ih _ (fun _ _ => cons_inj true),?_⟩
    intro p hp q hq e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    have h := congrFun e 0
    simp [cons] at h

/-- 原论域始终不变；S 只约束模态边的目标（非诚实公告）。 -/
def ev (R : X → X → Prop) (S : X → Prop) (V : X → Vec n) : Form → X → Prop
  | .bot,_ => False
  | .atom i,x => ∃ j : Fin n,j.val=i ∧ V x j=true
  | .neg p,x => ¬ev R S V p x
  | .conj p q,x => ev R S V p x ∧ ev R S V q x
  | .box p,x => ∀ y,R x y → S y → ev R S V p y

def step (R : X → X → Prop) (V : X → Vec n) (p : Form) : Nat → X → Prop
  | 0 => fun _ => True
  | k+1 => fun x => step R V p k x ∧ ev R (step R V p k) V p x

def Eucl (R : X → X → Prop) : Prop := ∀ x y z,R x y → R x z → R y z

theorem row_eq {R : X → X → Prop} (h : Eucl R) {x y : X} (hx : R x x) (hxy : R x y) :
    ∀ z,R x z ↔ R y z :=
  fun z => ⟨h x y z hxy, h y x z (h x y x hxy hx)⟩

theorem reachable_ref {R : X → X → Prop} (h : Eucl R) {x y : X} (hxy : R x y) : R y y :=
  h x y y hxy hxy

theorem ev_type {R : X → X → Prop} {S : X → Prop} {V : X → Vec n} {x y : X}
    (hr : ∀ z,R x z ↔ R y z) (hv : V x=V y) (p : Form) :
    ev R S V p x ↔ ev R S V p y := by
  induction p with
  | bot => rfl
  | atom i => simp [ev,hv]
  | neg p ih => exact not_congr ih
  | conj p q ip iq => exact and_congr ip iq
  | box p ih =>
    exact ⟨fun h z hz => h z ((hr z).mpr hz),fun h z hz => h z ((hr z).mp hz)⟩

theorem step_type {R : X → X → Prop} {V : X → Vec n} {x y : X}
    (hr : ∀ z,R x z ↔ R y z) (hv : V x=V y) (p : Form) (k : Nat) :
    step R V p k x ↔ step R V p k y := by
  induction k with
  | zero => rfl
  | succ k ih => exact and_congr ih (ev_type hr hv p)

theorem ev_class {R : X → X → Prop} {V : X → Vec n} {S T : X → Prop}
    (h : Eucl R) {x : X} (hx : R x x) (hs : ∀ y,R x y → (S y ↔ T y))
    (p : Form) (y : X) (hy : R x y) : ev R S V p y ↔ ev R T V p y := by
  induction p generalizing y with
  | bot | atom => rfl
  | neg p ih => exact not_congr (ih y hy)
  | conj p q ip iq => exact and_congr (ip y hy) (iq y hy)
  | box p ih =>
    have eq := row_eq h hx hy
    constructor
    · intro k z hz ht
      have hz' := (eq z).mpr hz
      exact (ih z hz').mp (k z hz ((hs z hz').mpr ht))
    · intro k z hz ht
      have hz' := (eq z).mpr hz
      exact (ih z hz').mpr (k z hz ((hs z hz').mp ht))

def same_class (R : X → X → Prop) (V : X → Vec n) (p : Form) (x : X) (k : Nat) : Prop :=
  ∀ y,R x y → (step R V p k y ↔ step R V p (k+1) y)

theorem class_persist {R : X → X → Prop} {V : X → Vec n} (h : Eucl R) {x : X}
    (hx : R x x) (p : Form) {k : Nat} (hs : same_class R V p x k) :
    same_class R V p x (k+1) := by
  intro y hy
  exact and_congr (hs y hy) (ev_class h hx hs p y hy)

theorem class_after {R : X → X → Prop} {V : X → Vec n} (h : Eucl R) {x : X}
    (hx : R x x) (p : Form) {k m : Nat} (hs : same_class R V p x k) (hm : k≤m) :
    same_class R V p x m := by
  induction m with
  | zero => have e : k=0 := by omega
            rw [← e]; exact hs
  | succ m ih =>
    by_cases e : k=m+1
    · rw [← e]; exact hs
    · exact class_persist h hx p (ih (by omega))

def present (R : X → X → Prop) (V : X → Vec n) (p : Form) (x : X) (k : Nat) (t : Vec n) : Prop :=
  ∃ y,R x y ∧ step R V p k y ∧ V y=t

/-- 每次类中的严格变化都删除一个完整的真值型，不只是一个世界。 -/
theorem lost_type {R : X → X → Prop} {V : X → Vec n} (h : Eucl R) {x : X}
    (hx : R x x) (p : Form) (k : Nat) (hn : ¬same_class R V p x k) :
    ∃ t,present R V p x k t ∧ ¬present R V p x (k+1) t := by
  classical
  have he : ∃ y,R x y ∧ step R V p k y ∧ ¬step R V p (k+1) y := by
    by_cases he : ∃ y,R x y ∧ step R V p k y ∧ ¬step R V p (k+1) y
    · exact he
    · exact False.elim (hn (fun y hy => ⟨fun hk => Classical.byContradiction (fun hn => he ⟨y,hy,hk,hn⟩),And.left⟩))
  obtain ⟨y,hy,hky,hnky⟩ := he
  refine ⟨V y,⟨y,hy,hky,rfl⟩,?_⟩
  rintro ⟨z,hz,hkz,hvz⟩
  have eq (w : X) : R y w ↔ R z w := (row_eq h hx hy w).symm.trans (row_eq h hx hz w)
  exact hnky ((step_type eq hvz.symm p (k+1)).mpr hkz)

/-- 对每个原始等价类单独作有限计数；因此无限多类也有同一个上界。 -/
theorem bound_class {R : X → X → Prop} {V : X → Vec n} (h : Eucl R) {x : X}
    (hx : R x x) (p : Form) : same_class R V p x (2^n) := by
  classical
  let L (k : Nat) := (types n).filter fun t => decide (present R V p x k t)
  have hlen : (L 0).length≤2^n := by
    have hh := (List.filter_sublist (l := types n) (p := fun t => decide (present R V p x 0 t))).length_le
    rwa [types_len] at hh
  have dec (k : Nat) (hn : ¬same_class R V p x k) : (L (k+1)).length<(L k).length := by
    obtain ⟨t,ht,hn⟩ := lost_type h hx p k hn
    have hd : (t::L (k+1)).Nodup := List.nodup_cons.mpr
      ⟨fun he => hn (decide_eq_true_eq.mp (List.mem_filter.mp he).2),
        List.filter_sublist.nodup (types_nodup n)⟩
    have hs : t::L (k+1) ⊆ L k := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact List.mem_filter.mpr ⟨types_mem n _,decide_eq_true_eq.mpr ht⟩
      · obtain ⟨hy,he⟩ := List.mem_filter.mp hw
        obtain ⟨y,hy',hsy,e⟩ := decide_eq_true_eq.mp he
        exact List.mem_filter.mpr ⟨hy,decide_eq_true_eq.mpr ⟨y,hy',hsy.1,e⟩⟩
    have hh := hd.length_le_of_subset hs
    simp at hh
    omega
  by_cases he : same_class R V p x (2^n)
  · exact he
  have hdec (k : Nat) (hk : k≤2^n) : (L (k+1)).length<(L k).length :=
    dec k (fun hs => he (class_after h hx p hs hk))
  have aux (k : Nat) (hk : k≤2^n+1) : (L k).length+k≤(L 0).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d := hdec k (by omega)
      have e := ih (by omega)
      omega
  have e := aux (2^n+1) (by omega)
  omega

def same_model (R : X → X → Prop) (V : X → Vec n) (p : Form) (k : Nat) : Prop :=
  ∀ x y,(R x y ∧ step R V p k y) ↔ (R x y ∧ step R V p (k+1) y)

/-- 精确上界适用于任意论域，含初始非自反或非串行的欧氏模型。 -/
theorem eucl_bound {R : X → X → Prop} {V : X → Vec n} (h : Eucl R) (p : Form) :
    same_model R V p (2^n) := by
  intro x y
  constructor
  · rintro ⟨hr,hs⟩
    have hy := reachable_ref h hr
    exact ⟨hr,(bound_class (V := V) h hy p y hy).mp hs⟩
  · exact fun ⟨hr,hs⟩ => ⟨hr,hs.1⟩

-- 尖锐性：在一个 S5 类中有一个世界表示每个真值型。
def universal (_x _y : Vec n) : Prop := True

def delta (t : Vec n) : Form :=
  Modal.allF (List.finRange n) (fun j => if t j then .atom j.val else .neg (.atom j.val))

theorem ev_all {R : X → X → Prop} {S : X → Prop} {V : X → Vec n}
    {A : Type} (l : List A) (f : A → Form) (x : X) :
    ev R S V (Modal.allF l f) x ↔ ∀ i,i∈l → ev R S V (f i) x := by
  induction l with
  | nil => simp [Modal.allF,Modal.top,ev]
  | cons i l ih =>
    change ev R S V (f i) x ∧ ev R S V (Modal.allF l f) x ↔ _
    simp [ih]

theorem delta_true (S : Vec n → Prop) (t x : Vec n) :
    ev universal S id (delta t) x ↔ x=t := by
  classical
  rw [delta,ev_all]
  have a (i : Fin n) : ev universal S id (.atom i.val) x ↔ x i=true := by
    constructor
    · rintro ⟨j,hj,hx⟩
      obtain rfl := Fin.eq_of_val_eq hj
      exact hx
    · exact fun h => ⟨i,rfl,h⟩
  constructor
  · intro h
    funext i
    have e := h i (List.mem_finRange i)
    cases he : t i
    · have e' : ev universal S id (.neg (.atom i.val)) x := by
        simpa only [he,Bool.false_eq_true,ite_false] using e
      have hn : ¬ x i=true := fun h => e' ((a i).mpr h)
      cases hx : x i
      · rfl
      · exact False.elim (hn hx)
    · exact (a i).mp (by simpa only [he,ite_true] using e)
  · intro h i _
    subst x
    cases he : t i
    · simp only [Bool.false_eq_true,ite_false]
      intro h
      have e := (a i).mp h
      exact Bool.noConfusion (he.symm.trans e)
    · simp only [ite_true]
      exact (a i).mpr he

theorem dia_delta (S : Vec n → Prop) (t x : Vec n) :
    ev universal S id (Modal.dia (delta t)) x ↔ S t := by
  classical
  change (¬∀ y,True → S y → ¬ev universal S id (delta t) y) ↔ S t
  constructor
  · intro h
    exact Classical.byContradiction (fun hn => h fun y _ hy he => hn ((delta_true S t y).mp he ▸ hy))
  · intro h k
    exact k t trivial h ((delta_true S t t).mpr rfl)

/-- 递归写出纸稿的最小真值型删除公式（首个尚在的类型被删）。 -/
def peel : List (Vec n) → Form
  | [] => Modal.top
  | t::l => .conj (Modal.disj (.neg (Modal.dia (delta t))) (.neg (delta t)))
      (Modal.disj (Modal.dia (delta t)) (peel l))

theorem peel_sem (S : Vec n → Prop) (t x : Vec n) (l : List (Vec n)) :
    ev universal S id (peel (t::l)) x ↔
      ((¬S t ∨ x≠t) ∧ (S t ∨ ev universal S id (peel l) x)) := by
  classical
  simp only [peel,Modal.disj,ev] -- 展开布尔连接词，保留 diamond 与 delta 的语义
  change (¬(¬(¬ev universal S id (Modal.dia (delta t)) x) ∧ ¬(¬ev universal S id (delta t) x)) ∧
    ¬(¬ ev universal S id (Modal.dia (delta t)) x ∧ ¬ ev universal S id (peel l) x)) ↔ _
  rw [dia_delta,delta_true]
  grind

theorem peel_drop {l : List (Vec n)} (hn : l.Nodup) (k : Nat) (x : Vec n) :
    (x∈l.drop k ∧ ev universal (fun y => y∈l.drop k) id (peel l) x) ↔
      x∈l.drop (k+1) := by
  induction l generalizing k with
  | nil => simp
  | cons t l ih =>
    cases k with
    | zero =>
      simp only [List.drop_zero,List.drop_succ_cons]
      rw [peel_sem]
      have h : t∈t::l := by simp
      have hn' := (List.nodup_cons.mp hn).1
      simp [h,List.mem_cons]
      grind
    | succ k =>
      simp only [List.drop_succ_cons]
      rw [peel_sem]
      have ht : t∉l.drop k := fun e => (List.nodup_cons.mp hn).1 (List.drop_subset _ _ e)
      simp only [ht,not_false_eq_true,true_or,true_and,false_or]
      exact ih (List.nodup_cons.mp hn).2 k

theorem peel_step (n k : Nat) (x : Vec n) :
    step universal id (peel (types n)) k x ↔ x∈(types n).drop k := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => types_mem n x,fun _ => trivial⟩
  | succ k ih =>
    have eq : step universal id (peel (types n)) k = fun y => y∈(types n).drop k := by
      funext y
      apply propext
      exact ih y
    change step universal id (peel (types n)) k x ∧ ev universal (step universal id (peel (types n)) k) id (peel (types n)) x ↔ _
    rw [eq]
    exact peel_drop (types_nodup n) k x

/-- 尖锐性：同一 S5 类的任意前 2^n 步都真正改变模型。 -/
theorem eucl_sharp (n k : Nat) (hk : k<2^n) :
    ¬same_model (universal (n := n)) id (peel (types n)) k := by
  have hk' : k<(types n).length := by rwa [types_len]
  let t := (types n)[k]
  have e : (types n).drop k=t::(types n).drop (k+1) := List.drop_eq_getElem_cons hk'
  have ht : t∈(types n).drop k := by rw [e]; simp
  have hf : t∉(types n).drop (k+1) := by
    have h := (List.drop_sublist k (types n)).nodup (types_nodup n)
    rw [e] at h
    exact (List.nodup_cons.mp h).1
  intro h
  have hh := (h t t).mp ⟨trivial,(peel_step n k t).mpr ht⟩
  exact hf ((peel_step n (k+1) t).mp hh.2)

def bounded (n : Nat) : Form → Prop
  | .bot => True
  | .atom i => i<n
  | .neg p | .box p => bounded n p
  | .conj p q => bounded n p ∧ bounded n q

theorem bounded_all {A : Type} (l : List A) (f : A → Form)
    (h : ∀ i,i∈l → bounded n (f i)) : bounded n (Modal.allF l f) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨h i (.head _),ih (fun j hj => h j (.tail _ hj))⟩

theorem delta_bounded (t : Vec n) : bounded n (delta t) := by
  apply bounded_all
  intro i _
  split <;> exact i.isLt

theorem peel_bounded (l : List (Vec n)) : bounded n (peel l) := by
  induction l with
  | nil => trivial
  | cons t l ih =>
    exact ⟨⟨delta_bounded t,delta_bounded t⟩,⟨delta_bounded t,ih⟩⟩

/-- 上界及达界模型：真实语法只使用 n 个原子，初始关系为等价关系。 -/
theorem announcement_exact (n : Nat) :
    (∀ (X : Type u) (R : X → X → Prop) (V : X → Vec n) (p : Form),
      Eucl R → same_model R V p (2^n)) ∧
    ∃ p : Form, bounded n p ∧ same_model (universal (n := n)) id p (2^n) ∧
      ∀ k<2^n,¬same_model (universal (n := n)) id p k :=
  ⟨fun _ _ _ p h => eucl_bound h p,peel (types n),peel_bounded _,
    eucl_bound (fun _ _ _ _ _ => trivial) _,eucl_sharp n⟩

/-- 有限真值型可计算相等，不引入非计算实例。 -/
def eqType (v w : Vec n) : Bool := (List.finRange n).all (fun i => v i == w i)

theorem eqType_spec (v w : Vec n) : eqType v w=true ↔ v=w := by
  rw [eqType,List.all_eq_true]
  constructor
  · intro h
    funext i
    exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · rintro rfl i _
    simp

instance : DecidableEq (Vec n) := fun v w =>
  if h : eqType v w=true then .isTrue ((eqType_spec v w).mp h)
  else .isFalse (fun e => h ((eqType_spec v w).mpr e))

def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | x::l => subsets l ++ (subsets l).map (List.cons x)

theorem filter_subsets {A : Type} (l : List A) (S : A → Bool) : l.filter S∈subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    cases h : S x
    · exact List.mem_append_left _ (by simpa [List.filter_cons,h] using ih)
    · simp only [List.filter_cons,h,ite_true,subsets]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem ev_some {R : X → X → Prop} {S : X → Prop} {V : X → Vec n}
    {A : Type} (l : List A) (f : A → Form) (x : X) :
    ev R S V (Modal.someF l f) x ↔ ∃ i,i∈l ∧ ev R S V (f i) x := by
  classical
  simp only [Modal.someF,ev,ev_all]
  constructor
  · intro h
    exact Classical.byContradiction (fun hn => h fun i hi he => hn ⟨i,hi,he⟩)
  · rintro ⟨i,hi,he⟩ h
    exact h i hi he

def test (l : List (Vec n)) : Form :=
  Modal.allF (types n) (fun t => if t∈l then Modal.dia (delta t) else .neg (Modal.dia (delta t)))

theorem test_sem (l : List (Vec n)) (S : Vec n → Bool) (x : Vec n) :
    ev universal (fun y => S y=true) id (test l) x ↔ ∀ t,t∈l ↔ S t=true := by
  rw [test,ev_all]
  constructor
  · intro h t
    have ht := h t (types_mem n t)
    by_cases e : t∈l
    · simp only [e,ite_true,dia_delta] at ht
      exact ⟨fun _ => ht,fun _ => e⟩
    · simp only [e,ite_false,ev,dia_delta] at ht
      exact ⟨fun z => False.elim (e z),fun z => False.elim (ht z)⟩
  · intro h t _
    by_cases e : t∈l
    · simp only [e,ite_true,dia_delta]
      exact (h t).mp e
    · simp only [e,ite_false,ev,dia_delta]
      exact fun ht => e ((h t).mpr ht)

/-- 对每个当前真值型集合精确测试，再给出要求留下的类型集合。 -/
def dynamics (F : (Vec n → Bool) → (Vec n → Bool)) : Form :=
  Modal.someF (subsets (types n)) (fun l => .conj (test l)
    (Modal.someF ((types n).filter (F (fun t => decide (t∈l)))) delta))

theorem dynamics_sem (F : (Vec n → Bool) → (Vec n → Bool)) (S : Vec n → Bool) (x : Vec n) :
    ev universal (fun y => S y=true) id (dynamics F) x ↔ F S x=true := by
  classical
  rw [dynamics,ev_some]
  constructor
  · rintro ⟨l,hl,h⟩
    have ht := (test_sem l S x).mp h.1
    have e : (fun t => decide (t∈l))=S := by
      funext t
      by_cases z : t∈l
      · exact (by simp [z,(ht t).mp z])
      · have k : S t=false := by cases h : S t <;> simp_all
        simp [z,k]
    obtain ⟨t,hm,he⟩ := (ev_some _ _ _).mp h.2
    have hF := (List.mem_filter.mp hm).2
    rw [e] at hF
    exact (delta_true _ _ _ |>.mp he).symm ▸ hF
  · intro hF
    let l := (types n).filter S
    have ht (t : Vec n) : t∈l ↔ S t=true := by simp [l,List.mem_filter,types_mem]
    have e : (fun t => decide (t∈l))=S := by
      funext t
      cases h : S t <;> simp [ht,h]
    refine ⟨l,filter_subsets _ _,(test_sem l S x).mpr ht,?_⟩
    apply (ev_some _ _ _).mpr
    refine ⟨x,List.mem_filter.mpr ⟨types_mem n _,?_⟩,(delta_true _ _ _).mpr rfl⟩
    rw [e]; exact hF

def depth : Form → Nat
  | .bot | .atom _ => 0
  | .neg p => depth p
  | .box p => depth p+1
  | .conj p q => max (depth p) (depth q)

theorem depth_all {A : Type} (l : List A) (f : A → Form) (d : Nat)
    (h : ∀ i,i∈l → depth (f i)≤d) : depth (Modal.allF l f)≤d := by
  induction l with
  | nil => simp [Modal.allF,Modal.top,depth]
  | cons i l ih =>
    change max (depth (f i)) (depth (Modal.allF l f))≤d
    exact Nat.max_le.mpr ⟨h i (.head _),ih (fun j hj => h j (.tail _ hj))⟩

theorem depth_some {A : Type} (l : List A) (f : A → Form) (d : Nat)
    (h : ∀ i,i∈l → depth (f i)≤d) : depth (Modal.someF l f)≤d :=
  depth_all l (fun i => .neg (f i)) d h

theorem depth_delta (t : Vec n) : depth (delta t)≤0 := by
  apply depth_all
  intro i _
  split <;> exact Nat.le_refl 0

theorem depth_dynamics (F : (Vec n → Bool) → (Vec n → Bool)) : depth (dynamics F)≤1 := by
  apply depth_some
  intro l _
  apply Nat.max_le.mpr
  refine ⟨?_,depth_some _ _ 1 (fun t _ => Nat.le_trans (depth_delta t) (by decide))⟩
  apply depth_all
  intro t _
  split <;> have h := depth_delta t <;> simp [Modal.dia,depth] <;> omega

theorem dynamics_bounded (F : (Vec n → Bool) → (Vec n → Bool)) : bounded n (dynamics F) := by
  apply bounded_all
  intro l _
  refine ⟨?_,?_⟩
  · apply bounded_all
    intro t _
    split <;> exact delta_bounded t
  · apply bounded_all
    exact fun t _ => delta_bounded t

/-- 每一个收缩的有限型集合映射都由一条深度一的公告实现。
    更新时还要与当前集合相交，收缩性使该交集正是目标集合。 -/
theorem contracting_realized (F : (Vec n → Bool) → (Vec n → Bool))
    (h : ∀ S x,F S x=true → S x=true) :
    ∃ p : Form, bounded n p ∧ depth p≤1 ∧
      ∀ S x,(S x=true ∧ ev universal (fun y => S y=true) id p x) ↔ F S x=true :=
  ⟨dynamics F,dynamics_bounded F,depth_dynamics F,fun S x => ⟨fun k => (dynamics_sem F S x).mp k.2,
    fun k => ⟨h S x k,(dynamics_sem F S x).mpr k⟩⟩⟩

end AB
