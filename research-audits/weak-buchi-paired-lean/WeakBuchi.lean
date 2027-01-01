module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.GDelta.Basic
@[expose] public section

/-! # 确定性 Büchi 双侧可识别与弱确定性的精确等价
以真实有限状态自动机、无限输入运行和有限字路径实现积自动机的 SCC 标记。 -/
namespace WeakBuchi
open Set
variable {A : Type}

structure DBA (A : Type) where
  Q : Type
  [finite : Finite Q]
  start : Q
  delta : Q→A→Q
  acc : Set Q
attribute [instance] DBA.finite

def often (p : Nat→Prop) := ∀ n,∃ m≥n,p m

def read (M : DBA A) (q : M.Q) (l : List A) := l.foldl M.delta q

def run_from (M : DBA A) (q : M.Q) (w : Nat→A) : Nat→M.Q
  | 0 => q
  | n+1 => M.delta (run_from M q w n) (w n)

abbrev run (M : DBA A) (w : Nat→A) := run_from M M.start w

def accepts (M : DBA A) (w : Nat→A) := often (fun n => run M w n∈M.acc)
def reach (M : DBA A) (p q : M.Q) := ∃ l,read M p l=q
def scc (M : DBA A) (p q : M.Q) := reach M p q ∧ reach M q p
def weak (M : DBA A) : Prop := ∀ p q,scc M p q → (p∈M.acc ↔ q∈M.acc)

theorem reach_refl (M : DBA A) (p : M.Q) : reach M p p := ⟨[],rfl⟩
theorem reach_trans (M : DBA A) {p q r : M.Q} :
    reach M p q → reach M q r → reach M p r := by
  rintro ⟨l,rfl⟩ ⟨m,h⟩
  exact ⟨l++m,by simpa [read,List.foldl_append] using h⟩

theorem scc_eqv (M : DBA A) : Equivalence (scc M) :=
  ⟨fun p => ⟨reach_refl M p,reach_refl M p⟩,fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨reach_trans M h.1 k.1,reach_trans M k.2 h.2⟩⟩

/-- 任意运行的实际有限区段恰为某个有限输入字，包括长度数据。 -/
theorem segment (M : DBA A) (w : Nat→A) (a n : Nat) :
    ∃ l : List A,l.length=n ∧ read M (run M w a) l=run M w (a+n) := by
  induction n with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,h,e⟩ := ih
    refine ⟨l++[w (a+n)],by simp [h],?_⟩
    rw [read,List.foldl_append]
    change M.delta (read M (run M w a) l) (w (a+n))=_
    rw [e]; rfl

theorem reach_run (M : DBA A) (w : Nat→A) {a b : Nat} (h : a≤b) :
    reach M (run M w a) (run M w b) := by
  obtain ⟨l,_,k⟩ := segment M w a (b-a)
  exact ⟨l,by simpa [Nat.add_sub_of_le h] using k⟩

-- 有限状态空间：足够晚之后每个出现的状态都无限次出现。
theorem recurrent_tail {Q : Type} [Finite Q] (r : Nat→Q) :
    ∃ n,∀ m≥n,often (fun j => r j=r m) := by
  classical
  have h (q : Q) : ∃ n,¬often (fun j => r j=q) → ∀ m≥n,r m≠q := by
    by_cases e : often (fun j => r j=q)
    · exact ⟨0,fun k => (k e).elim⟩
    · unfold often at e; push Not at e
      obtain ⟨n,hn⟩ := e
      exact ⟨n,fun _ => hn⟩
  choose N hN using h
  obtain ⟨n,hn⟩ := (finite_range N).bddAbove
  refine ⟨n,fun m hm => ?_⟩
  by_contra e
  exact hN (r m) e m ((hn (mem_range_self (r m))).trans hm) rfl

theorem eventual_scc (M : DBA A) (w : Nat→A) :
    ∃ n,often (fun j => run M w j=run M w n) ∧
      ∀ m≥n,scc M (run M w n) (run M w m) := by
  obtain ⟨n,h⟩ := recurrent_tail (run M w)
  refine ⟨n,h n le_rfl,fun m hm => ⟨reach_run M w hm,?_⟩⟩
  obtain ⟨k,hk,e⟩ := h n le_rfl m
  obtain ⟨l,t⟩ := reach_run M w hk
  exact ⟨l,t.trans e⟩

-- 运行与拼接/循环输入之间的实语义联系。
theorem run_add (M : DBA A) (q : M.Q) (w : Nat→A) (a n : Nat) :
    run_from M q w (a+n) = run_from M (run_from M q w a) (fun j => w (a+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run_from,ih]

theorem run_read (M : DBA A) (q : M.Q) (w : Nat→A) (l : List A)
    (h : ∀ (i : Nat) (hi : i<l.length),w i=l[i]) :
    run_from M q w l.length = read M q l := by
  induction l generalizing q w with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,Nat.add_comm,run_add]
    change run_from M (M.delta q (w 0)) (fun j => w (1+j)) l.length = read M (M.delta q a) l
    rw [h 0 (by simp)]
    apply ih
    intro i hi
    rw [Nat.add_comm]
    exact h (i+1) (by simpa using hi)

def prepend (l : List A) (w : Nat→A) (n : Nat) : A :=
  if h : n<l.length then l[n] else w (n-l.length)

def cycle_word (l : List A) (h : l≠[]) (n : Nat) : A :=
  l[n%l.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h))

theorem prepend_tail (l : List A) (w : Nat→A) :
    (fun j => prepend l w (l.length+j))=w := by
  funext j; simp [prepend]

theorem cycle_shift (l : List A) (h : l≠[]) (k : Nat) :
    (fun j => cycle_word l h (k*l.length+j))=cycle_word l h := by
  funext j; simp [cycle_word,Nat.add_mod]

theorem cycle_prefix (M : DBA A) (q : M.Q) (u v : List A) (h : u++v≠[]) :
    run_from M q (cycle_word (u++v) h) u.length=read M q u := by
  apply run_read
  intro i hi
  have k : i<(u++v).length := by simp; omega
  unfold cycle_word
  calc (u++v)[i%(u++v).length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h)) = (u++v)[i]'k := by congr 1; exact Nat.mod_eq_of_lt k
       _ = u[i] := List.getElem_append_left hi

theorem cycle_return (M : DBA A) (q : M.Q) (l : List A) (h : l≠[]) (e : read M q l=q)
    (k : Nat) : run_from M q (cycle_word l h) (k*l.length)=q := by
  induction k with
  | zero => simp [run_from]
  | succ k ih =>
    rw [Nat.succ_mul,run_add,ih,cycle_shift]
    refine (run_read M q _ l ?_).trans e
    intro i hi; simp [cycle_word,Nat.mod_eq_of_lt hi]

/-- 具体的最终周期无限字；在每次循环中，在指定前段后访问同一状态。 -/
theorem periodic_visit (M : DBA A) (p l u v : List A) (h : l≠[])
    (e : u++v=l) (ret : read M (read M M.start p) l=read M M.start p) (k : Nat) :
    run M (prepend p (cycle_word l h)) (p.length+(k*l.length+u.length)) =
      read M (read M M.start p) u := by
  have hp : run_from M M.start (prepend p (cycle_word l h)) p.length = read M M.start p := by
    apply run_read; intro i hi; simp [prepend,hi]
  change run_from M M.start _ _ = _
  rw [run_add,hp,prepend_tail,run_add,cycle_return M _ l h ret,cycle_shift]
  subst l
  exact cycle_prefix M _ u v h


def product (M N : DBA A) : DBA A where
  Q := M.Q×N.Q
  start := (M.start,N.start)
  delta := fun q a => (M.delta q.1 a,N.delta q.2 a)
  acc := ∅

theorem run_product (M N : DBA A) (w : Nat→A) (n : Nat) :
    run (product M N) w n = (run M w n,run N w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((product M N).delta (run (product M N) w n) (w n)) = _
    rw [ih]; rfl

theorem read_append (M : DBA A) (q : M.Q) (u v : List A) :
    read M q (u++v) = read M (read M q u) v := List.foldl_append

/-- 可达循环 SCC 若同时含两个接受条件，就实际构造一个被两台自动机同时接受的周期尾字。 -/
theorem common_word (M N : DBA A) (w : Nat→A) (n : Nat)
    (hp : often (fun j => run (product M N) w j=run (product M N) w n))
    (q r : (product M N).Q)
    (hq : scc (product M N) (run (product M N) w n) q)
    (hr : scc (product M N) (run (product M N) w n) r)
    (mq : q.1∈M.acc) (nr : r.2∈N.acc) :
    ∃ z,accepts M z ∧ accepts N z := by
  let P := product M N
  let x := run P w n
  obtain ⟨p,_,hpre⟩ := segment P w 0 n
  have hpre' : read P P.start p=x := by simpa [run_from,x] using hpre
  obtain ⟨u,hu⟩ := hq.1
  obtain ⟨v,hv⟩ := reach_trans P hq.2 hr.1
  obtain ⟨s,hs⟩ := hr.2
  obtain ⟨j,hj,e⟩ := hp (n+1)
  obtain ⟨d,hd,he⟩ := segment P w n (j-n)
  have hd' : read P x d=x := by
    change read P (run P w n) d = run P w n
    exact he.trans (by simpa [Nat.add_sub_of_le (by omega : n≤j),P] using e)
  let l := u++v++s++d
  have hl : l≠[] := by
    intro h
    have t := congrArg List.length h
    simp [l,hd] at t
    omega
  have ret : read P (read P P.start p) l=read P P.start p := by
    rw [hpre']; simp only [l,read_append,hu,hv,hs,hd',P,x]
  let z := prepend p (cycle_word l hl)
  have vq (k : Nat) : run P z (p.length+(k*l.length+u.length))=q :=
    (periodic_visit P p l u (v++s++d) hl (by simp [l,List.append_assoc]) ret k).trans
      (by rw [hpre']; exact hu)
  have vr (k : Nat) : run P z (p.length+(k*l.length+(u++v).length))=r :=
    (periodic_visit P p l (u++v) (s++d) hl (by simp [l,List.append_assoc]) ret k).trans
      (by rw [hpre',read_append,hu,hv])
  refine ⟨z,?_,?_⟩
  · intro k
    have h := Nat.le_mul_of_pos_right k (List.length_pos_iff.mpr hl)
    refine ⟨p.length+(k*l.length+u.length),by omega,?_⟩
    have e := congrArg Prod.fst (vq k)
    change (run (product M N) z _).1=q.1 at e
    rw [run_product] at e
    change run M z _∈M.acc
    change run M z _=q.1 at e
    rw [e]; exact mq
  · intro k
    have h := Nat.le_mul_of_pos_right k (List.length_pos_iff.mpr hl)
    refine ⟨p.length+(k*l.length+(u++v).length),by omega,?_⟩
    have e := congrArg Prod.snd (vr k)
    change (run (product M N) z _).2=r.2 at e
    rw [run_product] at e
    change run N z _∈N.acc
    change run N z _=r.2 at e
    rw [e]; exact nr

def mark (M N : DBA A) (x : (product M N).Q) : Prop :=
  ∃ q,scc (product M N) x q ∧ q.1∈M.acc

theorem mark_constant (M N : DBA A) {x y : (product M N).Q}
    (h : scc (product M N) x y) : mark M N x ↔ mark M N y := by
  have E := scc_eqv (product M N)
  exact ⟨fun ⟨q,k,hq⟩ => ⟨q,E.trans (E.symm h) k,hq⟩,
    fun ⟨q,k,hq⟩ => ⟨q,E.trans h k,hq⟩⟩

def with_acc (M : DBA A) (S : Set M.Q) : DBA A := {M with acc := S}

theorem run_change (M : DBA A) (S : Set M.Q) (w : Nat→A) (n : Nat) :
    run (with_acc M S) w n=run M w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.delta (run (with_acc M S) w n) (w n) = M.delta (run M w n) (w n)
    rw [ih]

theorem weak_accept (M : DBA A) (h : weak M) (w : Nat→A) {n : Nat}
    (k : ∀ m≥n,scc M (run M w n) (run M w m)) :
    accepts M w ↔ run M w n∈M.acc := by
  constructor
  · intro e
    obtain ⟨m,hm,t⟩ := e n
    exact (h _ _ (k m hm)).mpr t
  · intro t i
    exact ⟨max i n,le_max_left _ _,(h _ _ (k _ (le_max_right _ _))).mp t⟩

theorem weak_complement (M : DBA A) (h : weak M) (w : Nat→A) :
    accepts (with_acc M M.accᶜ) w ↔ ¬accepts M w := by
  obtain ⟨n,_,k⟩ := eventual_scc M w
  have hw : weak (with_acc M M.accᶜ) := by
    intro p q t
    exact not_congr (h p q t)
  have k' (m : Nat) (hm : m≥n) :
      scc (with_acc M M.accᶜ) (run (with_acc M M.accᶜ) w n) (run (with_acc M M.accᶜ) w m) := by
    rw [run_change,run_change]
    exact k m hm
  rw [weak_accept _ hw w k',weak_accept M h w k,run_change]
  rfl

/-- 双侧语言互补的条件保证积运行所在循环 SCC 的弱标记正好对应第一台接受。 -/
theorem paired_to_weak (M N : DBA A) (c : ∀ w,accepts M w ↔ ¬accepts N w) :
    ∃ K : DBA A,weak K ∧ ∀ w,accepts K w ↔ accepts M w := by
  classical
  let P := product M N
  let K := with_acc P {x | mark M N x}
  have hk : weak K := fun _ _ e => mark_constant M N e
  refine ⟨K,hk,fun w => ?_⟩
  obtain ⟨n,hp,hs⟩ := eventual_scc P w
  have hsk (m : Nat) (hm : m≥n) : scc K (run K w n) (run K w m) := by
    change scc (with_acc P _) _ _
    rw [run_change,run_change]
    exact hs m hm
  rw [weak_accept K hk w hsk]
  change run (with_acc P {x | mark M N x}) w n∈{x | mark M N x} ↔ _
  rw [run_change]; change mark M N (run P w n) ↔ _
  constructor
  · rintro ⟨q,hq,mq⟩
    by_contra k
    have hN : accepts N w := by by_contra hn; exact k ((c w).mpr hn)
    obtain ⟨m,hm,hn⟩ := hN n
    let r := run P w m
    have nr : r.2∈N.acc := by simpa [r,P,run_product] using hn
    obtain ⟨z,h1,h2⟩ := common_word M N w n hp q r hq (hs m hm) mq nr
    exact (c z).mp h1 h2
  · intro h
    obtain ⟨m,hm,e⟩ := h n
    exact ⟨run P w m,hs m hm,by simpa [P,run_product] using e⟩

def deterministic_buchi (W : Set (Nat→A)) :=
  ∃ M : DBA A,∀ w,accepts M w ↔ w∈W
def deterministic_weak (W : Set (Nat→A)) :=
  ∃ M : DBA A,weak M ∧ ∀ w,accepts M w ↔ w∈W

/-- 原纸稿 §4：字语言及其补语言均确定性 Büchi 可识别 iff 字语言确定性弱可识别。 -/
theorem paired_buchi_iff_weak (W : Set (Nat→A)) :
    (deterministic_buchi W ∧ deterministic_buchi Wᶜ) ↔ deterministic_weak W := by
  constructor
  · rintro ⟨⟨M,hM⟩,⟨N,hN⟩⟩
    have c (w : Nat→A) : accepts M w ↔ ¬accepts N w := by
      classical
      rw [hM,hN]; simp
    obtain ⟨K,hK,k⟩ := paired_to_weak M N c
    exact ⟨K,hK,fun w => (k w).trans (hM w)⟩
  · rintro ⟨M,hM,m⟩
    exact ⟨⟨M,m⟩,⟨with_acc M M.accᶜ,fun w => (weak_complement M hM w).trans (not_congr (m w))⟩⟩


-- 将同一台有限状态机当作有限前缀接受机，定义其开放的成功前缀语言。
def prefix_language (M : DBA A) : Set (Nat→A) := {w | ∃ n,run M w n∈M.acc}
def enter_test (M : DBA A) (q : M.Q) := with_acc M {x | scc M q x}

noncomputable def leave_test (M : DBA A) (q : M.Q) : DBA A := by
  classical
  exact {
    Q := M.Q×Bool
    start := (M.start,decide (scc M q M.start))
    delta := fun x a => (M.delta x.1 a,x.2 || decide (scc M q (M.delta x.1 a)))
    acc := {x | x.2=true ∧ ¬scc M q x.1} }

theorem enter_spec (M : DBA A) (q : M.Q) (w : Nat→A) :
    w∈prefix_language (enter_test M q) ↔ ∃ n,scc M q (run M w n) := by
  change (∃ n,scc M q (run (with_acc M {x | scc M q x}) w n)) ↔ _
  simp only [run_change]

theorem leave_run (M : DBA A) (q : M.Q) (w : Nat→A) (n : Nat) :
    (run (leave_test M q) w n).1=run M w n ∧
      ((run (leave_test M q) w n).2=true ↔ ∃ i≤n,scc M q (run M w i)) := by
  classical
  induction n with
  | zero => simp [run_from,leave_test]
  | succ n ih =>
    obtain ⟨h,k⟩ := ih
    constructor
    · change M.delta (run (leave_test M q) w n).1 (w n)=M.delta (run M w n) (w n)
      rw [h]
    · change ((run (leave_test M q) w n).2 || decide (scc M q (M.delta (run (leave_test M q) w n).1 (w n))))=true ↔ _
      rw [h,Bool.or_eq_true, k,decide_eq_true_eq]
      change ((∃ i≤n,scc M q (run M w i)) ∨ scc M q (run M w (n+1))) ↔ _
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨n+1,le_rfl,e⟩
      · rintro ⟨i,hi,e⟩
        rcases lt_or_eq_of_le hi with h|rfl
        · exact .inl ⟨i,by omega,e⟩
        · exact .inr e

theorem leave_spec (M : DBA A) (q : M.Q) (w : Nat→A) :
    w∈prefix_language (leave_test M q) ↔ ∃ i j,i≤j ∧ scc M q (run M w i) ∧ ¬scc M q (run M w j) := by
  change (∃ j,(run (leave_test M q) w j).2=true ∧ ¬scc M q (run (leave_test M q) w j).1) ↔ _
  constructor
  · rintro ⟨j,hs,h⟩
    obtain ⟨e,k⟩ := leave_run M q w j
    obtain ⟨i,hi,he⟩ := k.mp hs
    exact ⟨i,j,hi,he,by rwa [e] at h⟩
  · rintro ⟨i,j,hi,he,hn⟩
    obtain ⟨e,k⟩ := leave_run M q w j
    exact ⟨j,k.mpr ⟨i,hi,he⟩,fun t => hn (e ▸ t)⟩

theorem run_prefix_eq (M : DBA A) (w v : Nat→A) (n : Nat)
    (h : ∀ i<n,w i=v i) : run M w n=run M v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.delta (run M w n) (w n)=M.delta (run M v n) (v n)
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem run_test_open [TopologicalSpace A] [DiscreteTopology A] (M : DBA A) (n : Nat) (S : Set M.Q) :
    IsOpen {w : Nat→A | run M w n∈S} := by
  rw [isOpen_iff_mem_nhds]
  intro w hn
  let U := (Set.Iio n).pi (fun i => {w i})
  have hU : IsOpen U := isOpen_set_pi (Set.finite_lt_nat n) fun _ _ => isOpen_discrete _
  refine Filter.mem_of_superset (hU.mem_nhds (show w∈U from fun _ _ => rfl)) fun v hv => ?_
  have e := run_prefix_eq M v w n (fun i hi => hv i hi)
  change run M v n∈S
  rwa [e]

theorem prefix_open [TopologicalSpace A] [DiscreteTopology A] (M : DBA A) :
    IsOpen (prefix_language M) := by
  have e : prefix_language M = ⋃ n,{w | run M w n∈M.acc} := by ext w; simp [prefix_language]
  rw [e]; exact isOpen_iUnion fun n => run_test_open M n M.acc

theorem prefix_compl_gdelta [TopologicalSpace A] [DiscreteTopology A] (M : DBA A) :
    IsGδ (prefix_language M)ᶜ := by
  have e : (prefix_language M)ᶜ = ⋂ n,{w | run M w n∈M.accᶜ} := by ext w; simp [prefix_language]
  rw [e]; exact IsGδ.iInter_of_isOpen fun n => run_test_open M n M.accᶜ

/-- 弱自动机语言是有限个真正正则开放测试的差的并：进入接受 SCC 而永不离开。
任意状态索引的 SCC 重复不会改变该有限并。 -/
theorem weak_prefix_decomposition (M : DBA A) (h : weak M) :
    {w | accepts M w} = ⋃ q∈M.acc,prefix_language (enter_test M q) \ prefix_language (leave_test M q) := by
  ext w; simp only [mem_ofPred_eq,mem_iUnion,mem_sdiff,enter_spec,leave_spec]
  constructor
  · intro hw
    obtain ⟨n,_,hs⟩ := eventual_scc M w
    let q := run M w n
    refine ⟨q,(weak_accept M h w hs).mp hw,⟨n,(scc_eqv M).refl q⟩,?_⟩
    rintro ⟨i,j,hij,hi,hj⟩
    let k := max j n
    have he : scc M q (run M w k) := hs k (le_max_right _ _)
    exact hj ⟨reach_trans M hi.1 (reach_run M w hij),
      reach_trans M (reach_run M w (le_max_left _ _)) he.2⟩
  · rintro ⟨q,hq,⟨i,hi⟩,hj⟩ n
    let m := max i n
    have hm : scc M q (run M w m) := by
      classical
      by_contra e
      exact hj ⟨i,m,le_max_left _ _,hi,e⟩
    exact ⟨m,le_max_right _ _,(h _ _ hm).mp hq⟩


/-- 原稿的有限布尔组合蕴含义务级拓扑性质，两侧均为 Gδ。 -/
theorem weak_delta [TopologicalSpace A] [DiscreteTopology A] (M : DBA A) (h : weak M) :
    IsGδ {w | accepts M w} ∧ IsGδ ({w | accepts M w}ᶜ) := by
  rw [weak_prefix_decomposition M h]
  constructor
  · exact IsGδ.biUnion (toFinite _) fun q _ =>
      (prefix_open (enter_test M q)).isGδ.inter (prefix_compl_gdelta (leave_test M q))
  · simp only [compl_iUnion,compl_sdiff]
    exact IsGδ.biInter (to_countable _) fun q _ =>
      (prefix_open (leave_test M q)).isGδ.union (prefix_compl_gdelta (enter_test M q))

end WeakBuchi
