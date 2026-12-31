import Std

/-! McNulty §2 四状态自动代数：用幽灵元素给出不可对偶化证明。 -/
namespace AA

abbrev Q := Fin 4
abbrev M := Fin 8
-- 状态编码 0–3，三个字母编码 4–6，默认元编码 7。
def st (x : Q) : M := ⟨x.val,by omega⟩
def z : M := 7
def lt (d : Q) : M := if d=0 then z else ⟨d.val+3,by omega⟩
def mul (x y : M) : M :=
  if x.val<4 ∧ 4≤y.val ∧ y.val≤6 then ⟨(x.val+y.val-3)%4,by omega⟩ else z

theorem st_inj : ∀ x y : Q, st x=st y → x=y := by unfold st; decide
theorem st_ne_z : ∀ x : Q, st x≠z := by unfold st z; decide
theorem st_lt : ∀ t e : Q, e≠2 → mul (st t) (lt (2+e))=st ((t+2)+e) := by
  unfold mul st lt z; decide
theorem mul_z : ∀ x : M, mul x z=z ∧ mul z x=z := by unfold mul z; decide
theorem mul_ss : ∀ x y : Q, mul (st x) (st y)=z := by unfold mul st z; decide
theorem mul_ls : ∀ x y : Q, mul (lt x) (st y)=z := by unfold mul st lt z; decide
theorem mul_ll : ∀ x y : Q, mul (lt x) (lt y)=z := by unfold mul lt z; decide

-- 有限支撑偏差在 Z/4 中求和，零延拓不改变总和。
def sm (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n+1 => sm f n + f n

theorem q_rearrange : ∀ a b c d : Q, (a+b)+(c+d)=(a+c)+(b+d) := by decide
theorem q_sub : ∀ a b c d : Q, (a-b)+(c-d)=(a+c)-(b+d) := by decide
theorem sm_add (f g : Nat → Q) (n : Nat) :
    sm (fun i => f i+g i) n = sm f n + sm g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm,ih]; exact q_rearrange _ _ _ _
theorem sm_sub (f g : Nat → Q) (n : Nat) :
    sm (fun i => f i-g i) n = sm f n - sm g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sm,ih]; exact q_sub _ _ _ _
theorem sm_extend (f : Nat → Q) (n m : Nat) (h : n≤m) (hz : ∀ i,n≤i → f i=0) :
    sm f m=sm f n := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    rw [e]
  | succ m ih =>
    by_cases e : n=m+1
    · subst n; rfl
    · simp only [sm,hz m (by omega),Fin.add_zero]
      exact ih (by omega)

def ind (i j : Nat) : Q := if j=i then 1 else 0
theorem sm_ind (i n : Nat) : sm (ind i) n = if i<n then 1 else 0 := by
  induction n with
  | zero => simp [sm]
  | succ n ih =>
    simp only [sm,ih,ind]
    by_cases a : i<n <;> by_cases b : n=i
    · omega
    · simp [a,b,show i<n+1 by omega]
    · subst i; simp
    · simp [a,b,show ¬i<n+1 by omega]

def eta (i j k : Nat) : Q := ind j k-ind i k

def vs (t : Q) (f : Nat → Q) : Nat → M := fun i => st (t+f i)
def wl (f : Nat → Q) : Nat → M := fun i => lt (2+f i)
def zz : Nat → M := fun _ => z

def closedA (v : Nat → M) : Prop :=
  v=zz ∨
    (∃ t f n, v=vs t f ∧ sm f n=1 ∧ ∀ i,n≤i → f i=0) ∨
    (∃ f n, v=wl f ∧ sm f n=0 ∧ (∀ i,n≤i → f i=0) ∧ ∀ i,f i≠2)

def pmul (v w : Nat → M) : Nat → M := fun i => mul (v i) (w i)

theorem vs_wl (t : Q) (f g : Nat → Q) (hg : ∀ i,g i≠2) :
    pmul (vs t f) (wl g) = vs (t+2) (fun i => f i+g i) := by
  funext i
  change mul (st (t+f i)) (lt (2+g i)) = st ((t+2)+(f i+g i))
  rw [st_lt _ _ (hg i)]
  congr 1
  have h : ∀ a b c : Q, ((a+b)+2)+c=(a+2)+(b+c) := by decide
  exact h _ _ _

theorem closed_mul {v w : Nat → M} (hv : closedA v) (hw : closedA w) :
    closedA (pmul v w) := by
  rcases hv with rfl|⟨t,f,n,rfl,hs,hf⟩|⟨f,n,rfl,hs,hf,he⟩
  · left; funext i; exact (mul_z _).2
  · rcases hw with rfl|⟨t',g,m,rfl,hs',hg⟩|⟨g,m,rfl,hs',hg,hne⟩
    · left; funext i; exact (mul_z _).1
    · left; funext i; exact mul_ss _ _
    · right; left
      refine ⟨t+2,fun i => f i+g i,max n m,vs_wl t f g hne,?_,?_⟩
      · rw [sm_add,sm_extend f n _ (Nat.le_max_left ..) hf,
          sm_extend g m _ (Nat.le_max_right ..) hg,hs,hs']; decide
      · intro i hi
        change f i+g i=0
        rw [hf i (by omega),hg i (by omega)]; decide
  · rcases hw with rfl|⟨t,g,m,rfl,hs',hg⟩|⟨g,m,rfl,hs',hg,hne⟩
    · left; funext i; exact (mul_z _).1
    · left; funext i; exact mul_ls _ _
    · left; funext i; exact mul_ll _ _

abbrev A := {v : Nat → M // closedA v}
def amul (v w : A) : A := ⟨pmul v.1 w.1,closed_mul v.2 w.2⟩

def v (i : Nat) : A := ⟨vs 0 (ind i),.inr (.inl
  ⟨0,ind i,i+1,rfl,by rw [sm_ind]; simp,fun j hj => by
    simp [ind,show j≠i by omega]⟩)⟩

def w (f : Nat → Q) (n : Nat) (hs : sm f n=0) (hf : ∀ i,n≤i → f i=0)
    (he : ∀ i,f i≠2) : A := ⟨wl f,.inr (.inr ⟨f,n,rfl,hs,hf,he⟩)⟩

def w0 : A := w (fun _ => 0) 0 rfl (fun _ _ => rfl) (fun _ => by decide)

theorem eta_sum (i j : Nat) : sm (eta i j) (max i j+1)=0 := by
  unfold eta
  rw [sm_sub,sm_ind,sm_ind]
  simp [show i<max i j+1 by omega,show j<max i j+1 by omega,Fin.sub_self]

theorem eta_support (i j k : Nat) (h : max i j+1≤k) : eta i j k=0 := by
  simp [eta,ind,show k≠i by omega,show k≠j by omega,Fin.sub_self]

theorem eta_ne (i j k : Nat) : eta i j k≠2 := by
  unfold eta ind
  split <;> split <;> decide

def wij (i j : Nat) : A := w (eta i j) (max i j+1) (eta_sum i j) (eta_support i j) (eta_ne i j)

-- 四个互异指标给出互不相交的两个差分，仍是容许的字母元组。
theorem eta_pair_ne {i j k l : Nat} (h : i≠k ∧ i≠l ∧ j≠k ∧ j≠l) (t : Nat) :
    eta i j t + eta k l t ≠ 2 := by
  unfold eta ind
  split <;> split <;> split <;> split <;> simp_all <;> decide

def wijk (i j k l : Nat) (h : i≠k ∧ i≠l ∧ j≠k ∧ j≠l) : A :=
  w (fun t => eta i j t+eta k l t) (max (max i j+1) (max k l+1))
    (by rw [sm_add,sm_extend _ _ _ (Nat.le_max_left ..) (eta_support i j),
      sm_extend _ _ _ (Nat.le_max_right ..) (eta_support k l),eta_sum,eta_sum]; decide)
    (fun t ht => by rw [eta_support i j t (by omega),eta_support k l t (by omega)]; decide)
    (eta_pair_ne h)

-- 核心恒等式来自逐坐标加法；第二式实现指标之间的转移。
theorem v_w0 (i : Nat) : amul (amul (v i) w0) w0 = v i := by
  apply Subtype.ext; funext t
  change mul (mul (st (0+ind i t)) (lt (2+0))) (lt (2+0)) = st (0+ind i t)
  have h : ∀ x : Q,mul (mul (st x) (lt 2)) (lt 2)=st x := by unfold mul st lt z; decide
  exact h _

theorem v_wij (i j : Nat) : amul (amul (v i) (wij i j)) w0 = v j := by
  apply Subtype.ext; funext t
  change mul (mul (st (0+ind i t)) (lt (2+eta i j t))) (lt 2) = st (0+ind j t)
  have h : ∀ x y : Q,x.val≤1 → y.val≤1 →
      mul (mul (st (0+x)) (lt (2+(y-x)))) (lt 2)=st (0+y) := by unfold mul st lt z; decide
  exact h _ _ (by unfold ind; split <;> decide) (by unfold ind; split <;> decide)

theorem v_pair (s i j k l : Nat) (h : i≠k ∧ i≠l ∧ j≠k ∧ j≠l) :
    amul (v s) (wijk i j k l h) =
      amul (amul (amul (v s) (wij i j)) (wij k l)) w0 := by
  apply Subtype.ext; funext t
  change mul (st (0+ind s t)) (lt (2+(eta i j t+eta k l t))) =
    mul (mul (mul (st (0+ind s t)) (lt (2+eta i j t))) (lt (2+eta k l t))) (lt 2)
  have e : ∀ x a b : Q,a≠2 → b≠2 → a+b≠2 →
      mul (st x) (lt (2+(a+b))) =
        mul (mul (mul (st x) (lt (2+a))) (lt (2+b))) (lt 2) := by unfold mul st lt z; decide
  exact e _ _ _ (eta_ne i j t) (eta_ne k l t) (eta_pair_ne h t)

structure Hom where
  f : A → M
  map_mul : ∀ x y,f (amul x y)=mul (f x) (f y)

def hval (h : Hom) (i : Nat) : M := h.f (v i)

theorem h_double (h : Hom) (i : Nat) : mul (mul (hval h i) (h.f w0)) (h.f w0)=hval h i := by
  simpa only [hval,h.map_mul] using congrArg h.f (v_w0 i)

theorem h_move (h : Hom) (i j : Nat) :
    mul (mul (hval h i) (h.f (wij i j))) (h.f w0)=hval h j := by
  simpa only [hval,h.map_mul] using congrArg h.f (v_wij i j)

theorem h_pair (h : Hom) (s i j k l : Nat) (hd : i≠k ∧ i≠l ∧ j≠k ∧ j≠l) :
    mul (hval h s) (h.f (wijk i j k l hd)) =
      mul (mul (mul (hval h s) (h.f (wij i j))) (h.f (wij k l))) (h.f w0) := by
  simpa only [hval,h.map_mul] using congrArg h.f (v_pair s i j k l hd)

-- 以下有限表的断言均是四状态自动代数的直接运算。
theorem double_state : ∀ x y : M, mul (mul x y) y=x → x.val<4 ∨ x=z := by unfold mul z; decide
theorem double_letter : ∀ x y : M,x.val<4 → mul (mul x y) y=x → y=lt 2 := by
  unfold mul lt z; decide
theorem step_no_opposite : ∀ x y w : M,x.val<4 → y.val<4 →
    mul (mul x w) (lt 2)=y → (x.val+2)%4 ≠ y.val := by unfold mul lt z; decide
theorem two_vals : ∀ x y t : M,x.val<4 → y.val<4 → t.val<4 → x≠y →
    (x.val+2)%4≠y.val → (x.val+2)%4≠t.val → (y.val+2)%4≠t.val →
    t=x ∨ t=y := by decide
theorem pair_calc : ∀ x y a b : M, x.val<4 → y.val<4 → x≠y →
    mul (mul x a) (lt 2)=y → mul (mul x b) (lt 2)=y →
    mul (mul (mul x a) b) (lt 2)=x := by unfold mul lt z; decide
theorem no_fixed : ∀ x c : M, x.val<4 → mul x c≠x := by unfold mul z; decide

theorem h_all_state (h : Hom) (hn : ∀ i,hval h i≠z) (i : Nat) :
    (hval h i).val<4 := (double_state _ _ (h_double h i)).resolve_right (hn i)

theorem h_noopp (h : Hom) (hn : ∀ i,hval h i≠z) (i j : Nat) :
    ((hval h i).val+2)%4≠(hval h j).val := by
  have e := double_letter _ _ (h_all_state h hn i) (h_double h i)
  exact step_no_opposite _ _ _ (h_all_state h hn i) (h_all_state h hn j)
    (e ▸ h_move h i j)

theorem h_two (h : Hom) (hn : ∀ i,hval h i≠z) {i j : Nat} (he : hval h i≠hval h j) (k : Nat) :
    hval h k=hval h i ∨ hval h k=hval h j :=
  two_vals _ _ _ (h_all_state h hn i) (h_all_state h hn j) (h_all_state h hn k)
    he (h_noopp h hn i j) (h_noopp h hn i k) (h_noopp h hn j k)

theorem h_unique_repeat (h : Hom) (hn : ∀ i,hval h i≠z)
    {i k j l : Nat} (hik : i≠k) (hjl : j≠l)
    (hi : hval h i=hval h k) (hj : hval h j=hval h l) :
    hval h i=hval h j := by
  by_cases e : hval h i=hval h j
  · exact e
  have hd : i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
    refine ⟨hik,?_,?_,hjl⟩
    · intro h'; subst l; exact e hj.symm
    · intro h'; subst k; exact e hi
  have h0 := double_letter _ _ (h_all_state h hn i) (h_double h i)
  have h1 := h_move h i j
  have h2 := h_move h k l
  rw [h0] at h1 h2
  rw [← hi,← hj] at h2
  have ht := pair_calc _ _ _ _ (h_all_state h hn i) (h_all_state h hn j) e h1 h2
  have hp := h_pair h i i j k l hd
  rw [h0] at hp
  exact False.elim (no_fixed _ _ (h_all_state h hn i) (hp.trans ht))

/-- 同一重复值由前三个坐标确定，并在序列尾部恒定。 -/
def maj (x y t : M) : M := if x=y then x else t

theorem h_tail (h : Hom) : ∃ n,∀ i,n≤i →
    hval h i=maj (hval h 0) (hval h 1) (hval h 2) := by
  by_cases hz : ∃ i,hval h i=z
  · obtain ⟨j,hj⟩ := hz
    have he (i : Nat) : hval h i=z := by
      have hh := h_move h j i
      rw [hj,(mul_z _).2,(mul_z _).2] at hh
      exact hh.symm
    exact ⟨0,fun i _ => by simp [he,maj]⟩
  have hn (i : Nat) : hval h i≠z := fun hi => hz ⟨i,hi⟩
  have rep : ∃ i j : Nat,i≠j ∧ hval h i=maj (hval h 0) (hval h 1) (hval h 2) ∧
      hval h j=maj (hval h 0) (hval h 1) (hval h 2) := by
    by_cases e : hval h 0=hval h 1
    · exact ⟨0,1,by decide,by simp [maj,e],by simp [maj,e]⟩
    · rcases h_two h hn e 2 with h|h
      · exact ⟨0,2,by decide,by simp [maj,e,h],by simp [maj,e]⟩
      · exact ⟨1,2,by decide,by simp [maj,e,h],by simp [maj,e]⟩
  obtain ⟨i,j,hij,hi,hj⟩ := rep
  by_cases he : ∃ k,hval h k≠hval h i
  · obtain ⟨k,hk⟩ := he
    refine ⟨k+1,fun l hl => ?_⟩
    rcases h_two h hn hk.symm l with he|he
    · exact he.trans hi
    · have e := h_unique_repeat h hn hij (show k≠l by omega) (hi.trans hj.symm) he.symm
      exact False.elim (hk e.symm)
  · exact ⟨0,fun l _ => (Classical.byContradiction fun h => he ⟨l,h⟩ : hval h l=hval h i).trans hi⟩

def ghost (h : Hom) : M := maj (hval h 0) (hval h 1) (hval h 2)

def proj (i : Nat) : Hom := ⟨fun a => a.1 i,fun _ _ => rfl⟩

theorem ghost_proj (i : Nat) : ghost (proj i)=st 0 := by
  obtain ⟨n,h⟩ := h_tail (proj i)
  have e := h (max n i+1) (by omega)
  change st (0+ind (max n i+1) i)=ghost (proj i) at e
  simpa [ind,show i≠max n i+1 by omega,Fin.add_zero] using e.symm

/-- 幽灵元组是常值状态 0，但不属于构造的子代数。 -/
theorem ghost_out : ¬closedA (fun _ => st 0) := by
  intro h
  rcases h with h|⟨t,f,n,h,hs,hf⟩|⟨f,n,h,hs,hf,he⟩
  · exact st_ne_z 0 (congrFun h 0)
  · have e := congrFun h n
    change st 0=st (t+f n) at e
    rw [hf n (by omega),Fin.add_zero] at e
    have ht := st_inj _ _ e
    subst t
    have fz (i : Nat) : f i=0 := by
      have e := congrFun h i
      change st 0=st (0+f i) at e
      rw [Fin.zero_add] at e
      exact (st_inj _ _ e).symm
    have sz (m : Nat) : sm f m=0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [sm,ih,fz,Fin.add_zero]
    have e := (sz n).symm.trans hs
    contradiction
  · have e := congrFun h n
    change st 0=lt (2+f n) at e
    rw [hf n (by omega),Fin.add_zero] at e
    exact (show st 0≠lt 2 by unfold st lt z; decide) e

theorem ghost_not_eval : ¬∃ a : A,∀ h,ghost h=h.f a := by
  rintro ⟨a,h⟩
  have e : a.1=(fun _ => st 0) := by
    funext i
    exact (h (proj i)).symm.trans (ghost_proj i)
  exact ghost_out (e ▸ a.2)

/-- Hom(A,M) 子空间的乘积离散拓扑：每点存在有限坐标邻域使值恒定。 -/
def continuous (g : Hom → M) : Prop :=
  ∀ h,∃ l : List A,∀ k,(∀ a,a∈l → h.f a=k.f a) → g h=g k

theorem ghost_cont : continuous ghost := by
  intro h
  refine ⟨[v 0,v 1,v 2],fun k e => ?_⟩
  unfold ghost hval
  rw [e _ (by simp),e _ (by simp),e _ (by simp)]

/-- 任意有限个同态在同一个尾指标处同时取到各自的幽灵值。 -/
theorem common_tail (n : Nat) (f : Fin n → Hom) :
    ∃ N,∀ (i : Fin n) k,N≤k → hval (f i) k=ghost (f i) := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨N,hN⟩ := ih (fun i => f i.succ)
    obtain ⟨K,hK⟩ := h_tail (f 0)
    refine ⟨max N K,fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · exact fun k hk => hK k (by omega)
    · exact fun k hk => hN j k (by omega)

def preserves_rel (g : Hom → M) (n : Nat) (r : (Fin n → M) → Prop) : Prop :=
  ∀ f : Fin n → Hom,(∀ a : A,r (fun i => (f i).f a)) → r (fun i => g (f i))

def preserves_op (g : Hom → M) (n : Nat) (p : (Fin n → M) → Option M) : Prop :=
  ∀ (f : Fin n → Hom) (h : Hom),
    (∀ a : A,p (fun i => (f i).f a)=some (h.f a)) → p (fun i => g (f i))=some (g h)

theorem ghost_rel (n : Nat) (r : (Fin n → M) → Prop) : preserves_rel ghost n r := by
  intro f hf
  obtain ⟨N,hN⟩ := common_tail n f
  have e : (fun i => (f i).f (v N)) = (fun i => ghost (f i)) := funext fun i => hN i N (by omega)
  exact e ▸ hf (v N)

theorem ghost_op (n : Nat) (p : (Fin n → M) → Option M) : preserves_op ghost n p := by
  intro f h hp
  obtain ⟨N,hN⟩ := common_tail n f
  obtain ⟨K,hK⟩ := h_tail h
  have e : (fun i => (f i).f (v (max N K))) = (fun i => ghost (f i)) :=
    funext fun i => hN i _ (by omega)
  have hh := hp (v (max N K))
  rw [e] at hh
  change p (fun i => ghost (f i)) = some (hval h (max N K)) at hh
  rw [hK _ (Nat.le_max_right ..)] at hh
  exact hh

/-- 任意有限元关系与（可部分定义的）运算。实际相容的 alter ego 是其特例。 -/
structure Alter where
  rel : (n : Nat) → ((Fin n → M) → Prop) → Prop
  op : (n : Nat) → ((Fin n → M) → Option M) → Prop

def morph (E : Alter) (g : Hom → M) : Prop :=
  continuous g ∧
  (∀ n r,E.rel n r → preserves_rel g n r) ∧
  (∀ n p,E.op n p → preserves_op g n p)

/-- 对任意 finitary alter ego，A⊆M^ℕ 的自然求值映射都不满射。
    因此四状态代数 M 不可自然对偶化；无需调用外部幽灵元素准则。 -/
theorem not_dualizable (E : Alter) :
    ∃ g : Hom → M,morph E g ∧ ¬∃ a : A,∀ h,g h=h.f a :=
  ⟨ghost,⟨ghost_cont,fun n r _ => ghost_rel n r,fun n p _ => ghost_op n p⟩,ghost_not_eval⟩

end AA
