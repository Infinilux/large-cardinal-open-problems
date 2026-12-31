import Cores.EffectiveLob

/-! Onoprienko–Vereshchagin §8(10)：纯三角模态片段的精确公理化。 -/
namespace PT
open EL (F S IT D)

inductive M where
  | var : Nat → M
  | bot : M
  | imp : M → M → M
  | conj : M → M → M
  | disj : M → M → M
  | box : M → M

def neg (p : M) := M.imp p .bot
def iffM (p q : M) := M.conj (.imp p q) (.imp q p)

def enc : M → F .pb
  | .var n => .var n
  | .bot => .bot
  | .imp p q => .imp (enc p) (enc q)
  | .conj p q => .conj (enc p) (enc q)
  | .disj p q => .disj (enc p) (enc q)
  | .box p => .prf (.ask (enc p))

/-- 擦除 ?，将 ! 译为三角。命题变量可作任意重命名（含选用新变量）。 -/
def t (g : Nat → Nat) : {s : S} → F s → M
  | .pb, .var n => .var n
  | .pr, .var n => .var (g n)
  | _, .bot => .bot
  | _, .imp p q => .imp (t g p) (t g q)
  | _, .conj p q => .conj (t g p) (t g q)
  | _, .disj p q => .disj (t g p) (t g q)
  | _, .ask p => t g p
  | _, .prf p => .box (t g p)

theorem t_enc (g : Nat → Nat) (p : M) : t g (enc p)=p := by
  induction p <;> simp_all [enc,t]

def be (V : Nat → Prop) (W : M → Prop) : M → Prop
  | .var n => V n
  | .bot => False
  | .imp p q => be V W p → be V W q
  | .conj p q => be V W p ∧ be V W q
  | .disj p q => be V W p ∨ be V W q
  | .box p => W p

def Taut (p : M) := ∀ V W,be V W p

inductive Pos : M → Prop where
  | bot : Pos .bot
  | box (p : M) : Pos (.box p)
  | conj {p q} : Pos p → Pos q → Pos (.conj p q)
  | disj {p q} : Pos p → Pos q → Pos (.disj p q)

/-- iGL + 方框经典重言式；布尔标志控制附加的稳定性方案 (S)。 -/
inductive L (b : Bool) : M → Prop where
  | ipc {p} : IT [] (enc p) → L b p
  | k (p q) : L b (.imp (.box (.imp p q)) (.imp (.box p) (.box q)))
  | lob (p) : L b (.imp (.box (.imp (.box p) p)) (.box p))
  | classical {p} : Taut p → L b (.box p)
  | stable {p} : b=true → Pos p → L b (.imp (neg (neg p)) p)
  | mp {p q} : L b (.imp p q) → L b p → L b q
  | nec {p} : L b p → L b (.box p)

def full : EL.Flags := ⟨true,true,false,false⟩
variable {b : Bool}

theorem l_comp {p q r : M} (h : L b (.imp p q)) (k : L b (.imp q r)) : L b (.imp p r) := by
  refine .mp (.mp (.ipc ?_) h) k
  simp only [enc]
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.impE (p := enc q) (.hyp (by simp))
    (IT.impE (p := enc p) (.hyp (by simp)) (.hyp (by simp)))

theorem l_pair {p q r t u : M} (h : L b (.imp p q)) (k : L b (.imp r t))
    (l : L b (.imp q (.imp t u))) : L b (.imp (.conj p r) u) := by
  refine .mp (.mp (.mp (.ipc ?_) h) k) l
  simp only [enc]
  apply IT.impI
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.impE (p := enc t) (IT.impE (p := enc q) (.hyp (by simp))
    (IT.impE (p := enc p) (.hyp (by simp)) (IT.andL (q := enc r) (.hyp (by simp)))))
    (IT.impE (p := enc r) (.hyp (by simp)) (IT.andR (p := enc p) (.hyp (by simp))))

theorem l_cases {p q r : M} (h : L b (.imp p r)) (k : L b (.imp q r)) :
    L b (.imp (.disj p q) r) := by
  refine .mp (.mp (.ipc ?_) h) k
  simp only [enc]
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.orE (p := enc p) (q := enc q) (.hyp (by simp))
    (IT.impE (p := enc p) (.hyp (by simp)) (.hyp (by simp)))
    (IT.impE (p := enc q) (.hyp (by simp)) (.hyp (by simp)))

theorem l_mono {p q : M} (h : L b (.imp p q)) : L b (.imp (.box p) (.box q)) :=
  .mp (.k p q) (.nec h)

/-- 4 由 iGL 的 K 与 Löb 推出，不额外设为公理。 -/
theorem l_four (p : M) : L b (.imp (.box p) (.box (.box p))) := by
  let q := M.conj p (.box p)
  have a : L b (.imp q p) := .ipc (.impI (IT.andL (q := enc (.box p)) (.hyp (by simp [q,enc]))))
  have c : L b (.imp q (.box p)) := .ipc (.impI (IT.andR (p := enc p) (.hyp (by simp [q,enc]))))
  have h := l_mono a
  have k : L b (.imp p (.imp (.box q) q)) := by
    refine .mp (.ipc ?_) h
    simp only [enc,q]
    apply IT.impI
    apply IT.impI
    apply IT.impI
    exact .andI (.hyp (by simp)) (IT.impE (p := enc (.box q)) (.hyp (by simp [q,enc])) (.hyp (by simp [q,enc])))
  exact l_comp (l_comp (l_mono k) (.lob q)) (l_mono c)

theorem l_pos {p : M} (hp : Pos p) : L b (.imp p (.box p)) := by
  induction hp with
  | bot => exact .ipc (.impI (.botE (.hyp (by simp [enc]))))
  | box p => exact l_four p
  | conj hp hq ip iq =>
    rename_i p q
    have h : L b (.imp p (.imp q (.conj p q))) :=
      .ipc (.impI (.impI (.andI (.hyp (by simp)) (.hyp (by simp)))))
    exact l_pair ip iq (l_comp (l_mono h) (.k q (.conj p q)))
  | disj hp hq ip iq =>
    rename_i p q
    have h : L b (.imp p (.disj p q)) := .ipc (.impI (.orL (.hyp (by simp))))
    have k : L b (.imp q (.disj p q)) := .ipc (.impI (.orR (.hyp (by simp))))
    exact l_cases (l_comp ip (l_mono h)) (l_comp iq (l_mono k))

theorem t_sig (g : Nat → Nat) {p : F .pb} (h : EL.Sig p) : Pos (t g p) := by
  induction h with
  | bot => exact .bot
  | atom p => exact .box _
  | conj _ _ ip iq => exact .conj ip iq
  | disj _ _ ip iq => exact .disj ip iq

theorem t_it (g : Nat → Nat) {Γ : List (F .pb)} {p} (h : IT Γ p) :
    IT (Γ.map (fun q => enc (t g q))) (enc (t g p)) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | impI h ih => exact .impI ih
  | impE h k ih ik => exact .impE ih ik
  | andI h k ih ik => exact .andI ih ik
  | andL h ih => exact .andL ih
  | andR h ih => exact .andR ih
  | orL h ih => exact .orL ih
  | orR h ih => exact .orR ih
  | orE h k l ih ik il => exact .orE ih ik il
  | botE h ih => exact .botE ih

theorem t_be (g : Nat → Nat) (V : Nat → Prop) (W : M → Prop) : ∀ p : F .pr,
    be V W (t g p) ↔ EL.be (V ∘ g) (fun q => be V W (t g q)) p
  | .var n => by simp [t,be,EL.be,Function.comp_def]
  | .bot => by simp [t,be,EL.be]
  | .imp p q => by simp only [t,be,EL.be]; exact imp_congr (t_be g V W p) (t_be g V W q)
  | .conj p q => by simp only [t,be,EL.be]; exact and_congr (t_be g V W p) (t_be g V W q)
  | .disj p q => by simp only [t,be,EL.be]; exact or_congr (t_be g V W p) (t_be g V W q)
  | .ask p => by simp [t,EL.be]

theorem l_refl_iff (p : M) : L b (iffM p p) := by
  apply L.ipc
  simp only [iffM,enc]
  exact .andI (.impI (.hyp (by simp))) (.impI (.hyp (by simp)))

/-- 按两类推导同时归纳：问题线直接翻译，命题线前面必须加方框。 -/
def line (g : Nat → Nat) : {s : S} → F s → M
  | .pb,p => t g p
  | .pr,p => .box (t g p)

theorem forward (g : Nat → Nat) {s : S} {p : F s} (h : D full EL.empty p) : L true (line g p) := by
  induction h with
  | hyp h => contradiction
  | a1 h => exact .classical (fun V W => (t_be g V W _).mpr (h _ _))
  | a2 h => exact .ipc (t_it g h)
  | a3 p q => exact .k _ _
  | a4i p q | a4c p q | a4d p q => exact .nec (l_refl_iff _)
  | a4b => exact .nec (l_refl_iff _)
  | a5 _ h => exact l_pos (t_sig g h)
  | a6 p _ => exact .lob _
  | a7 h => exact .stable rfl (t_sig g h)
  | a5p e _ | a6p _ e => contradiction
  | mp h k ih ik =>
    rename_i s p q
    cases s with
    | pb => exact .mp ih ik
    | pr => exact .mp (.mp (.k (t g p) (t g q)) ih) ik
  | ato h ih => exact ih
  | pto h ih => exact .nec ih

-- 反向翻译；经典重言式在 ? 之下折叠为经典命题逻辑。
def collapse : M → F .pr
  | .var n => .ask (.var n)
  | .bot => .bot
  | .imp p q => .imp (collapse p) (collapse q)
  | .conj p q => .conj (collapse p) (collapse q)
  | .disj p q => .disj (collapse p) (collapse q)
  | .box p => .ask (enc (.box p))

theorem collapse_be (V : Nat → Prop) (W : F .pb → Prop) (p : M) :
    EL.be V W (collapse p) ↔ be (fun i => W (.var i)) (fun q => W (enc (.box q))) p := by
  induction p <;> simp_all [collapse,EL.be,be]

theorem collapse_iff (p : M) : D full EL.empty (EL.iffF (.ask (enc p)) (collapse p)) := by
  induction p with
  | var n | box n => exact .a1 (by intro V W; simp [enc,collapse,EL.iffF,EL.be])
  | bot => exact .a4b
  | imp p q ip iq =>
    refine .mp (.mp (.mp (.a1 ?_) (.a4i (enc p) (enc q))) ip) iq
    intro V W; simp [enc,collapse,EL.iffF,EL.be]; grind
  | conj p q ip iq =>
    refine .mp (.mp (.mp (.a1 ?_) (.a4c (enc p) (enc q))) ip) iq
    intro V W; simp [enc,collapse,EL.iffF,EL.be]; grind
  | disj p q ip iq =>
    refine .mp (.mp (.mp (.a1 ?_) (.a4d (enc p) (enc q))) ip) iq
    intro V W; simp [enc,collapse,EL.iffF,EL.be]; grind

theorem enc_sig {p : M} (h : Pos p) : EL.Sig (enc p) := by
  induction h with
  | bot => exact .bot
  | box p => exact .atom _
  | conj _ _ ip iq => exact .conj ip iq
  | disj _ _ ip iq => exact .disj ip iq

theorem backward {p : M} (h : L true p) : D full EL.empty (enc p) := by
  induction h with
  | ipc h => exact .a2 h
  | k p q =>
    have h : D full EL.empty (.imp (.ask (enc (.imp p q))) (.imp (.ask (enc p)) (.ask (enc q)))) :=
      EL.c_from (.a4i (enc p) (enc q)) (by intro V W; simp [enc,EL.iffF,EL.be] <;> grind)
    exact EL.p_comp (EL.transfer h) (.a3 _ _)
  | lob p =>
    have h : D full EL.empty (.imp (.ask (enc (.imp (.box p) p))) (.imp (EL.box (.ask (enc p))) (.ask (enc p)))) :=
      EL.c_from (.a4i (enc (.box p)) (enc p)) (by intro V W; simp [enc,EL.box,EL.iffF,EL.be] <;> grind)
    exact EL.p_comp (EL.transfer h) (.a6 _ rfl)
  | classical h =>
    rename_i p
    have hc : D full EL.empty (collapse p) :=
      .a1 (fun V W => (collapse_be V W p).mpr (h _ _))
    have hi : D full EL.empty (.imp (collapse p) (.ask (enc p))) :=
      EL.c_from (collapse_iff p) (by intro V W; simp [EL.iffF,EL.be])
    exact .ato (.mp hi hc)
  | stable _ h => exact .a7 (enc_sig h)
  | mp h k ih ik => exact .mp ih ik
  | nec h ih => exact .ato (.pto ih)

/-- 原问题的精确演绎等价：iGL + □经典重言式 + 正模态稳定性 (S)。 -/
theorem pure_triangle (p : M) : D full EL.empty (enc p) ↔ L true p := by
  constructor
  · intro h
    have k := forward id h
    simpa only [line,t_enc] using k
  · exact backward

-- 五点反框架：直觉主义根 0 上方是 1、2；两个独立模态终点 3、4。
def leR (x y : Fin 5) : Prop := x=y ∨ (x=0 ∧ (y=1 ∨ y=2))
def relR (x y : Fin 5) : Prop :=
  ((x=0 ∨ x=1) ∧ y=3) ∨ ((x=0 ∨ x=2) ∧ y=4)

theorem le_refl : ∀ x : Fin 5,leR x x := by unfold leR; decide
theorem le_trans : ∀ x y z : Fin 5,leR x y → leR y z → leR x z := by unfold leR; decide
theorem rel_down : ∀ x y z : Fin 5,leR x y → relR y z → relR x z := by unfold leR relR; decide
theorem target_max : ∀ x y z : Fin 5,relR x y → leR y z → y=z := by unfold leR relR; decide
theorem target_end : ∀ x y z : Fin 5,relR x y → ¬relR y z := by unfold relR; decide

def ev (V : Nat → Fin 5 → Prop) : M → Fin 5 → Prop
  | .var n,x => V n x
  | .bot,_ => False
  | .imp p q,x => ∀ y,leR x y → ev V p y → ev V q y
  | .conj p q,x => ev V p x ∧ ev V q x
  | .disj p q,x => ev V p x ∨ ev V q x
  | .box p,x => ∀ y,relR x y → ev V p y

theorem ev_mono {V : Nat → Fin 5 → Prop} (hV : ∀ n x y,leR x y → V n x → V n y)
    (p : M) (x y : Fin 5) (h : leR x y) : ev V p x → ev V p y := by
  induction p generalizing x y with
  | var n => exact hV n x y h
  | bot => exact id
  | imp p q ip iq => exact fun hp z hz => hp z (le_trans _ _ _ h hz)
  | conj p q ip iq => exact fun ⟨hp,hq⟩ => ⟨ip x y h hp,iq x y h hq⟩
  | disj p q ip iq => exact fun hp => hp.elim (fun h' => .inl (ip x y h h')) (fun h' => .inr (iq x y h h'))
  | box p ih => exact fun hp z hz => hp z (rel_down _ _ _ h hz)

/-- 复用原两类型系统的 IPC 自然演绎，并对五点直觉主义框架证明可靠性。 -/
theorem it_frame {V : Nat → Fin 5 → Prop} (hV : ∀ n x y,leR x y → V n x → V n y)
    {Γ : List (F .pb)} {p} (h : IT Γ p) (x : Fin 5)
    (hΓ : ∀ q,q∈Γ → ev V (t id q) x) : ev V (t id p) x := by
  induction h generalizing x with
  | hyp h => exact hΓ _ h
  | impI h ih =>
    intro y hxy hp
    exact ih y (fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hp)
      (fun hq => ev_mono hV (t id q) x y hxy (hΓ q hq)))
  | impE _ _ ip iq => exact ip x hΓ x (le_refl x) (iq x hΓ)
  | andI _ _ ip iq => exact ⟨ip x hΓ,iq x hΓ⟩
  | andL _ ip => exact (ip x hΓ).1
  | andR _ ip => exact (ip x hΓ).2
  | orL _ ip => exact .inl (ip x hΓ)
  | orR _ ip => exact .inr (ip x hΓ)
  | orE _ _ _ ip iq ir =>
    rcases ip x hΓ with hp|hq
    · exact iq x (fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hp) (hΓ q))
    · exact ir x (fun q hq' => (List.mem_cons.mp hq').elim (fun e => e.symm ▸ hq) (hΓ q))
  | botE _ ip => exact False.elim (ip x hΓ)

theorem max_boolean (V : Nat → Fin 5 → Prop) (x : Fin 5) (h : ∀ y,leR x y → x=y)
    (p : M) : ev V p x ↔ be (fun i => V i x) (fun q => ev V (.box q) x) p := by
  induction p with
  | var i => rfl
  | bot => rfl
  | imp p q ip iq =>
    have e : ev V (.imp p q) x ↔ (ev V p x → ev V q x) := by
      exact ⟨fun k => k x (le_refl x),fun k y hy => (h y hy).symm ▸ k⟩
    exact e.trans (imp_congr ip iq)
  | conj p q ip iq => exact and_congr ip iq
  | disj p q ip iq => exact or_congr ip iq
  | box p ih => rfl

theorem base_sound {V : Nat → Fin 5 → Prop} (hV : ∀ n x y,leR x y → V n x → V n y)
    {p : M} (h : L false p) : ∀ x,ev V p x := by
  induction h with
  | ipc h =>
    intro x
    have r := it_frame hV h x (by simp)
    simpa only [t_enc] using r
  | k p q =>
    intro x y hxy hp z hyz hq w hr
    exact hp w (rel_down _ _ _ hyz hr) w (le_refl w) (hq w hr)
  | lob p =>
    intro x y hxy h z hyz
    exact h z hyz z (le_refl z) (fun w hw => False.elim (target_end _ _ _ hyz hw))
  | classical h =>
    intro x y hxy
    exact (max_boolean V y (fun z => target_max x y z hxy) _).mpr (h _ _)
  | stable e _ => contradiction
  | mp _ _ ip iq => exact fun x => ip x x (le_refl x) (iq x)
  | nec _ ip => exact fun x y _ => ip y

def val (n : Nat) (x : Fin 5) : Prop := (n=0 ∧ x=3) ∨ (n=1 ∧ x=4)

theorem val_mono : ∀ n x y,leR x y → val n x → val n y := by
  intro n x y h k
  rcases h with rfl|⟨rfl,_⟩
  · exact k
  · simp [val] at k

def witness : M := .disj (.box (.var 0)) (.box (.var 1))
def missing : M := .imp (neg (neg witness)) witness

theorem missing_fails : ¬ev val missing 0 := by
  have no : ¬ev val witness 0 := by
    rintro (h|h)
    · exact (show ¬val 0 4 by unfold val; decide) (h 4 (by unfold relR; decide))
    · exact (show ¬val 1 3 by unfold val; decide) (h 3 (by unfold relR; decide))
  have e1 : ∀ y : Fin 5,relR 1 y → y=3 := by unfold relR; decide
  have e2 : ∀ y : Fin 5,relR 2 y → y=4 := by unfold relR; decide
  have t1 : ev val witness 1 := .inl (fun y hy => (e1 y hy).symm ▸ (show val 0 3 by unfold val; decide))
  have t2 : ev val witness 2 := .inr (fun y hy => (e2 y hy).symm ▸ (show val 1 4 by unfold val; decide))
  have nn : ev val (neg (neg witness)) 0 := by
    intro y hy h
    rcases hy with e|⟨_,e|e⟩
    · subst y
      exact h 1 (by unfold leR; decide) t1
    · subst y
      exact h 1 (le_refl 1) t1
    · subst y
      exact h 2 (le_refl 2) t2
  intro h
  exact no (h 0 (le_refl 0) nn)

/-- 原猜想严格不足：稳定性析取实例已构成反例。 -/
theorem conjecture_strict :
    D full EL.empty (enc missing) ∧ ¬L false missing := by
  refine ⟨(pure_triangle missing).mpr (.stable rfl (.disj (.box _) (.box _))),?_⟩
  exact fun h => missing_fails (base_sound val_mono h 0)

end PT
