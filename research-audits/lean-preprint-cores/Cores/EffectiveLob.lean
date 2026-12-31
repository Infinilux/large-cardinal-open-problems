import Std

/-! Onoprienko–Vereshchagin §8(2),(3)：有效性公理与可证性公理的区别。 -/
namespace EL

inductive S where | pr | pb
inductive F : S → Type where
  | var {s} : Nat → F s
  | bot {s} : F s
  | imp {s} : F s → F s → F s
  | conj {s} : F s → F s → F s
  | disj {s} : F s → F s → F s
  | ask : F .pb → F .pr
  | prf : F .pr → F .pb

variable {s : S}
def neg (p : F s) := F.imp p .bot
def iffF (p q : F s) := F.conj (.imp p q) (.imp q p)
def box (p : F .pr) := F.ask (.prf p)

inductive Sig : F .pb → Prop where
  | bot : Sig .bot
  | atom (p : F .pr) : Sig (.prf p)
  | conj {p q} : Sig p → Sig q → Sig (.conj p q)
  | disj {p q} : Sig p → Sig q → Sig (.disj p q)

/-- 经典重言式把 ?-公式视为独立原子。 -/
def be (V : Nat → Prop) (W : F .pb → Prop) : F .pr → Prop
  | .var i => V i
  | .bot => False
  | .imp p q => be V W p → be V W q
  | .conj p q => be V W p ∧ be V W q
  | .disj p q => be V W p ∨ be V W q
  | .ask p => W p

def CT (p : F .pr) : Prop := ∀ V W,be V W p

/-- 直觉主义命题逻辑的自然演绎；非命题连接词作为原子。 -/
inductive IT : List (F .pb) → F .pb → Prop where
  | hyp {Γ : List (F .pb)} {p} : p∈Γ → IT Γ p
  | impI {Γ : List (F .pb)} {p q} : IT (p::Γ) q → IT Γ (.imp p q)
  | impE {Γ : List (F .pb)} {p q} : IT Γ (.imp p q) → IT Γ p → IT Γ q
  | andI {Γ : List (F .pb)} {p q} : IT Γ p → IT Γ q → IT Γ (.conj p q)
  | andL {Γ : List (F .pb)} {p q} : IT Γ (.conj p q) → IT Γ p
  | andR {Γ : List (F .pb)} {p q} : IT Γ (.conj p q) → IT Γ q
  | orL {Γ : List (F .pb)} {p q} : IT Γ p → IT Γ (.disj p q)
  | orR {Γ : List (F .pb)} {p q} : IT Γ q → IT Γ (.disj p q)
  | orE {Γ : List (F .pb)} {p q r} : IT Γ (.disj p q) → IT (p::Γ) r → IT (q::Γ) r → IT Γ r
  | botE {Γ : List (F .pb)} {p} : IT Γ .bot → IT Γ p

structure Flags where
  e5 : Bool
  e6 : Bool
  p5 : Bool
  p6 : Bool

abbrev Hyp := (s : S) → F s → Prop

/-- 源论文的两类型 Hilbert 演绎，四个标志分别控制 A5、A6 及其方框版本。 -/
inductive D (f : Flags) (H : Hyp) : {s : S} → F s → Prop where
  | hyp {s : S} {p : F s} : H s p → D f H p
  | a1 {p} : CT p → D f H p
  | a2 {p} : IT [] p → D f H p
  | a3 (p q : F .pr) : D f H (.imp (.prf (.imp p q)) (.imp (.prf p) (.prf q)))
  | a4i (p q : F .pb) : D f H (iffF (.ask (.imp p q)) (.imp (.ask p) (.ask q)))
  | a4c (p q : F .pb) : D f H (iffF (.ask (.conj p q)) (.conj (.ask p) (.ask q)))
  | a4d (p q : F .pb) : D f H (iffF (.ask (.disj p q)) (.disj (.ask p) (.ask q)))
  | a4b : D f H (iffF (.ask .bot) .bot)
  | a5 {p} : f.e5=true → Sig p → D f H (.imp p (.prf (.ask p)))
  | a6 (p : F .pr) : f.e6=true → D f H (.imp (.prf (.imp (box p) p)) (.prf p))
  | a7 {p} : Sig p → D f H (.imp (neg (neg p)) p)
  | a5p {p} : f.p5=true → Sig p → D f H (.imp (.ask p) (box (.ask p)))
  | a6p (p : F .pr) : f.p6=true → D f H (.imp (box (.imp (box p) p)) (box p))
  | mp {s : S} {p q : F s} : D f H (.imp p q) → D f H p → D f H q
  | ato {p} : D f H p → D f H (.prf p)
  | pto {p} : D f H p → D f H (.ask p)

def empty : Hyp := fun _ _ => False
def weak : Flags := ⟨false,false,true,true⟩

-- 只用 A1/A2 与 MP 的演绎组合，绝不在局部假设下使用类型转换规则。
variable {f : Flags} {H : Hyp}

theorem c_from {p q : F .pr} (h : D f H p) (k : CT (.imp p q)) : D f H q :=
  .mp (.a1 k) h

theorem transfer {p q : F .pr} (h : D f H (.imp p q)) :
    D f H (.imp (.prf p) (.prf q)) :=
  .mp (.a3 p q) (.ato h)

theorem p_comp {p q r : F .pb} (h : D f H (.imp p q)) (k : D f H (.imp q r)) :
    D f H (.imp p r) := by
  refine .mp (.mp (.a2 ?_) h) k
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.impE (p := q) (.hyp (by simp)) (IT.impE (p := p) (.hyp (by simp)) (.hyp (by simp)))

theorem p_pair {p q r t : F .pb} (h : D f H (.imp p q)) (k : D f H (.imp r t))
    {u : F .pb} (l : D f H (.imp q (.imp t u))) : D f H (.imp (.conj p r) u) := by
  refine .mp (.mp (.mp (.a2 ?_) h) k) l
  apply IT.impI
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.impE (p := t) (IT.impE (p := q) (.hyp (by simp))
    (IT.impE (p := p) (.hyp (by simp)) (IT.andL (q := r) (.hyp (by simp)))))
    (IT.impE (p := r) (.hyp (by simp)) (IT.andR (p := p) (.hyp (by simp))))

theorem p_cases {p q r : F .pb} (h : D f H (.imp p r)) (k : D f H (.imp q r)) :
    D f H (.imp (.disj p q) r) := by
  refine .mp (.mp (.a2 ?_) h) k
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.orE (p := p) (q := q) (.hyp (by simp))
    (IT.impE (p := p) (.hyp (by simp)) (.hyp (by simp)))
    (IT.impE (p := q) (.hyp (by simp)) (.hyp (by simp)))

theorem p_same {p q r : F .pb} (h : D f H (.imp p (.imp q r)))
    (k : D f H (.imp p q)) : D f H (.imp p r) := by
  refine .mp (.mp (.a2 ?_) h) k
  apply IT.impI
  apply IT.impI
  apply IT.impI
  exact IT.impE (p := q) (IT.impE (p := p) (.hyp (by simp)) (.hyp (by simp)))
    (IT.impE (p := p) (.hyp (by simp)) (.hyp (by simp)))

theorem prK (p q : F .pr) : D f H (.imp (box (.imp p q)) (.imp (box p) (box q))) := by
  have h : D f H (.ask (.imp (.prf (.imp p q)) (.imp (.prf p) (.prf q)))) := .pto (.a3 p q)
  have h1 := D.a4i (f := f) (H := H) (.prf (.imp p q)) (.imp (.prf p) (.prf q))
  have h2 := D.a4i (f := f) (H := H) (.prf p) (.prf q)
  refine .mp (.mp (.mp (.a1 ?_) h) h1) h2
  intro V W
  simp only [be,iffF,box]
  grind

theorem box_mono {p q : F .pr} (h : D f H (.imp p q)) :
    D f H (.imp (box p) (box q)) := .mp (prK p q) (.pto (.ato h))

/-- A6 单独即可推出 !A→!□A；令 B=A∧□A 并使用其 Löb 实例。 -/
theorem atomic_from_a6 (hf : f.e6=true) (p : F .pr) :
    D f H (.imp (.prf p) (.prf (box p))) := by
  let b := F.conj p (box p)
  have h : D f H (.imp b p) := .a1 (by intro V W; simp [b,be] <;> grind)
  have h1 := box_mono h
  have h2 : D f H (.imp p (.imp (box b) b)) :=
    c_from h1 (by intro V W; simp [b,be]; grind)
  have h3 : D f H (.imp b (box p)) := .a1 (by intro V W; simp [b,be] <;> grind)
  exact p_comp (p_comp (transfer h2) (.a6 b hf)) (transfer h3)

/-- 用 Σ 的归纳将原子共反射扩张到整个原文 A5 方案。 -/
theorem a5_from_a6 (hf : f.e6=true) {p : F .pb} (h : Sig p) :
    D f H (.imp p (.prf (.ask p))) := by
  induction h with
  | bot => exact .a2 (.impI (.botE (.hyp (by simp))))
  | atom p => exact atomic_from_a6 hf p
  | conj hp hq ip iq =>
    rename_i p q
    have h : D f H (.imp (.ask p) (.imp (.ask q) (.ask (.conj p q)))) :=
      c_from (.a4c p q) (by intro V W; simp [iffF,be] <;> grind)
    have k := p_comp (transfer h) (.a3 (.ask q) (.ask (.conj p q)))
    exact p_pair ip iq k
  | disj hp hq ip iq =>
    rename_i p q
    have h : D f H (.imp (.ask p) (.ask (.disj p q))) :=
      c_from (.a4d p q) (by intro V W; simp [iffF,be] <;> grind)
    have k : D f H (.imp (.ask q) (.ask (.disj p q))) :=
      c_from (.a4d p q) (by intro V W; simp [iffF,be] <;> grind)
    exact p_cases (p_comp ip (transfer h)) (p_comp iq (transfer k))

/-- A5 与可证性 Löb (A6□) 合起来推出有效性 Löb (A6)。 -/
theorem a6_from_a5_p6 (h5 : f.e5=true) (h6 : f.p6=true) (p : F .pr) :
    D f H (.imp (.prf (.imp (box p) p)) (.prf p)) := by
  have h : D f H (.imp (.prf (.imp (box p) p)) (.prf (box (.imp (box p) p)))) :=
    .a5 h5 (.atom _)
  have k := p_comp h (transfer (.a6p p h6))
  exact p_same (.a3 (box p) p) k

-- 三个命题指标 0,1,2，四个问题点中 0,1,2 为标记点，3 为附加点。
abbrev W : S → Type | .pr => Fin 3 | .pb => Fin 4

def mark (t : Fin 3) : Fin 4 := ⟨t.val,by omega⟩
def consult (w : Fin 4) (t : Fin 3) : Prop := (w=1 ∧ t=2) ∨ (w=3 ∧ t=1)

abbrev Val := (s : S) → Nat → W s → Prop

def tr (V : Val) : {s : S} → F s → W s → Prop
  | _, .var i, w => V _ i w
  | _, .bot, _ => False
  | _, .imp p q, w => tr V p w → tr V q w
  | _, .conj p q, w => tr V p w ∧ tr V q w
  | _, .disj p q, w => tr V p w ∨ tr V q w
  | _, .ask p, t => tr V p (mark t)
  | _, .prf p, w => ∀ t, consult w t → tr V p t

theorem tr_be (V : Val) (t : Fin 3) : ∀ p : F .pr,
    tr V p t ↔ be (fun i => V .pr i t) (fun q => tr V q (mark t)) p
  | .var i => by simp only [tr,be]
  | .bot => by simp only [tr,be]
  | .imp p q => by simp only [tr,be]; exact imp_congr (tr_be V t p) (tr_be V t q)
  | .conj p q => by simp only [tr,be]; exact and_congr (tr_be V t p) (tr_be V t q)
  | .disj p q => by simp only [tr,be]; exact or_congr (tr_be V t p) (tr_be V t q)
  | .ask p => by simp only [tr,be]

theorem it_sound (V : Val) (w : Fin 4) {Γ : List (F .pb)} {p} (h : IT Γ p)
    (hΓ : ∀ q,q∈Γ → tr V q w) : tr V p w := by
  induction h with
  | hyp h => exact hΓ _ h
  | impI h ih =>
    intro hp
    exact ih (fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hp) (hΓ q))
  | impE _ _ ih iq => exact (ih hΓ) (iq hΓ)
  | andI _ _ ih iq => exact ⟨ih hΓ,iq hΓ⟩
  | andL _ ih => exact (ih hΓ).1
  | andR _ ih => exact (ih hΓ).2
  | orL _ ih => exact .inl (ih hΓ)
  | orR _ ih => exact .inr (ih hΓ)
  | orE _ _ _ ih ip iq =>
    rcases ih hΓ with hp|hq
    · exact ip (fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hp) (hΓ q))
    · exact iq (fun q hr => (List.mem_cons.mp hr).elim (fun e => e.symm ▸ hq) (hΓ q))
  | botE _ ih => exact False.elim (ih hΓ)

theorem consult_mark (t u : Fin 3) : consult (mark t) u ↔ t=1 ∧ u=2 := by
  have h : ∀ t u : Fin 3,consult (mark t) u ↔ t=1 ∧ u=2 := by unfold consult mark; decide
  exact h t u

theorem box_tr (V : Val) (p : F .pr) (t : Fin 3) :
    tr V (box p) t ↔ (t=1 → tr V p 2) := by
  change (∀ u : Fin 3, consult (mark t) u → tr V p u) ↔ _
  simp only [consult_mark]
  exact ⟨fun h e => h 2 ⟨e,rfl⟩,fun h u ⟨e,hu⟩ => hu.symm ▸ h e⟩

theorem sig_step (V : Val) {p : F .pb} (h : Sig p) :
    tr V (.ask p) 1 → tr V (.ask p) 2 := by
  induction h with
  | bot => exact id
  | atom p => intro _; exact (box_tr V p 2).mpr (by intro h; contradiction)
  | conj _ _ ih iq => exact fun ⟨hp,hq⟩ => ⟨ih hp,iq hq⟩
  | disj _ _ ih iq => exact fun h => h.elim (fun hp => .inl (ih hp)) (fun hq => .inr (iq hq))

/-- 整个削弱演绎的可靠性，允许固定赋值下的全局前提。 -/
theorem weak_sound (V : Val) {H : Hyp}
    (hh : ∀ s p,H s p → ∀ w,tr V p w) {s : S} {p : F s}
    (h : D weak H p) : ∀ w,tr V p w := by
  classical
  induction h with
  | hyp h => exact hh _ _ h
  | a1 h => exact fun t => (tr_be V t _).mpr (h _ _)
  | a2 h => exact fun w => it_sound V w h (by simp)
  | a3 p q => exact fun w h k t ht => (h t ht) (k t ht)
  | a4i p q | a4c p q | a4d p q => exact fun _ => ⟨id,id⟩
  | a4b => exact fun _ => ⟨id,id⟩
  | a5 hf _ | a6 _ hf => contradiction
  | a7 h => exact fun _ h => Classical.byContradiction h
  | a5p _ h =>
    intro t hp
    apply (box_tr V _ t).mpr
    intro e; subst t
    exact sig_step V h hp
  | a6p p _ =>
    intro t h
    apply (box_tr V p t).mpr
    intro e; subst t
    have hp := (box_tr V (.imp (box p) p) 1).mp h rfl
    exact hp ((box_tr V p 2).mpr (by intro h; contradiction))
  | mp _ _ ih iq => exact fun w => ih w (iq w)
  | ato _ ih => exact fun w t _ => ih t
  | pto _ ih => exact fun t => ih (mark t)

def pVar : F .pr := .var 0
def qVar : F .pr := .var 1
def A5 : F .pb := .imp (.prf pVar) (.prf (box pVar))
def A6 (p : F .pr) : F .pb := .imp (.prf (.imp (box p) p)) (.prf p)
def fp : F .pb := .prf (iffF pVar (.imp (box pVar) qVar))
def fixed : Hyp
  | .pb,p => p=fp
  | .pr,_ => False

def V5 : Val
  | .pr, i,t => i=0 ∧ t=1
  | .pb, _,_ => False

def V0 : Val := fun _ _ _ => False

theorem a5_failure : ¬tr V5 A5 3 := by
  intro h
  have he : tr V5 (.prf pVar) 3 := by
    intro t ht
    have e : t=1 := (ht.resolve_left (fun e => (show (3 : Fin 4)≠1 by decide) e.1)).2
    exact ⟨rfl,e⟩
  have hb := h he 1 (.inr ⟨rfl,rfl⟩)
  have hf := (box_tr V5 pVar 1).mp hb rfl
  exact (show (2 : Fin 3)≠1 by decide) hf.2

theorem a6_failure : ¬tr V0 (A6 pVar) 3 := by
  intro h
  have he : tr V0 (.prf (.imp (box pVar) pVar)) 3 := by
    intro t ht hb
    have e : t=1 := (ht.resolve_left (fun e => (show (3 : Fin 4)≠1 by decide) e.1)).2
    subst t
    exact (box_tr V0 pVar 1).mp hb rfl
  exact h he 1 (.inr ⟨rfl,rfl⟩)

theorem weak_no_a5 : ¬D weak empty A5 := by
  intro h
  exact a5_failure (weak_sound V5 (by intro s p h; contradiction) h 3)

theorem weak_no_a6 : ¬D weak empty (A6 pVar) := by
  intro h
  exact a6_failure (weak_sound V0 (by intro s p h; contradiction) h 3)

theorem fp_true (t : Fin 3) : tr V5 (iffF pVar (.imp (box pVar) qVar)) t := by
  have e : ∀ t : Fin 3,tr V5 pVar t ↔ t=1 := by simp [tr,pVar,V5]
  have eq : ∀ t : Fin 3, ¬tr V5 qVar t := by simp [tr,qVar,V5]
  change (tr V5 pVar t → (tr V5 (box pVar) t → tr V5 qVar t)) ∧
    ((tr V5 (box pVar) t → tr V5 qVar t) → tr V5 pVar t)
  rw [e t,box_tr, e 2]
  by_cases h : t=1
  · simp [h]
  · simp [h,eq t]

theorem fixed_true (s : S) (p : F s) (hh : fixed s p) : ∀ w,tr V5 p w := by
  cases s with
  | pr => contradiction
  | pb =>
    have e : p=fp := hh
    subst p
    exact fun w t _ => fp_true t

theorem fixed_no_a6 : ¬D weak fixed (A6 qVar) := by
  intro h
  have hf := weak_sound V5 fixed_true h 3
  have he : tr V5 (.prf (.imp (box qVar) qVar)) 3 := by
    intro t ht hb
    have e : t=1 := (ht.resolve_left (fun e => (show (3 : Fin 4)≠1 by decide) e.1)).2
    subst t
    have h := (box_tr V5 qVar 1).mp hb rfl
    exact False.elim (by have h' : 1=0 := h.1; contradiction)
  have e := hf he 1 (.inr ⟨rfl,rfl⟩)
  have hn : 1=0 := e.1
  contradiction

/-- §8(2),(3)：仅有可证性版本不能推出有效性版本，即使添加指定固定点前提。 -/
theorem effective_separation :
    ¬D weak empty A5 ∧ ¬D weak empty (A6 pVar) ∧ ¬D weak fixed (A6 qVar) :=
  ⟨weak_no_a5,weak_no_a6,fixed_no_a6⟩

end EL
