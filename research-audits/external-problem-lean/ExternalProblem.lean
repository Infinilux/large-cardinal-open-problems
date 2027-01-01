import Cores.EffectiveLob
set_option warningAsError true

/-! # 外部问题演绎中的 A7 与 A9 独立性
沿用 EL 的双类型语言；内部系统验证全局真值，外部规则只验证指定点。 -/
namespace ExternalProblem
open EL
variable {s : S}

inductive ConjSig : F .pb → Prop where
  | bot : ConjSig .bot
  | atom (p : F .pr) : ConjSig (.prf p)
  | conj {p q} : ConjSig p → ConjSig q → ConjSig (.conj p q)

-- K 选择保留的 A7 实例：空集合、合取式或全体 Σ-式。
inductive IntD (K : F .pb → Prop) : {s : S} → F s → Prop where
  | a1 {p} : CT p → IntD K p
  | a2 {p} : IT [] p → IntD K p
  | a3 (p q : F .pr) : IntD K (.imp (.prf (.imp p q)) (.imp (.prf p) (.prf q)))
  | a4i (p q : F .pb) : IntD K (iffF (.ask (.imp p q)) (.imp (.ask p) (.ask q)))
  | a4c (p q : F .pb) : IntD K (iffF (.ask (.conj p q)) (.conj (.ask p) (.ask q)))
  | a4d (p q : F .pb) : IntD K (iffF (.ask (.disj p q)) (.disj (.ask p) (.ask q)))
  | a4b : IntD K (iffF (.ask .bot) .bot)
  | a5 {p} : Sig p → IntD K (.imp p (.prf (.ask p)))
  | a6 (p : F .pr) : IntD K (.imp (.prf (.imp (box p) p)) (.prf p))
  | a7 {p} : K p → IntD K (.imp (neg (neg p)) p)
  | mp {s : S} {p q : F s} : IntD K (.imp p q) → IntD K p → IntD K q
  | ato {p : F .pr} : IntD K p → IntD K (.prf p)
  | pto {p : F .pb} : IntD K p → IntD K (.ask p)
inductive ExtD (K : F .pb → Prop) (b : Bool) : {s : S} → F s → Prop where
  | internal {s : S} {p : F s} : IntD K p → ExtD K b p
  | a8 (p : F .pr) : ExtD K b (.imp (box p) p)
  | a9 (p : F .pb) : b=true → ExtD K b (.imp (.prf (.ask p)) (neg (neg p)))
  | mp {s : S} {p q : F s} : ExtD K b (.imp p q) → ExtD K b p → ExtD K b q
  | pto {p : F .pb} : ExtD K b p → ExtD K b (.ask p)

abbrev P := Option Bool
abbrev ple (a b : P) := a = none ∨ a = b
private theorem ple_refl (a : P) : ple a a := Or.inr rfl
private theorem ple_trans {a b c : P} (e : ple a b) (f : ple b c) : ple a c := by
  rcases e with h|rfl
  · exact Or.inl h
  · exact f
private theorem ple_max (t : Bool) (w : P) (h : ple (some t) w) : w = some t :=
  (h.resolve_left (by simp)).symm
-- 问题框架只要求预序、极大点与每点的极大扩张；三点叉是特例。
structure ProblemFrame where
  W : Type
  Top : Type
  le : W → W → Prop
  refl : ∀ w, le w w
  trans : ∀ {a b c}, le a b → le b c → le a c
  inc : Top → W
  maximal : ∀ t w, le (inc t) w → w = inc t
  extendMax : ∀ w, ∃ t, le w (inc t)
abbrev forkFrame : ProblemFrame :=
  ⟨P,Bool,ple,ple_refl,ple_trans,some,ple_max,fun w => ⟨w.getD false,by cases w <;> simp [ple]⟩⟩
abbrev Pt (W : Type) : S → Type | .pr => Unit | .pb => W

structure Sem extends ProblemFrame where
  I : Type
  R : I → I → Prop
  wf : WellFounded fun j i => R i j
  C : I → W → I → Prop
  down : ∀ i a b j, le a b → C i b j → C i a j
  closed : ∀ i a j z, C i a j → R j z → C i a z
  mark : I → Top
  marked : ∀ i j, C i (inc (mark i)) j ↔ R i j
  vp : Nat → I → Prop
  vb : Nat → I → W → Prop
  pers : ∀ n i a b, le a b → vb n i a → vb n i b

def ev (M : Sem) : {s : S} → F s → M.I → Pt M.W s → Prop
  | .pr,.var n,i,_ => M.vp n i | .pb,.var n,i,w => M.vb n i w
  | _,.bot,_,_ => False
  | .pr,.imp p q,i,w => ev M p i w → ev M q i w
  | .pb,.imp p q,i,w => ∀ v, M.le w v → ev M p i v → ev M q i v
  | _,.conj p q,i,w => ev M p i w ∧ ev M q i w
  | _,.disj p q,i,w => ev M p i w ∨ ev M q i w
  | _,.ask p,i,_ => ev M p i (M.inc (M.mark i))
  | _,.prf p,i,w => ∀ j, M.C i w j → ev M p j ()

theorem ev_pers (M : Sem) (i : M.I) : ∀ (p : F .pb) {a b : M.W},
    M.le a b → ev M p i a → ev M p i b
  | .var n,a,b,e,h => M.pers n i a b e h
  | .bot,_,_,_,h => h
  | .imp _p _q,_,_,e,h => fun v f => h v (M.trans e f)
  | .conj p q,_,_,e,h => ⟨ev_pers M i p e h.1,ev_pers M i q e h.2⟩
  | .disj p q,_,_,e,h => h.imp (ev_pers M i p e) (ev_pers M i q e)
  | .prf _p,a,b,e,h => fun j f => h j (M.down i a b j e f)
theorem max_imp (M : Sem) (i : M.I) (t : M.Top) (p q : F .pb) :
    ev M (.imp p q) i (M.inc t) ↔ (ev M p i (M.inc t) → ev M q i (M.inc t)) := by
  exact ⟨fun h => h _ (M.refl _),fun h w e => by rw [M.maximal t w e]; exact h⟩
theorem dn_max (M : Sem) (i : M.I) (p : F .pb) (w : M.W) :
    ev M (neg (neg p)) i w ↔ ∀ t, M.le w (M.inc t) → ev M p i (M.inc t) := by
  constructor
  · intro h t e
    exact Classical.byContradiction fun hp => h _ e ((max_imp M i t p .bot).mpr hp)
  · intro h v e hv
    obtain ⟨t,hv'⟩ := M.extendMax v
    exact hv (M.inc t) hv' (h t (M.trans e hv'))
private theorem ev_be (M : Sem) (i : M.I) : ∀ p : F .pr,
    ev M p i () ↔ be (fun n => M.vp n i) (fun q => ev M q i (M.inc (M.mark i))) p
  | .var _ | .bot | .ask _ => by simp only [ev, be]
  | .imp p q => by simp only [ev, be]; exact imp_congr (ev_be M i p) (ev_be M i q)
  | .conj p q => by simp only [ev, be]; exact and_congr (ev_be M i p) (ev_be M i q)
  | .disj p q => by simp only [ev, be]; exact or_congr (ev_be M i p) (ev_be M i q)
private theorem ev_it {Γ : List (F .pb)} {p : F .pb} (h : IT Γ p) (M : Sem) (i : M.I)
    (w : M.W) (a : ∀ q ∈ Γ, ev M q i w) : ev M p i w := by
  induction h generalizing w with
  | hyp h => exact a _ h
  | impI _ ih =>
    intro v e hp
    exact ih v (fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hp) (fun h => ev_pers M i q e (a q h)))
  | impE _ _ ih jh => exact ih w a w (M.refl _) (jh w a)
  | andI _ _ ih jh => exact ⟨ih w a,jh w a⟩
  | andL _ ih => exact (ih w a).1
  | andR _ ih => exact (ih w a).2
  | orL _ ih => exact Or.inl (ih w a)
  | orR _ ih => exact Or.inr (ih w a)
  | orE _ _ _ ih jh kh =>
    rcases ih w a with hp|hq
    · exact jh w (fun q h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hp) (a q))
    · exact kh w (fun q h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hq) (a q))
  | botE _ ih => exact False.elim (ih w a)

private theorem sig_move (M : Sem) {p : F .pb} (h : Sig p) {i j : M.I} {w : M.W}
    (c : M.C i w j) (e : ev M p i w) : ev M p j (M.inc (M.mark j)) := by
  induction h with
  | bot => exact e
  | atom p => exact fun z hz => e z (M.closed i w j z c ((M.marked j z).mp hz))
  | conj _ _ ih jh => exact ⟨ih e.1,jh e.2⟩
  | disj _ _ ih jh => exact e.imp ih jh
private theorem ev_lob (M : Sem) (p : F .pr) (i : M.I) (w : M.W)
    (h : ev M (.prf (.imp (box p) p)) i w) : ev M (.prf p) i w := by
  intro j hj
  induction j using M.wf.induction with
  | h j ih =>
    exact h j hj (fun z hz => ih z ((M.marked j z).mp hz) (M.closed i w j z hj ((M.marked j z).mp hz)))

-- 真实咨询集合的并覆盖保证所有单个 ! 式稳定；合取由归纳保持。
def cover (M : Sem) := ∀ i w j, M.C i w j → ∃ t, M.le w (M.inc t) ∧ M.C i (M.inc t) j
private theorem atom_stable (M : Sem) (h : cover M) {p : F .pb} (c : ConjSig p)
    (i : M.I) (w : M.W) (hp : ev M (neg (neg p)) i w) : ev M p i w := by
  have hm := (dn_max M i p w).mp hp
  clear hp
  induction c with
  | bot => obtain ⟨t,e⟩ := M.extendMax w; exact hm t e
  | atom a =>
    intro j hj; obtain ⟨t,e,k⟩ := h i w j hj; exact hm t e j k
  | conj _ _ ih jh => exact ⟨ih (fun t e => (hm t e).1),jh (fun t e => (hm t e).2)⟩

def glob (M : Sem) (p : F s) := ∀ i w, ev M p i w
theorem int_sound {K : F .pb → Prop} {p : F s} (h : IntD K p) (M : Sem) (hk : ∀ p, K p → ∀ i w, ev M (neg (neg p)) i w → ev M p i w) :
    glob M p := by
  induction h with
  | a1 h => rintro i ⟨⟩; exact (ev_be M i _).mpr (h _ _)
  | a2 h => exact fun i w => ev_it h M i w (by simp)
  | a3 p q =>
    intro i w v e a u f b j hj
    exact a j (M.down i v u j f hj) (b j hj)
  | a4i p q => rintro i ⟨⟩; exact ⟨(max_imp M i (M.mark i) p q).mp,(max_imp M i (M.mark i) p q).mpr⟩
  | a4c p q => rintro i ⟨⟩; exact ⟨id,id⟩
  | a4d p q => rintro i ⟨⟩; exact ⟨id,id⟩
  | a4b => rintro i ⟨⟩; exact ⟨id,id⟩
  | a5 h => exact fun i w v _ e j c => sig_move M h c e
  | a6 p => exact fun i w v _ h => ev_lob M p i v h
  | a7 c => exact fun i _ v _ hp => hk _ c i v hp
  | @mp s p q _ _ ih jh =>
    cases s with
    | pr => exact fun i w => ih i w (jh i w)
    | pb => exact fun i w => ih i w w (M.refl _) (jh i w)
  | ato _ ih => exact fun _ _ j _ => ih j ()
  | pto _ ih => exact fun i _ => ih i (M.inc (M.mark i))

def des (M : Sem) (o : M.I) (p : F s) := ∀ w, ev M p o w
theorem ext_sound {K : F .pb → Prop} {b : Bool} {p : F s} (h : ExtD K b p) (M : Sem) (o : M.I)
    (hk : ∀ p, K p → ∀ i w, ev M (neg (neg p)) i w → ev M p i w) (a8 : ∀ p, des M o (.imp (box p) p))
    (a9 : b=true → ∀ p, des M o (.imp (.prf (.ask p)) (neg (neg p)))) : des M o p := by
  induction h with
  | internal h => exact int_sound h M hk o
  | a8 p => exact a8 p
  | a9 p e => exact a9 e p
  | @mp s p q _ _ ih jh =>
    cases s with
    | pr => exact fun w => ih w (jh w)
    | pb => exact fun w => ih w w (M.refl _) (jh w)
  | pto _ ih => exact fun _ => ih (M.inc (M.mark o))

-- 两条有限层链，另有顶层 o 与孤立点 j。m 控制顶层两极大点是否分别咨询两链。
abbrev Ix := (Bool × Nat) ⊕ Bool
abbrev fin (t : Bool) (n : Nat) : Ix := .inl (t,n)
abbrev o : Ix := .inr false
abbrev ghost : Ix := .inr true
def chain (t : Bool) : Ix → Prop
  | .inl (u,_) => u = t | .inr _ => False
def rel : Ix → Ix → Prop
  | .inl (t,n),.inl (u,k) => t=u ∧ k<n
  | .inr false,.inl (t,_) => t=false
  | _,_ => False
def consult (m : Bool) : Ix → P → Ix → Prop
  | .inl a,_,j => rel (.inl a) j
  | .inr true,_,_ => False
  | .inr false,some t,j => chain (m && t) j
  | .inr false,none,j => chain false j ∨ (if m then chain true j else j=ghost)
def ix_mark : Ix → Bool
  | .inl (t,_) => t | .inr _ => false
def atom (a : Nat) (t : Bool) : Prop := if a=0 then t=false else t=true
def vp (a : Nat) : Ix → Prop
  | .inl (t,_) => atom a t | .inr false => atom a false | .inr true => False

private theorem rel_wf : WellFounded (fun j i => rel i j) := by
  have f (n : Nat) : ∀ t, Acc (fun j i => rel i j) (fin t n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t; apply Acc.intro; intro j e
      rcases j with ⟨u,k⟩|u
      · exact ih k e.2 u
      · exact e.elim
  refine ⟨fun i => ?_⟩
  rcases i with ⟨t,n⟩|t
  · exact f n t
  · apply Acc.intro; intro j e
    cases t
    · rcases j with ⟨u,k⟩|u
      · exact f k u
      · exact e.elim
    · cases j <;> exact e.elim
private theorem rel_chain {j z : Ix} {t : Bool} (h : chain t j) (e : rel j z) : chain t z := by
  rcases j with ⟨u,k⟩|u
  · rcases z with ⟨v,l⟩|v
    · exact e.1.symm.trans h
    · exact e.elim
  · exact h.elim
private theorem rel_trans {i j z : Ix} (h : rel i j) (e : rel j z) : rel i z := by
  rcases i with ⟨t,n⟩|t <;> rcases j with ⟨u,k⟩|u <;> rcases z with ⟨v,l⟩|v <;>
    try exact False.elim (by assumption)
  · exact ⟨h.1.trans e.1,Nat.lt_trans e.2 h.2⟩
  · cases t
    · exact e.1.symm.trans h
    · exact h.elim
  · cases t <;> exact h.elim
  · cases t <;> cases u <;> exact h.elim
private theorem c_down (m : Bool) (i : Ix) (a b : P) (j : Ix)
    (h : ple a b) (c : consult m i b j) : consult m i a j := by
  rcases h with rfl|rfl
  · rcases i with ⟨t,n⟩|t
    · cases b <;> exact c
    · cases t
      · cases b with
        | none => exact c
        | some b => cases m <;> cases b <;> simp_all [consult]
      · exact c
  · exact c
private theorem c_closed (m : Bool) (i : Ix) (w : P) (j z : Ix)
    (h : consult m i w j) (e : rel j z) : consult m i w z := by
  cases i with
  | inl p => exact rel_trans h e
  | inr t =>
    cases t
    · cases w with
      | some t => exact rel_chain h e
      | none =>
        rcases h with h|h
        · exact Or.inl (rel_chain h e)
        · cases m
          · have h' : j=ghost := h; subst j; cases z <;> exact e.elim
          · exact Or.inr (rel_chain h e)
    · exact h.elim
private theorem c_mark (m : Bool) (i j : Ix) :
    consult m i (some (ix_mark i)) j ↔ rel i j := by
  rcases i with ⟨t,n⟩|t
  · exact Iff.rfl
  · cases t <;> rcases j with ⟨u,n⟩|u <;> simp [consult,chain,rel,ix_mark]
abbrev model (m : Bool) : Sem where
  toProblemFrame := forkFrame
  I := Ix
  R := rel
  wf := rel_wf
  C := consult m
  down := c_down m
  closed := c_closed m
  mark := ix_mark
  marked := c_mark m
  vp := vp
  vb := fun _ _ _ => False
  pers := fun _ _ _ _ _ h => h

private theorem cover_disj : cover (model true) := by
  intro i w j h
  rcases i with ⟨t,n⟩ | t
  · exact ⟨w.getD false,by cases w <;> simp [ple],h⟩
  · cases t
    · cases w with
      | none =>
        rcases h with h|h
        · exact ⟨false,Or.inl rfl,h⟩
        · exact ⟨true,Or.inl rfl,h⟩
      | some w => exact ⟨w,Or.inr rfl,h⟩
    · exact h.elim

-- ! 每增加一层，稳定所需的有限层深度增加一；? 不增加深度。
def depth : {s : S} → F s → Nat
  | _,.var _ | _,.bot => 0
  | _,.imp p q | _,.conj p q | _,.disj p q => max (depth p) (depth q)
  | _,.ask p => depth p | _,.prf p => depth p+1
abbrev at_mark : (s : S) → Bool → Pt P s
  | .pr,_ => () | .pb,t => some t
def lim (m : Bool) : {s : S} → F s → Bool → Prop
  | .pr,.var a,t => atom a t | .pb,.var _,_ => False
  | _,.bot,_ => False
  | _,.imp p q,t => lim m p t → lim m q t
  | _,.conj p q,t => lim m p t ∧ lim m q t
  | _,.disj p q,t => lim m p t ∨ lim m q t
  | _,.ask p,t => lim m p t
  | _,.prf p,t => ∀ n, ev (model m) p (fin t n) ()
private theorem fin_prf (m t : Bool) (n : Nat) (p : F .pr) (w : P) :
    ev (model m) (.prf p) (fin t n) w ↔ ∀ k, k<n → ev (model m) p (fin t k) () := by
  constructor
  · intro h k e; exact h _ ⟨rfl,e⟩
  · rintro h (⟨u,k⟩|u) e
    · have eq : t=u := e.1; subst u; exact h k e.2
    · exact e.elim
private theorem fin_lim (m : Bool) {s : S} (p : F s) (t : Bool) (n : Nat) (h : depth p ≤ n) :
    ev (model m) p (fin t n) (at_mark s t) ↔ lim m p t := by
  induction p generalizing n with
  | @var s a => cases s <;> exact Iff.rfl
  | @bot s => cases s <;> exact Iff.rfl
  | @imp s p q ih jh =>
    have hp := ih n (Nat.le_trans (Nat.le_max_left _ _) h)
    have hq := jh n (Nat.le_trans (Nat.le_max_right _ _) h)
    cases s
    · exact imp_congr hp hq
    · exact (max_imp (model m) (fin t n) t p q).trans (imp_congr hp hq)
  | conj p q ih jh =>
    simp only [ev, lim]
    exact and_congr (ih n (Nat.le_trans (Nat.le_max_left _ _) h)) (jh n (Nat.le_trans (Nat.le_max_right _ _) h))
  | disj p q ih jh =>
    simp only [ev, lim]
    exact or_congr (ih n (Nat.le_trans (Nat.le_max_left _ _) h)) (jh n (Nat.le_trans (Nat.le_max_right _ _) h))
  | ask p ih => exact ih n h
  | prf p ih =>
    apply (fin_prf m t n p _).trans
    constructor
    · intro a k
      by_cases e : k<n
      · exact a k e
      have hp : depth p < n := h
      exact (ih k (Nat.le_trans (Nat.le_of_lt hp) (Nat.le_of_not_gt e))).mpr
        ((ih (depth p) (Nat.le_refl _)).mp (a _ hp))
    · exact fun a k _ => a k

private theorem top_prf (m t : Bool) (p : F .pr) :
    ev (model m) (.prf p) o (some t) ↔ lim m (.prf p) (m && t) := by
  constructor
  · intro h n; exact h _ rfl
  · rintro h (⟨u,n⟩|u) e
    · have k : u=(m && t) := e; subst u; exact h n
    · exact e.elim
private theorem top_pb (m t : Bool) : ∀ p : F .pb,
    ev (model m) p o (some t) ↔ lim m p (m && t)
  | .var _ | .bot => Iff.rfl
  | .imp p q => (max_imp (model m) o t p q).trans (imp_congr (top_pb m t p) (top_pb m t q))
  | .conj p q => and_congr (top_pb m t p) (top_pb m t q)
  | .disj p q => or_congr (top_pb m t p) (top_pb m t q)
  | .prf p => top_prf m t p
private theorem top_pr (m : Bool) : ∀ p : F .pr, ev (model m) p o () ↔ lim m p false
  | .var _ | .bot => Iff.rfl
  | .imp p q => imp_congr (top_pr m p) (top_pr m q)
  | .conj p q => and_congr (top_pr m p) (top_pr m q)
  | .disj p q => or_congr (top_pr m p) (top_pr m q)
  | .ask p => by
    change ev (model m) p o (some false) ↔ lim m p false; simpa only [Bool.and_false] using top_pb m false p
private theorem top_a8 (m : Bool) (p : F .pr) : des (model m) o (.imp (box p) p) := by
  rintro ⟨⟩ h
  exact (top_pr m p).mpr ((fin_lim m p false (depth p) (Nat.le_refl _)).mp (h _ ((c_mark m o (fin false (depth p))).mpr rfl)))
private theorem top_a9 (m : Bool) (p : F .pb) :
    des (model m) o (.imp (.prf (.ask p)) (neg (neg p))) := by
  intro w v _ h
  apply (dn_max (model m) o p v).mpr
  intro t e
  have hv := ev_pers (model m) o (.prf (.ask p)) e h
  exact (top_pb m t p).mpr ((fin_lim m p (m && t) (depth p) (Nat.le_refl _)).mp (hv _ rfl))

/-- §8(7)：删除 A7 后，单个 ! 式的双重否定消去不是外部定理。 -/
theorem atomic_independent :
    ¬ ExtD (fun _ => False) true (.imp (neg (neg (.prf (.var 0)))) (.prf (.var 0))) := by
  intro h
  have snd := ext_sound h (model false) o (fun _ h => h.elim) (top_a8 false) (fun _ => top_a9 false)
  have dn : ev (model false) (neg (neg (.prf (.var 0)))) o none :=
    (dn_max (model false) o _ none).mpr (by intro t _ j hj; rcases j with ⟨u,n⟩|u <;> simp_all [consult,chain,model,ev,vp,atom])
  have a := snd none none (ple_refl _) dn
  exact a ghost (Or.inr rfl)

/-- 保留全部单式及合取式 A7 后，析取式 A7 仍非外部定理。 -/
theorem disj_independent :
    let p : F .pb := .disj (.prf (.var 0)) (.prf (.var 1))
    ¬ ExtD ConjSig true (.imp (neg (neg p)) p) := by
  dsimp only
  intro h
  have snd := ext_sound h (model true) o (fun _ c => atom_stable (model true) cover_disj c) (top_a8 true) (fun _ => top_a9 true)
  let p : F .pb := .disj (.prf (.var 0)) (.prf (.var 1))
  have dn : ev (model true) (neg (neg p)) o none := (dn_max (model true) o p none).mpr (by
    intro t _; cases t
    · exact Or.inl (by intro j hj; rcases j with ⟨u,n⟩|u <;> simp_all [consult,chain,model,ev,vp,atom])
    · exact Or.inr (by intro j hj; rcases j with ⟨u,n⟩|u <;> simp_all [consult,chain,model,ev,vp,atom]))
  rcases snd none none (ple_refl _) dn with h|h
  · have e : true=false := h (fin true 0) (Or.inr rfl); cases e
  · have e : false=true := h (fin false 0) (Or.inl rfl); cases e
-- §8(8)：没有 A9 时外部规则不能新证任何问题式；A8 只产生命题。
private def extracted {K : F .pb → Prop} : {s : S} → F s → Prop
  | .pr,_ => True | .pb,p => IntD K p
private theorem no_a9_extract {K : F .pb → Prop} {p : F s} (h : ExtD K false p) :
    extracted (K := K) p := by
  induction h with
  | @internal s p h => cases s; exact True.intro; exact h
  | a8 => exact True.intro
  | a9 _ e => contradiction
  | @mp s p q _ _ ih jh => cases s; exact True.intro; exact IntD.mp ih jh
  | pto => exact True.intro

abbrev tiny : Sem where
  toProblemFrame := forkFrame
  I := Unit
  R := fun _ _ => False
  wf := ⟨fun i => Acc.intro i (fun _ h => h.elim)⟩
  C := fun _ _ _ => False
  down := fun _ _ _ _ _ h => h
  closed := fun _ _ _ _ h _ => h
  mark := fun _ => false
  marked := fun _ _ => Iff.rfl
  vp := fun _ _ => False
  vb := fun _ _ _ => False
  pers := fun _ _ _ _ _ h => h
private theorem tiny_flat {p : F .pb} (h : Sig p) (w v : P) :
    ev tiny p () w ↔ ev tiny p () v := by
  induction h with
  | bot => exact Iff.rfl
  | atom _ => exact ⟨fun _ _ h => h.elim,fun _ _ h => h.elim⟩
  | conj _ _ ih jh => exact and_congr ih jh
  | disj _ _ ih jh => exact or_congr ih jh
/-- A9 独立于全部内部定理与 A8，即使保留完整 A7。 -/
theorem a9_independent :
    ¬ ExtD Sig false (.imp (.prf (.ask .bot)) (neg (neg (.bot : F .pb)))) := by
  intro h
  have a := int_sound (no_a9_extract h) tiny (fun p c i w e => by
    cases i
    exact (tiny_flat c (some (w.getD false)) w).mp
      ((dn_max tiny () p w).mp e _ (by cases w <;> simp [ple])))
  have e := a () (some false) (some false) (ple_refl _) (fun _ h => h.elim)
  exact e (some false) (ple_refl _) (fun _ _ h => h)
end ExternalProblem
