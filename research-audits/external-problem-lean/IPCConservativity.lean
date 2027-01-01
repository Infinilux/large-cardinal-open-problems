import ExternalProblem
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range
set_option warningAsError true

/-! # 外部系统的 IPC 保守性（§8(6)）
先从原自然演绎证明有限 Kripke 反模型定理，再用各极大点标记 ω 层构造。 -/
namespace IPCConservativity
open EL ExternalProblem
abbrev Form := F .pb

private theorem wk {Γ Δ : List Form} {p : Form} (h : IT Γ p)
    (e : ∀ r ∈ Γ, r ∈ Δ) : IT Δ p := by
  have lift {Γ Δ : List Form} {p : Form} (e : ∀ r ∈ Γ,r ∈ Δ) :
      ∀ r ∈ p::Γ,r ∈ p::Δ := fun r h => List.mem_cons.mpr ((List.mem_cons.mp h).imp id (e r))
  induction h generalizing Δ with
  | hyp h => exact .hyp (e _ h)
  | impI _ ih => exact .impI (ih (lift e))
  | impE _ _ ih jh => exact .impE (ih e) (jh e)
  | andI _ _ ih jh => exact .andI (ih e) (jh e)
  | andL _ ih => exact .andL (ih e)
  | andR _ ih => exact .andR (ih e)
  | orL _ ih => exact .orL (ih e)
  | orR _ ih => exact .orR (ih e)
  | orE _ _ _ ih jh kh => exact .orE (ih e) (jh (lift e)) (kh (lift e))
  | botE _ ih => exact .botE (ih e)

def prv (T : Set Form) (p : Form) := ∃ l : List Form, (∀ q ∈ l,q ∈ T) ∧ IT l p
private theorem one_ctx {T : Set Form} {p : Form} (h : p∈T) :
    ∀ q∈[p],q∈T := by
  intro q e; have e' : q=p := by simpa using e
  exact e'.symm ▸ h
private theorem prv_mp {T : Set Form} {p q : Form} (h : prv T (.imp p q)) (k : prv T p) : prv T q := by
  obtain ⟨l,e,h⟩ := h; obtain ⟨m,f,k⟩ := k
  exact ⟨l++m,fun r hr => (List.mem_append.mp hr).elim (e r) (f r),
    .impE (wk h (fun _ hr => List.mem_append.mpr (Or.inl hr)))
          (wk k (fun _ hr => List.mem_append.mpr (Or.inr hr)))⟩
private theorem prv_ded {T : Set Form} {p q : Form} (h : prv (insert p T) q) : prv T (.imp p q) := by
  classical
  obtain ⟨l,e,h⟩ := h
  let m := l.filter (fun r => decide (r∈T))
  refine ⟨m,fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2,.impI (wk h ?_)⟩
  intro r hr
  exact List.mem_cons.mpr ((e r hr).imp id (fun ht => by simp [m,hr,ht]))
private theorem prv_cases {T : Set Form} {p q r : Form} (h : prv T (.disj p q))
    (e : prv T (.imp p r)) (f : prv T (.imp q r)) : prv T r := by
  have rule : IT [] (.imp (.disj p q) (.imp (.imp p r) (.imp (.imp q r) r))) :=
    .impI (.impI (.impI (IT.orE (p := p) (q := q) (.hyp (by simp))
      (IT.impE (p := p) (.hyp (by simp)) (.hyp (by simp)))
      (IT.impE (p := q) (.hyp (by simp)) (.hyp (by simp))))))
  exact prv_mp (prv_mp (prv_mp ⟨[],by simp,rule⟩ h) e) f

private theorem chain_capture {C : Set (Set Form)} (hc : IsChain (· ⊆ ·) C) (hne : C.Nonempty)
    (l : List Form) (h : ∀ q ∈ l,q ∈ ⋃₀ C) : ∃ T ∈ C, ∀ q∈l,q∈T := by
  induction l with
  | nil => obtain ⟨T,e⟩ := hne; exact ⟨T,e,by simp⟩
  | cons p l ih =>
    obtain ⟨A,ha,hp⟩ := Set.mem_sUnion.mp (h p (by simp))
    obtain ⟨B,hb,hl⟩ := ih fun q e => h q (List.mem_cons_of_mem _ e)
    have e : A ⊆ B ∨ B ⊆ A := by
      by_cases e : A=B
      · exact Or.inl (by rw [e])
      · exact hc ha hb e
    rcases e with e|e
    · exact ⟨B,hb,fun q h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ e hp) (hl q)⟩
    · exact ⟨A,ha,fun q h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ hp) (fun h => e (hl q h))⟩

structure Prime where
  T : Set Form
  closed : ∀ p, prv T p → p∈T
  bot : F.bot ∉ T
  split : ∀ p q, F.disj p q∈T → p∈T ∨ q∈T

-- 极大避开一个结论的理论是演绎闭的素理论。
private theorem prime_extend (T : Set Form) (p : Form) (h : ¬prv T p) :
    ∃ A : Prime, T ⊆ A.T ∧ p ∉ A.T := by
  obtain ⟨A,ha,hbad,hm⟩ := zorn_subset_nonempty {S : Set Form | ¬prv S p} (by
    intro C hC hc hn
    refine ⟨⋃₀ C,?_,fun B hB => Set.subset_sUnion_of_mem hB⟩
    rintro ⟨l,e,d⟩; obtain ⟨B,hB,k⟩ := chain_capture hc hn l e
    exact hC hB ⟨l,k,d⟩) T h
  have add (q : Form) (hq : q∉A) : prv (insert q A) p := by
    classical
    by_contra e
    exact hq (hm e (Set.subset_insert _ _) (Set.mem_insert _ _))
  have close (q) (e : prv A q) : q ∈ A := Classical.byContradiction fun h =>
    hbad (prv_mp (prv_ded (add q h)) e)
  have bot : F.bot ∉ A := fun e => hbad ⟨[.bot],one_ctx e,.botE (.hyp (by simp))⟩
  have sp (a b : Form) (e : F.disj a b∈A) : a∈A ∨ b∈A := by
    classical
    by_contra h
    have na := fun ha => h (Or.inl ha)
    have nb := fun hb => h (Or.inr hb)
    exact hbad (prv_cases ⟨[.disj a b],one_ctx e,.hyp (by simp)⟩
      (prv_ded (add a na)) (prv_ded (add b nb)))
  exact ⟨⟨A,close,bot,sp⟩,ha,fun e => hbad ⟨[p],one_ctx e,.hyp (by simp)⟩⟩

private theorem pr_and (T : Prime) (p q : Form) : F.conj p q∈T.T ↔ p∈T.T ∧ q∈T.T := by
  constructor
  · intro h
    have e : ∀ r∈[F.conj p q],r∈T.T := one_ctx h
    exact ⟨T.closed _ ⟨_,e,IT.andL (q := q) (.hyp (by simp))⟩,T.closed _ ⟨_,e,IT.andR (p := p) (.hyp (by simp))⟩⟩
  · rintro ⟨hp,hq⟩
    exact T.closed _ ⟨[p,q],by intro r e; simp at e; rcases e with rfl|rfl <;> assumption,
      .andI (.hyp (by simp)) (.hyp (by simp))⟩
private theorem pr_or (T : Prime) (p q : Form) : F.disj p q∈T.T ↔ p∈T.T ∨ q∈T.T := by
  refine ⟨T.split p q,?_⟩
  rintro (h|h)
  · exact T.closed _ ⟨[p],one_ctx h,.orL (.hyp (by simp))⟩
  · exact T.closed _ ⟨[q],one_ctx h,.orR (.hyp (by simp))⟩
private theorem pr_mp (T : Prime) (p q : Form) (h : F.imp p q∈T.T) (k : p∈T.T) : q∈T.T :=
  T.closed q ⟨[.imp p q,p],by intro r e; simp at e; rcases e with rfl|rfl <;> assumption,
    IT.impE (p := p) (.hyp (by simp)) (.hyp (by simp))⟩
private theorem pr_imp (T : Prime) (p q : Form) (h : F.imp p q∉T.T) :
    ∃ U : Prime, T.T⊆U.T ∧ p∈U.T ∧ q∉U.T := by
  obtain ⟨U,e,hq⟩ := prime_extend (insert p T.T) q (fun k => h (T.closed _ (prv_ded k)))
  exact ⟨U,fun _ hr => e (Set.mem_insert_of_mem _ hr),e (Set.mem_insert _ _),hq⟩

inductive Pure : Form → Prop where
  | var (n : Nat) : Pure (.var n)
  | bot : Pure .bot
  | imp {p q} : Pure p → Pure q → Pure (.imp p q)
  | conj {p q} : Pure p → Pure q → Pure (.conj p q)
  | disj {p q} : Pure p → Pure q → Pure (.disj p q)
def parts [DecidableEq Form] (p : Form) : Finset Form := match p with
  | .bot | .var _ | .prf _ => {p}
  | .imp a b | .conj a b | .disj a b => insert p (parts a ∪ parts b)
private theorem parts_self [DecidableEq Form] (p : Form) : p∈parts p := by cases p <;> simp [parts]
private theorem parts_sub [DecidableEq Form] (p : Form) {q : Form} (h : q ∈ parts p) : parts q ⊆ parts p := by
  cases p with
  | bot | var _ | prf _ =>
    simp only [parts,Finset.mem_singleton] at h; subst q; exact Finset.Subset.rfl
  | imp a b | conj a b | disj a b =>
    simp only [parts,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|e|e
    · exact Finset.Subset.rfl
    · exact fun r hr => by simp only [parts,Finset.mem_insert,Finset.mem_union]; exact Or.inr (Or.inl (parts_sub a e hr))
    · exact fun r hr => by simp only [parts,Finset.mem_insert,Finset.mem_union]; exact Or.inr (Or.inr (parts_sub b e hr))

-- 子公式的素理论迹是有限集上的点，按包含排序。
abbrev World (B : Finset Form) :=
  Set.range (fun T : Prime => {p : {p // p∈B} | p.val∈T.T})
def world (B : Finset Form) (T : Prime) : World B := ⟨_,T,rfl⟩
abbrev frame (B : Finset Form) : ProblemFrame where
  W := World B
  Top := {x : World B // ∀ y, x≤y → y=x}
  le := (·≤·)
  refl := fun _ => le_rfl
  trans := le_trans
  inc := Subtype.val
  maximal := fun t y e => t.property y e
  extendMax := by
    intro x
    have f : (Set.Ici x).Finite := Set.toFinite _
    obtain ⟨z,hz,hm⟩ := f.exists_maximal ⟨x,Set.self_mem_Ici⟩
    exact ⟨⟨z,fun y e => le_antisymm (hm (le_trans hz e) e) e⟩,hz⟩
def val (B : Finset Form) (a : Nat) (x : World B) :=
  ∃ h : F.var (s := .pb) a∈B, (⟨.var a,h⟩ : {p // p∈B})∈x.val

-- 每层各有所有极大点标记的副本；严格下降只进入有限层。
abbrev Level (A : Type) := (A × Nat) ⊕ A
def lower {A : Type} : Level A → Level A → Prop
  | .inl (_,n),.inl (_,k) => k<n
  | .inr _,.inl _ => True
  | _,_ => False
private theorem lower_wf (A : Type) : WellFounded (@lower A |> Function.swap) := by
  have f (n : Nat) : ∀ t : A, Acc (fun j i => lower i j) (.inl (t,n)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t; apply Acc.intro; rintro (⟨u,k⟩|u) e
      · exact ih k e u
      · exact e.elim
  refine ⟨fun i => ?_⟩
  rcases i with ⟨t,n⟩|t
  · exact f n t
  · apply Acc.intro; rintro (⟨u,k⟩|u) e
    · exact f k u
    · exact e.elim
private theorem lower_trans {A : Type} {i j k : Level A} (h : lower i j) (e : lower j k) : lower i k := by
  rcases i with ⟨t,n⟩|t <;> rcases j with ⟨u,l⟩|u <;> rcases k with ⟨v,m⟩|v <;>
    simp_all [lower]; omega
abbrev levels (B : Finset Form) : Sem where
  toProblemFrame := frame B
  I := Level (frame B).Top
  R := lower
  wf := lower_wf _
  C := fun i _ j => lower i j
  down := fun _ _ _ _ _ h => h
  closed := fun _ _ _ _ h e => lower_trans h e
  mark := fun i => match i with | .inl (t,_) => t | .inr t => t
  marked := fun _ _ => Iff.rfl
  vp := fun _ _ => False
  vb := fun n _ x => val B n x
  pers := fun _ _ _ _ e ⟨h,k⟩ => ⟨h,e k⟩

private theorem flat_sig (B : Finset Form) {p : Form} (h : Sig p) (i : (levels B).I)
    (x y : World B) : ev (levels B) p i x ↔ ev (levels B) p i y := by
  induction h with
  | bot | atom _ => exact Iff.rfl
  | conj _ _ ih jh => exact and_congr ih jh
  | disj _ _ ih jh => exact or_congr ih jh
private theorem stable (B : Finset Form) {s : S} (p : F s) (t : (frame B).Top) (n : Nat)
    (h : depth p ≤ n) (w : Pt (World B) s) :
    ev (levels B) p (.inl (t,n)) w ↔ ev (levels B) p (.inr t) w := by
  induction p generalizing n t with
  | @var s a => cases s <;> rfl
  | @bot s => cases s <;> rfl
  | @imp s p q ih jh =>
    have a (w) := ih t n (Nat.le_trans (Nat.le_max_left _ _) h) w
    have b (w) := jh t n (Nat.le_trans (Nat.le_max_right _ _) h) w
    cases s <;> simp only [ev,a,b]
  | conj p q ih jh =>
    simp only [ev]; exact and_congr (ih t n (Nat.le_trans (Nat.le_max_left _ _) h) w)
      (jh t n (Nat.le_trans (Nat.le_max_right _ _) h) w)
  | disj p q ih jh =>
    simp only [ev]; exact or_congr (ih t n (Nat.le_trans (Nat.le_max_left _ _) h) w)
      (jh t n (Nat.le_trans (Nat.le_max_right _ _) h) w)
  | ask p ih => exact ih t n h t.val
  | prf p ih =>
    constructor
    · rintro e (⟨u,k⟩|u) hk
      · by_cases lt : k<n
        · exact e _ lt
        have d : depth p<n := h
        exact (ih u k (Nat.le_trans (Nat.le_of_lt d) (Nat.le_of_not_gt lt)) ()).mpr
          ((ih u (depth p) (Nat.le_refl _) ()).mp (e _ d))
      · exact hk.elim
    · intro e j hj
      cases j with
      | inl x => exact e _ trivial
      | inr x => exact hj.elim

private theorem top_tag (B : Finset Form) (t u : (frame B).Top) (x : World B) : ∀ p : Form,
    ev (levels B) p (.inr t) x ↔ ev (levels B) p (.inr u) x
  | .var _ | .bot => Iff.rfl
  | .prf p => by
    change (∀ j, lower (.inr t) j → ev (levels B) p j ()) ↔ ∀ j, lower (.inr u) j → ev (levels B) p j ()
    constructor <;> intro h j e <;> cases j <;> exact h _ e
  | .conj p q => and_congr (top_tag B t u x p) (top_tag B t u x q)
  | .disj p q => or_congr (top_tag B t u x p) (top_tag B t u x q)
  | .imp p q => by
    constructor
    · intro h v e k; exact (top_tag B t u v q).mp (h v e ((top_tag B t u v p).mpr k))
    · intro h v e k; exact (top_tag B t u v q).mpr (h v e ((top_tag B t u v p).mp k))
termination_by p => sizeOf p

private theorem top_sound {p : Form} (h : ExtD Sig true p) (B : Finset Form) (t : (frame B).Top) :
    ∀ x, ev (levels B) p (.inr t) x := by
  apply ext_sound h (levels B) (.inr t)
  · intro p e i w hw
    obtain ⟨u,hu⟩ := (frame B).extendMax w
    exact (flat_sig B e i u.val w).mp ((dn_max (levels B) i p w).mp hw u hu)
  · rintro p ⟨⟩ h
    exact (stable B p t (depth p) (Nat.le_refl _) ()).mp (h (.inl (t,depth p)) trivial)
  · intro _ p w v _ h
    apply (dn_max (levels B) (.inr t) p v).mpr
    intro u _
    exact (top_tag B u t u.val p).mp
      ((stable B p u (depth p) (Nat.le_refl _) u.val).mp (h (.inl (u,depth p)) trivial))

private theorem truth [DecidableEq Form] (B : Finset Form)
    (hc : ∀ p∈B, parts p ⊆ B) {p : Form} (hp : p∈B) (h : Pure p) (T : Prime) (i : (levels B).I) :
    ev (levels B) p i (world B T) ↔ p∈T.T := by
  induction h generalizing T with
  | var a =>
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hp,h⟩⟩
  | bot => exact ⟨False.elim,fun h => T.bot h⟩
  | conj h k ih jh =>
    rename_i p q
    exact (and_congr (ih (hc _ hp (by simp [parts,parts_self])) T)
      (jh (hc _ hp (by simp [parts,parts_self])) T)).trans (pr_and T p q).symm
  | disj h k ih jh =>
    rename_i p q
    exact (or_congr (ih (hc _ hp (by simp [parts,parts_self])) T)
      (jh (hc _ hp (by simp [parts,parts_self])) T)).trans (pr_or T p q).symm
  | imp h k ih jh =>
    rename_i p q
    have a : p∈B := hc _ hp (by simp [parts,parts_self])
    have b : q∈B := hc _ hp (by simp [parts,parts_self])
    constructor
    · intro e
      by_contra ne
      obtain ⟨U,sub,hu,hq⟩ := pr_imp T p q ne
      exact hq ((jh b U).mp (e (world B U) (fun r hr => sub hr) ((ih a U).mpr hu)))
    · rintro e ⟨c,U,eq⟩ hw hv
      have he : world B U = ⟨c,U,eq⟩ := Subtype.ext eq
      rw [←he] at hw hv ⊢
      exact (jh b U).mpr (pr_mp U p q (hw (show ⟨.imp p q,hp⟩∈(world B T).val from e)) ((ih a U).mp hv))

-- 纯语言上的普通 Kripke 语义，不含任何类型转换。
def ipc_ev (P : ProblemFrame) (v : Nat → P.W → Prop) : Form → P.W → Prop
  | .var n,x => v n x
  | .bot,_ | .prf _,_ => False
  | .imp p q,x => ∀ y,P.le x y → ipc_ev P v p y → ipc_ev P v q y
  | .conj p q,x => ipc_ev P v p x ∧ ipc_ev P v q x
  | .disj p q,x => ipc_ev P v p x ∨ ipc_ev P v q x
private theorem ev_ipc {p : Form} (h : Pure p) (M : Sem) (i : M.I) (w : M.W) :
    ev M p i w ↔ ipc_ev M.toProblemFrame (fun n x => M.vb n i x) p w := by
  induction h generalizing w <;> simp only [ev, ipc_ev, *]

/-- 由素理论取迹直接得到通常 IPC 的有限 Kripke 反模型（不引用完备性）。 -/
theorem ipc_fmp {p : Form} (h : Pure p) (hn : ¬IT [] p) :
    ∃ B : Finset Form, Finite (World B) ∧
      (∀ n (x y : World B), x≤y → val B n x → val B n y) ∧
      ∃ x, ¬ipc_ev (frame B) (val B) p x := by
  classical
  have npr : ¬ prv ∅ p := by
    rintro ⟨l,hl,k⟩; apply hn
    exact wk k (fun r hr => (hl r hr).elim)
  obtain ⟨T,_,ht⟩ := prime_extend ∅ p npr
  let B := parts p
  obtain ⟨t,_⟩ := (frame B).extendMax (world B T)
  refine ⟨B,inferInstance,fun n x y e ⟨a,h⟩ => ⟨a,e h⟩,world B T,fun e => ht ?_⟩
  exact (truth B (fun q h => parts_sub p h) (parts_self p) h T (.inr t)).mp
    ((ev_ipc h (levels B) (.inr t) (world B T)).mpr e)

/-- 主结论：完整外部演绎在纯问题语言上恰为 IPC。 -/
theorem ipc_conservative {p : Form} (h : Pure p) : ExtD Sig true p ↔ IT [] p := by
  refine ⟨?_,fun h => .internal (.a2 h)⟩
  intro d
  classical
  by_contra hn
  obtain ⟨B,_,_,x,hx⟩ := ipc_fmp h hn
  obtain ⟨t,_⟩ := (frame B).extendMax x
  exact hx ((ev_ipc h (levels B) (.inr t) x).mp (top_sound d B t x))
end IPCConservativity
