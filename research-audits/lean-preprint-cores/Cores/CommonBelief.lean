import Cores.PolarityFragment

/-! Ding–Holliday–Zhang §6：共同信念的非坍缩及无限主体的正边界。 -/
namespace CB
open PF (F ev names)
universe u v
variable {A : Type u} {X : Type v}

/-- C 是正长度可达闭包，不是自反可达闭包。 -/
inductive reach (R : A → X → X → Prop) : X → X → Prop where
  | edge (a : A) {x y : X} : R a x y → reach R x y
  | trans {x y z : X} : reach R x y → reach R y z → reach R x z

def extR (R : A → X → X → Prop) : Option A → X → X → Prop
  | none => reach R
  | some a => R a

/-- last 表示沿语法分支最近的主体；C 不解除该限制。 -/
def alt (C : Bool) (last : Option A) : F (Option A) → Prop
  | .lit .. => True
  | .conj p q | .disj p q => alt C last p ∧ alt C last q
  | .box none p | .dia none p => C=true ∧ alt C last p
  | .box (some a) p | .dia (some a) p => last≠some a ∧ alt C (some a) p

def pureC : F (Option A) → Prop
  | .lit .. => True
  | .conj p q | .disj p q => pureC p ∧ pureC q
  | .box none p | .dia none p => pureC p
  | .box (some _) _ | .dia (some _) _ => False

inductive small : F (Option A) → Prop where
  | ord {p} : alt false none p → small p
  | pure {p} : pureC p → small p
  | conj {p q} : small p → small q → small (.conj p q)
  | disj {p q} : small p → small q → small (.disj p q)

theorem alt_more {p : F (Option A)} {o : Option A} (h : alt false o p) : alt true o p := by
  induction p generalizing o with
  | lit i b => trivial
  | conj p q ip iq | disj p q ip iq => exact ⟨ip h.1,iq h.2⟩
  | box a p ih | dia a p ih =>
    cases a with
    | none => exact False.elim (Bool.noConfusion h.1)
    | some a => exact ⟨h.1,ih h.2⟩

theorem pure_alt {p : F (Option A)} (h : pureC p) (o : Option A) : alt true o p := by
  induction p generalizing o with
  | lit i b => trivial
  | conj p q ip iq | disj p q ip iq => exact ⟨ip h.1 o,iq h.2 o⟩
  | box a p ih | dia a p ih => cases a with
    | none => exact ⟨rfl,ih h o⟩
    | some a => exact False.elim h

theorem small_big {p : F (Option A)} (h : small p) : alt true none p := by
  induction h with
  | ord h => exact alt_more h
  | pure h => exact pure_alt h none
  | conj _ _ ip iq | disj _ _ ip iq => exact ⟨ip,iq⟩

def Serial (R : A → X → X → Prop) : Prop := ∀ a x,∃ y,R a x y
def Trans (R : A → X → X → Prop) : Prop := ∀ a x y z,R a x y → R a y z → R a x z

/-- 记住最近一步主体；重复该主体时只容许原地环。 -/
def serialLift (R : A → X → X → Prop) (a : A) (s t : Option A × X) : Prop :=
  (s.1≠some a ∧ t.1=some a ∧ R a s.2 t.2) ∨ (s.1=some a ∧ s=t)

theorem sl_serial {R : A → X → X → Prop} (h : Serial R) : Serial (serialLift R) := by
  intro a s
  by_cases e : s.1=some a
  · exact ⟨s,.inr ⟨e,rfl⟩⟩
  · obtain ⟨y,hy⟩ := h a s.2
    exact ⟨(some a,y),.inl ⟨e,rfl,hy⟩⟩

theorem sl_trans (R : A → X → X → Prop) : Trans (serialLift R) := by
  intro a s t u h k
  rcases h with ⟨h,e,hs⟩|⟨_,rfl⟩
  · rcases k with ⟨hn,_,_⟩|⟨_,rfl⟩
    · contradiction
    · exact .inl ⟨h,e,hs⟩
  · exact k

/-- 所有启用的交替步骤准确对应旧的边，故保持交替公式。
    准则分别由串行提升与备用主体提升实现。 -/
theorem ord_truth {R : A → X → X → Prop} {S : A → (Option A × X) → (Option A × X) → Prop}
    {P : A → Prop} {V : Nat → X → Prop}
    (hf : ∀ a s t,P a → s.1≠some a → S a s t → t.1=some a ∧ R a s.2 t.2)
    (hb : ∀ a s y,P a → s.1≠some a → R a s.2 y → S a s (some a,y))
    {p : F (Option A)} (s : Option A × X) (h : alt false s.1 p)
    (hp : ∀ a,some a∈names p → P a) :
    ev (extR S) (fun i t => V i t.2) p s ↔ ev (extR R) V p s.2 := by
  induction p generalizing s with
  | lit i b => cases b <;> rfl
  | conj p q ip iq =>
    exact and_congr (ip s h.1 (fun a k => hp a (List.mem_append_left _ k)))
      (iq s h.2 (fun a k => hp a (List.mem_append_right _ k)))
  | disj p q ip iq =>
    exact or_congr (ip s h.1 (fun a k => hp a (List.mem_append_left _ k)))
      (iq s h.2 (fun a k => hp a (List.mem_append_right _ k)))
  | box a p ih =>
    cases a with
    | none => exact False.elim (Bool.noConfusion h.1)
    | some a =>
      have ha := hp a (.head _)
      have hp' (b : A) (k : some b∈names p) := hp b (.tail _ k)
      constructor
      · intro k y hy
        exact (ih (some a,y) h.2 hp').mp (k _ (hb a s y ha h.1 hy))
      · intro k t ht
        obtain ⟨e,ht⟩ := hf a s t ha h.1 ht
        exact (ih t (e.symm ▸ h.2) hp').mpr (k _ ht)
  | dia a p ih =>
    cases a with
    | none => exact False.elim (Bool.noConfusion h.1)
    | some a =>
      have ha := hp a (.head _)
      have hp' (b : A) (k : some b∈names p) := hp b (.tail _ k)
      constructor
      · rintro ⟨t,ht,k⟩
        obtain ⟨e,ht⟩ := hf a s t ha h.1 ht
        exact ⟨t.2,ht,(ih t (e.symm ▸ h.2) hp').mp k⟩
      · rintro ⟨y,hy,k⟩
        exact ⟨(some a,y),hb a s y ha h.1 hy,(ih (some a,y) h.2 hp').mpr k⟩

theorem sl_truth {R : A → X → X → Prop} {V : Nat → X → Prop}
    {p : F (Option A)} (s : Option A × X) (h : alt false s.1 p) :
    ev (extR (serialLift R)) (fun i t => V i t.2) p s ↔ ev (extR R) V p s.2 := by
  refine ord_truth (P := fun _ => True) ?_ ?_ s h (fun _ _ => trivial)
  · rintro a s t _ hn (⟨_,e,ht⟩|⟨e,_⟩)
    · exact ⟨e,ht⟩
    · exact False.elim (hn e)
  · exact fun a s y _ hn hy => .inl ⟨hn,rfl,hy⟩

def validD (p : F (Option A)) : Prop :=
  ∀ (X : Type (max u v)) (R : A → X → X → Prop), Serial R →
    ∀ V x,ev (extR R) V p x

def validD4 (p : F (Option A)) : Prop :=
  ∀ (X : Type (max u v)) (R : A → X → X → Prop), Serial R → Trans R →
    ∀ V x,ev (extR R) V p x

/-- 未引入 C 的交替片段上，KD 与 KD4 确实相同。 -/
theorem ord_collapse {p : F (Option A)} (h : alt false none p) :
    validD.{u,v} p ↔ validD4.{u,v} p := by
  constructor
  · intro h X R hs _ V x; exact h X R hs V x
  · intro k X R hs V x
    exact (sl_truth (R := R) (V := V) (none,x) h).mp
      (k _ (serialLift R) (sl_serial hs) (sl_trans R) (fun i t => V i t.2) (none,x))

/-- □ₐp → ¬C(p→C¬p) 的否定范式，只包含交替块和纯 C 块。 -/
def sep (a : A) : F (Option A) :=
  .disj (.dia (some a) (.lit 0 false)) (.dia none (.conj (.lit 0 true) (.dia none (.lit 0 true))))

theorem sep_small (a : A) : small (sep a) := by
  refine .disj (.ord ?_) (.pure ?_)
  · simp [alt]
  · trivial

theorem sep_valid (a : A) : validD4.{u,v} (sep a) := by
  intro X R hs ht V x
  by_cases h : ∃ y,R a x y ∧ ¬V 0 y
  · exact .inl h
  have hp (y : X) (hy : R a x y) : V 0 y := Classical.byContradiction (fun k => h ⟨y,hy,k⟩)
  obtain ⟨y,hy⟩ := hs a x
  obtain ⟨z,hz⟩ := hs a y
  exact .inr ⟨y,.edge a hy,hp y hy,z,.edge a hz,hp z (ht a x y z hy hz)⟩

-- 三点串行框架 x→y→z→z，所有主体使用同一个关系。
def chain (_a : A) (x y : Fin 3) : Prop := y.val=min (x.val+1) 2

theorem chain_serial : Serial (chain (A := A)) := by
  intro a x
  exact ⟨⟨min (x.val+1) 2,by omega⟩,rfl⟩

theorem chain_pos {x y : Fin 3} (h : reach (chain (A := A)) x y) :
    y.val>0 ∧ (x.val≥1 → y.val=2) := by
  induction h with
  | edge a h => unfold chain at h; omega
  | trans h k ih ik => omega

theorem chain_fail (a : A) :
    ¬ev (extR chain) (fun _ x => x=(1 : Fin 3)) (sep a) 0 := by
  intro h
  rcases h with ⟨y,hy,hn⟩|⟨y,hy,hy1,z,hz,hz1⟩
  · apply hn
    exact Fin.eq_of_val_eq hy
  · have e := chain_pos hz
    have ex := congrArg Fin.val hy1
    have ez := congrArg Fin.val hz1
    omega

/-- 将有限反模型提升到任意论域宇宙，不改变模态语义。 -/
theorem sep_invalid (a : A) : ¬validD.{u,v} (sep a) := by
  intro h
  let R : A → ULift.{max u v} (Fin 3) → ULift.{max u v} (Fin 3) → Prop :=
    fun a x y => chain a x.down y.down
  have hs : Serial R := by
    intro b x
    obtain ⟨y,hy⟩ := chain_serial b x.down
    exact ⟨ULift.up y,hy⟩
  have hr {x y : ULift.{max u v} (Fin 3)} (h : reach R x y) :
      reach (chain (A := A)) x.down y.down := by
    induction h with
    | edge b h => exact .edge b h
    | trans _ _ ih iq => exact .trans ih iq
  have k := h _ R hs (fun _ x => x.down=(1 : Fin 3)) ⟨0⟩
  apply chain_fail a
  rcases k with ⟨y,hy,hn⟩|⟨y,hy,hy1,z,hz,hz1⟩
  · exact .inl ⟨y.down,hy,hn⟩
  · exact .inr ⟨y.down,hr hy,hy1,z.down,hr hz,hz1⟩

/-- §6 两个问题的否定答案：对任意非空主体集，两个共同信念片段
    都区分 KD 与 KD4，而普通交替片段不区分。 -/
theorem common_noncollapse (a : A) :
    (∀ p : F (Option A),alt false none p → (validD.{u,v} p ↔ validD4.{u,v} p)) ∧
    ∃ p : F (Option A),small p ∧ alt true none p ∧ validD4.{u,v} p ∧ ¬validD.{u,v} p :=
  ⟨fun _ h => ord_collapse h,sep a,sep_small a,small_big (sep_small a),sep_valid a,sep_invalid a⟩

/-- 对于不出现于公式的备用主体 b，直接用旧共同可达关系作其新关系；
    其他主体只能从不同最近标签进入自身标签。 -/
def spareLift (b : A) (R : A → X → X → Prop) (a : A) (s t : Option A × X) : Prop :=
  (a=b ∧ reach R s.2 t.2) ∨ (a≠b ∧ s.1≠some a ∧ t.1=some a ∧ R a s.2 t.2)

theorem sp_trans (b : A) (R : A → X → X → Prop) : Trans (spareLift b R) := by
  intro a s t u h k
  rcases h with ⟨e,h⟩|⟨ne,_,e,h⟩ <;> rcases k with ⟨e',k⟩|⟨ne',hn,e',k⟩
  · exact .inl ⟨e,.trans h k⟩
  · contradiction
  · contradiction
  · contradiction

theorem sp_reach (b : A) (R : A → X → X → Prop) (s t : Option A × X) :
    reach (spareLift b R) s t ↔ reach R s.2 t.2 := by
  constructor
  · intro h
    induction h with
    | edge a h =>
      rcases h with ⟨_,h⟩|⟨_,_,_,h⟩
      · exact h
      · exact .edge a h
    | trans _ _ ip iq => exact .trans ip iq
  · exact fun h => .edge b (.inl ⟨rfl,h⟩)

theorem sp_ord {b : A} {R : A → X → X → Prop} {V : Nat → X → Prop}
    {p : F (Option A)} (s : Option A × X) (h : alt false s.1 p) (hb : some b∉names p) :
    ev (extR (spareLift b R)) (fun i t => V i t.2) p s ↔ ev (extR R) V p s.2 := by
  refine ord_truth (P := fun a => a≠b) ?_ ?_ s h ?_
  · rintro a s t ne hn (⟨e,ht⟩|⟨_,_,e,ht⟩)
    · contradiction
    · exact ⟨e,ht⟩
  · exact fun a s y ne hn hy => .inr ⟨ne,hn,rfl,hy⟩
  · intro a ha e
    subst a
    exact hb ha

theorem sp_pure {b : A} {R : A → X → X → Prop} {V : Nat → X → Prop}
    {p : F (Option A)} (s : Option A × X) (h : pureC p) :
    ev (extR (spareLift b R)) (fun i t => V i t.2) p s ↔ ev (extR R) V p s.2 := by
  induction p generalizing s with
  | lit i b => cases b <;> rfl
  | conj p q ip iq => exact and_congr (ip s h.1) (iq s h.2)
  | disj p q ip iq => exact or_congr (ip s h.1) (iq s h.2)
  | box a p ih =>
    cases a with
    | some a => exact False.elim h
    | none =>
      constructor
      · intro k y hy
        exact (ih (none,y) h).mp (k _ ((sp_reach b R s (none,y)).mpr hy))
      · intro k t ht
        exact (ih t h).mpr (k _ ((sp_reach b R s t).mp ht))
  | dia a p ih =>
    cases a with
    | some a => exact False.elim h
    | none =>
      constructor
      · rintro ⟨t,ht,k⟩
        exact ⟨t.2,(sp_reach b R s t).mp ht,(ih t h).mp k⟩
      · rintro ⟨y,hy,k⟩
        exact ⟨(none,y),(sp_reach b R s (none,y)).mpr hy,(ih (none,y) h).mpr k⟩

theorem sp_small {b : A} {R : A → X → X → Prop} {V : Nat → X → Prop}
    {p : F (Option A)} (h : small p) (hb : some b∉names p) (x : X) :
    ev (extR (spareLift b R)) (fun i t => V i t.2) p (none,x) ↔ ev (extR R) V p x := by
  induction h with
  | ord h => exact sp_ord (none,x) h hb
  | pure h => exact sp_pure (none,x) h
  | conj _ _ ip iq =>
    exact and_congr (ip (fun e => hb (List.mem_append_left _ e))) (iq (fun e => hb (List.mem_append_right _ e)))
  | disj _ _ ip iq =>
    exact or_congr (ip (fun e => hb (List.mem_append_left _ e))) (iq (fun e => hb (List.mem_append_right _ e)))

def validK (p : F (Option A)) : Prop :=
  ∀ (X : Type (max u v)) (R : A → X → X → Prop) V x,ev (extR R) V p x

def validK4 (p : F (Option A)) : Prop :=
  ∀ (X : Type (max u v)) (R : A → X → X → Prop),Trans R →
    ∀ V x,ev (extR R) V p x

/-- 无限主体时，小片段仍无法区分 CK 和 CK4：每个公式总有一个未使用主体。 -/
theorem infinite_K_collapse (inf : ∀ l : List A,∃ a,a∉l)
    {p : F (Option A)} (h : small p) : validK.{u,v} p ↔ validK4.{u,v} p := by
  constructor
  · intro h X R _ V x; exact h X R V x
  · intro k X R V x
    obtain ⟨b,hb⟩ := inf ((names p).filterMap id)
    have hn : some b∉names p := fun e => hb (List.mem_filterMap.mpr ⟨some b,e,rfl⟩)
    exact (sp_small (R := R) (V := V) h hn x).mp
      (k _ (spareLift b R) (sp_trans b R) (fun i t => V i t.2) (none,x))

/-- 混合片段允许 C 与主体模态交互，故即使没有串行性也能检测传递性。
    ¬(◇ₐp ∧ □ₐp ∧ C(p→◇ₐ¬p)) 的否定范式。 -/
def mixed_sep (a : A) : F (Option A) :=
  .disj (.box (some a) (.lit 0 false))
    (.disj (.dia (some a) (.lit 0 false))
      (.dia none (.conj (.lit 0 true) (.box (some a) (.lit 0 true)))))

theorem mixed_alt (a : A) : alt true none (mixed_sep a) := by simp [mixed_sep,alt]

theorem mixed_valid (a : A) : validK4.{u,v} (mixed_sep a) := by
  intro X R h V x
  by_cases hp : ∃ y,R a x y ∧ V 0 y
  · obtain ⟨y,hy,hpy⟩ := hp
    by_cases hn : ∃ z,R a x z ∧ ¬V 0 z
    · exact .inr (.inl hn)
    · exact .inr (.inr ⟨y,.edge a hy,hpy,fun z hz =>
        Classical.byContradiction (fun e => hn ⟨z,h a x y z hy hz,e⟩)⟩)
  · exact .inl (fun y hy hpy => hp ⟨y,hy,hpy⟩)

theorem mixed_invalid (a : A) : ¬validK.{u,v} (mixed_sep a) := by
  intro h
  let R : A → ULift.{max u v} (Fin 3) → ULift.{max u v} (Fin 3) → Prop :=
    fun a x y => chain a x.down y.down
  have k := h _ R (fun _ x => x.down=(1 : Fin 3)) ⟨0⟩
  rcases k with k|⟨y,hy,hn⟩|⟨y,_,hy,z⟩
  · exact k ⟨1⟩ rfl rfl
  · exact hn (Fin.eq_of_val_eq hy)
  · have e : R a y ⟨2⟩ := by
      change 2 = min (y.down.val+1) 2
      rw [hy]
      decide
    have e' := z ⟨2⟩ e
    exact (show (2 : Fin 3) ≠ 1 by decide) e'

theorem mixed_K_noncollapse (a : A) :
    ∃ p : F (Option A),alt true none p ∧ validK4.{u,v} p ∧ ¬validK.{u,v} p :=
  ⟨mixed_sep a,mixed_alt a,mixed_valid a,mixed_invalid a⟩

end CB
