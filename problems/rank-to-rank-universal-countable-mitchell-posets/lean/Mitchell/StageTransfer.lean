import Mitchell.Ordinals
import Mitchell.Reflection

/-! # Absoluteness of the rank recursion up to a covered height -/
namespace Mitchell
open V
universe u

namespace V

/-- Adjoin a set to itself. -/
noncomputable def succ (a : V.{u}) : V.{u} :=
  collect (fun i : Option (idx a) => match i with
    | none => a
    | some j => item a j)

theorem mem_succ {a b : V} : a ∈ᵥ succ b ↔ a ∈ᵥ b ∨ a = b := by
  rw [succ, mem_collect]
  constructor
  · rintro ⟨_|i, rfl⟩
    · exact .inr rfl
    · exact .inl (item_mem b i)
  · rintro (⟨i,rfl⟩|rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩

theorem succ_trans {a} (h : Trans a) : Trans (succ a) := by
  intro x hx y hy
  apply mem_succ.mpr
  rcases mem_succ.mp hx with he|rfl
  · exact .inl (h x he y hy)
  · exact .inl hy

end V

/-- One extra universal quantifier, restricted to the target class only
after applying elementarity. -/
theorem BD.moveAll {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {n} {P : Env.{u} n → V.{u} → Prop}
    (hp : BD (fun w => P (tail w) (w 0))) (v : Env n) (h : ∀ z, P v z) :
    ∀ z, M z → P (j ∘ v) z := by
  obtain ⟨p, he⟩ := hp
  have hn : Sat AllV (.neg (.ex (.neg p))) v := by
    rintro ⟨z, _, hz⟩
    exact hz ((he AllV (fun _ _ => trivial) (push z v) (fun _ => trivial)).mpr (h z))
  have e := (hj.2 _ _).mpr hn
  intro z hz
  have hh : Sat M p (push z (j ∘ v)) :=
    Classical.byContradiction (fun h' => e ⟨z, hz, h'⟩)
  exact (he M hm _ (by intro i; cases i using Fin.cases; exact hz; exact hj.1 _)).mp hh

namespace Stage
def Rule (D G K z : V) := ∀ b, b ∈ᵥ D → ∀ y, y ∈ᵥ K → op b y ∈ᵥ G →
    (z ∈ᵥ y ↔ ∃ c, c ∈ᵥ b ∧ ∃ t, t ∈ᵥ K ∧ op c t ∈ᵥ G ∧ V.Sub z t)

theorem bd_rule : Quaternary.{u} Rule := by
  intro _ _ _ _ _ hd hg hk hz
  unfold Rule
  apply BD.all hd
  apply BD.all hk.old
  apply BD.imp (bd_edge Var.new.old .new hg.old.old)
  apply BD.iff (BD.mem hz.old.old .new)
  apply BD.some Var.new.old
  apply BD.some hk.old.old.old
  exact (bd_edge Var.new.old .new hg.old.old.old.old).and (bd_sub hz.old.old.old.old .new)

theorem rule_move {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {D G K} (h : ∀ z, Rule D G K z) :
    ∀ z, M z → Rule (j D) (j G) (j K) z := by
  let v : Env 3 := push D (push G (push K Fin.elim0))
  apply BD.moveAll hj hm (P := fun w z => Rule (w 0) (w 1) (w 2) z) _ v h
  exact bd_rule (a := fun w : Env 4 => w 1) (x := fun w => w 2)
    (y := fun w => w 3) (z := fun w => w 0)
    ⟨1, fun _ => rfl⟩ ⟨2, fun _ => rfl⟩ ⟨3, fun _ => rfl⟩ ⟨0, fun _ => rfl⟩

def Covers (M : V.{u} → Prop) (a : V.{u}) := ∀ x, x ∈ᵥ stage a → M x

theorem calculate {M : V.{u} → Prop} (hm : ClassTrans M) {D G K} (hk : M K)
    (hd : V.Trans D) (total : Dead.Starts D G K)
    (hr : ∀ z, M z → Rule D G K z) {a} (ha : a ∈ᵥ D)
    (ho : Ordinal a) (hc : Covers M a) :
    ∀ y, y ∈ᵥ K → op a y ∈ᵥ G → y = stage a := by
  induction a using V.wf.induction with
  | h a ih =>
    intro y hy hgy
    have lower {c t} (h : c ∈ᵥ a) (ht : t ∈ᵥ K) (he : op c t ∈ᵥ G) :
        t = stage c :=
      ih c h (hd _ ha _ h) (ho.member h)
        (fun x hx => hc _ (stage_mono (ho.trans _ h) x hx)) t ht he
    apply V.ext
    intro z
    constructor
    · intro hz
      have h := hr z (hm (hm hk hy) hz)
      obtain ⟨c,hc',t,ht,e,hs⟩ := (h a ha y hy hgy).mp hz
      rw [lower hc' ht e] at hs
      exact mem_stage.mpr ⟨_, hc', hs⟩
    · intro hz
      apply (hr z (hc z hz) a ha y hy hgy).mpr
      obtain ⟨c,hc',hs⟩ := mem_stage.mp hz
      obtain ⟨t,ht,e⟩ := total c (hd _ ha _ hc')
      exact ⟨c,hc',t,ht,e, by rwa [lower hc' ht e]⟩

noncomputable def table (D : V) := collect (fun i : idx D => op (item D i) (stage (item D i)))
noncomputable def values (D : V) := collect (fun i : idx D => stage (item D i))

theorem table_mem {x D} (h : x ∈ᵥ D) : op x (stage x) ∈ᵥ table D := by
  obtain ⟨i,rfl⟩ := h
  exact mem_collect.mpr ⟨i,rfl⟩

theorem val_mem {x D} (h : x ∈ᵥ D) : stage x ∈ᵥ values D := by
  obtain ⟨i,rfl⟩ := h
  exact mem_collect.mpr ⟨i,rfl⟩

theorem table_eq {x y D} (h : op x y ∈ᵥ table D) : y = stage x := by
  obtain ⟨i,e⟩ := mem_collect.mp h
  obtain ⟨e₁,e₂⟩ := op_inj e
  exact e₂.symm.trans (congrArg stage e₁)

theorem rule {D} (hd : V.Trans D) (z) : Rule D (table D) (values D) z := by
  intro b hb y _ he
  rw [table_eq he, mem_stage]
  constructor
  · rintro ⟨c,hc,hs⟩
    have h := hd b hb c hc
    exact ⟨c,hc,_,val_mem h, table_mem h, hs⟩
  · rintro ⟨c,hc,t,_,ht,hs⟩
    exact ⟨c,hc,by rwa [← table_eq ht]⟩

end Stage

open Stage

theorem IsElementary.stage_eq {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {a} (ha : Ordinal a) (h : Covers M (j a)) :
    j (stage a) = stage (j a) := by
  let D := V.succ a
  have hd : V.Trans D := succ_trans ha.trans
  have hd' := (Binary.move hj hm (R := fun x _ => V.Trans x) (fun hx _ => bd_trans hx)
    D D).mpr hd
  have he : a ∈ᵥ D := mem_succ.mpr (.inr rfl)
  have ht : Dead.Starts D (table D) (values D) :=
    fun x hx => ⟨_, val_mem hx, table_mem hx⟩
  have ht' := (Dead.bd_starts.move hj hm _ _ _).mpr ht
  apply calculate hm (hj.1 _) hd' ht' (rule_move hj hm (rule hd))
    ((hj.mem hm _ _).mpr he) (hj.ord hm ha) h
  · exact (hj.mem hm _ _).mpr (val_mem he)
  · rw [← hj.op hm]
    exact (hj.mem hm _ _).mpr (table_mem he)

end Mitchell
