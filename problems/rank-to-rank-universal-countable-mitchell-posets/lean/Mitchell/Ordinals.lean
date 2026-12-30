import Mitchell.Operations

/-! # Ordinal comparisons, rank cuts and bounded transfer -/
namespace Mitchell
open V
universe u

namespace V
variable {a b c : V.{u}}

theorem minimal {P : V.{u} → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, y ∈ᵥ x → ¬ P y := by
  obtain ⟨x, hx⟩ := h
  induction x using wf.induction with
  | h x ih =>
    by_cases k : ∃ y, y ∈ᵥ x ∧ P y
    · obtain ⟨y,hy,hp⟩ := k
      exact ih y hy hp
    · exact ⟨x, hx, fun y hy h => k ⟨y, hy, h⟩⟩

theorem Ordinal.member (ha : Ordinal a) (hb : b ∈ᵥ a) : Ordinal b where
  trans := ha.el_trans _ hb
  el_trans _ hx := ha.el_trans _ (ha.trans _ hb _ hx)
  linear _ _ hx hy := ha.linear _ _ (ha.trans _ hb _ hx) (ha.trans _ hb _ hy)

theorem Ordinal.initial (ha : Ordinal a) (hb : Trans b) (h : Sub b a) :
    b ∈ᵥ a ∨ b = a := by
  by_cases k : ∃ x, x ∈ᵥ a ∧ ¬ x ∈ᵥ b
  · obtain ⟨x, ⟨hx,hn⟩, he⟩ := minimal k
    have e : b = x := by
      apply V.ext
      intro y
      constructor
      · intro hy
        rcases ha.linear _ _ hx (h _ hy) with l|l|l
        · exact False.elim (hn (hb _ hy _ l))
        · exact False.elim (hn (l.symm ▸ hy))
        · exact l
      · intro hy
        exact Classical.byContradiction (fun nh => he y hy ⟨ha.trans _ hx _ hy, nh⟩)
    exact .inl (e.symm ▸ hx)
  · exact .inr (V.ext fun x =>
      ⟨h x, fun hx => Classical.byContradiction (fun hn => k ⟨x,hx,hn⟩)⟩)

theorem Ordinal.compare (ha : Ordinal a) (hb : Ordinal b) :
    a ∈ᵥ b ∨ a = b ∨ b ∈ᵥ a := by
  by_cases k : ∃ x, x ∈ᵥ a ∧ ¬ x ∈ᵥ b
  · obtain ⟨x, ⟨hx,hn⟩, he⟩ := minimal k
    have h : Sub x b := fun y hy =>
      Classical.byContradiction (fun nh => he y hy ⟨ha.trans _ hx _ hy, nh⟩)
    have e := (hb.initial (ha.el_trans _ hx) h).resolve_left hn
    exact .inr (.inr (e ▸ hx))
  · have h : Sub a b := fun x hx => Classical.byContradiction (fun hn => k ⟨x,hx,hn⟩)
    exact (hb.initial ha.trans h).imp_right Or.inl

theorem Ordinal.at_stage (ha : Ordinal a) (hb : Ordinal b) :
    b ∈ᵥ stage a ↔ b ∈ᵥ a := by
  induction a using wf.induction generalizing b with
  | h a ih =>
    constructor
    · intro he
      obtain ⟨c, hc, h⟩ := mem_stage.mp he
      have ho := ha.member hc
      have hs : Sub b c := fun x hx => (ih _ hc ho (hb.member hx)).mp (h x hx)
      exact (ho.initial hb.trans hs).elim (ha.trans _ hc _) (fun e => e.symm ▸ hc)
    · intro he
      exact mem_stage.mpr ⟨b, he, fun x hx => (ih _ he hb (hb.member hx)).mpr hx⟩

theorem Ordinal.self_sub (ha : Ordinal a) : Sub a (stage a) :=
  fun _ hx => (ha.at_stage (ha.member hx)).mpr hx

def OrdCut (D c : V) : Prop := Sub c D ∧ ∀ x, x ∈ᵥ D → (Ordinal x ↔ x ∈ᵥ c)

theorem Ordinal.cut (ha : Ordinal a) : OrdCut (stage a) a :=
  ⟨ha.self_sub, fun _ hx => ⟨fun ho => (ha.at_stage ho).mp hx, ha.member⟩⟩

theorem OrdCut.eq (h : OrdCut c a) (k : OrdCut c b) : a = b := by
  apply V.ext
  intro x
  exact ⟨fun e => (k.2 x (h.1 x e)).mp ((h.2 x (h.1 x e)).mpr e),
         fun e => (h.2 x (k.1 x e)).mp ((k.2 x (k.1 x e)).mpr e)⟩

end V

variable {n : Nat} {x y : Env.{u} n → V.{u}}

theorem bd_sub : Binary.{u} Sub := by
  intro _ _ _ hx hy
  unfold V.Sub
  apply BD.all hx
  exact BD.mem .new hy.old

theorem bd_trans (hx : Var x) : BD (fun v => Trans (x v)) := by
  unfold V.Trans
  apply BD.all hx
  exact bd_sub .new hx.old

theorem bd_ord (hx : Var x) : BD (fun v => Ordinal (x v)) := by
  have h : BD (fun v => Trans (x v) ∧ (∀ a, a ∈ᵥ x v → Trans a) ∧
      ∀ a, a ∈ᵥ x v → ∀ b, b ∈ᵥ x v → a ∈ᵥ b ∨ a = b ∨ b ∈ᵥ a) := by
    apply BD.and (bd_trans hx)
    apply BD.and
    · apply BD.all hx; exact bd_trans .new
    apply BD.all hx
    apply BD.all hx.old
    exact (BD.mem Var.new.old .new).or ((BD.eq Var.new.old .new).or (BD.mem .new Var.new.old))
  exact h.congr (fun _ => ⟨fun e =>
    ⟨e.1, e.2.1, fun a b ha hb => e.2.2 a ha b hb⟩, fun e =>
    ⟨e.trans, e.el_trans, fun a ha b hb => e.linear a b ha hb⟩⟩)

theorem bd_limit (hx : Var x) : BD (fun v => Limit (x v)) := by
  have h : BD (fun v => Ordinal (x v) ∧ (∃ a, a ∈ᵥ x v ∧ a = a) ∧
      ∀ a, a ∈ᵥ x v → ∃ b, b ∈ᵥ x v ∧ a ∈ᵥ b) := by
    apply BD.and (bd_ord hx)
    apply BD.and
    · apply BD.some hx; exact BD.eq .new .new
    apply BD.all hx
    apply BD.some hx.old
    exact BD.mem Var.new.old .new
  exact h.congr (fun _ => ⟨fun e =>
    ⟨e.1, ⟨_, e.2.1.choose_spec.1⟩, e.2.2⟩, fun e =>
    ⟨e.toOrdinal, ⟨_, e.nonempty.choose_spec, rfl⟩, e.above⟩⟩)

theorem bd_cut : Binary.{u} OrdCut := by
  intro _ _ _ hd hc
  unfold OrdCut
  apply BD.and (bd_sub hc hd)
  apply BD.all hd
  exact (bd_ord .new).iff (BD.mem .new hc.old)

variable {j : V.{u} → V.{u}} {M : V.{u} → Prop}
namespace IsElementary
variable (hj : IsElementary j M) (hm : ClassTrans M)
include hj hm

theorem ord {a} (h : Ordinal a) : Ordinal (j a) :=
  (Binary.move hj hm (R := fun x _ => Ordinal x) (fun hx _ => bd_ord hx) a a).mpr h

theorem limit {a} (h : Limit a) : Limit (j a) :=
  (Binary.move hj hm (R := fun x _ => Limit x) (fun hx _ => bd_limit hx) a a).mpr h

theorem rank_ordinal {a b} (ha : Ordinal a) (hb : Ordinal b)
    (h : j (stage a) = stage b) : j a = b := by
  have he := (bd_cut.move hj hm _ _).mpr ha.cut
  rw [h] at he
  exact he.eq hb.cut

end IsElementary
end Mitchell
