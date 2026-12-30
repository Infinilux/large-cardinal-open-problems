import Mitchell.Sets

/-! # The cumulative hierarchy in the tree universe -/
namespace Mitchell.V
universe u
variable {a b c x y z : V.{u}}

def Sub (a b : V) := ∀ x, x ∈ᵥ a → x ∈ᵥ b
def Trans (a : V) := ∀ x, x ∈ᵥ a → Sub x a

structure Ordinal (a : V) : Prop where
  trans : Trans a
  el_trans : ∀ x, x ∈ᵥ a → Trans x
  linear : ∀ x y, x ∈ᵥ a → y ∈ᵥ a → x ∈ᵥ y ∨ x = y ∨ y ∈ᵥ x

structure Limit (a : V) : Prop extends Ordinal a where
  nonempty : ∃ x, x ∈ᵥ a
  above : ∀ x, x ∈ᵥ a → ∃ y, y ∈ᵥ a ∧ x ∈ᵥ y

theorem irr (x : V) : ¬ x ∈ᵥ x := fun h => no_chain wf (fun _ => x) (fun _ => h)

noncomputable def idx (x : V.{u}) : Type u := x.repr.index
noncomputable def item (x : V) (i : idx x) : V := mk (x.repr.child i)

theorem item_mem (x : V) (i) : item x i ∈ᵥ x := ⟨i, rfl⟩

noncomputable def subset (x : V) (p : idx x → Prop) : V :=
  collect (fun i : {i : idx x // p i} => item x i.val)

theorem subset_sub (x : V) (p) : Sub (subset x p) x := by
  intro z hz
  obtain ⟨i, rfl⟩ := mem_collect.mp hz
  exact item_mem _ _

theorem subset_rep (h : Sub a x) : ∃ p, subset x p = a := by
  refine ⟨fun i => item x i ∈ᵥ a, ext fun z => ?_⟩
  rw [subset, mem_collect]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.property
  · intro hz
    obtain ⟨i, hi⟩ := h z hz
    change item x i = z at hi
    exact ⟨⟨i, hi.symm ▸ hz⟩, hi⟩

/-- V_a is the union of the power sets of V_b, for b ∈ a. -/
noncomputable def stage : V.{u} → V.{u} :=
  wf.fix (C := fun _ => V.{u}) fun a recu =>
    let F := fun i : idx a => recu (item a i) (item_mem a i)
    collect (fun w : Σ i : idx a, (idx (F i) → Prop) => subset (F w.1) w.2)

theorem mem_stage : x ∈ᵥ stage a ↔ ∃ b, b ∈ᵥ a ∧ Sub x (stage b) := by
  conv => lhs; rhs; unfold stage; rw [WellFounded.fix_eq]
  dsimp only
  rw [mem_collect]
  constructor
  · rintro ⟨⟨i, p⟩, rfl⟩
    exact ⟨_, item_mem a i, subset_sub _ p⟩
  · rintro ⟨b, ⟨i, rfl⟩, hb⟩
    obtain ⟨p, hp⟩ := subset_rep hb
    exact ⟨⟨i, p⟩, hp⟩

theorem stage_mono (h : Sub a b) : Sub (stage a) (stage b) := by
  intro z hz
  obtain ⟨t, ht, he⟩ := mem_stage.mp hz
  exact mem_stage.mpr ⟨_, h _ ht, he⟩

theorem stage_lt (h : a ∈ᵥ b) : stage a ∈ᵥ stage b :=
  mem_stage.mpr ⟨a, h, fun _ hx => hx⟩

theorem stage_trans (h : Trans a) : Trans (stage a) := by
  intro z hz y hy
  obtain ⟨t, ht, he⟩ := mem_stage.mp hz
  exact stage_mono (h _ ht) y (he _ hy)

theorem Limit.lower (h : Limit a) (hx : x ∈ᵥ stage a) :
    ∃ b, b ∈ᵥ a ∧ x ∈ᵥ stage b := by
  obtain ⟨t, ht, hs⟩ := mem_stage.mp hx
  obtain ⟨b, hb, he⟩ := h.above _ ht
  exact ⟨b, hb, mem_stage.mpr ⟨t, he, hs⟩⟩

theorem Limit.common (h : Limit a) (hx : x ∈ᵥ stage a) (hy : y ∈ᵥ stage a) :
    ∃ b, b ∈ᵥ a ∧ x ∈ᵥ stage b ∧ y ∈ᵥ stage b := by
  obtain ⟨b, hb, ex⟩ := h.lower hx
  obtain ⟨c, hc, ey⟩ := h.lower hy
  rcases h.linear _ _ hb hc with e|e|e
  · exact ⟨c, hc, stage_mono (h.el_trans c hc _ e) _ ex, ey⟩
  · exact ⟨c, hc, e ▸ ex, ey⟩
  · exact ⟨b, hb, ex, stage_mono (h.el_trans b hb _ e) _ ey⟩

noncomputable def duo (x y : V.{u}) : V.{u} :=
  collect (fun i : ULift.{u} Bool => if i.down then x else y)

theorem mem_duo : z ∈ᵥ duo x y ↔ z = x ∨ z = y := by
  rw [duo, mem_collect]
  constructor
  · rintro ⟨⟨b⟩, rfl⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl|rfl)
    · exact ⟨⟨true⟩, rfl⟩
    · exact ⟨⟨false⟩, rfl⟩

theorem Limit.duo_closed (h : Limit a) (hx : x ∈ᵥ stage a) (hy : y ∈ᵥ stage a) :
    duo x y ∈ᵥ stage a := by
  obtain ⟨b, hb, ex, ey⟩ := h.common hx hy
  exact mem_stage.mpr ⟨b, hb, fun _ hz =>
    (mem_duo.mp hz).elim (fun e => e.symm ▸ ex) (fun e => e.symm ▸ ey)⟩

noncomputable def op (x y : V) := duo (duo x x) (duo x y)

theorem Limit.op_closed (h : Limit a) (hx : x ∈ᵥ stage a) (hy : y ∈ᵥ stage a) :
    op x y ∈ᵥ stage a := h.duo_closed (h.duo_closed hx hx) (h.duo_closed hx hy)

theorem Trans.parts (h : Trans a) (he : op x y ∈ᵥ a) : x ∈ᵥ a ∧ y ∈ᵥ a := by
  have e : duo x y ∈ᵥ a := h _ he _ (mem_duo.mpr (.inr rfl))
  exact ⟨h _ e _ (mem_duo.mpr (.inl rfl)), h _ e _ (mem_duo.mpr (.inr rfl))⟩

theorem op_inj {r s : V} (he : op x y = op r s) : x = r ∧ y = s := by
  have left {a b c d : V.{u}} (h : op a b = op c d) : a = c := by
    have e : duo a a ∈ᵥ op c d := h ▸ (show duo a a ∈ᵥ op a b from mem_duo.mpr (.inl rfl))
    have he' : c ∈ᵥ duo a a := by
      rcases mem_duo.mp e with h'|h' <;> rw [h'] <;> exact mem_duo.mpr (.inl rfl)
    exact (mem_duo.mp he').elim Eq.symm Eq.symm
  have right {a b c d : V.{u}} (h : op a b = op c d) : b = c ∨ b = d := by
    have e : duo a b ∈ᵥ op c d := h ▸ (show duo a b ∈ᵥ op a b from mem_duo.mpr (.inr rfl))
    have he' : b ∈ᵥ duo a b := mem_duo.mpr (.inr rfl)
    rcases mem_duo.mp e with h'|h' <;> rw [h'] at he'
    · exact .inl ((mem_duo.mp he').elim id id)
    · exact mem_duo.mp he'
  have hx := left he
  refine ⟨hx, ?_⟩
  rcases right he with e|e
  · rcases right he.symm with d|d
    · exact (e.trans hx.symm).trans d.symm
    · exact d.symm
  · exact e

end Mitchell.V
