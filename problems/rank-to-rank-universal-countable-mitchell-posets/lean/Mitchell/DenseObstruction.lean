import Mitchell.ApplicationTheory

/-! # A limit suggested by Goldberg's wellfounded bounded-critical slices

The combinatorial argument below is independent of large cardinals.
A linear order with a countable strictly-between dense family that is
a countable union of well-founded slices must be countable.

Goldberg's Theorem 6.7 / Corollary 6.8 supplies the bounded-critical
well-foundedness hypothesis for actual fixed-height λ-extenders.
That external large-cardinal theorem is not reproved in this file.
-/
namespace Mitchell
universe v

private theorem exists_minimal {P : Type v} {r : P → P → Prop}
    (hwf : WellFounded r) (S : P → Prop) (hne : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → ¬ r y x := by
  obtain ⟨x,hx⟩ := hne
  revert hx
  induction x using hwf.induction with
  | h x ih =>
    intro hx
    by_cases e : ∃ y, S y ∧ r y x
    · obtain ⟨y,hy,hyx⟩ := e
      exact ih y hyx hy
    · exact ⟨x,hx,fun y hy hyx => e ⟨y,hy,hyx⟩⟩

private def BetweenCode {P : Type v} (r : P → P → Prop)
    (layer : P → Nat) (dense : Nat → P) (x : P) (k : Nat) : Prop :=
  (k = 0 ∧ ∀ y, layer y = layer x → ¬ r x y) ∨
  ∃ i y, k = 2*i+1 ∧ layer y = layer x ∧ r x y ∧
    (∀ z, layer z = layer x → r x z → ¬ r z y) ∧
    r x (dense i) ∧ r (dense i) y

/-- Countable well-founded slices of a densely separable linear order
are enough to obtain an actual countable injection of the entire order. -/
theorem countable_of_dense_wellfounded_slices {P : Type v} {r : P → P → Prop}
    (hr : Strict r) (total : ∀ x y, x ≠ y → r x y ∨ r y x)
    (dense : Nat → P) (hd : ∀ x y, r x y → ∃ i, r x (dense i) ∧ r (dense i) y)
    (layer : P → Nat)
    (hwf : WellFounded (fun x y => layer x = layer y ∧ r x y)) : AtMostCountable P := by
  classical
  have pick (x : P) : ∃ k, BetweenCode r layer dense x k := by
    by_cases h : ∃ y, layer y = layer x ∧ r x y
    · obtain ⟨y,⟨hy,hxy⟩,hmin⟩ :=
        exists_minimal hwf (fun y => layer y = layer x ∧ r x y) h
      obtain ⟨i,hxi,hiy⟩ := hd x y hxy
      exact ⟨2*i+1,.inr ⟨i,y,rfl,hy,hxy,
        fun z hz hxz hzy => hmin z ⟨hz,hxz⟩ ⟨hz.trans hy.symm,hzy⟩,hxi,hiy⟩⟩
    · exact ⟨0,.inl ⟨rfl,fun y hy hxy => h ⟨y,hy,hxy⟩⟩⟩
  let code (x : P) := (pick x).choose
  have spec (x : P) : BetweenCode r layer dense x (code x) := (pick x).choose_spec
  have no_equal {x z : P} (hl : layer x = layer z) (hk : code x = code z) (hxz : r x z) : False := by
    rcases spec x with ⟨hx,hx'⟩ | ⟨i,y,hx,hy,hxy,hmin,hxi,hiy⟩
    · exact hx' _ hl.symm hxz
    rcases spec z with ⟨hz,hz'⟩ | ⟨j,w,hz,hw,hzw,hmin',hzj,hjw⟩
    · omega
    have e : i = j := by omega
    subst j
    have hyz : y = z ∨ r y z := by
      by_cases e : y = z
      · exact .inl e
      · rcases total y z e with h|h
        · exact .inr h
        · exact False.elim (hmin _ hl.symm hxz h)
    have hiz : r (dense i) z := hyz.elim (fun e => e ▸ hiy) (hr.trans hiy)
    exact hr.irrefl z (hr.trans hzj hiz)
  refine ⟨fun x => Slots.cell (layer x) (code x),?_⟩
  intro x z e
  obtain ⟨hl,hk⟩ := Slots.cell_inj e
  by_cases h : x = z
  · exact h
  · exact False.elim ((total x z h).elim (no_equal hl hk) (no_equal hl.symm hk.symm))

end Mitchell

#print axioms Mitchell.countable_of_dense_wellfounded_slices
