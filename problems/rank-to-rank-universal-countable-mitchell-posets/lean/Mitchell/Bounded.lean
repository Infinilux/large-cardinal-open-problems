import Mitchell.Los
import Mitchell.Hierarchy

/-! # Bounded transfer in the full universe

A small definability calculus compiles bounded formulas into the pure
membership language of Łoś's theorem. Quantification over a set is
absolute to a transitive target containing that set.
-/
namespace Mitchell
open V
universe u

abbrev Env (n : Nat) := Fin n → V.{u}
def tail {n : Nat} (w : Env (n+1)) : Env n := fun i => w i.succ

def ClassTrans (M : V.{u} → Prop) := ∀ {x y}, M x → y ∈ᵥ x → M y

def Var {n} (x : Env.{u} n → V.{u}) : Prop := ∃ i, ∀ v, x v = v i

def BD {n} (P : Env.{u} n → Prop) : Prop :=
  ∃ p : Formula n, ∀ M, ClassTrans M → ∀ v, (∀ i, M (v i)) → (Sat M p v ↔ P v)

variable {n : Nat} {x y : Env.{u} n → V.{u}} {P Q : Env.{u} n → Prop}

theorem Var.new : Var (fun w : Env.{u} (n+1) => w 0) := ⟨_, fun _ => rfl⟩

theorem Var.old (h : Var x) : Var (fun w => x (tail w)) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.succ, fun w => hi (tail w)⟩

theorem BD.mem (hx : Var x) (hy : Var y) : BD (fun v => x v ∈ᵥ y v) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact ⟨.mem i k, fun _ _ v _ => by simp only [hi, hk, Sat]⟩

theorem BD.eq (hx : Var x) (hy : Var y) : BD (fun v => x v = y v) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨k, hk⟩ := hy
  exact ⟨.eq i k, fun _ _ v _ => by simp only [hi, hk, Sat]⟩

theorem BD.neg (hp : BD P) : BD (fun v => ¬ P v) := by
  obtain ⟨p, h⟩ := hp
  exact ⟨.neg p, fun M hm v hv => not_congr (h M hm v hv)⟩

theorem BD.and (hp : BD P) (hq : BD Q) : BD (fun v => P v ∧ Q v) := by
  obtain ⟨p, h⟩ := hp
  obtain ⟨q, k⟩ := hq
  exact ⟨.conj p q, fun M hm v hv => and_congr (h M hm v hv) (k M hm v hv)⟩

theorem BD.congr (hp : BD P) (h : ∀ v, P v ↔ Q v) : BD Q := by
  rwa [show Q = P from funext fun v => propext (h v).symm]

theorem BD.imp (hp : BD P) (hq : BD Q) : BD (fun v => P v → Q v) :=
  (hp.and hq.neg).neg.congr (fun _ => by simp)

theorem BD.or (hp : BD P) (hq : BD Q) : BD (fun v => P v ∨ Q v) :=
  (hp.neg.imp hq).congr (fun _ => by
    constructor
    · intro h; exact Classical.or_iff_not_imp_left.mpr h
    · exact fun h e => h.resolve_left e)

theorem BD.iff (hp : BD P) (hq : BD Q) : BD (fun v => P v ↔ Q v) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ => ⟨fun e => ⟨e.1,e.2⟩, fun e => ⟨e.mp,e.mpr⟩⟩)

theorem BD.some {R : Env.{u} n → V.{u} → Prop} (hx : Var x)
    (hr : BD (fun w => R (tail w) (w 0))) :
    BD (fun v => ∃ a, a ∈ᵥ x v ∧ R v a) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨p, hp⟩ := hr
  refine ⟨.ex (.conj (.mem 0 i.succ) p), fun M hm v hv => ?_⟩
  have h (a : V.{u}) (ha : M a) : Sat M p (push a v) ↔ R v a := by
    rw [hp M hm _ (by intro j; cases j using Fin.cases; exact ha; exact hv _)]
    rfl
  dsimp only
  rw [hi]
  constructor
  · rintro ⟨a, ha, hmem, e⟩
    exact ⟨a, hmem, (h a ha).mp e⟩
  · rintro ⟨a, ha, e⟩
    have hm' := hm (hv i) ha
    exact ⟨a, hm', ha, (h a hm').mpr e⟩

theorem BD.all {R : Env.{u} n → V.{u} → Prop} (hx : Var x)
    (hr : BD (fun w => R (tail w) (w 0))) :
    BD (fun v => ∀ a, a ∈ᵥ x v → R v a) :=
  (BD.some (R := fun v a => ¬ R v a) hx hr.neg).neg.congr (fun _ => by simp)

theorem BD.move {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) (hp : BD P) (v : Env n) : P (j ∘ v) ↔ P v := by
  obtain ⟨p, he⟩ := hp
  exact (he M hm _ (fun i => hj.1 _)).symm.trans
    ((hj.2 p v).trans (he AllV (fun _ _ => trivial) v (fun _ => trivial)))

/-- A relation is bounded-definable uniformly in its variables. -/
def Binary (R : V.{u} → V.{u} → Prop) : Prop :=
  ∀ {n} {x y : Env.{u} n → V.{u}}, Var x → Var y → BD (fun v => R (x v) (y v))

def Ternary (R : V.{u} → V.{u} → V.{u} → Prop) : Prop :=
  ∀ {n} {x y z : Env.{u} n → V.{u}}, Var x → Var y → Var z →
    BD (fun v => R (x v) (y v) (z v))

theorem Binary.move {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {R} (hr : Binary R) (a b : V.{u}) : R (j a) (j b) ↔ R a b := by
  let v : Env 2 := push a (push b Fin.elim0)
  exact BD.move hj hm (hr (x := fun z => z 0) (y := fun z => z 1)
    ⟨0, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩) v

theorem Ternary.move {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {R} (hr : Ternary R) (a b c : V.{u}) :
    R (j a) (j b) (j c) ↔ R a b c := by
  let v : Env 3 := push a (push b (push c Fin.elim0))
  exact BD.move hj hm (hr (x := fun z => z 0) (y := fun z => z 1) (z := fun z => z 2)
    ⟨0, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩ ⟨2, fun _ => rfl⟩) v

theorem IsElementary.mem {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) (a b) : j a ∈ᵥ j b ↔ a ∈ᵥ b :=
  Binary.move hj hm (R := V.el) (fun h k => BD.mem h k) a b

theorem bd_duo : Ternary.{u} (fun x y z => duo x y = z) := by
  intro n x y z hx hy hz
  have h : BD (fun v => x v ∈ᵥ z v ∧ y v ∈ᵥ z v ∧
      ∀ t, t ∈ᵥ z v → t = x v ∨ t = y v) := by
    apply BD.and (BD.mem hx hz)
    apply BD.and (BD.mem hy hz)
    apply BD.all hz
    exact (BD.eq .new hx.old).or (BD.eq .new hy.old)
  apply h.congr
  intro v
  constructor
  · rintro ⟨e, d, k⟩
    exact V.ext (fun a => mem_duo.trans
      ⟨fun he => he.elim (fun t => t.symm ▸ e) (fun t => t.symm ▸ d), k a⟩)
  · intro e
    rw [← e]
    exact ⟨mem_duo.mpr (.inl rfl), mem_duo.mpr (.inr rfl), fun _ => mem_duo.mp⟩

theorem bd_op : Ternary.{u} (fun x y z => op x y = z) := by
  intro n x y z hx hy hz
  have h : BD (fun v => ∃ a, a ∈ᵥ z v ∧ ∃ b, b ∈ᵥ z v ∧
      duo (x v) (x v) = a ∧ duo (x v) (y v) = b ∧ duo a b = z v) := by
    apply BD.some hz
    apply BD.some hz.old
    exact (bd_duo hx.old.old hx.old.old Var.new.old).and
      ((bd_duo hx.old.old hy.old.old .new).and (bd_duo Var.new.old .new hz.old.old))
  apply h.congr
  intro v
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, e⟩
    exact e
  · intro e
    rw [← e]
    exact ⟨_, mem_duo.mpr (.inl rfl), _, mem_duo.mpr (.inr rfl), rfl, rfl, rfl⟩

theorem IsElementary.op {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) (a b) : j (V.op a b) = V.op (j a) (j b) :=
  ((bd_op.move hj hm a b _).mpr rfl).symm

end Mitchell
