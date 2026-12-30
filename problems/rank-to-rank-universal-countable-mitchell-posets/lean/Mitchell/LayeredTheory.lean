import Mitchell.GroupedOrder
import Mitchell.Fibres

/-! # Universality with prescribed critical-point classes -/
namespace Mitchell
open V
universe u v

/-- Upgrade the countably separating downset construction to the
canonical indexed family of finite-support ultrafilters. -/
theorem grouped_from_separating_downsets {lam : V.{u}} {P : Type v}
    {r : P → P → Prop} (E₀ : RankExtender lam) (hr : Strict r) (C : Cuts r) :
    ∃ (F : P → RankExtender lam) (E : P → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ C.color s = C.color t) ∧
      ∀ s t, (F t).target (E s) ↔ r s t := by
  let H := E₀.rankToRank
  refine ⟨H.scaled C,fun s => H.ladder.groupedCode (H.scaled C s).good,
    fun _ => rfl,?_ ,H.scaled_color C,?_⟩
  · intro s t e
    have h := (H.ladder.groupedCode_eq_iff H.start (H.scaled C s).good
      (H.scaled C t).good).mp e
    apply H.scaled_injective C hr
    change (H.scaled C s).code = (H.scaled C t).code
    rw [RankExtender.code_eq,RankExtender.code_eq]
    exact congrArg (extender H.ladder.founded) h
  · intro s t
    exact (H.ladder.groupedCode_derived_iff H.start (H.scaled C s).good
      (H.scaled C t).good).trans (H.scaled_order C hr s t)

theorem grouped_all_orders_at_once {lam : V.{u}} (E₀ : RankExtender lam) :
    ∃ (F : OrderCode × Nat → RankExtender lam) (E : OrderCode × Nat → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ s.2 = t.2) ∧
      ∀ s t, (F t).target (E s) ↔ s.1 = t.1 ∧ s.1.rel s.2 t.2 :=
  grouped_from_separating_downsets E₀ (Fibre.strict OrderCode.rel OrderCode.strict)
    (Fibre.data OrderCode.bits OrderCode.rel OrderCode.bits_inj OrderCode.strict)

namespace TwoLevel
variable {L R : Type v} (p : Nat → L → Prop) (q : Nat → R → Prop)

/-- Any countable intersection of implications between the two levels. -/
def order : L ⊕ R → L ⊕ R → Prop
  | .inl x, .inr y => ∀ n, p n x → q n y
  | _, _ => False

theorem strict : Strict (order p q) where
  irrefl s := by cases s <;> exact id
  trans := by intro s t u; cases s <;> cases t <;> cases u <;> simp [order]

def layer : L ⊕ R → Nat
  | .inl _ => 0
  | .inr _ => 1

def test (cL : L → Branch) (cR : R → Branch) (n : Nat) (s : L ⊕ R) : Prop :=
  match n % 6, s with
  | 0, .inl _ => True
  | 0, .inr _ => False
  | 1, .inl x => cL x (n / 6) = true
  | 2, .inl x => cL x (n / 6) = false
  | 1, .inr _ | 2, .inr _ => False
  | 3, .inl _ | 4, .inl _ => True
  | 3, .inr y => cR y (n / 6) = true
  | 4, .inr y => cR y (n / 6) = false
  | _, .inl x => ¬ p (n / 6) x
  | _, .inr y => ¬ q (n / 6) y

private theorem bit_diff {A : Type v} {c : A → Branch} (hc : Function.Injective c)
    {x y : A} (h : x ≠ y) : ∃ k, c x k ≠ c y k :=
  Classical.byContradiction fun hn => h (hc (funext fun k =>
    Classical.byContradiction fun hne => hn ⟨k,hne⟩))

/-- The two levels can be uncountable (even of size continuum). Only
their labels and the forbidden rectangles must admit countable coding. -/
def cuts (cL : L → Branch) (cR : R → Branch)
    (hL : Function.Injective cL) (hR : Function.Injective cR) : Cuts (order p q) where
  color := layer
  apart := by
    intro s t h
    cases s <;> cases t <;> simp_all [order,layer]
  test := test p q cL cR
  down := by
    intro n s t h ht
    cases s <;> cases t <;> try {exact False.elim h}
    rename_i x y
    have hs : n%6 = 0 ∨ n%6 = 1 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 ∨ n%6 = 5 := by omega
    rcases hs with e|e|e|e|e|e
    · simp only [test,e] at ht
    · simp only [test,e] at ht
    · simp only [test,e] at ht
    · simp only [test,e]
    · simp only [test,e]
    · simp only [test,e] at ht ⊢
      exact fun hp => ht (h _ hp)

  split := by
    intro s t hne hn
    cases s <;> cases t
    · rename_i x y
      obtain ⟨k,hk⟩ := bit_diff hL (fun e => hne (congrArg Sum.inl e))
      cases hy : cL y k
      · have hmod : (6*k+2)%6 = 2 := by omega
        have hdiv : (6*k+2)/6 = k := by omega
        exact ⟨6*k+2,by simp [test,hmod,hdiv,hy],by simpa [test,hmod,hdiv,hy] using hk⟩
      · have hmod : (6*k+1)%6 = 1 := by omega
        have hdiv : (6*k+1)/6 = k := by omega
        exact ⟨6*k+1,by simp [test,hmod,hdiv,hy],by simpa [test,hmod,hdiv,hy] using hk⟩
    · rename_i x y
      have ex : ∃ k, p k x ∧ ¬ q k y := Classical.byContradiction fun h =>
        hn (fun k hp => Classical.byContradiction fun hq => h ⟨k,hp,hq⟩)
      obtain ⟨k,hp,hq⟩ := ex
      have hm : (6*k+5)%6 = 5 := by omega
      have hd : (6*k+5)/6 = k := by omega
      exact ⟨6*k+5,by simpa [test,hm,hd] using hq,by simpa [test,hm,hd] using hp⟩
    · exact ⟨0,by simp [test],by simp [test]⟩
    · rename_i x y
      obtain ⟨k,hk⟩ := bit_diff hR (fun e => hne (congrArg Sum.inr e))
      cases hy : cR y k
      · have hm : (6*k+4)%6 = 4 := by omega
        have hd : (6*k+4)/6 = k := by omega
        exact ⟨6*k+4,by simp [test,hm,hd,hy],by simpa [test,hm,hd,hy] using hk⟩
      · have hm : (6*k+3)%6 = 3 := by omega
        have hd : (6*k+3)/6 = k := by omega
        exact ⟨6*k+3,by simp [test,hm,hd,hy],by simpa [test,hm,hd,hy] using hk⟩

def fromEdge (edge : L → R → Prop) : L ⊕ R → L ⊕ R → Prop
  | .inl x, .inr y => edge x y
  | _, _ => False

/-- Exact characterization of the countable-downset method for two levels.
A countable rectangle cover of the nonedges is necessary and sufficient,
provided each level embeds into binary sequences. This is a classification
of this coding method, not of all possible Mitchell realizations. -/
theorem cuts_iff_constraints (cL : L → Branch) (cR : R → Branch)
    (hL : Function.Injective cL) (hR : Function.Injective cR)
    (edge : L → R → Prop) :
    Nonempty (Cuts (fromEdge edge)) ↔
      ∃ p : Nat → L → Prop, ∃ q : Nat → R → Prop,
      ∀ x y, edge x y ↔ ∀ n, p n x → q n y := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun n x => ¬ C.test n (.inl x),fun n y => ¬ C.test n (.inr y),?_⟩
    intro x y
    constructor
    · exact fun h n hx hy => hx (C.down (s := .inl x) (t := .inr y) (n := n) h hy)
    · intro h
      apply Classical.byContradiction
      intro hn
      obtain ⟨n,hy,hx⟩ := C.split (s := .inl x) (t := .inr y) (by intro e; cases e) hn
      exact h n hx hy
  · rintro ⟨p,q,h⟩
    have e : fromEdge edge = order p q := by
      funext s t
      apply propext
      cases s <;> cases t <;> first | rfl | exact h _ _
    rw [e]
    exact ⟨cuts p q cL cR hL hR⟩

theorem realize {lam : V.{u}} (E₀ : RankExtender lam)
    (cL : L → Branch) (cR : R → Branch)
    (hL : Function.Injective cL) (hR : Function.Injective cR) :
    ∃ (F : L ⊕ R → RankExtender lam) (E : L ⊕ R → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ layer s = layer t) ∧
      ∀ s t, (F t).target (E s) ↔ order p q s t :=
  grouped_from_separating_downsets E₀ (strict p q) (cuts p q cL cR hL hR)

end TwoLevel

/-- Two continuum-sized layers, each with a single common critical point,
with all cross comparisons exactly inclusion of the binary supports.
This order is not a disjoint union of countable components. -/
theorem continuum_two_layer {lam : V.{u}} (E₀ : RankExtender lam) :
    ∃ (F : Branch ⊕ Branch → RankExtender lam) (E : Branch ⊕ Branch → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ TwoLevel.layer s = TwoLevel.layer t) ∧
      (∀ x y, (F (.inr y)).target (E (.inl x)) ↔ ∀ n, x n = true → y n = true) ∧
      (∀ x y, ¬ (F (.inl y)).target (E (.inl x))) ∧
      (∀ x y, ¬ (F (.inr y)).target (E (.inr x))) ∧
      (∀ x y, ¬ (F (.inl y)).target (E (.inr x))) := by
  obtain ⟨F,E,hE,hinj,hcrit,hord⟩ := TwoLevel.realize
    (fun n (x : Branch) => x n = true) (fun n (x : Branch) => x n = true)
    E₀ id id (fun _ _ h => h) (fun _ _ h => h)
  exact ⟨F,E,hE,hinj,hcrit,fun x y => hord (.inl x) (.inr y),
    fun x y h => (hord (.inl x) (.inl y)).mp h,
    fun x y h => (hord (.inr x) (.inr y)).mp h,
    fun x y h => (hord (.inr x) (.inl y)).mp h⟩

/-- A cylinder in binary sequence space. -/
def InCylinder (s : List Bool) (x : Branch) : Prop :=
  ∀ i : Fin s.length, s[i.val] = x i.val

/-- The complement of the relation is open in the product of the two
Cantor spaces, expressed explicitly via finite cylinders. -/
def CylinderClosed (edge : Branch → Branch → Prop) : Prop :=
  ∀ x y, ¬ edge x y → ∃ s t : List Bool,
    InCylinder s x ∧ InCylinder t y ∧
      ∀ x' y', InCylinder s x' → InCylinder t y' → ¬ edge x' y'

theorem cylinder_constraints {edge : Branch → Branch → Prop} (h : CylinderClosed edge) :
    ∃ p q : Nat → Branch → Prop, ∀ x y, edge x y ↔ ∀ n, p n x → q n y := by
  let bad (s t : List Bool) := ∀ x y, InCylinder s x → InCylinder t y → ¬ edge x y
  let p (n : Nat) (x : Branch) := ∃ s t, n = Slots.cell (bits s) (bits t) ∧ bad s t ∧ InCylinder s x
  let q (n : Nat) (y : Branch) := ∀ s t, n = Slots.cell (bits s) (bits t) → bad s t → ¬ InCylinder t y
  refine ⟨p,q,?_⟩
  intro x y
  constructor
  · intro he n hp s t eq ht hy
    obtain ⟨s',t',eq',hb,hx⟩ := hp
    obtain ⟨hs,ht'⟩ := Slots.cell_inj (eq'.symm.trans eq)
    have h₁ := bits_injective hs
    have h₂ := bits_injective ht'
    subst s' t'
    exact ht _ _ hx hy he
  · intro he
    apply Classical.byContradiction
    intro hn
    obtain ⟨s,t,hx,hy,hbad⟩ := h x y hn
    exact he _ ⟨s,t,rfl,hbad,hx⟩ s t rfl hbad hy

/-- Every cylinder-closed relation between two Cantor spaces is realized
as the exact cross-layer Mitchell relation, with two critical points and
no comparison within a layer or from right to left. -/
theorem closed_incidence {lam : V.{u}} (E₀ : RankExtender lam)
    (edge : Branch → Branch → Prop) (h : CylinderClosed edge) :
    ∃ (F : Branch ⊕ Branch → RankExtender lam) (E : Branch ⊕ Branch → V.{u}),
      (∀ s, E s = (F s).A.groupedCode (F s).good) ∧ Function.Injective E ∧
      (∀ s t, (F s).crit = (F t).crit ↔ TwoLevel.layer s = TwoLevel.layer t) ∧
      ∀ s t, (F t).target (E s) ↔ TwoLevel.fromEdge edge s t := by
  obtain ⟨p,q,hpq⟩ := cylinder_constraints h
  have e : TwoLevel.fromEdge edge = TwoLevel.order p q := by
    funext s t
    apply propext
    cases s <;> cases t <;> first | rfl | exact hpq _ _
  rw [e]
  exact TwoLevel.realize p q E₀ id id (fun _ _ h => h) (fun _ _ h => h)

end Mitchell

#print axioms Mitchell.grouped_from_separating_downsets
#print axioms Mitchell.grouped_all_orders_at_once
#print axioms Mitchell.TwoLevel.cuts_iff_constraints
#print axioms Mitchell.TwoLevel.realize
#print axioms Mitchell.continuum_two_layer

#print axioms Mitchell.closed_incidence
