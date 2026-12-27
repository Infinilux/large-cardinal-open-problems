import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Logic.Small.Set
import Mathlib.SetTheory.ZFC.Basic

/-! # Forcing names and valuation

A raw name is a well-founded indexed tree with condition-labelled edges.
Bisimulation disregards child enumeration, while preserving actual edge
labels and the child names. Valuation produces Mathlib's ZF sets. -/

namespace KYForcingNames
open scoped Classical
universe u v

/-- Indexed well-founded tree of individually labelled children. -/
structure RawName (P : Type u) : Type (u + 1) where
  Index : Type u
  label : Index → P
  child : Index → RawName P

namespace RawName

variable {P : Type u}

/-- Matches children in both directions with their actual condition labels. -/
def Bisim : RawName P → RawName P → Prop
  | ⟨_, p, x⟩, ⟨_, q, y⟩ =>
    (∀ i, ∃ j, p i = q j ∧ Bisim (x i) (y j)) ∧
    (∀ j, ∃ i, p i = q j ∧ Bisim (x i) (y j))

theorem bisim_iff {x y : RawName P} :
    Bisim x y ↔
      (∀ i, ∃ j, x.label i = y.label j ∧ Bisim (x.child i) (y.child j)) ∧
      (∀ j, ∃ i, x.label i = y.label j ∧ Bisim (x.child i) (y.child j)) := by
  cases x
  cases y
  rfl

protected theorem Bisim.refl : ∀ x : RawName P, Bisim x x
  | ⟨_, _, x⟩ =>
    bisim_iff.mpr ⟨fun i ↦ ⟨i, rfl, Bisim.refl (x i)⟩, fun i ↦ ⟨i, rfl, Bisim.refl (x i)⟩⟩

protected theorem Bisim.symm : ∀ {x y : RawName P}, Bisim x y → Bisim y x
  | ⟨_, _, x⟩, ⟨_, _, y⟩, h => by
    obtain ⟨hl, hr⟩ := bisim_iff.mp h
    refine bisim_iff.mpr ⟨?_, ?_⟩
    · intro j
      obtain ⟨i, hp, hb⟩ := hr j
      exact ⟨i, hp.symm, Bisim.symm (x := x i) (y := y j) hb⟩
    · intro i
      obtain ⟨j, hp, hb⟩ := hl i
      exact ⟨j, hp.symm, Bisim.symm (x := x i) (y := y j) hb⟩

protected theorem Bisim.trans : ∀ {x y z : RawName P}, Bisim x y → Bisim y z → Bisim x z
  | ⟨_, _, x⟩, ⟨_, _, y⟩, ⟨_, _, z⟩, h, k => by
    obtain ⟨hl, hr⟩ := bisim_iff.mp h
    obtain ⟨kl, kr⟩ := bisim_iff.mp k
    refine bisim_iff.mpr ⟨?_, ?_⟩
    · intro i
      obtain ⟨j, hp, hb⟩ := hl i
      obtain ⟨l, kq, kb⟩ := kl j
      exact ⟨l, hp.trans kq, Bisim.trans (x := x i) (y := y j) (z := z l) hb kb⟩
    · intro l
      obtain ⟨j, kq, kb⟩ := kr l
      obtain ⟨i, hp, hb⟩ := hr j
      exact ⟨i, hp.trans kq, Bisim.trans (x := x i) (y := y j) (z := z l) hb kb⟩

instance : Setoid (RawName P) :=
  ⟨Bisim, Bisim.refl, Bisim.symm, Bisim.trans⟩

/-- Recursively discard branches whose conditions are absent from F. -/
def val (F : Set P) : RawName P → PSet.{u}
  | ⟨I, l, x⟩ => ⟨{i : I // l i ∈ F}, fun i ↦ val F (x i.1)⟩

theorem val_bisim (F : Set P) : ∀ {x y : RawName P}, Bisim x y → PSet.Equiv (val F x) (val F y)
  | ⟨_, p, x⟩, ⟨_, q, y⟩, h => by
    obtain ⟨hl, hr⟩ := bisim_iff.mp h
    apply PSet.equiv_iff.mpr
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hp, hb⟩ := hl i
      exact ⟨⟨j, (show p i = q j from hp) ▸ hi⟩, val_bisim F (x := x i) (y := y j) hb⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hp, hb⟩ := hr j
      exact ⟨⟨i, (show q j = p i from hp.symm) ▸ hj⟩, val_bisim F (x := x i) (y := y j) hb⟩

/-- Relabel every edge, leaving the enumeration of the tree unchanged. -/
def relabel {Q : Type u} (f : P → Q) : RawName P → RawName Q
  | ⟨I, l, x⟩ => ⟨I, f ∘ l, fun i ↦ relabel f (x i)⟩

theorem relabel_bisim {Q : Type u} (f : P → Q) :
    ∀ {x y : RawName P}, Bisim x y → Bisim (relabel f x) (relabel f y)
  | ⟨_, _, x⟩, ⟨_, _, y⟩, h => by
    obtain ⟨hl, hr⟩ := bisim_iff.mp h
    apply bisim_iff.mpr
    constructor
    · intro i
      obtain ⟨j, hp, hb⟩ := hl i
      exact ⟨j, congrArg f hp, relabel_bisim f (x := x i) (y := y j) hb⟩
    · intro j
      obtain ⟨i, hp, hb⟩ := hr j
      exact ⟨i, congrArg f hp, relabel_bisim f (x := x i) (y := y j) hb⟩

@[simp] theorem relabel_id : ∀ x : RawName P, relabel id x = x
  | ⟨_, _, x⟩ => by simp only [relabel, Function.id_comp]; congr; funext i; exact relabel_id (x i)

theorem relabel_comp {Q R : Type u} (g : Q → R) (f : P → Q) :
    ∀ x : RawName P, relabel g (relabel f x) = relabel (g ∘ f) x
  | ⟨_, _, x⟩ => by
    simp only [relabel, Function.comp_assoc]
    congr
    funext i
    exact relabel_comp g f (x i)

theorem val_relabel {Q : Type u} (f : P → Q) (F : Set Q) :
    ∀ x : RawName P, val F (relabel f x) = val (f ⁻¹' F) x
  | ⟨_, _, x⟩ => by
    simp only [relabel, val]
    congr
    funext i
    exact val_relabel f F (x i.1)

/-- The check name uses the distinguished unit condition on every edge. -/
def check (top : P) : PSet.{u} → RawName P
  | ⟨I, x⟩ => ⟨I, fun _ ↦ top, fun i ↦ check top (x i)⟩

theorem check_bisim (top : P) : ∀ {x y : PSet.{u}},
    PSet.Equiv x y → Bisim (check top x) (check top y)
  | ⟨_, x⟩, ⟨_, y⟩, h => by
    apply bisim_iff.mpr
    constructor
    · intro i
      obtain ⟨j, hj⟩ := h.exists_left i
      exact ⟨j, rfl, check_bisim top (x := x i) (y := y j) hj⟩
    · intro j
      obtain ⟨i, hi⟩ := h.exists_right j
      exact ⟨i, rfl, check_bisim top (x := x i) (y := y j) hi⟩

theorem val_check {top : P} {F : Set P} (hF : top ∈ F) :
    ∀ x : PSet.{u}, PSet.Equiv (val F (check top x)) x
  | ⟨_, x⟩ => by
    apply PSet.equiv_iff.mpr
    exact ⟨fun i ↦ ⟨i.1, val_check hF (x i.1)⟩, fun i ↦ ⟨⟨i, hF⟩, val_check hF (x i)⟩⟩

theorem relabel_check {Q : Type u} (f : P → Q) (top : P) :
    ∀ x : PSet.{u}, relabel f (check top x) = check (f top) x
  | ⟨_, x⟩ => by
    simp only [check, relabel]
    congr
    funext i
    exact relabel_check f top (x i)

end RawName

/-- Actual condition-labelled names, with redundant enumerations identified. -/
def Name (P : Type u) : Type (u + 1) := Quotient (inferInstance : Setoid (RawName P))

namespace Name

variable {P Q R : Type u}

def mk (x : RawName P) : Name P := Quotient.mk' x

theorem mk_eq_mk {x y : RawName P} : mk x = mk y ↔ x.Bisim y := Quotient.eq''

def val (F : Set P) (x : Name P) : ZFSet.{u} :=
  Quotient.lift (fun a ↦ ZFSet.mk (a.val F)) (fun _ _ h ↦ ZFSet.sound (RawName.val_bisim F h)) x

@[simp] theorem val_mk (F : Set P) (x : RawName P) : val F (mk x) = ZFSet.mk (x.val F) := rfl

def relabel (f : P → Q) (x : Name P) : Name Q :=
  Quotient.lift (fun a ↦ mk (a.relabel f)) (fun _ _ h ↦ mk_eq_mk.mpr (RawName.relabel_bisim f h)) x

@[simp] theorem relabel_mk (f : P → Q) (x : RawName P) :
    relabel f (mk x) = mk (x.relabel f) := rfl

@[simp] theorem relabel_id (x : Name P) : relabel id x = x :=
  Quotient.inductionOn x (fun a ↦ congrArg mk (RawName.relabel_id a))

theorem relabel_comp (g : Q → R) (f : P → Q) (x : Name P) :
    relabel g (relabel f x) = relabel (g ∘ f) x :=
  Quotient.inductionOn x (fun a ↦ congrArg mk (RawName.relabel_comp g f a))

theorem val_relabel (f : P → Q) (F : Set Q) (x : Name P) :
    val F (relabel f x) = val (f ⁻¹' F) x :=
  Quotient.inductionOn x (fun a ↦ congrArg ZFSet.mk (RawName.val_relabel f F a))

def check (top : P) (x : ZFSet.{u}) : Name P :=
  Quotient.lift (fun a ↦ mk (RawName.check top a))
    (fun _ _ h ↦ mk_eq_mk.mpr (RawName.check_bisim top h)) x

@[simp] theorem check_mk (top : P) (x : PSet.{u}) :
    check top (ZFSet.mk x) = mk (RawName.check top x) := rfl

theorem val_check {top : P} {F : Set P} (hF : top ∈ F) (x : ZFSet.{u}) :
    val F (check top x) = x :=
  Quotient.inductionOn x (fun a ↦ ZFSet.sound (RawName.val_check hF a))

theorem relabel_check (f : P → Q) (top : P) (x : ZFSet.{u}) :
    relabel f (check top x) = check (f top) x :=
  Quotient.inductionOn x (fun a ↦ congrArg mk (RawName.relabel_check f top a))

/-- The immediate condition-name pairs of a particular tree. -/
def rawEntries (x : RawName P) : Set (P × Name P) :=
  Set.range (fun i ↦ (x.label i, mk (x.child i)))

private theorem bisim_rawEntries {x y : RawName P} :
    x.Bisim y ↔ rawEntries x = rawEntries y := by
  rw [RawName.bisim_iff]
  constructor
  · rintro ⟨hl, hr⟩
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, h, k⟩ := hl i
      exact ⟨j, Prod.ext h.symm (mk_eq_mk.mpr k).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, h, k⟩ := hr j
      exact ⟨i, Prod.ext h (mk_eq_mk.mpr k)⟩
  · intro h
    constructor
    · intro i
      have h' : (x.label i, mk (x.child i)) ∈ rawEntries y :=
        h ▸ (show (x.label i, mk (x.child i)) ∈ rawEntries x from ⟨i, rfl⟩)
      obtain ⟨j, h⟩ := h'
      exact ⟨j, (congrArg Prod.fst h).symm, mk_eq_mk.mp (congrArg Prod.snd h).symm⟩
    · intro j
      have h' : (y.label j, mk (y.child j)) ∈ rawEntries x :=
        h.symm ▸ (show (y.label j, mk (y.child j)) ∈ rawEntries y from ⟨j, rfl⟩)
      obtain ⟨i, h⟩ := h'
      exact ⟨i, congrArg Prod.fst h, mk_eq_mk.mp (congrArg Prod.snd h)⟩

/-- The immediate condition-name pairs, independent of the representative. -/
def entries (x : Name P) : Set (P × Name P) :=
  Quotient.lift rawEntries (fun _ _ h ↦ bisim_rawEntries.mp h) x

@[simp] theorem entries_mk (x : RawName P) : entries (mk x) = rawEntries x := rfl

theorem eq_iff_entries {x y : Name P} : x = y ↔ entries x = entries y :=
  Quotient.inductionOn₂ x y (fun _ _ ↦ mk_eq_mk.trans bisim_rawEntries)

instance small_entries (x : Name P) : Small.{u} (entries x) :=
  Quotient.inductionOn x (fun _ ↦ small_range _)

/-- Assemble a name from an arbitrary small set of condition-name pairs. -/
noncomputable def ofEntries (S : Set (P × Name P)) [Small.{u} S] : Name P :=
  let e := (equivShrink S).symm
  mk ⟨Shrink.{u} S, (fun i ↦ (e i).1.1), (fun i ↦ Quotient.out (e i).1.2)⟩

@[simp] theorem entries_ofEntries (S : Set (P × Name P)) [Small.{u} S] :
    entries (ofEntries S) = S := by
  let e := (equivShrink S).symm
  ext z
  change (∃ i : Shrink.{u} S, ((e i).1.1, mk (Quotient.out (e i).1.2)) = z) ↔ z ∈ S
  have hq (x : Name P) : mk (Quotient.out x) = x := Quotient.out_eq x
  simp only [hq, Prod.eta]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro h
    let z' : S := ⟨z, h⟩
    exact ⟨e.symm z', congrArg Subtype.val (e.apply_symm_apply z')⟩

/-- The ordinary forcing evaluation membership equation. -/
theorem mem_val_iff (F : Set P) (x : Name P) (a : ZFSet.{u}) :
    a ∈ val F x ↔ ∃ q ∈ F, ∃ y, (q, y) ∈ entries x ∧ val F y = a := by
  induction x using Quotient.inductionOn with
  | _ x =>
    rcases x with ⟨I, l, c⟩
    let x : RawName P := ⟨I, l, c⟩
    change a ∈ val F (mk x) ↔ ∃ q ∈ F, ∃ y, (q, y) ∈ entries (mk x) ∧ val F y = a
    rw [← ZFSet.mk_out a, val_mk, ZFSet.mk_mem_iff, PSet.mem_def]
    change (∃ i : {i : I // l i ∈ F}, PSet.Equiv a.out (RawName.val F (c i.1))) ↔ _
    constructor
    · rintro ⟨⟨i, hi⟩, hv⟩
      exact ⟨l i, hi, mk (c i), ⟨i, rfl⟩, (ZFSet.sound hv).symm⟩
    · rintro ⟨q, hq, y, ⟨i, hi⟩, hv⟩
      have hl : l i = q := congrArg Prod.fst hi
      have hc : mk (c i) = y := congrArg Prod.snd hi
      exact ⟨⟨i, hl.symm ▸ hq⟩, ZFSet.exact ((congrArg (val F) hc).trans hv).symm⟩

theorem entries_relabel (f : P → Q) (x : Name P) :
    entries (relabel f x) = (fun a : P × Name P ↦ (f a.1, relabel f a.2)) '' entries x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    rcases x with ⟨I, l, c⟩
    exact Set.range_comp (fun a : P × Name P ↦ (f a.1, relabel f a.2))
      (fun i : I ↦ (l i, mk (c i)))

/-- Immediate subname relation, forgetting the edge condition. -/
def Child (y x : Name P) : Prop := ∃ p, (p, y) ∈ entries x

private theorem child_acc_mk : ∀ x : RawName P, Acc (Child (P := P)) (mk x)
  | ⟨_, _, x⟩ => .intro _ (by
    intro y hy
    obtain ⟨q, i, hi⟩ := hy
    have h : mk (x i) = y := congrArg Prod.snd hi
    rw [← h]
    exact child_acc_mk (x i))

/-- The extensional immediate-subname relation is well founded. -/
theorem child_wf : WellFounded (Child (P := P)) :=
  ⟨fun x ↦ Quotient.inductionOn x child_acc_mk⟩

/-- A property holds hereditarily if it holds at all nodes of a name. -/
noncomputable def Hereditary (S : Name P → Prop) (x : Name P) : Prop :=
  child_wf.fix (fun z ih ↦ S z ∧ ∀ y (h : Child y z), ih y h) x

theorem hereditary_iff (S : Name P → Prop) (x : Name P) :
    Hereditary S x ↔ S x ∧ ∀ y, Child y x → Hereditary S y := by
  conv_lhs => rw [Hereditary, WellFounded.fix_eq]
  rfl

/-- The evaluated names satisfying any hereditary predicate form a transitive class.
This does not assert that the class is a model of any set theory. -/
theorem hereditary_values_transitive (S : Name P → Prop) (F : Set P)
    {x : Name P} (hx : Hereditary S x) {a : ZFSet.{u}} (ha : a ∈ val F x) :
    ∃ y, Hereditary S y ∧ val F y = a := by
  obtain ⟨p, _, y, hy, ha'⟩ := (mem_val_iff F x a).mp ha
  exact ⟨y, ((hereditary_iff S x).mp hx).2 y ⟨p, hy⟩, ha'⟩

section Restrictions

variable [Preorder P]

/-- Restrict a name below p by strengthening each eligible root condition. -/
noncomputable def restrict (x : Name P) (p : P) : Name P :=
  let r := Quotient.out x
  mk ⟨Σ i : r.Index, {q : P // q ≤ r.label i ∧ q ≤ p},
    (fun i ↦ i.2.1), (fun i ↦ r.child i.1)⟩

theorem mem_entries_restrict {x : Name P} {p q : P} {y : Name P} :
    (q, y) ∈ entries (restrict x p) ↔ ∃ r, (r, y) ∈ entries x ∧ q ≤ r ∧ q ≤ p := by
  let z := Quotient.out x
  have h : mk z = x := Quotient.out_eq x
  conv_rhs => rw [← h]
  constructor
  · rintro ⟨⟨i, r, hrl, hrp⟩, heq⟩
    have hr : r = q := congrArg Prod.fst heq
    have hc : mk (z.child i) = y := congrArg Prod.snd heq
    exact ⟨z.label i, ⟨i, Prod.ext rfl hc⟩, hr ▸ hrl, hr ▸ hrp⟩
  · rintro ⟨r, ⟨i, hi⟩, hqr, hqp⟩
    have hr : z.label i = r := congrArg Prod.fst hi
    have hc : mk (z.child i) = y := congrArg Prod.snd hi
    exact ⟨⟨i, q, hr.symm ▸ hqr, hqp⟩, Prod.ext rfl hc⟩

/-- For an up-closed directed filter, restriction evaluates to the
original value if p is active, or to empty if p is inactive. -/
theorem val_restrict (F : Set P) (x : Name P) (p : P)
    (up : ∀ {q r}, q ∈ F → q ≤ r → r ∈ F)
    (dir : ∀ {q r}, q ∈ F → r ∈ F → ∃ s ∈ F, s ≤ q ∧ s ≤ r) :
    val F (restrict x p) = if p ∈ F then val F x else ∅ := by
  classical
  apply ZFSet.ext
  intro a
  by_cases h : p ∈ F
  · rw [ite_eq_left h, mem_val_iff, mem_val_iff]
    constructor
    · rintro ⟨q, hq, y, hy, hv⟩
      obtain ⟨r, hr, hqr, _⟩ := mem_entries_restrict.mp hy
      exact ⟨r, up hq hqr, y, hr, hv⟩
    · rintro ⟨q, hq, y, hy, hv⟩
      obtain ⟨r, hr, hrq, hrp⟩ := dir hq h
      exact ⟨r, hr, y, mem_entries_restrict.mpr ⟨q, hy, hrq, hrp⟩, hv⟩
  · rw [ite_eq_right h, mem_val_iff]
    constructor
    · rintro ⟨q, hq, y, hy, _⟩
      obtain ⟨r, _, _, hqp⟩ := mem_entries_restrict.mp hy
      exact (h (up hq hqp)).elim
    · intro ha
      exact (ZFSet.notMem_empty a ha).elim

end Restrictions

section Action

variable {G : Type v} [Group G] [MulAction G P]

instance : MulAction G (Name P) where
  smul g x := relabel (g • ·) x
  one_smul x := by
    change relabel ((1 : G) • ·) x = x
    simp only [one_smul]
    exact relabel_id x
  mul_smul g h x := by
    change relabel ((g * h) • ·) x = relabel (g • ·) (relabel (h • ·) x)
    rw [relabel_comp]
    simp only [Function.comp_def, mul_smul]

theorem entries_smul (g : G) (x : Name P) :
    entries (g • x) = (fun a : P × Name P ↦ (g • a.1, g • a.2)) '' entries x :=
  entries_relabel (g • ·) x

/-- Simultaneously translating the name and conditions preserves its value. -/
theorem val_smul_image (g : G) (F : Set P) (x : Name P) :
    val ((g • ·) '' F) (g • x) = val F x := by
  change val ((g • ·) '' F) (relabel (g • ·) x) = val F x
  rw [val_relabel]
  congr 1
  ext q
  constructor
  · rintro ⟨p, hp, h⟩
    have he : p = q := by
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) h
    exact he ▸ hp
  · intro h
    exact ⟨q, h, rfl⟩

theorem smul_check (g : G) (top : P) (h : g • top = top) (x : ZFSet.{u}) :
    g • check top x = check top x := by
  change relabel (g • ·) (check top x) = check top x
  rw [relabel_check, h]

/-- Usual subgroup filter criterion for symmetry, with the collection of
acceptable stabilizers given explicitly. -/
def Symmetric (S : Set (Subgroup G)) (x : Name P) : Prop :=
  MulAction.stabilizer G x ∈ S

/-- Hereditarily symmetric names for a given collection of acceptable stabilizers. -/
noncomputable def HS (S : Set (Subgroup G)) (x : Name P) : Prop :=
  Hereditary (Symmetric S) x

theorem hs_iff (S : Set (Subgroup G)) (x : Name P) :
    HS S x ↔ Symmetric S x ∧ ∀ y, Child y x → HS S y :=
  hereditary_iff (Symmetric S) x

theorem child_smul_iff (g : G) {x y : Name P} : Child (g • y) (g • x) ↔ Child y x := by
  constructor
  · rintro ⟨q, hq⟩
    rw [entries_smul] at hq
    obtain ⟨⟨r, z⟩, hr, heq⟩ := hq
    have hz : g • z = g • y := congrArg Prod.snd heq
    have h : z = y := by
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) hz
    exact ⟨r, h ▸ hr⟩
  · rintro ⟨q, hq⟩
    exact ⟨g • q, entries_smul g x ▸ ⟨(q, y), hq, rfl⟩⟩

/-- Hereditary symmetry is preserved once the stabilizer criterion is
preserved by translation (as for a conjugation-closed subgroup filter). -/
theorem hs_smul (S : Set (Subgroup G))
    (normal : ∀ (g : G) (x : Name P), Symmetric S x → Symmetric S (g • x))
    (g : G) (x : Name P) (hx : HS S x) : HS S (g • x) := by
  induction x using child_wf.induction with
  | h x ih =>
    obtain ⟨hx, hchild⟩ := (hs_iff S x).mp hx
    refine (hs_iff S (g • x)).mpr ⟨normal g x hx, ?_⟩
    intro y hy
    have he : g • (g⁻¹ • y) = y := smul_inv_smul _ _
    have hz : Child (g⁻¹ • y) x := (child_smul_iff g).mp (he.symm ▸ hy)
    exact he ▸ ih (g⁻¹ • y) hz (hchild _ hz)

theorem hs_smul_of_normal (S : Set (Subgroup G))
    (normal : ∀ K ∈ S, ∀ g : G, K.map (MulAut.conj g).toMonoidHom ∈ S)
    (g : G) (x : Name P) (hx : HS S x) : HS S (g • x) := by
  refine hs_smul S (fun h y hy ↦ ?_) g x hx
  change MulAction.stabilizer G (h • y) ∈ S
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact normal _ hy h

end Action

end Name

end KYForcingNames

#print axioms KYForcingNames.Name.eq_iff_entries
#print axioms KYForcingNames.Name.mem_val_iff
#print axioms KYForcingNames.Name.child_wf
#print axioms KYForcingNames.Name.val_check
#print axioms KYForcingNames.Name.val_smul_image
#print axioms KYForcingNames.Name.val_restrict
#print axioms KYForcingNames.Name.hereditary_values_transitive
#print axioms KYForcingNames.Name.hs_smul
#print axioms KYForcingNames.Name.hs_smul_of_normal
