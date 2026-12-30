import Mathlib.Tactic

/-!
# Universal modality: the finite diagram formula

Formalization of the finite-frame characterization in §2 of
`problems/polyhedral-modal-definability/paper/UniversalModality.md`
in Infinilux/xiaoti-kuangzuo.  The paper's main theorem (definability
of classes of compact polyhedra under the universal modality) is
**not** formalized here; only its finite combinatorial core is.

For a nonempty finite poset `F`, with a propositional variable `p_f`
for each `f ∈ F`, the diagram formula `D_F` is the conjunction of

* `[∀]` (exactly one of the `p_f` holds);
* for each `f ∈ F`, `[∀](p_f → (□(∨_{g ≥ f} p_g) ∧ ∧_{g ≥ f} ◇p_g))`;
* for each `f ∈ F`, `⟨∀⟩ p_f`,

where `□` is the interior box on a poset (`□φ` at `x` means `φ` at
every `y ≥ x`), `◇` its dual, `[∀]` the universal modality and
`⟨∀⟩` its dual.  The paper states (§2, proof of sufficiency):

> On any nonempty posetal frame `X`, `D_F` is satisfiable precisely
> when there is a total surjective p-morphism `X → F`.  Indeed the
> first part defines the label map, the second expresses exactly
> monotonicity and back, and the last expresses surjectivity.
> Conversely label each point according to any such p-morphism.

This file defines the modal syntax and satisfaction relation from
scratch, builds `D_F` exactly as the three-part conjunction above,
and proves the full if-and-only-if
(`diagram_satisfiable_iff`).

No `sorry`, no custom axioms.
-/

namespace UniversalModality

/-- Modal formulas with propositional variables indexed by `F`,
Boolean implication and falsity, the interior box `□`, and the
universal modality `[∀]`. -/
inductive Form (F : Type*) where
  | var : F → Form F
  | bot : Form F
  | imp : Form F → Form F → Form F
  | box : Form F → Form F
  | univ : Form F → Form F

namespace Form

variable {F : Type*}

def top : Form F := imp bot bot
def neg (φ : Form F) : Form F := imp φ bot
def and (φ ψ : Form F) : Form F := neg (imp φ (neg ψ))
def or (φ ψ : Form F) : Form F := imp (neg φ) ψ
/-- The diamond `◇`, dual of `□`. -/
def dia (φ : Form F) : Form F := neg (box (neg φ))
/-- The existential universal modality `⟨∀⟩`, dual of `[∀]`. -/
def exUniv (φ : Form F) : Form F := neg (univ (neg φ))

/-- Finite conjunction of a list of formulas. -/
def bigAnd : List (Form F) → Form F
  | [] => top
  | φ :: l => and φ (bigAnd l)

/-- Finite disjunction of a list of formulas. -/
def bigOr : List (Form F) → Form F
  | [] => bot
  | φ :: l => or φ (bigOr l)

end Form

variable {F X : Type*} [PartialOrder X]

/-- Satisfaction on a posetal frame `X` under a valuation
`V : F → Set X`.  `□φ` holds at `x` iff `φ` holds at every
`y ≥ x`; `[∀]φ` holds at `x` iff `φ` holds at every point. -/
def Sat (V : F → Set X) (x : X) : Form F → Prop
  | .var f => x ∈ V f
  | .bot => False
  | .imp φ ψ => Sat V x φ → Sat V x ψ
  | .box φ => ∀ y : X, x ≤ y → Sat V y φ
  | .univ φ => ∀ y : X, Sat V y φ

variable {V : F → Set X} {x : X} {φ ψ : Form F}

@[simp] theorem sat_var {f : F} : Sat V x (.var f) ↔ x ∈ V f := Iff.rfl
@[simp] theorem sat_bot : Sat V x (.bot : Form F) ↔ False := Iff.rfl
@[simp] theorem sat_imp : Sat V x (.imp φ ψ) ↔ (Sat V x φ → Sat V x ψ) :=
  Iff.rfl
@[simp] theorem sat_box :
    Sat V x (.box φ) ↔ ∀ y : X, x ≤ y → Sat V y φ := Iff.rfl
@[simp] theorem sat_univ :
    Sat V x (.univ φ) ↔ ∀ y : X, Sat V y φ := Iff.rfl
@[simp] theorem sat_top : Sat V x (Form.top : Form F) ↔ True := by
  simp [Form.top]
@[simp] theorem sat_neg : Sat V x (Form.neg φ) ↔ ¬ Sat V x φ := by
  simp [Form.neg]
@[simp] theorem sat_and :
    Sat V x (Form.and φ ψ) ↔ Sat V x φ ∧ Sat V x ψ := by
  simp [Form.and, not_imp]
@[simp] theorem sat_or :
    Sat V x (Form.or φ ψ) ↔ Sat V x φ ∨ Sat V x ψ := by
  simp [Form.or, imp_iff_not_or]
@[simp] theorem sat_dia :
    Sat V x (Form.dia φ) ↔ ∃ y : X, x ≤ y ∧ Sat V y φ := by
  simp [Form.dia, not_forall, not_imp]
@[simp] theorem sat_exUniv :
    Sat V x (Form.exUniv φ) ↔ ∃ y : X, Sat V y φ := by
  simp [Form.exUniv, not_forall]

theorem sat_bigAnd {l : List (Form F)} :
    Sat V x (Form.bigAnd l) ↔ ∀ φ ∈ l, Sat V x φ := by
  induction l with
  | nil => simp [Form.bigAnd]
  | cons φ l ih => simp [Form.bigAnd, ih, forall_eq_or_imp]

theorem sat_bigOr {l : List (Form F)} :
    Sat V x (Form.bigOr l) ↔ ∃ φ ∈ l, Sat V x φ := by
  induction l with
  | nil => simp [Form.bigOr]
  | cons φ l ih => simp [Form.bigOr, ih]

variable [PartialOrder F] [Fintype F] [DecidableEq F]
  [DecidableRel ((· ≤ ·) : F → F → Prop)]

/-- "Exactly one of the `p_f` holds", as a formula: some `p_f`
holds, and each `p_f` excludes every `p_g` with `g ≠ f`. -/
noncomputable def exactlyOne : Form F :=
  Form.and
    (Form.bigOr (Finset.univ.toList.map Form.var))
    (Form.bigAnd (Finset.univ.toList.map fun f =>
      Form.imp (.var f)
        (Form.bigAnd ((Finset.univ.filter (fun g => g ≠ f)).toList.map
          fun g => Form.neg (.var g)))))

omit [PartialOrder F] [DecidableRel ((· ≤ ·) : F → F → Prop)] in
theorem sat_exactlyOne :
    Sat V x (exactlyOne : Form F) ↔ ∃! f : F, x ∈ V f := by
  constructor
  · intro h
    rw [exactlyOne, sat_and, sat_bigOr] at h
    obtain ⟨⟨ψ, hψ, hψsat⟩, hexcl⟩ := h
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hψ
    obtain ⟨f, rfl⟩ := hψ
    refine ⟨f, hψsat, ?_⟩
    intro g hg
    by_contra hne
    rw [sat_bigAnd] at hexcl
    have hf := hexcl _ (by
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact ⟨f, rfl⟩)
    rw [sat_imp, sat_var, sat_bigAnd] at hf
    have hg' := hf hψsat _ (by
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨g, hne, rfl⟩)
    rw [sat_neg, sat_var] at hg'
    exact hg' hg
  · rintro ⟨f, hf, huniq⟩
    rw [exactlyOne, sat_and]
    constructor
    · rw [sat_bigOr]
      exact ⟨.var f, by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact ⟨f, rfl⟩, hf⟩
    · rw [sat_bigAnd]
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hψ
      obtain ⟨g, rfl⟩ := hψ
      rw [sat_imp, sat_var, sat_bigAnd]
      intro hg χ hχ
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hχ
      obtain ⟨h, hne, rfl⟩ := hχ
      rw [sat_neg, sat_var]
      intro hh
      exact hne ((huniq h hh).trans (huniq g hg).symm)

/-- The diagram formula `D_F`: the three-part conjunction from §2
of the paper. -/
noncomputable def diagram : Form F :=
  Form.and (Form.univ exactlyOne)
    (Form.and
      (Form.bigAnd (Finset.univ.toList.map fun f =>
        Form.univ (Form.imp (.var f)
          (Form.and
            (.box (Form.bigOr
              ((Finset.univ.filter (fun g => f ≤ g)).toList.map
                Form.var)))
            (Form.bigAnd
              ((Finset.univ.filter (fun g => f ≤ g)).toList.map
                fun g => Form.dia (.var g)))))))
      (Form.bigAnd (Finset.univ.toList.map fun f =>
        Form.exUniv (.var f))))

/-- A p-morphism between posets: a monotone map with the back
property — if `f x ≤ y` then some `x' ≥ x` has `f x' = y`
(§1 of the paper). -/
def IsPMorphism (f : X → F) : Prop :=
  Monotone f ∧ ∀ x : X, ∀ y : F, f x ≤ y →
    ∃ x' : X, x ≤ x' ∧ f x' = y

/-- The label map read off from a valuation satisfying the first
part of `D_F`: `label x` is the unique `f` with `x ∈ V f`. -/
noncomputable def label (V : F → Set X)
    (h : ∀ x : X, ∃! f : F, x ∈ V f) (x : X) : F :=
  Classical.choose (h x)

omit [PartialOrder F] [PartialOrder X] [Fintype F] [DecidableEq F]
  [DecidableRel ((· ≤ ·) : F → F → Prop)] in
theorem mem_label (h : ∀ x : X, ∃! f : F, x ∈ V f) (x : X) :
    x ∈ V (label V h x) :=
  (Classical.choose_spec (h x)).1

omit [PartialOrder F] [PartialOrder X] [Fintype F] [DecidableEq F]
  [DecidableRel ((· ≤ ·) : F → F → Prop)] in
theorem label_eq_of_mem (h : ∀ x : X, ∃! f : F, x ∈ V f)
    {x : X} {f : F} (hf : x ∈ V f) : f = label V h x :=
  (Classical.choose_spec (h x)).2 f hf

/-- **Finite diagram characterization** (§2 of the paper): on a
nonempty posetal frame `X`, the diagram formula `D_F` of a nonempty
finite poset `F` is satisfiable if and only if there is a total
surjective p-morphism `X → F`. -/
theorem diagram_satisfiable_iff [Nonempty F] [Nonempty X] :
    (∃ V : F → Set X, ∃ x : X, Sat V x (diagram : Form F)) ↔
      ∃ f : X → F, Function.Surjective f ∧ IsPMorphism f := by
  constructor
  · -- From a satisfying valuation, read off the label map.
    rintro ⟨V, x₀, hsat⟩
    rw [diagram, sat_and, sat_and] at hsat
    obtain ⟨hone, hmono_back, hsurj⟩ := hsat
    rw [sat_univ] at hone
    have huniq : ∀ x : X, ∃! f : F, x ∈ V f :=
      fun x => sat_exactlyOne.mp (hone x)
    refine ⟨label V huniq, ?_, ?_, ?_⟩
    · -- Surjectivity, from `⟨∀⟩ p_f` for each `f`.
      intro f
      rw [sat_bigAnd] at hsurj
      have hf := hsurj _ (by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact ⟨f, rfl⟩)
      rw [sat_exUniv] at hf
      obtain ⟨y, hy⟩ := hf
      rw [sat_var] at hy
      exact ⟨y, (label_eq_of_mem huniq hy).symm⟩
    · -- Monotonicity, from the `□(∨_{g ≥ f} p_g)` clause.
      intro x y hxy
      rw [sat_bigAnd] at hmono_back
      have hf := hmono_back _ (by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact ⟨label V huniq x, rfl⟩)
      rw [sat_univ] at hf
      have hx := hf x
      rw [sat_imp, sat_var, sat_and, sat_box] at hx
      obtain ⟨hone', hback⟩ := hx (mem_label huniq x)
      have hy := hone' y hxy
      rw [sat_bigOr] at hy
      obtain ⟨ψ, hψ, hψsat⟩ := hy
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and] at hψ
      obtain ⟨g, hg, rfl⟩ := hψ
      rw [sat_var] at hψsat
      rwa [label_eq_of_mem huniq hψsat] at hg
    · -- Back property, from the `∧_{g ≥ f} ◇p_g` clause.
      intro x g hg
      rw [sat_bigAnd] at hmono_back
      have hf := hmono_back _ (by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact ⟨label V huniq x, rfl⟩)
      rw [sat_univ] at hf
      have hx := hf x
      rw [sat_imp, sat_var, sat_and, sat_bigAnd] at hx
      obtain ⟨hone', hback⟩ := hx (mem_label huniq x)
      have hg' := hback _ (by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨g, hg, rfl⟩)
      rw [sat_dia] at hg'
      obtain ⟨y, hxy, hy⟩ := hg'
      rw [sat_var] at hy
      exact ⟨y, hxy, (label_eq_of_mem huniq hy).symm⟩
  · -- Conversely, label each point by the p-morphism.
    rintro ⟨f, hsurj, hmono, hback⟩
    refine ⟨fun g => {x | f x = g}, Classical.arbitrary X, ?_⟩
    rw [diagram, sat_and, sat_and]
    refine ⟨?_, ?_, ?_⟩
    · -- Exactly one label at every point.
      rw [sat_univ]
      intro x
      rw [sat_exactlyOne]
      exact ⟨f x, rfl, fun g hg => hg.symm⟩
    · -- Monotonicity and back, pointwise.
      rw [sat_bigAnd]
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hψ
      obtain ⟨g, rfl⟩ := hψ
      rw [sat_univ]
      intro x
      rw [sat_imp, sat_var, sat_and]
      intro hx
      constructor
      · rw [sat_box]
        intro y hxy
        rw [sat_bigOr]
        refine ⟨.var (f y), ?_, rfl⟩
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨f y, hx ▸ hmono hxy, rfl⟩
      · rw [sat_bigAnd]
        intro χ hχ
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and] at hχ
        obtain ⟨h, hh, rfl⟩ := hχ
        rw [sat_dia]
        obtain ⟨y, hxy, hy⟩ := hback x h (hx ▸ hh)
        exact ⟨y, hxy, hy⟩
    · -- Surjectivity, from `⟨∀⟩ p_g` for each `g`.
      rw [sat_bigAnd]
      intro ψ hψ
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and] at hψ
      obtain ⟨g, rfl⟩ := hψ
      rw [sat_exUniv]
      obtain ⟨x, hx⟩ := hsurj g
      exact ⟨x, hx⟩

end UniversalModality
