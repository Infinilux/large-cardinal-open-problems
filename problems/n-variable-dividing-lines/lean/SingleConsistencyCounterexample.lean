import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Order
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Kim Q10.27: a single-consistency straight pattern outside the higher-arity class

Source: arXiv:2609.36394v4, Definitions 10.1(iv), 10.2, 10.4 and
10.26; Question 10.27. The complete pure equality theory of infinite
sets belongs to every class in the proposed framework, but exhibits the
singleton-positive straight pattern on the rationals.

We prove the pure-equality case directly (without assuming the general
stability theorem) using the actual first-order semantics of Mathlib.
Only the necessary cofinality/singleton-type requirements of the
higher-arity configurations are used; the resulting class of possible
configurations is deliberately larger than the source's.
-/

namespace SingleConsistencyCounterexample
open FirstOrder
open Filter
open scoped Classical
noncomputable section

abbrev EL : Language := Language.empty

def EqPattern {A M N : Type} (a : A → M) (b : A → N) : Prop :=
  ∀ i j, a i = a j ↔ b i = b j

theorem eqPattern_symm {A M N : Type} {a : A → M} {b : A → N}
    (h : EqPattern a b) : EqPattern b a :=
  fun i j => (h i j).symm

/-- Equal finite equality patterns extend to a permutation, even when the
tuples have repeated entries. -/
theorem eqPattern_perm {A M : Type} [Finite A] {a b : A → M}
    (h : EqPattern a b) : ∃ e : Equiv.Perm M, ∀ i, e (a i) = b i := by
  let idx : Set.range a → A := fun x => x.property.choose
  have hi (x : Set.range a) : a (idx x) = x.val := x.property.choose_spec
  let g : Set.range a → M := fun x => b (idx x)
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    rw [← hi x,← hi y]
    exact (h _ _).mpr he
  let _ : Finite (Set.range a) := (Set.finite_range a).to_subtype
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Subtype.val g Subtype.val_injective hg
  refine ⟨e,fun i => ?_⟩
  let x : Set.range a := ⟨a i,⟨i,rfl⟩⟩
  calc
    e (a i) = b (idx x) := he x
    _ = b i := (h _ _).mp (hi x)

/-- Every first-order formula in the empty language is invariant under
finite equality pattern. This uses actual first-order formulas, including
all quantifiers, not a restricted Boolean syntax. -/
theorem realizes_eqPattern {A M : Type} [Finite A] [EL.Structure M]
    (φ : EL.Formula A) {a b : A → M} (h : EqPattern a b) :
    φ.Realize a ↔ φ.Realize b := by
  obtain ⟨e,he⟩ := eqPattern_perm h
  let e' : M ≃[EL] M := {toEquiv := e}
  have hh : e' ∘ a = b := funext he
  have hh' := Language.StrongHomClass.realize_formula e' φ (v := a)
  rw [hh] at hh'
  exact hh'.symm

variable {L : Language} {I : Type} [L.Structure I]

def QFSame {A : Type} (s t : A → I) : Prop :=
  ∀ φ : L.Formula A, φ.IsQF → (φ.Realize s ↔ φ.Realize t)

theorem qfSymm {A : Type} {s t : A → I} (h : QFSame (L := L) s t) : QFSame (L := L) t s :=
  fun φ hφ => (h φ hφ).symm

theorem qfTrans {A : Type} {s t v : A → I}
    (h : QFSame (L := L) s t) (h' : QFSame (L := L) t v) : QFSame (L := L) s v :=
  fun φ hφ => (h φ hφ).trans (h' φ hφ)

theorem qfPrecomp {A B : Type} {a b : A → I} (h : QFSame (L := L) a b)
    (g : B → A) : QFSame (L := L) (a ∘ g) (b ∘ g) := by
  intro φ hφ
  have hr : (φ.relabel g).IsQF := hφ.relabel (Sum.inl ∘ g)
  simpa only [Language.Formula.realize_relabel] using h (φ.relabel g) hr

/-- Equality of quantifier-free types includes equality of every pair of
coordinate values. -/
theorem qfEqPattern {A : Type} {a b : A → I} (h : QFSame (L := L) a b) :
    EqPattern a b := by
  intro i j
  let φ : L.Formula A := (Language.Term.var i).equal (Language.Term.var j)
  have hφ : φ.IsQF := (Language.BoundedFormula.IsAtomic.equal _ _).isQF
  simpa [φ,Language.Formula.realize_equal] using h φ hφ

theorem qfEmbedding {A : Type} (f : I ↪[L] I) (a : A → I) : QFSame (L := L) a (f ∘ a) := by
  intro φ hφ
  have h := hφ.realize_embedding f (v := a) (xs := (default : Fin 0 → I))
  unfold Language.Formula.Realize
  rw [Unique.eq_default (f ∘ (default : Fin 0 → I))] at h
  exact h.symm

/-- Generalized indiscernibility, using arbitrary finite variable sets
instead of their bijective enumerations by finite ordinals. -/
def Indiscernible {M : Type} [EL.Structure M] {d : ℕ} (a : I → Fin d → M) : Prop :=
  ∀ (A : Type) [Finite A] (s t : A → I), QFSame (L := L) s t →
    ∀ ψ : EL.Formula (A × Fin d),
      ψ.Realize (fun z => a (s z.1) z.2) ↔ ψ.Realize (fun z => a (t z.1) z.2)

theorem indisc_eqPattern {M : Type} [EL.Structure M] {d : ℕ}
    {a : I → Fin d → M} (h : Indiscernible (L := L) a)
    {A : Type} [Finite A] {s t : A → I} (he : QFSame (L := L) s t) :
    EqPattern (fun z : A × Fin d => a (s z.1) z.2)
      (fun z : A × Fin d => a (t z.1) z.2) := by
  intro i j
  let φ : EL.Formula (A × Fin d) := (Language.Term.var i).equal (Language.Term.var j)
  simpa [φ,Language.Formula.realize_equal] using h A s t he φ

/-- Finite ordinals and arbitrary finite variable types give the same
notion of generalized indiscernibility, by renaming the formulas. -/
def FinIndiscernible {M : Type} [EL.Structure M] {d : ℕ} (a : I → Fin d → M) : Prop :=
  ∀ m (s t : Fin m → I), QFSame (L := L) s t →
    ∀ ψ : EL.Formula (Fin m × Fin d),
      ψ.Realize (fun z => a (s z.1) z.2) ↔ ψ.Realize (fun z => a (t z.1) z.2)

theorem indiscernible_iff_fin {M : Type} [EL.Structure M] {d : ℕ}
    (a : I → Fin d → M) :
    Indiscernible (L := L) a ↔ FinIndiscernible (L := L) a := by
  constructor
  · intro h m s t hst ψ
    exact h (Fin m) s t hst ψ
  · intro h A _ s t hst ψ
    let _ : Fintype A := Fintype.ofFinite A
    let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let ψ' := ψ.relabel (fun z : A × Fin d => (e.symm z.1,z.2))
    have he := h _ (s ∘ e) (t ∘ e) (qfPrecomp hst e) ψ'
    simpa [ψ',Language.Formula.realize_relabel,Function.comp_def] using he

/-- The exact parts of source cofinality needed in the proof: the image of
an index embedding is disjoint from the finite parameter set, qf types
there remain equal over those parameters, and every X-singleton tuple
type occurs in the image intersected with X. The source's full finite
type-equivalence in its last bullet implies this last requirement. -/
def CofinalCore {k : ℕ} (X : Set (Fin k → I)) : Prop :=
  ∀ Z : Set I, Z.Finite →
    ∃ f : I ↪[L] I,
      Disjoint (Set.range f) Z ∧
      (∀ s t : Fin k → I,
        Set.range s ⊆ Set.range f → Set.range t ⊆ Set.range f →
        QFSame (L := L) s t →
        QFSame (L := L) (Sum.elim s (fun z : Z => z.val)) (Sum.elim t (fun z : Z => z.val))) ∧
      (∀ s ∈ X, ∃ t ∈ X, Set.range t ⊆ Set.range f ∧ QFSame (L := L) s t)

def CoveredTypes {k : ℕ} (X Y : Set (Fin k → I)) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, QFSame (L := L) y x

/-- Full finite similarity on families of ordered k-tuples, as in the
source's Def.10.1(iv) and Notation 2.12(ii): each finite subfamily has a
matching finite subfamily with the same concatenated tuple type. -/
def FiniteEmbeds {k : ℕ} (A B : Set (Fin k → I)) : Prop :=
  ∀ F : Finset (↥A), ∃ g : (↥F) → (↥B), Function.Injective g ∧
    QFSame (L := L) (fun z : (↥F) × Fin k => z.1.val.val z.2)
      (fun z : (↥F) × Fin k => (g z.1).val z.2)

def FiniteSimilar {k : ℕ} (A B : Set (Fin k → I)) : Prop :=
  FiniteEmbeds (L := L) A B ∧ FiniteEmbeds (L := L) B A

/-- A singleton tuple is a finite subfamily. -/
theorem finiteEmbeds_covered {k : ℕ} {A B : Set (Fin k → I)}
    (h : FiniteEmbeds (L := L) A B) : CoveredTypes (L := L) B A := by
  intro a ha
  let F : Finset (↥A) := {⟨a,ha⟩}
  let z : ↥F := ⟨⟨a,ha⟩,Finset.mem_singleton_self _⟩
  obtain ⟨g,_,hg⟩ := h F
  exact ⟨(g z).val,(g z).property,qfPrecomp hg (fun i => (z,i))⟩

/-- Source Def.10.1(iv) with its full finite-similarity last clause,
and with every finite tuple allowed in its second clause. -/
def SourceCofinal {k : ℕ} (X : Set (Fin k → I)) : Prop :=
  ∀ Z : Set I, Z.Finite →
    ∃ f : I ↪[L] I,
      Disjoint (Set.range f) Z ∧
      (∀ m (s t : Fin m → I),
        Set.range s ⊆ Set.range f → Set.range t ⊆ Set.range f →
        QFSame (L := L) s t →
        QFSame (L := L) (Sum.elim s (fun z : Z => z.val))
          (Sum.elim t (fun z : Z => z.val))) ∧
      FiniteSimilar (L := L) X {t ∈ X | Set.range t ⊆ Set.range f}

theorem source_cofinal_core {k : ℕ} {X : Set (Fin k → I)}
    (h : SourceCofinal (L := L) X) : CofinalCore (L := L) X := by
  intro Z hZ
  obtain ⟨f,hd,hq,hf⟩ := h Z hZ
  refine ⟨f,hd,hq k,?_⟩
  intro s hs
  obtain ⟨t,ht,he⟩ := finiteEmbeds_covered hf.1 s hs
  exact ⟨t,ht.1,ht.2,he⟩

/-- Exact relevant source Def.10.2(vii), eliminating the redundant
notation W for the union of its two disjoint parts. -/
def SourceVII {k : ℕ} (X : Set (Fin k → I))
    (Ybar : Set (Set (Fin k → I))) : Prop :=
  ∃ X' Y' Y, Y ∈ Ybar ∧ Disjoint X' Y' ∧
    FiniteSimilar (L := L) X' X ∧ FiniteSimilar (L := L) Y' Y ∧
      ∀ ν ∈ Y', FiniteSimilar (L := L) (insert ν X') X

/-- Clause (vii) alone implies both a nonempty negative family and the
needed tuple-type coverage for one negative set. Hence we need not rely
on the use of generated structures in Def.10.2(v). -/
theorem source_vii_covered_some {k : ℕ} {X : Set (Fin k → I)}
    {Ybar : Set (Set (Fin k → I))} (h : SourceVII (L := L) X Ybar) :
    ∃ Y ∈ Ybar, CoveredTypes (L := L) X Y := by
  obtain ⟨X',Y',Y,hY,_,_,hYY',hadd⟩ := h
  refine ⟨Y,hY,?_⟩
  intro y hy
  obtain ⟨y',hy',he⟩ := finiteEmbeds_covered hYY'.2 y hy
  obtain ⟨x,hx,he'⟩ := finiteEmbeds_covered (hadd y' hy').1 y' (Set.mem_insert _ _)
  exact ⟨x,hx,qfTrans he he'⟩

abbrev ParamTuple (k d : ℕ) := Fin k × Fin d

def Valuation {M : Type} {p k d : ℕ}
    (a : I → Fin d → M) (b : Fin p → M) (s : Fin k → I) :
    Fin p ⊕ ParamTuple k d → M :=
  Sum.elim b (fun z => a (s z.1) z.2)

def AllRealized {M : Type} [EL.Structure M] {p k d : ℕ}
    (φ : EL.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (X : Set (Fin k → I)) (b : Fin p → M) : Prop :=
  ∀ x ∈ X, φ.Realize (Valuation a b x)

def FinConsistent {M : Type} [EL.Structure M] {p k d : ℕ}
    (φ : EL.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (X : Set (Fin k → I)) : Prop :=
  ∀ F : Finset (↥X), ∃ b : Fin p → M, ∀ x ∈ F, φ.Realize (Valuation a b x.val)

/-- A finite set of index parameters records all the occurrences of
coordinates of b in the entire parameter family. -/
theorem finite_support_indices [Nonempty I] {M : Type} {p d : ℕ}
    (a : I → Fin d → M) (b : Fin p → M) :
    ∃ Z : Set I, Z.Finite ∧
      ∀ j i t, a i t = b j → ∃ z ∈ Z, ∃ u, a z u = b j := by
  let rep : Fin p → I := fun j =>
    if h : ∃ i t, a i t = b j then h.choose else Classical.choice inferInstance
  refine ⟨Set.range rep,Set.finite_range rep,?_⟩
  intro j i t he
  have h : ∃ i t, a i t = b j := ⟨i,t,he⟩
  have hrep : rep j = h.choose := by simp [rep,h]
  refine ⟨rep j,⟨j,rfl⟩,?_⟩
  rw [hrep]
  exact h.choose_spec

/-- The pure equality analogue of definability of a local type: over
the finite set Z a change of index tuple preserving qf type cannot change
the value of any formula with the fixed tuple b. -/
theorem finite_local_invariance {M : Type} [EL.Structure M] {p k d : ℕ}
    {a : I → Fin d → M} (ha : Indiscernible (L := L) a)
    (b : Fin p → M) {Z : Set I} (hZ : Z.Finite)
    (hsupp : ∀ j i t, a i t = b j → ∃ z ∈ Z, ∃ u, a z u = b j)
    {s t : Fin k → I}
    (hst : QFSame (L := L) (Sum.elim s (fun z : Z => z.val)) (Sum.elim t (fun z : Z => z.val)))
    (φ : EL.Formula (Fin p ⊕ ParamTuple k d)) :
    φ.Realize (Valuation a b s) ↔ φ.Realize (Valuation a b t) := by
  let _ : Finite Z := hZ.to_subtype
  have he := indisc_eqPattern ha hst
  apply realizes_eqPattern φ
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      change (b i = a (s j.1) j.2) ↔ b i = a (t j.1) j.2
      constructor
      · intro h
        obtain ⟨z,hz,u,hzu⟩ := hsupp i (s j.1) j.2 h.symm
        have h' := (he (Sum.inr (⟨z,hz⟩ : Z),u) (Sum.inl j.1,j.2)).mp
          (hzu.trans h)
        exact hzu.symm.trans h'
      · intro h
        obtain ⟨z,hz,u,hzu⟩ := hsupp i (t j.1) j.2 h.symm
        have h' := (he (Sum.inr (⟨z,hz⟩ : Z),u) (Sum.inl j.1,j.2)).mpr
          (hzu.trans h)
        exact hzu.symm.trans h'
  | inr i =>
    cases j with
    | inl j =>
      change a (s i.1) i.2 = b j ↔ a (t i.1) i.2 = b j
      constructor
      · intro h
        obtain ⟨z,hz,u,hzu⟩ := hsupp j (s i.1) i.2 h
        exact ((he (Sum.inl i.1,i.2) (Sum.inr (⟨z,hz⟩ : Z),u)).mp
          (h.trans hzu.symm)).trans hzu
      · intro h
        obtain ⟨z,hz,u,hzu⟩ := hsupp j (t i.1) i.2 h
        exact ((he (Sum.inl i.1,i.2) (Sum.inr (⟨z,hz⟩ : Z),u)).mpr
          (h.trans hzu.symm)).trans hzu
    | inr j => exact he (Sum.inl i.1,i.2) (Sum.inl j.1,j.2)

/-- The source's transfer from X to f(Y), followed by the finite-pattern
transfer from f(Y) back to Y. -/
theorem realized_X_implies_finite_Y {M : Type} [EL.Structure M] [Nonempty M]
    {p k d : ℕ} (φ : EL.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M) (ha : Indiscernible (L := L) a)
    (X Y : Set (Fin k → I)) (hc : CofinalCore (L := L) X)
    (hcover : CoveredTypes (L := L) X Y)
    (b : Fin p → M) (hb : AllRealized φ a X b) :
    FinConsistent φ a Y := by
  classical
  by_cases hI : Nonempty I
  · let _ : Nonempty I := hI
    obtain ⟨Z,hZ,hsupp⟩ := finite_support_indices a b
    obtain ⟨f,_,hover,hX⟩ := hc Z hZ
    have hfY (y : ↥Y) : φ.Realize (Valuation a b (f ∘ y.val)) := by
      obtain ⟨x,hx,hxy⟩ := hcover y.val y.property
      obtain ⟨t,ht,htr,hxt⟩ := hX x hx
      have hsame : QFSame (L := L) (f ∘ y.val) t :=
        qfTrans (qfSymm (qfEmbedding f y.val)) (qfTrans hxy hxt)
      have hr : Set.range (f ∘ y.val) ⊆ Set.range f := by
        rintro _ ⟨i,rfl⟩
        exact ⟨y.val i,rfl⟩
      exact (finite_local_invariance ha b hZ hsupp (hover _ _ hr htr hsame) φ).mpr
        (hb t ht)
    intro F
    let s : (↥F × Fin k) → I := fun v => f (v.1.val.val v.2)
    let t : (↥F × Fin k) → I := fun v => v.1.val.val v.2
    have hst : QFSame (L := L) s t := qfSymm (qfEmbedding f t)
    have he := indisc_eqPattern ha hst
    obtain ⟨e,he'⟩ := eqPattern_perm he
    let ee : M ≃[EL] M := {toEquiv := e}
    refine ⟨fun i => ee (b i),?_⟩
    intro y hy
    have hy' := hfY y
    have hmap : ee ∘ Valuation a b (f ∘ y.val) =
        Valuation a (fun i => ee (b i)) y.val := by
      funext u
      cases u with
      | inl i => rfl
      | inr z => exact he' (((⟨y,hy⟩ : ↥F),z.1),z.2)
    rw [← hmap]
    exact (Language.StrongHomClass.realize_formula ee φ).mpr hy'
  · let _ : IsEmpty I := not_nonempty_iff.mp hI
    -- Only the zero-arity case can have index tuples over an empty index
    -- structure. Then every parameter tuple is the same, and coverage
    -- supplies a positive instance if a negative instance is present.
    intro F
    refine ⟨b,?_⟩
    intro y hy
    obtain ⟨x,hx,_⟩ := hcover y.val y.property
    have he : x = y.val := funext fun i => isEmptyElim (x i)
    simpa only [he] using hb x hx

/-- Lift a finitely consistent positive family to an ultrapower in which
it has an actual realization, apply the preceding result there, and use
Łoś's theorem to transfer each resulting finite Y-pattern down. This
handles consistency exactly, without assuming an already saturated model. -/
theorem finite_consistency_transfer {M : Type} [EL.Structure M] [Nonempty M]
    {p k d : ℕ} (φ : EL.Formula (Fin p ⊕ ParamTuple k d))
    (a : I → Fin d → M) (ha : Indiscernible (L := L) a)
    (X Y : Set (Fin k → I)) (hc : CofinalCore (L := L) X)
    (hcover : CoveredTypes (L := L) X Y)
    (hX : FinConsistent φ a X) : FinConsistent φ a Y := by
  classical
  let u : Ultrafilter (Finset (↥X)) := Ultrafilter.of atTop
  let _ : (q : Finset (↥X)) → EL.Structure M := fun _ => inferInstance
  let _ : (q : Finset (↥X)) → Nonempty M := fun _ => inferInstance
  let N := (u : Filter (Finset (↥X))).Product (fun _ => M)
  let _ : EL.Structure N := inferInstanceAs (EL.Structure
    ((u : Filter (Finset (↥X))).Product (fun _ => M)))
  let _ : Nonempty N := inferInstanceAs (Nonempty
    ((u : Filter (Finset (↥X))).Product (fun _ => M)))
  let diag : M → N := fun m => (fun _ : Finset (↥X) => m)
  have hd (A : Type) (ψ : EL.Formula A) (v : A → M) :
      ψ.Realize (diag ∘ v) ↔ ψ.Realize v := by
    have he := Language.Ultraproduct.realize_formula_cast
      (u := u) (M := fun _ => M) ψ (fun i _ => v i)
    exact he.trans eventually_const
  let a' : I → Fin d → N := fun i t => diag (a i t)
  have ha' : Indiscernible (L := L) a' := by
    intro A _ s t hst ψ
    exact (hd (A × Fin d) ψ (fun z => a (s z.1) z.2)).trans
      ((ha A s t hst ψ).trans (hd (A × Fin d) ψ (fun z => a (t z.1) z.2)).symm)
  let bF : Finset (↥X) → Fin p → M := fun F => (hX F).choose
  let b' : Fin p → N := fun j => (fun F => bF F j)
  have hb' : AllRealized φ a' X b' := by
    intro x hx
    let v : Fin p ⊕ ParamTuple k d → Finset (↥X) → M :=
      Sum.elim (fun j F => bF F j) (fun z _ => a (x z.1) z.2)
    have hv : (fun i => (v i : N)) = Valuation a' b' x := by
      funext i
      cases i <;> rfl
    rw [← hv]
    apply (Language.Ultraproduct.realize_formula_cast
      (u := u) (M := fun _ => M) φ v).mpr
    have hcone : ∀ᶠ F : Finset (↥X) in (u : Filter _), (⟨x,hx⟩ : ↥X) ∈ F :=
      Eventually.filter_mono (Ultrafilter.of_le atTop)
        (eventually_atTop.mpr ⟨{⟨x,hx⟩},fun F hF => hF (Finset.mem_singleton_self _)⟩)
    apply hcone.mono
    intro F hF
    have hr := (hX F).choose_spec ⟨x,hx⟩ hF
    have he : (fun i => v i F) = Valuation a (bF F) x := by
      funext i
      cases i <;> rfl
    rwa [he]
  have hY := realized_X_implies_finite_Y φ a' ha' X Y hc hcover b' hb'
  intro F
  obtain ⟨bN,hbN⟩ := hY F
  let repr : Fin p → Finset (↥X) → M :=
    fun j => (Quotient.exists_rep (bN j)).choose
  have hrepr (j : Fin p) : (repr j : N) = bN j :=
    (Quotient.exists_rep (bN j)).choose_spec
  have hAll : ∀ᶠ q : Finset (↥X) in (u : Filter _),
      ∀ y ∈ F, φ.Realize (Valuation a (fun j => repr j q) y.val) := by
    apply (eventually_all_finset F).mpr
    intro y hy
    let v : Fin p ⊕ ParamTuple k d → Finset (↥X) → M :=
      Sum.elim repr (fun z _ => a (y.val z.1) z.2)
    have hv : (fun i => (v i : N)) = Valuation a' bN y.val := by
      funext i
      cases i with
      | inl j => exact hrepr j
      | inr j => rfl
    have hh : φ.Realize (fun i => (v i : N)) := hv.symm ▸ hbN y hy
    have h := (Language.Ultraproduct.realize_formula_cast
      (u := u) (M := fun _ => M) φ v).mp hh
    apply h.mono
    intro q hq
    have he : (fun i => v i q) = Valuation a (fun j => repr j q) y.val := by
      funext i
      cases i <;> rfl
    rwa [← he]
  obtain ⟨q,hq⟩ := hAll.exists
  exact ⟨fun j => repr j q,hq⟩

/-- These are necessary conditions in Def.10.2. The nonempty negative
family follows from clause (vii), not by adding an unmentioned hypothesis.
The finite-type coverage and singleton-type requirements are explicit.
The omitted stronger clauses are not used, so proving the result for this
larger class proves it for all original configurations. -/
structure HigherCore (L : Language) (I : Type) [L.Structure I] (k : ℕ) where
  X : Set (Fin k → I)
  Ybar : Set (Set (Fin k → I))
  cofinal : CofinalCore (L := L) X
  coveredSome : ∃ Y ∈ Ybar, CoveredTypes (L := L) X Y

/-- Failure of membership of the complete pure equality theory in a
dividing-line class (source Def.10.4, expressed with finite satisfiability). -/
def ExcludesEquality {k : ℕ} (D : HigherCore L I k) : Prop :=
  ∃ (M : Type) (s : EL.Structure M),
    let _ : EL.Structure M := s
    Infinite M ∧
    ∃ (p d : ℕ) (φ : EL.Formula (Fin p ⊕ ParamTuple k d))
      (a : I → Fin d → M),
      Indiscernible (L := L) a ∧ FinConsistent φ a D.X ∧
      ∀ Y ∈ D.Ybar, ¬ FinConsistent φ a Y

theorem every_higher_core_includes_equality {k : ℕ} (D : HigherCore L I k) :
    ¬ ExcludesEquality D := by
  rintro ⟨M,s,hInf,p,d,φ,a,ha,hX,hbad⟩
  let _ : EL.Structure M := s
  let _ : Infinite M := hInf
  let _ : Nonempty M := Infinite.nonempty M
  obtain ⟨Y,hY,hcov⟩ := D.coveredSome
  exact hbad Y hY (finite_consistency_transfer φ a ha D.X Y D.cofinal hcov hX)

/-- Direct reduction from the original cofinality and clause (vii) to
the larger class of configurations used in the proof. -/
def from_source_conditions {k : ℕ} (X : Set (Fin k → I))
    (Ybar : Set (Set (Fin k → I))) (hc : SourceCofinal (L := L) X)
    (h7 : SourceVII (L := L) X Ybar) : HigherCore L I k where
  X := X
  Ybar := Ybar
  cofinal := source_cofinal_core hc
  coveredSome := source_vii_covered_some h7

theorem source_conditions_include_equality {k : ℕ} (X : Set (Fin k → I))
    (Ybar : Set (Set (Fin k → I))) (hc : SourceCofinal (L := L) X)
    (h7 : SourceVII (L := L) X Ybar) :
    ¬ ExcludesEquality (from_source_conditions X Ybar hc h7) :=
  every_higher_core_includes_equality _

/-- Def.10.26 with exactly one consistency pair and with empty
inconsistency family: the two sides are disjoint and not both empty. -/
structure SinglePattern (I : Type) (k : ℕ) where
  pos : Set (Fin k → I)
  neg : Set (Fin k → I)
  disjoint : Disjoint pos neg
  nonempty : pos.Nonempty ∨ neg.Nonempty

def SignedConsistent {M : Type} [EL.Structure M] {p k d : ℕ}
    (φ : EL.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M)
    (P : SinglePattern I k) : Prop :=
  ∀ F : Finset (↥P.pos), ∀ G : Finset (↥P.neg),
    ∃ b : Fin p → M,
      (∀ x ∈ F, φ.Realize (Valuation a b x.val)) ∧
      (∀ x ∈ G, ¬ φ.Realize (Valuation a b x.val))

def ExhibitsEquality {k : ℕ} (P : SinglePattern I k) : Prop :=
  ∃ (M : Type) (s : EL.Structure M),
    let _ : EL.Structure M := s
    Infinite M ∧
    ∃ (p d : ℕ) (φ : EL.Formula (Fin p ⊕ ParamTuple k d)) (a : I → Fin d → M),
      Indiscernible (L := L) a ∧ SignedConsistent φ a P

/-- The source's full pure equality theory is the complete theory of
infinite sets, as already available in Mathlib. -/
theorem equality_theory_complete : EL.infiniteTheory.IsComplete :=
  Cardinal.empty_infinite_Theory_isComplete

theorem equality_model_iff_infinite {M : Type} [EL.Structure M] :
    M ⊨ EL.infiniteTheory ↔ Infinite M := Language.model_infiniteTheory_iff EL

/-- A nondegenerate single-consistency straight pattern in a linear order:
exactly the zero index is positive, all others are negative. -/
def rationalPattern : SinglePattern ℚ 1 where
  pos := {x | x 0 = 0}
  neg := {x | x 0 ≠ 0}
  disjoint := Set.disjoint_left.mpr (fun _ hx hy => hy hx)
  nonempty := Or.inl ⟨fun _ => 0,rfl⟩

section Rational
local instance : Language.order.Structure ℚ := Language.orderStructure ℚ

theorem rational_pattern_exhibited :
    ExhibitsEquality (L := Language.order) rationalPattern := by
  let _ : EL.Structure ℚ := Language.emptyStructure
  let a : ℚ → Fin 1 → ℚ := fun q _ => q
  let φ : EL.Formula (Fin 1 ⊕ ParamTuple 1 1) :=
    (Language.Term.var (.inl 0)).equal (Language.Term.var (.inr (0,0)))
  refine ⟨ℚ,Language.emptyStructure,inferInstance,1,1,φ,a,?_,?_⟩
  · intro A _ s t hst ψ
    apply realizes_eqPattern ψ
    intro i j
    exact qfEqPattern (L := Language.order) hst i.1 j.1
  · intro F G
    refine ⟨fun _ => 0,?_,?_⟩
    · intro x _
      have hx : x.val 0 = 0 := x.property
      simpa [φ,Language.Formula.realize_equal,Valuation,a] using hx.symm
    · intro x _
      have hx : x.val 0 ≠ 0 := x.property
      simpa [φ,Language.Formula.realize_equal,Valuation,a,eq_comm] using hx

/-- Q10.27's universal membership assertion is false. The specific
avoidance class excludes the complete pure equality theory, whereas every
class satisfying even the stated necessary conditions (hence every
original higher-arity dividing line) includes it. -/
theorem question_10_27 :
    ExhibitsEquality (L := Language.order) rationalPattern ∧
    ∀ (L' : Language) (I' : Type) [L'.Structure I'] (k : ℕ)
      (D : HigherCore L' I' k), ¬ ExcludesEquality D :=
  ⟨rational_pattern_exhibited,fun _ _ _ _ D => every_higher_core_includes_equality D⟩

theorem rational_pattern_nondegenerate :
    rationalPattern.pos.Nonempty ∧ rationalPattern.neg.Nonempty :=
  ⟨⟨fun _ => 0,rfl⟩,⟨fun _ => 1,one_ne_zero⟩⟩

/-- The same negative answer directly in terms of the original
cofinality and clause (vii), without the intermediate core notation. -/
theorem question_10_27_source :
    ExhibitsEquality (L := Language.order) rationalPattern ∧
    ∀ (L' : Language) (I' : Type) [L'.Structure I'] (k : ℕ)
      (X : Set (Fin k → I')) (Ybar : Set (Set (Fin k → I')))
      (hc : SourceCofinal (L := L') X) (h7 : SourceVII (L := L') X Ybar),
      ¬ ExcludesEquality (from_source_conditions X Ybar hc h7) :=
  ⟨rational_pattern_exhibited,fun _ _ _ _ X Ybar hc h7 =>
    source_conditions_include_equality X Ybar hc h7⟩

end Rational

/-- For any nonempty index structure the source also permits the all-positive
single-consistency pattern. Therefore no condition only on that index
structure can force membership for *every* such pattern. -/
def allPositive [Nonempty I] : SinglePattern I 1 where
  pos := Set.univ
  neg := ∅
  disjoint := Set.disjoint_empty _
  nonempty := Or.inl ⟨fun _ => Classical.choice inferInstance,Set.mem_univ _⟩

theorem all_positive_exhibited [Nonempty I] :
    ExhibitsEquality (L := L) (allPositive (I := I)) := by
  let _ : EL.Structure ℕ := Language.emptyStructure
  let φ : EL.Formula (Fin 1 ⊕ ParamTuple 1 1) := ⊤
  let a : I → Fin 1 → ℕ := fun _ _ => 0
  refine ⟨ℕ,Language.emptyStructure,inferInstance,1,1,φ,a,?_,?_⟩
  · intro A _ s t _ ψ
    rfl
  · intro F G
    refine ⟨fun _ => 0,?_,?_⟩
    · intro _ _
      simp [φ]
    · intro x _
      exact (Set.notMem_empty _ x.property).elim

theorem no_index_only_condition [Nonempty I] :
    ∃ P : SinglePattern I 1, ExhibitsEquality (L := L) P ∧
      ∀ (L' : Language) (I' : Type) [L'.Structure I'] (k : ℕ)
      (D : HigherCore L' I' k), ¬ ExcludesEquality D :=
  ⟨allPositive,all_positive_exhibited,fun _ _ _ _ D => every_higher_core_includes_equality D⟩

#print axioms indiscernible_iff_fin
#print axioms source_cofinal_core
#print axioms source_vii_covered_some
#print axioms source_conditions_include_equality
#print axioms finite_consistency_transfer
#print axioms every_higher_core_includes_equality
#print axioms equality_theory_complete
#print axioms question_10_27
#print axioms question_10_27_source
#print axioms no_index_only_condition
#print axioms realizes_eqPattern
#print axioms realized_X_implies_finite_Y

end
end SingleConsistencyCounterexample
