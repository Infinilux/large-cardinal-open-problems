import KYAtomicForcing

/-! # First-order forcing over an admitted name pool

Formula variables are indexed by a finite context. The primitive language is
equality, membership, conjunction, negation and existential quantification,
a functionally complete presentation of classical first-order set theory.
Quantifiers range over the specified pool, not over ambient ZF sets. -/

namespace KYForcingNames.FirstOrder

open Name Atomic
open scoped Classical

universe u
variable {P : Type u}

/-- De Bruijn formulas, with the new bound variable at position zero. -/
inductive Formula : ℕ → Type where
  | equal (i j : Fin n) : Formula n
  | member (i j : Fin n) : Formula n
  | conj (φ ψ : Formula n) : Formula n
  | neg (φ : Formula n) : Formula n
  | exists_ (φ : Formula (n+1)) : Formula n

/-- Satisfaction in the membership structure induced on a specified class. -/
def Sat (M : Set ZFSet.{u}) : {n : ℕ} → Formula n → (Fin n → ZFSet.{u}) → Prop
  | _, .equal i j, ρ => ρ i = ρ j
  | _, .member i j, ρ => ρ i ∈ ρ j
  | _, .conj φ ψ, ρ => Sat M φ ρ ∧ Sat M ψ ρ
  | _, .neg φ, ρ => ¬ Sat M φ ρ
  | _, .exists_ φ, ρ => ∃ x ∈ M, Sat M φ (Fin.cons x ρ)

/-- Evaluations of admitted names, not ambient values of arbitrary names. -/
def values (W : Set (Name P)) (F : Set P) : Set ZFSet.{u} :=
  {z | ∃ x ∈ W, val F x = z}

def EnvIn (W : Set (Name P)) {n : ℕ} (ρ : Fin n → Name P) : Prop :=
  ∀ i, ρ i ∈ W

theorem envIn_cons {W : Set (Name P)} {n : ℕ} {ρ : Fin n → Name P} {x : Name P}
    (hx : x ∈ W) (hρ : EnvIn W ρ) : EnvIn W (Fin.cons x ρ) := by
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.cons_zero] using hx
  · simpa only [Fin.cons_succ] using hρ j

private theorem val_cons (F : Set P) (x : Name P) {n : ℕ} (ρ : Fin n → Name P) :
    (val F ∘ (Fin.cons x ρ : Fin (n+1) → Name P)) = Fin.cons (val F x) (val F ∘ ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]

variable [Preorder P]

/-- First-order forcing relative to W. Negation has the no-extension clause;
existence has a dense-witness clause with witnesses required to lie in W. -/
noncomputable def Forces (W : Set (Name P)) :
    {n : ℕ} → Formula n → P → (Fin n → Name P) → Prop
  | _, .equal i j, p, ρ => EqForce p (ρ i) (ρ j)
  | _, .member i j, p, ρ => MemForce p (ρ i) (ρ j)
  | _, .conj φ ψ, p, ρ => Forces W φ p ρ ∧ Forces W ψ p ρ
  | _, .neg φ, p, ρ => ∀ q ≤ p, ¬ Forces W φ q ρ
  | _, .exists_ φ, p, ρ =>
    DenseBelow {q | ∃ x ∈ W, Forces W φ q (Fin.cons x ρ)} p

theorem forces_mono (W : Set (Name P)) {n} (φ : Formula n) {p q : P}
    (h : p ≤ q) (ρ : Fin n → Name P) (hf : Forces W φ q ρ) : Forces W φ p ρ := by
  induction φ generalizing p q with
  | equal i j => exact eqForce_mono h hf
  | member i j => exact memForce_mono h hf
  | conj φ ψ ihφ ihψ =>
    exact ⟨ihφ h ρ hf.1, ihψ h ρ hf.2⟩
  | neg φ ih => exact fun r hr ↦ hf r (hr.trans h)
  | exists_ φ ih => exact denseBelow_mono h hf

/-- Formula forcing is stable under holding densely below the given condition. -/
theorem forces_dense (W : Set (Name P)) {n} (φ : Formula n) (p : P)
    (ρ : Fin n → Name P) (h : DenseBelow {q | Forces W φ q ρ} p) : Forces W φ p ρ := by
  induction φ generalizing p with
  | equal i j => exact eqForce_dense h
  | member i j => exact memForce_dense h
  | conj φ ψ ihφ ihψ =>
    refine ⟨ihφ p ρ ?_, ihψ p ρ ?_⟩ <;> intro q hq <;> obtain ⟨r, hr, hf, hg⟩ := h q hq
    · exact ⟨r, hr, hf⟩
    · exact ⟨r, hr, hg⟩
  | neg φ ih =>
    intro q hq hf
    obtain ⟨r, hr, hg⟩ := h q hq
    exact hg r le_rfl (forces_mono W φ hr ρ hf)
  | exists_ φ ih =>
    intro q hq
    obtain ⟨r, hr, hf⟩ := h q hq
    obtain ⟨t, ht, hw⟩ := hf r le_rfl
    exact ⟨t, ht.trans hr, hw⟩

/-- The set of conditions deciding a formula by forcing it or its negation. -/
def decision (W : Set (Name P)) {n} (φ : Formula n) (ρ : Fin n → Name P) : Set P :=
  {p | Forces W φ p ρ ∨ Forces W (.neg φ) p ρ}

theorem decision_dense (W : Set (Name P)) {n} (φ : Formula n) (ρ : Fin n → Name P)
    (p : P) : DenseBelow (decision W φ ρ) p := by
  intro q hq
  by_cases h : ∃ r ≤ q, Forces W φ r ρ
  · obtain ⟨r, hr, hφ⟩ := h
    exact ⟨r, hr, .inl hφ⟩
  · exact ⟨q, le_rfl, .inr (fun r hr hφ ↦ h ⟨r, hr, hφ⟩)⟩

/-- The dense-below witness set for an existential instance. -/
def existsWitness (W : Set (Name P)) {n} (φ : Formula (n+1))
    (ρ : Fin n → Name P) : Set P :=
  {p | ∃ x ∈ W, Forces W φ p (Fin.cons x ρ)}

theorem force_exists_of_witness {W : Set (Name P)} {n} {φ : Formula (n+1)}
    {ρ : Fin n → Name P} {p : P} (h : p ∈ existsWitness W φ ρ) :
    Forces W (.exists_ φ) p ρ := by
  obtain ⟨x, hx, hf⟩ := h
  exact fun q hq ↦ ⟨q, le_rfl, x, hx, forces_mono W φ hq _ hf⟩

/-- All local dense-set obligations required by the truth theorem, restricted
to admitted formula parameters and to a child-closed pool for atomic recursion. -/
def obligations (A W : Set (Name P)) : Set (Set P) :=
  Atomic.obligations A ∪ {D |
    (∃ (n : ℕ) (φ : Formula n) (ρ : Fin n → Name P),
      EnvIn W ρ ∧ D = decision W φ ρ) ∨
    (∃ (n : ℕ) (φ : Formula (n+1)) (ρ : Fin n → Name P),
      EnvIn W ρ ∧ D = existsWitness W φ ρ)}

/-- For every formula, truth in the interpreted membership structure is
equivalent to being forced by a condition in the supplied filter.
The only genericity requirement is meeting the explicit ground-eligible
obligations; it is not a premise about truth itself. -/
theorem truth (A W : Set (Name P)) (F : Set P)
    (generic : GenericOver (obligations A W) F)
    (hWA : W ⊆ A)
    (closed : ∀ ⦃x y⦄, x ∈ A → Child y x → y ∈ A)
    {n : ℕ} (φ : Formula n) (ρ : Fin n → Name P) (hρ : EnvIn W ρ) :
    (∃ p ∈ F, Forces W φ p ρ) ↔ Sat (values W F) φ (val F ∘ ρ) := by
  have ga : GenericOver (Atomic.obligations A) F := generic.mono Set.subset_union_left
  induction φ with
  | equal i j =>
    exact (atomic_truth A F ga closed _ _ (hWA (hρ i)) (hWA (hρ j))).1
  | member i j =>
    exact (atomic_truth A F ga closed _ _ (hWA (hρ i)) (hWA (hρ j))).2.1
  | conj φ ψ ihφ ihψ =>
    constructor
    · rintro ⟨p, hp, hf, hg⟩
      exact ⟨(ihφ ρ hρ).mp ⟨p, hp, hf⟩, (ihψ ρ hρ).mp ⟨p, hp, hg⟩⟩
    · rintro ⟨hf, hg⟩
      obtain ⟨p, hp, hf⟩ := (ihφ ρ hρ).mpr hf
      obtain ⟨q, hq, hg⟩ := (ihψ ρ hρ).mpr hg
      obtain ⟨r, hr, hrp, hrq⟩ := generic.directed hp hq
      exact ⟨r, hr, forces_mono W φ hrp ρ hf, forces_mono W ψ hrq ρ hg⟩
  | neg φ ih =>
    constructor
    · rintro ⟨p, hp, hf⟩ ht
      obtain ⟨q, hq, hqf⟩ := (ih ρ hρ).mpr ht
      obtain ⟨r, _, hrp, hrq⟩ := generic.directed hp hq
      exact hf r hrp (forces_mono W φ hrq ρ hqf)
    · intro ht
      obtain ⟨p, hp⟩ := generic.nonempty
      have hD : decision W φ ρ ∈ obligations A W :=
        .inr (.inl ⟨_, φ, ρ, hρ, rfl⟩)
      obtain ⟨q, hq, _, hd⟩ := generic.meet p hp _ hD (decision_dense W φ ρ p)
      rcases hd with h | h
      · exact (ht ((ih ρ hρ).mp ⟨q, hq, h⟩)).elim
      · exact ⟨q, hq, h⟩
  | exists_ φ ih =>
    constructor
    · rintro ⟨p, hp, hf⟩
      have hD : existsWitness W φ ρ ∈ obligations A W :=
        .inr (.inr ⟨_, φ, ρ, hρ, rfl⟩)
      obtain ⟨q, hq, _, x, hx, hg⟩ :=
        generic.meet p hp _ hD (show DenseBelow (existsWitness W φ ρ) p from hf)
      refine ⟨val F x, ⟨x, hx, rfl⟩, ?_⟩
      have ht := (ih (Fin.cons x ρ) (envIn_cons hx hρ)).mp ⟨q, hq, hg⟩
      rw [show val F ∘ Fin.cons x ρ = Fin.cons (val F x) (val F ∘ ρ) from val_cons F x ρ] at ht
      exact ht
    · rintro ⟨v, ⟨x, hx, rfl⟩, ht⟩
      rw [← val_cons F x ρ] at ht
      obtain ⟨p, hp, hf⟩ := (ih (Fin.cons x ρ) (envIn_cons hx hρ)).mpr ht
      exact ⟨p, hp, force_exists_of_witness ⟨x, hx, hf⟩⟩

/-- If the admitted quantifier pool is already closed under subnames it
also serves as the atomic-recursion arena. -/
theorem truth_childClosed (W : Set (Name P)) (F : Set P)
    (generic : GenericOver (obligations W W) F)
    (closed : ∀ ⦃x y⦄, x ∈ W → Child y x → y ∈ W)
    {n : ℕ} (φ : Formula n) (ρ : Fin n → Name P) (hρ : EnvIn W ρ) :
    (∃ p ∈ F, Forces W φ p ρ) ↔ Sat (values W F) φ (val F ∘ ρ) :=
  truth W W F generic Set.Subset.rfl closed φ ρ hρ

/-- Use the usual globally-dense genericity formulation. The premise
explicitly states which globalized obligations belong to the ground
dense-set collection; nothing is assumed about all ambient dense sets. -/
theorem truth_of_globalMeeting (A W : Set (Name P)) (C : Set (Set P)) (F : Set P)
    (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (globalize_mem : ∀ E ∈ obligations A W, ∀ p : P, globalize E p ∈ C)
    (meet : ∀ E ∈ C, (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E)
    (hWA : W ⊆ A)
    (closed : ∀ ⦃x y⦄, x ∈ A → Child y x → y ∈ A)
    {n : ℕ} (φ : Formula n) (ρ : Fin n → Name P) (hρ : EnvIn W ρ) :
    (∃ p ∈ F, Forces W φ p ρ) ↔ Sat (values W F) φ (val F ∘ ρ) :=
  truth A W F (GenericOver.of_globalMeeting hn up dir globalize_mem meet) hWA closed φ ρ hρ

section Symmetry

variable {G : Type*} [Group G] [MulAction G P]

/-- Act on every name in the variable environment. -/
def actEnv (g : G) {n} (ρ : Fin n → Name P) : Fin n → Name P := fun i ↦ g • ρ i

omit [Preorder P] in
@[simp] theorem actEnv_cons (g : G) (x : Name P) {n} (ρ : Fin n → Name P) :
    actEnv g (Fin.cons x ρ) = Fin.cons (g • x) (actEnv g ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp only [actEnv, Fin.cons_zero, Fin.cons_succ]

/-- Full formula symmetry for a translation-invariant quantifier pool and
a group acting by order automorphisms of conditions. -/
theorem symmetry (W : Set (Name P))
    (invariant : ∀ (g : G) ⦃x : Name P⦄, x ∈ W → g • x ∈ W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    {n} (φ : Formula n) (g : G) (p : P) (ρ : Fin n → Name P) :
    Forces W φ (g • p) (actEnv g ρ) ↔ Forces W φ p ρ := by
  induction φ generalizing p with
  | equal i j => exact (atomic_equivariant ord g p (ρ i) (ρ j)).1
  | member i j => exact (atomic_equivariant ord g p (ρ i) (ρ j)).2.1
  | conj φ ψ ihφ ihψ => exact (ihφ p ρ).and (ihψ p ρ)
  | neg φ ih =>
    constructor
    · intro h q hqp hf
      exact h (g • q) ((ord g _ _).mpr hqp) ((ih q ρ).mpr hf)
    · intro h q hqp hf
      have hh : g⁻¹ • q ≤ p := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqp)
      have hf' : Forces W φ (g • (g⁻¹ • q)) (actEnv g ρ) := by
        simpa only [smul_inv_smul] using hf
      exact h _ hh ((ih _ ρ).mp hf')
  | exists_ φ ih =>
    constructor
    · intro h q hqp
      obtain ⟨t, ht, x, hx, hf⟩ := h (g • q) ((ord g _ _).mpr hqp)
      have ht' : g⁻¹ • t ≤ q := (ord g _ _).mp (by simpa only [smul_inv_smul] using ht)
      have hf' : Forces W φ (g • (g⁻¹ • t)) (actEnv g (Fin.cons (g⁻¹ • x) ρ)) := by
        simpa only [smul_inv_smul, actEnv_cons] using hf
      exact ⟨g⁻¹ • t, ht', g⁻¹ • x, invariant _ hx, (ih _ _).mp hf'⟩
    · intro h q hqp
      have hh : g⁻¹ • q ≤ p := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqp)
      obtain ⟨t, ht, x, hx, hf⟩ := h (g⁻¹ • q) hh
      have ht' : g • t ≤ q := by simpa only [smul_inv_smul] using (ord g _ _).mpr ht
      have hf' : Forces W φ (g • t) (Fin.cons (g • x) (actEnv g ρ)) := by
        simpa only [actEnv_cons] using (ih t (Fin.cons x ρ)).mpr hf
      exact ⟨g • t, ht', g • x, invariant _ hx, hf'⟩

end Symmetry

#print axioms decision_dense
#print axioms forces_dense
#print axioms truth
#print axioms truth_of_globalMeeting
#print axioms symmetry

end KYForcingNames.FirstOrder
