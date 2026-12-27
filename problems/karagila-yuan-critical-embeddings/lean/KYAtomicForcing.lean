import KYForcingNames

/-! # Recursive atomic forcing and its dense obligations

Atomic equality and membership recurse on immediate subnames. Two
orientations of membership retain the original order of the name pair,
so the recursion uses the lexicographic product of the two well-founded
subname relations. -/

namespace KYForcingNames.Atomic

open Name
open scoped Classical
universe u
variable {P : Type u} [Preorder P]

private inductive Tag
  | eq | left | right

private abbrev Lower :=
  Prod.Lex (Child (P := P)) (Child (P := P))

omit [Preorder P] in
private theorem lower_wf : WellFounded (Lower (P := P)) :=
  child_wf.prod_lex child_wf

private def step (z : Name P × Name P)
    (rec : ∀ w, Lower w z → Tag → P → Prop) : Tag → P → Prop
  | .eq, p =>
    (∀ (r : P) (a : Name P) (h : (r, a) ∈ z.1.entries), ∀ q ≤ p, q ≤ r →
      rec (a, z.2) (.left _ _ ⟨r, h⟩) .left q) ∧
    (∀ (r : P) (b : Name P) (h : (r, b) ∈ z.2.entries), ∀ q ≤ p, q ≤ r →
      rec (z.1, b) (.right _ ⟨r, h⟩) .right q)
  | .left, p =>
    ∀ q ≤ p, ∃ t ≤ q, ∃ (r : P) (b : Name P) (h : (r, b) ∈ z.2.entries),
      t ≤ r ∧ rec (z.1, b) (.right _ ⟨r, h⟩) .eq t
  | .right, p =>
    ∀ q ≤ p, ∃ t ≤ q, ∃ (r : P) (a : Name P) (h : (r, a) ∈ z.1.entries),
      t ≤ r ∧ rec (a, z.2) (.left _ _ ⟨r, h⟩) .eq t

private noncomputable def forcing (z : Name P × Name P) : Tag → P → Prop :=
  lower_wf.fix step z

/-- Atomic forcing for equality of the two names. -/
noncomputable def EqForce (p : P) (x y : Name P) : Prop := forcing (x, y) .eq p
/-- Atomic forcing for membership of x in y. -/
noncomputable def MemForce (p : P) (x y : Name P) : Prop := forcing (x, y) .left p
/-- Atomic forcing for membership of y in x, with the pair left in place. -/
noncomputable def RevMemForce (p : P) (x y : Name P) : Prop := forcing (x, y) .right p

/-- Immediate membership-witness conditions. -/
def witness (x y : Name P) : Set P :=
  {p | ∃ r b, (r, b) ∈ y.entries ∧ p ≤ r ∧ EqForce p x b}

/-- Immediate reverse-membership-witness conditions. -/
def revWitness (x y : Name P) : Set P :=
  {p | ∃ r a, (r, a) ∈ x.entries ∧ p ≤ r ∧ EqForce p a y}

/-- A set is dense below p if every extension of p has a further extension in it. -/
def DenseBelow (D : Set P) (p : P) : Prop :=
  ∀ q ≤ p, ∃ t ≤ q, t ∈ D

theorem eqForce_iff (p : P) (x y : Name P) :
    EqForce p x y ↔
      (∀ r a, (r, a) ∈ x.entries → ∀ q ≤ p, q ≤ r → MemForce q a y) ∧
      (∀ r b, (r, b) ∈ y.entries → ∀ q ≤ p, q ≤ r → RevMemForce q x b) := by
  conv_lhs => rw [EqForce, forcing, WellFounded.fix_eq]
  rfl

theorem memForce_iff (p : P) (x y : Name P) : MemForce p x y ↔ DenseBelow (witness x y) p := by
  conv_lhs => rw [MemForce, forcing, WellFounded.fix_eq]
  constructor <;> intro h q hq <;> obtain ⟨t, ht, r, b, hb, htr, hf⟩ := h q hq <;>
    exact ⟨t, ht, r, b, hb, htr, hf⟩

theorem revMemForce_iff (p : P) (x y : Name P) :
    RevMemForce p x y ↔ DenseBelow (revWitness x y) p := by
  conv_lhs => rw [RevMemForce, forcing, WellFounded.fix_eq]
  constructor <;> intro h q hq <;> obtain ⟨t, ht, r, b, hb, htr, hf⟩ := h q hq <;>
    exact ⟨t, ht, r, b, hb, htr, hf⟩

theorem denseBelow_mono {D : Set P} {p q : P} (hpq : p ≤ q) (h : DenseBelow D q) :
    DenseBelow D p :=
  fun r hr ↦ h r (hr.trans hpq)

theorem eqForce_mono {p q : P} {x y : Name P} (hpq : p ≤ q) (h : EqForce q x y) :
    EqForce p x y := by
  obtain ⟨hl, hr⟩ := (eqForce_iff q x y).mp h
  exact (eqForce_iff p x y).mpr
    ⟨fun r a har t ht htr ↦ hl r a har t (ht.trans hpq) htr,
     fun r b hbr t ht htr ↦ hr r b hbr t (ht.trans hpq) htr⟩

theorem memForce_mono {p q : P} {x y : Name P} (hpq : p ≤ q) (h : MemForce q x y) :
    MemForce p x y :=
  (memForce_iff p x y).mpr (denseBelow_mono hpq ((memForce_iff q x y).mp h))

theorem revMemForce_mono {p q : P} {x y : Name P} (hpq : p ≤ q) (h : RevMemForce q x y) :
    RevMemForce p x y :=
  (revMemForce_iff p x y).mpr (denseBelow_mono hpq ((revMemForce_iff q x y).mp h))

theorem witness_memForce {p : P} {x y : Name P} (h : p ∈ witness x y) :
    MemForce p x y := by
  obtain ⟨r, b, hb, hpr, he⟩ := h
  exact (memForce_iff p x y).mpr fun q hq ↦ ⟨q, le_rfl, r, b, hb, hq.trans hpr, eqForce_mono hq he⟩

theorem revWitness_revMemForce {p : P} {x y : Name P} (h : p ∈ revWitness x y) :
    RevMemForce p x y := by
  obtain ⟨r, a, ha, hpr, he⟩ := h
  exact (revMemForce_iff p x y).mpr
    fun q hq ↦ ⟨q, le_rfl, r, a, ha, hq.trans hpr, eqForce_mono hq he⟩

theorem memForce_dense {p : P} {x y : Name P}
    (h : DenseBelow {q | MemForce q x y} p) : MemForce p x y := by
  apply (memForce_iff p x y).mpr
  intro q hq
  obtain ⟨t, ht, hf⟩ := h q hq
  obtain ⟨v, hv, hw⟩ := (memForce_iff t x y).mp hf t le_rfl
  exact ⟨v, hv.trans ht, hw⟩

theorem revMemForce_dense {p : P} {x y : Name P}
    (h : DenseBelow {q | RevMemForce q x y} p) : RevMemForce p x y := by
  apply (revMemForce_iff p x y).mpr
  intro q hq
  obtain ⟨t, ht, hf⟩ := h q hq
  obtain ⟨v, hv, hw⟩ := (revMemForce_iff t x y).mp hf t le_rfl
  exact ⟨v, hv.trans ht, hw⟩

theorem eqForce_dense {p : P} {x y : Name P}
    (h : DenseBelow {q | EqForce q x y} p) : EqForce p x y := by
  refine (eqForce_iff p x y).mpr ⟨?_, ?_⟩
  · intro r a ha q hqp hqr
    apply memForce_dense
    intro t ht
    obtain ⟨v, hv, hf⟩ := h t (ht.trans hqp)
    exact ⟨v, hv, ((eqForce_iff v x y).mp hf).1 r a ha v le_rfl (hv.trans (ht.trans hqr))⟩
  · intro r b hb q hqp hqr
    apply revMemForce_dense
    intro t ht
    obtain ⟨v, hv, hf⟩ := h t (ht.trans hqp)
    exact ⟨v, hv, ((eqForce_iff v x y).mp hf).2 r b hb v le_rfl (hv.trans (ht.trans hqr))⟩

/-- A decision for equality either forces equality or supplies a named
member on one side whose membership on the other side is impossible
below the deciding condition. -/
def eqDecision (x y : Name P) : Set P :=
  {p |
    EqForce p x y ∨
    (∃ r a, (r, a) ∈ x.entries ∧ p ≤ r ∧ ∀ q ≤ p, ¬ MemForce q a y) ∨
    (∃ r b, (r, b) ∈ y.entries ∧ p ≤ r ∧ ∀ q ≤ p, ¬ RevMemForce q x b)}

/-- The required counterexample-producing equality decision set is dense. -/
theorem eqDecision_dense (x y : Name P) (p : P) : DenseBelow (eqDecision x y) p := by
  intro q hq
  by_cases hEq : EqForce q x y
  · exact ⟨q, le_rfl, .inl hEq⟩
  · rw [eqForce_iff, not_and_or] at hEq
    push Not at hEq
    rcases hEq with ⟨r, a, ha, t, ht, htr, hn⟩ | ⟨r, b, hb, t, ht, htr, hn⟩
    · have h : ¬ DenseBelow {v | MemForce v a y} t := fun hh ↦ hn (memForce_dense hh)
      unfold DenseBelow at h
      push Not at h
      obtain ⟨v, hvt, hv⟩ := h
      exact ⟨v, hvt.trans ht, .inr (.inl ⟨r, a, ha, hvt.trans htr, hv⟩)⟩
    · have h : ¬ DenseBelow {v | RevMemForce v x b} t := fun hh ↦ hn (revMemForce_dense hh)
      unfold DenseBelow at h
      push Not at h
      obtain ⟨v, hvt, hv⟩ := h
      exact ⟨v, hvt.trans ht, .inr (.inr ⟨r, b, hb, hvt.trans htr, hv⟩)⟩

/-- A filter meeting the selected dense-below obligations. The collection
may be restricted to ground-model dense sets; no ambient generic is assumed. -/
structure GenericOver (D : Set (Set P)) (F : Set P) : Prop where
  nonempty : F.Nonempty
  up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F
  directed : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q
  meet : ∀ p ∈ F, ∀ E ∈ D, DenseBelow E p → ∃ q ∈ F, q ≤ p ∧ q ∈ E

/-- Turn a dense-below obligation into a global dense set by adding the
conditions incompatible with the chosen initial condition. -/
def globalize (E : Set P) (p : P) : Set P :=
  {q | (q ≤ p ∧ q ∈ E) ∨ ¬ ∃ r : P, r ≤ q ∧ r ≤ p}

theorem globalize_dense {E : Set P} {p : P} (hd : DenseBelow E p) (q : P) :
    ∃ r ≤ q, r ∈ globalize E p := by
  by_cases h : ∃ r : P, r ≤ q ∧ r ≤ p
  · obtain ⟨r, hrq, hrp⟩ := h
    obtain ⟨s, hsr, hs⟩ := hd r hrp
    exact ⟨s, hsr.trans hrq, .inl ⟨hsr.trans hrp, hs⟩⟩
  · exact ⟨q, le_rfl, .inr h⟩

/-- Meeting all global dense sets in a ground collection suffices if the
globalizations of the required local obligations belong to that collection. -/
theorem GenericOver.of_globalMeeting {D C : Set (Set P)} {F : Set P}
    (hn : F.Nonempty)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (globalize_mem : ∀ E ∈ D, ∀ p : P, globalize E p ∈ C)
    (meet : ∀ E ∈ C, (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E) :
    GenericOver D F := by
  refine ⟨hn, up, dir, ?_⟩
  intro p hp E hE hD
  obtain ⟨q, hq, hqD⟩ := meet _ (globalize_mem E hE p) (globalize_dense hD)
  rcases hqD with hqD | hbad
  · exact ⟨q, hq, hqD⟩
  · obtain ⟨r, _, hrq, hrp⟩ := dir hq hp
    exact (hbad ⟨r, hrq, hrp⟩).elim

/-- Only the syntax-defined witness and equality-decision sets for
pairs of admissible names are needed for atomic truth. -/
def obligations (A : Set (Name P)) : Set (Set P) :=
  {D | ∃ x ∈ A, ∃ y ∈ A, D = witness x y ∨ D = revWitness x y ∨ D = eqDecision x y}

theorem GenericOver.mono {D E : Set (Set P)} {F : Set P}
    (h : GenericOver E F) (hDE : D ⊆ E) : GenericOver D F :=
  ⟨h.nonempty, h.up, h.directed, fun p hp U hU ↦ h.meet p hp U (hDE hU)⟩

/-- The three atomic forcing equivalences, for a downward-closed family
of admissible names and a filter meeting its syntax-defined obligations. -/
theorem atomic_truth (A : Set (Name P)) (F : Set P)
    (generic : GenericOver (obligations A) F)
    (closed : ∀ ⦃x y⦄, x ∈ A → Child y x → y ∈ A)
    (x y : Name P) (hx : x ∈ A) (hy : y ∈ A) :
    ((∃ p ∈ F, EqForce p x y) ↔ val F x = val F y) ∧
    ((∃ p ∈ F, MemForce p x y) ↔ val F x ∈ val F y) ∧
    ((∃ p ∈ F, RevMemForce p x y) ↔ val F y ∈ val F x) := by
  revert hx hy
  refine lower_wf.induction (C := fun z : Name P × Name P ↦ z.1 ∈ A → z.2 ∈ A →
    ((∃ p ∈ F, EqForce p z.1 z.2) ↔ val F z.1 = val F z.2) ∧
    ((∃ p ∈ F, MemForce p z.1 z.2) ↔ val F z.1 ∈ val F z.2) ∧
    ((∃ p ∈ F, RevMemForce p z.1 z.2) ↔ val F z.2 ∈ val F z.1)) (x, y) ?_
  rintro ⟨x, y⟩ ih hx hy
  have leftChild (r : P) (a : Name P) (ha : (r, a) ∈ x.entries) :=
    ih (a, y) (Prod.Lex.left y y ⟨r, ha⟩) (closed hx ⟨r, ha⟩) hy
  have rightChild (r : P) (b : Name P) (hb : (r, b) ∈ y.entries) :=
    ih (x, b) (Prod.Lex.right x ⟨r, hb⟩) hx (closed hy ⟨r, hb⟩)
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨p, hp, hf⟩
      obtain ⟨hl, hr⟩ := (eqForce_iff p x y).mp hf
      apply ZFSet.ext
      intro v
      constructor
      · intro hv
        obtain ⟨r, hrf, a, ha, rfl⟩ := (mem_val_iff F x v).mp hv
        obtain ⟨q, hq, hqp, hqr⟩ := generic.directed hp hrf
        exact (leftChild r a ha).2.1.mp ⟨q, hq, hl r a ha q hqp hqr⟩
      · intro hv
        obtain ⟨r, hrf, b, hb, rfl⟩ := (mem_val_iff F y v).mp hv
        obtain ⟨q, hq, hqp, hqr⟩ := generic.directed hp hrf
        exact (rightChild r b hb).2.2.mp ⟨q, hq, hr r b hb q hqp hqr⟩
    · intro he
      obtain ⟨p, hp⟩ := generic.nonempty
      have ho : eqDecision x y ∈ obligations A := ⟨x, hx, y, hy, .inr (.inr rfl)⟩
      obtain ⟨q, hq, _, hd⟩ := generic.meet p hp _ ho (eqDecision_dense x y p)
      rcases hd with h | ⟨r, a, ha, hqr, hn⟩ | ⟨r, b, hb, hqr, hn⟩
      · exact ⟨q, hq, h⟩
      · have hm : val F a ∈ val F y := he ▸
          (mem_val_iff F x _).mpr ⟨r, generic.up hq hqr, a, ha, rfl⟩
        obtain ⟨t, ht, hf⟩ := (leftChild r a ha).2.1.mpr hm
        obtain ⟨s, _, hsq, hst⟩ := generic.directed hq ht
        exact (hn s hsq (memForce_mono hst hf)).elim
      · have hm : val F b ∈ val F x := he.symm ▸
          (mem_val_iff F y _).mpr ⟨r, generic.up hq hqr, b, hb, rfl⟩
        obtain ⟨t, ht, hf⟩ := (rightChild r b hb).2.2.mpr hm
        obtain ⟨s, _, hsq, hst⟩ := generic.directed hq ht
        exact (hn s hsq (revMemForce_mono hst hf)).elim
  · constructor
    · rintro ⟨p, hp, hf⟩
      have ho : witness x y ∈ obligations A := ⟨x, hx, y, hy, .inl rfl⟩
      obtain ⟨q, hq, _, r, b, hb, hqr, hqb⟩ :=
        generic.meet p hp _ ho ((memForce_iff p x y).mp hf)
      exact (mem_val_iff F _ _).mpr
        ⟨r, generic.up hq hqr, b, hb, ((rightChild r b hb).1.mp ⟨q, hq, hqb⟩).symm⟩
    · intro hv
      obtain ⟨r, hr, b, hb, he⟩ := (mem_val_iff F _ _).mp hv
      obtain ⟨q, hq, hf⟩ := (rightChild r b hb).1.mpr he.symm
      obtain ⟨t, ht, htr, htq⟩ := generic.directed hr hq
      exact ⟨t, ht, witness_memForce ⟨r, b, hb, htr, eqForce_mono htq hf⟩⟩
  · constructor
    · rintro ⟨p, hp, hf⟩
      have ho : revWitness x y ∈ obligations A := ⟨x, hx, y, hy, .inr (.inl rfl)⟩
      obtain ⟨q, hq, _, r, a, ha, hqr, hqa⟩ :=
        generic.meet p hp _ ho ((revMemForce_iff p x y).mp hf)
      exact (mem_val_iff F _ _).mpr
        ⟨r, generic.up hq hqr, a, ha, (leftChild r a ha).1.mp ⟨q, hq, hqa⟩⟩
    · intro hv
      obtain ⟨r, hr, a, ha, he⟩ := (mem_val_iff F _ _).mp hv
      obtain ⟨q, hq, hf⟩ := (leftChild r a ha).1.mpr he
      obtain ⟨t, ht, htr, htq⟩ := generic.directed hr hq
      exact ⟨t, ht, revWitness_revMemForce ⟨r, a, ha, htr, eqForce_mono htq hf⟩⟩

section Equivariance

variable {G : Type*} [Group G] [MulAction G P]

private theorem smul_forces
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) (x y : Name P) :
    (∀ p, EqForce p x y → EqForce (g • p) (g • x) (g • y)) ∧
    (∀ p, MemForce p x y → MemForce (g • p) (g • x) (g • y)) ∧
    (∀ p, RevMemForce p x y → RevMemForce (g • p) (g • x) (g • y)) := by
  refine lower_wf.induction (C := fun z : Name P × Name P ↦
    (∀ p, EqForce p z.1 z.2 → EqForce (g • p) (g • z.1) (g • z.2)) ∧
    (∀ p, MemForce p z.1 z.2 → MemForce (g • p) (g • z.1) (g • z.2)) ∧
    (∀ p, RevMemForce p z.1 z.2 → RevMemForce (g • p) (g • z.1) (g • z.2))) (x, y) ?_
  rintro ⟨x, y⟩ ih
  have leftChild (r : P) (a : Name P) (ha : (r, a) ∈ x.entries) :=
    ih (a, y) (Prod.Lex.left y y ⟨r, ha⟩)
  have rightChild (r : P) (b : Name P) (hb : (r, b) ∈ y.entries) :=
    ih (x, b) (Prod.Lex.right x ⟨r, hb⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    obtain ⟨hl, hr⟩ := (eqForce_iff p x y).mp h
    refine (eqForce_iff (g • p) (g • x) (g • y)).mpr ⟨?_, ?_⟩
    · intro s z hsz q hqp hqs
      rw [entries_smul] at hsz
      obtain ⟨⟨r, a⟩, ha, h⟩ := hsz
      cases h
      have hqp' : g⁻¹ • q ≤ p := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqp)
      have hqr' : g⁻¹ • q ≤ r := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqs)
      simpa only [smul_inv_smul] using
        (leftChild r a ha).2.1 _ (hl r a ha _ hqp' hqr')
    · intro s z hsz q hqp hqs
      rw [entries_smul] at hsz
      obtain ⟨⟨r, b⟩, hb, h⟩ := hsz
      cases h
      have hqp' : g⁻¹ • q ≤ p := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqp)
      have hqr' : g⁻¹ • q ≤ r := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqs)
      simpa only [smul_inv_smul] using
        (rightChild r b hb).2.2 _ (hr r b hb _ hqp' hqr')
  · intro p h
    apply (memForce_iff _ _ _).mpr
    intro q hqp
    have hqp' : g⁻¹ • q ≤ p := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqp)
    obtain ⟨t, ht, r, b, hb, htr, hf⟩ := (memForce_iff p x y).mp h _ hqp'
    refine ⟨g • t, ?_, g • r, g • b, ?_, (ord g _ _).mpr htr, (rightChild r b hb).1 _ hf⟩
    · simpa only [smul_inv_smul] using (ord g _ _).mpr ht
    · rw [entries_smul]
      exact ⟨(r, b), hb, rfl⟩
  · intro p h
    apply (revMemForce_iff _ _ _).mpr
    intro q hqp
    have hqp' : g⁻¹ • q ≤ p := (ord g _ _).mp (by simpa only [smul_inv_smul] using hqp)
    obtain ⟨t, ht, r, a, ha, htr, hf⟩ := (revMemForce_iff p x y).mp h _ hqp'
    refine ⟨g • t, ?_, g • r, g • a, ?_, (ord g _ _).mpr htr, (leftChild r a ha).1 _ hf⟩
    · simpa only [smul_inv_smul] using (ord g _ _).mpr ht
    · rw [entries_smul]
      exact ⟨(r, a), ha, rfl⟩

/-- Atomic symmetry lemma for any group acting by condition order automorphisms. -/
theorem atomic_equivariant
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (g : G) (p : P) (x y : Name P) :
    (EqForce (g • p) (g • x) (g • y) ↔ EqForce p x y) ∧
    (MemForce (g • p) (g • x) (g • y) ↔ MemForce p x y) ∧
    (RevMemForce (g • p) (g • x) (g • y) ↔ RevMemForce p x y) := by
  obtain ⟨hE, hL, hR⟩ := smul_forces ord g x y
  obtain ⟨kE, kL, kR⟩ := smul_forces ord g⁻¹ (g • x) (g • y)
  refine ⟨⟨?_, hE p⟩, ⟨?_, hL p⟩, ⟨?_, hR p⟩⟩
  · intro h
    simpa only [inv_smul_smul] using kE _ h
  · intro h
    simpa only [inv_smul_smul] using kL _ h
  · intro h
    simpa only [inv_smul_smul] using kR _ h

end Equivariance

#print axioms eqForce_iff
#print axioms eqDecision_dense
#print axioms atomic_truth
#print axioms GenericOver.of_globalMeeting
#print axioms atomic_equivariant

end KYForcingNames.Atomic
