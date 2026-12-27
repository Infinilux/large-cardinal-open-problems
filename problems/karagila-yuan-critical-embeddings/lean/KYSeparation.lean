import KYGroundTruth

/-! Internal Separation for ground-admitted, hereditarily symmetric names.
The new name is made from genuine condition refinements forcing the
separating formula. Its only ground-code input is admission of that
explicit name; support and semantic correctness are derived. -/

namespace KYGroundModel

open KYForcingNames
open KYForcingNames.Atomic (GenericOver)
open KYForcingNames.FirstOrder
open scoped Classical

universe u v

variable {P : Type u} [Preorder P]

/-- Separate by strengthening each root condition and requiring forcing
of the formula at the corresponding child. -/
noncomputable def separationName (W : Set (Name P)) {n} (φ : Formula (n+1))
    (ρ : Fin n → Name P) (x : Name P) : Name P :=
  let z := Quotient.out x
  Name.mk ⟨Σ i : z.Index, {p : P // p ≤ z.label i ∧
    Forces W φ p (Fin.cons (Name.mk (z.child i)) ρ)},
    (fun s ↦ s.2.1), (fun s ↦ z.child s.1)⟩

theorem mem_entries_separationName (W : Set (Name P)) {n} (φ : Formula (n+1))
    (ρ : Fin n → Name P) {x a : Name P} {p : P} :
    (p, a) ∈ Name.entries (separationName W φ ρ x) ↔
      ∃ r, (r, a) ∈ Name.entries x ∧ p ≤ r ∧ Forces W φ p (Fin.cons a ρ) := by
  let z := Quotient.out x
  have h : Name.mk z = x := Quotient.out_eq x
  conv_rhs => rw [← h]
  constructor
  · rintro ⟨⟨i, q, hql, hqf⟩, heq⟩
    have hp : q = p := congrArg Prod.fst heq
    have ha : Name.mk (z.child i) = a := congrArg Prod.snd heq
    exact ⟨z.label i, ⟨i, Prod.ext rfl ha⟩, hp ▸ hql, hp ▸ ha ▸ hqf⟩
  · rintro ⟨r, ⟨i, hi⟩, hpr, hf⟩
    have hr : z.label i = r := congrArg Prod.fst hi
    have ha : Name.mk (z.child i) = a := congrArg Prod.snd hi
    exact ⟨⟨i, p, hr.symm ▸ hpr, ha.symm ▸ hf⟩, Prod.ext rfl ha⟩

/-- Any child of the separated name was already a child of the given name. -/
theorem separationName_child (W : Set (Name P)) {n} (φ : Formula (n+1))
    (ρ : Fin n → Name P) {x a : Name P} (h : Name.Child a (separationName W φ ρ x)) :
    Name.Child a x := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨r, hr, _, _⟩ := (mem_entries_separationName W φ ρ).mp hp
  exact ⟨r, hr⟩

omit [Preorder P] in
private theorem val_cons_eq (F : Set P) {n} (x : Name P) (ρ : Fin n → Name P) :
    Name.val F ∘ (Fin.cons x ρ : Fin (n+1) → Name P) = Fin.cons (Name.val F x) (Name.val F ∘ ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]

/-- The actual valuation of the constructed separation name. -/
theorem val_separationName_iff (W : Set (Name P)) (F : Set P)
    (generic : GenericOver (FirstOrder.obligations W W) F)
    (closed : ∀ ⦃x y⦄, x ∈ W → Name.Child y x → y ∈ W)
    {n} (φ : Formula (n+1)) (ρ : Fin n → Name P) (hρ : EnvIn W ρ)
    {x : Name P} (hx : x ∈ W) (a : ZFSet.{u}) :
    a ∈ Name.val F (separationName W φ ρ x) ↔
      a ∈ Name.val F x ∧ Sat (values W F) φ (Fin.cons a (Name.val F ∘ ρ)) := by
  constructor
  · intro h
    obtain ⟨p, hp, b, hb, rfl⟩ := (Name.mem_val_iff F _ _).mp h
    obtain ⟨r, hr, hpr, hf⟩ := (mem_entries_separationName W φ ρ).mp hb
    have hB := envIn_cons (closed hx ⟨r, hr⟩) hρ
    have ht := (truth_childClosed W F generic closed φ _ hB).mp ⟨p, hp, hf⟩
    rw [val_cons_eq] at ht
    exact ⟨(Name.mem_val_iff F _ _).mpr ⟨r, generic.up hp hpr, b, hr, rfl⟩, ht⟩
  · rintro ⟨ha, hs⟩
    obtain ⟨r, hr, b, hb, rfl⟩ := (Name.mem_val_iff F _ _).mp ha
    rw [← val_cons_eq F b ρ] at hs
    have hB := envIn_cons (closed hx ⟨r, hb⟩) hρ
    obtain ⟨p, hp, hf⟩ := (truth_childClosed W F generic closed φ _ hB).mpr hs
    obtain ⟨q, hq, hqp, hqr⟩ := generic.directed hp hr
    refine (Name.mem_val_iff F _ _).mpr ⟨q, hq, b, ?_, rfl⟩
    exact (mem_entries_separationName W φ ρ).mpr ⟨r, hb, hqr, forces_mono W φ hqp _ hf⟩

variable {G : Type v} [Group G] [MulAction G P]

/-- Translating the separated name translates the original name and each parameter. -/
theorem separationName_smul (W : Set (Name P))
    (invariant : ∀ (g : G) ⦃x : Name P⦄, x ∈ W → g • x ∈ W)
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    {n} (φ : Formula (n+1)) (ρ : Fin n → Name P) (x : Name P) (g : G) :
    g • separationName W φ ρ x = separationName W φ (actEnv g ρ) (g • x) := by
  apply Name.eq_iff_entries.mpr
  rw [Name.entries_smul]
  ext ⟨p, a⟩
  constructor
  · rintro ⟨⟨q, b⟩, hb, h⟩
    cases h
    obtain ⟨r, hr, hqr, hf⟩ := (mem_entries_separationName W φ ρ).mp hb
    apply (mem_entries_separationName W φ (actEnv g ρ)).mpr
    refine ⟨g • r, ?_, (ord g _ _).mpr hqr, ?_⟩
    · rw [Name.entries_smul]
      exact ⟨(r, b), hr, rfl⟩
    · simpa only [actEnv_cons] using (symmetry W invariant ord φ g q (Fin.cons b ρ)).mpr hf
  · intro h
    obtain ⟨r, hr, hpr, hf⟩ := (mem_entries_separationName W φ (actEnv g ρ)).mp h
    rw [Name.entries_smul] at hr
    obtain ⟨⟨s, b⟩, hb, he⟩ := hr
    have hsr : g • s = r := congrArg Prod.fst he
    have hba : g • b = a := congrArg Prod.snd he
    have hp : g • (g⁻¹ • p) = p := smul_inv_smul g p
    have hps : g⁻¹ • p ≤ s := (ord g _ _).mp (by simpa only [hp, hsr] using hpr)
    have hfa : Forces W φ (g • (g⁻¹ • p)) (actEnv g (Fin.cons b ρ)) := by
      simpa only [hp, actEnv_cons, hba] using hf
    have hfb := (symmetry W invariant ord φ g (g⁻¹ • p) (Fin.cons b ρ)).mp hfa
    exact ⟨(g⁻¹ • p, b), (mem_entries_separationName W φ ρ).mpr ⟨s, hb, hps, hfb⟩,
      Prod.ext hp hba⟩

omit [Preorder P] in
/-- A finite tuple of hereditarily symmetric names has one uniform support
in a decreasing sequence of support subgroups. -/
private theorem eventually_fixes_env {H : ℕ → Subgroup G} (hH : Antitone H)
    {n} (ρ : Fin n → Name P) (hρ : ∀ i, Name.HS (Generated H) (ρ i)) :
    ∃ j, ∀ g ∈ H j, actEnv g ρ = ρ := by
  choose J hJ using fun i ↦ symmetric_iff.mp ((Name.hs_iff _ _).mp (hρ i)).1
  refine ⟨Finset.univ.sup J, ?_⟩
  intro g hg
  funext i
  exact hJ i g (hH (Finset.le_sup (Finset.mem_univ i)) hg)

/-- The constructed separation name inherits a finite common support of the
original and all parameters, and inherits its children's hereditary symmetry. -/
theorem separationName_hs (V : GroundArena P) (H : ℕ → Subgroup G) (hH : Antitone H)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    {n} (φ : Formula (n+1)) (ρ : Fin n → Name P)
    (hρ : EnvIn (admittedHS V (Generated H)) ρ)
    {x : Name P} (hx : x ∈ admittedHS V (Generated H)) :
    Name.HS (Generated H) (separationName (admittedHS V (Generated H)) φ ρ x) := by
  obtain ⟨i, hi⟩ := symmetric_iff.mp ((Name.hs_iff _ _).mp hx.2).1
  obtain ⟨j, hj⟩ := eventually_fixes_env hH ρ (fun k ↦ (hρ k).2)
  refine (Name.hs_iff _ _).mpr ⟨symmetric_iff.mpr ⟨max i j, ?_⟩, ?_⟩
  · intro g hg
    have hgi : g • x = x := hi g (hH (Nat.le_max_left _ _) hg)
    have hgj : actEnv g ρ = ρ := hj g (hH (Nat.le_max_right _ _) hg)
    have inv : ∀ (h : G) ⦃a : Name P⦄,
        a ∈ admittedHS V (Generated H) → h • a ∈ admittedHS V (Generated H) := by
      intro h a ha
      exact (admittedHS_generated_smul_iff V H normal groundAction h a).mpr ha
    rw [separationName_smul _ inv ord, hgi, hgj]
  · intro a ha
    exact ((Name.hs_iff _ _).mp hx.2).2 a (separationName_child _ _ _ ha)

/-- The exact ground-code closure needed by formula Separation. This is a
syntactic root operation independent of generic filters and truth in W. -/
def GroundSeparation (V : GroundArena P) (S : Set (Subgroup G)) : Prop :=
  ∀ {n} (φ : Formula (n+1)) (ρ : Fin n → Name P) (x : Name P),
    EnvIn (admittedHS V S) ρ → x ∈ admittedHS V S →
    V.admits (separationName (admittedHS V S) φ ρ x)

theorem separationName_admittedHS (V : GroundArena P) (H : ℕ → Subgroup G) (hH : Antitone H)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    {n} (φ : Formula (n+1)) (ρ : Fin n → Name P)
    (hρ : EnvIn (admittedHS V (Generated H)) ρ)
    {x : Name P} (hx : x ∈ admittedHS V (Generated H)) :
    separationName (admittedHS V (Generated H)) φ ρ x ∈ admittedHS V (Generated H) :=
  ⟨groundSep φ ρ x hρ hx, separationName_hs V H hH normal groundAction ord φ ρ hρ hx⟩

/-- All formula instances of internal Separation in W, with the resulting
set witnessed by the actual name and support construction above. -/
theorem separation_internal (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    (generic : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    {n} (φ : Formula (n+1)) (σ : Fin n → WType V (Generated H) F)
    (b : WType V (Generated H) F) :
    ∃ z : WType V (Generated H) F, ∀ a : WType V (Generated H) F,
      WMem a z ↔ WMem a b ∧ SatW V (Generated H) F φ (Fin.cons a σ) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_realizeEnv V (Generated H) F σ
  obtain ⟨x, hx, hval⟩ := (inW_iff_image V (Generated H) F _).mp b.2
  let W := admittedHS V (Generated H)
  let y := separationName W φ ρ x
  have hy : y ∈ W := separationName_admittedHS V H hH normal groundAction ord groundSep φ ρ hρ hx
  refine ⟨⟨Name.val F y, (inW_iff_image V (Generated H) F _).mpr ⟨y, hy, rfl⟩⟩, ?_⟩
  intro a
  have hh := val_separationName_iff W F generic (fun _ _ hx hy ↦ admittedHS_child hx hy) φ ρ hρ hx a.1
  rw [hval, admittedHS_values] at hh
  have he : (fun i ↦ ((Fin.cons a (realizeEnv V (Generated H) F ρ hρ) :
      Fin (n+1) → WType V (Generated H) F) i).1) =
      Fin.cons a.1 (Name.val F ∘ ρ) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
      rfl
  simpa only [WMem, SatW, he] using hh

/-- Normalize an intersection against the condition-strengthened immediate
subnames of x. This form is useful in the Power Set construction. -/
theorem intersection_name_normalized (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    (generic : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    {x y : Name P} (hx : x ∈ admittedHS V (Generated H)) (hy : y ∈ admittedHS V (Generated H)) :
    ∃ z ∈ admittedHS V (Generated H),
      Name.val F z = Name.val F x ∩ Name.val F y ∧
      ∀ p a, (p, a) ∈ Name.entries z → ∃ q, (q, a) ∈ Name.entries x ∧ p ≤ q := by
  let W := admittedHS V (Generated H)
  let ρ : Fin 1 → Name P := fun _ ↦ y
  let φ : Formula (1+1) := .member 0 1
  have hρ : EnvIn W ρ := fun _ ↦ hy
  let z := separationName W φ ρ x
  refine ⟨z, separationName_admittedHS V H hH normal groundAction ord groundSep φ ρ hρ hx, ?_, ?_⟩
  · apply ZFSet.ext
    intro a
    rw [ZFSet.mem_inter]
    exact val_separationName_iff W F generic (fun _ _ hx hy ↦ admittedHS_child hx hy) φ ρ hρ hx a
  · intro p a h
    obtain ⟨q, hq, hle, _⟩ := (mem_entries_separationName W φ ρ).mp h
    exact ⟨q, hq, hle⟩

#print axioms mem_entries_separationName
#print axioms val_separationName_iff
#print axioms separationName_hs
#print axioms separation_internal
#print axioms intersection_name_normalized

end KYGroundModel
