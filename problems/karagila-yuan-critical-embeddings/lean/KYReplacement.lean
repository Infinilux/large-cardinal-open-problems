import KYSeparation
import Mathlib.Data.Set.Lattice.Image

/-! Collection to Replacement in the interpreted ground-admitted W.

A small collection of admitted names giving forcing witnesses is closed
under a common support subgroup. The image name is then made from its
condition/name pairs. Ground admission of that particular image name is
stated explicitly; ambient smallness does not assert ground membership. -/

namespace KYGroundModel

open KYForcingNames
open KYForcingNames.Atomic (GenericOver)
open KYForcingNames.FirstOrder
open scoped Classical

universe u v
variable {P : Type u} [Preorder P]

/-- Context for a binary formula: output name, input name, fixed parameters. -/
def binaryEnv {A : Type*} {n : ℕ} (a b : A) (ρ : Fin n → A) : Fin (n+2) → A :=
  Fin.cons b (Fin.cons a ρ)

/-- A collection suffices if it contains a forcing witness at every
condition which already forces some witness on an eligible domain child. -/
def WitnessCollection (W B : Set (Name P)) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → Name P) (x : Name P) : Prop :=
  ∀ r a, (r, a) ∈ Name.entries x → ∀ p ≤ r,
    (∃ b ∈ W, Forces W φ p (binaryEnv a b ρ)) →
      ∃ b ∈ B, Forces W φ p (binaryEnv a b ρ)

theorem WitnessCollection.mono {W B C : Set (Name P)} {n : ℕ} {φ : Formula (n+2)}
    {ρ : Fin n → Name P} {x : Name P}
    (h : WitnessCollection W B φ ρ x) (hBC : B ⊆ C) :
    WitnessCollection W C φ ρ x := by
  intro r a ha p hp he
  obtain ⟨b, hb, hf⟩ := h r a ha p hp he
  exact ⟨b, hBC hb, hf⟩

/-- The set of root branches of the image name. -/
def imageEntries (W B : Set (Name P)) {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → Name P) (x : Name P) : Set (P × Name P) :=
  {z | z.2 ∈ B ∧ ∃ r a, (r, a) ∈ Name.entries x ∧ z.1 ≤ r ∧ Forces W φ z.1 (binaryEnv a z.2 ρ)}

instance small_imageEntries (W B : Set (Name P)) [Small.{u} B] {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → Name P) (x : Name P) : Small.{u} (imageEntries W B φ ρ x) := by
  refine small_of_injective (f := fun z : imageEntries W B φ ρ x ↦
    (z.1.1, (⟨z.1.2, z.2.1⟩ : B))) ?_
  intro a b h
  apply Subtype.ext
  exact Prod.ext (congrArg (Prod.fst : P × B → P) h) (congrArg (fun z : P × B ↦ z.2.1) h)

noncomputable def imageName (W B : Set (Name P)) [Small.{u} B] {n : ℕ} (φ : Formula (n+2))
    (ρ : Fin n → Name P) (x : Name P) : Name P :=
  Name.ofEntries (imageEntries W B φ ρ x)

@[simp] theorem entries_imageName (W B : Set (Name P)) [Small.{u} B] {n : ℕ}
    (φ : Formula (n+2)) (ρ : Fin n → Name P) (x : Name P) :
    Name.entries (imageName W B φ ρ x) = imageEntries W B φ ρ x :=
  Name.entries_ofEntries _

omit [Preorder P] in
private theorem envIn_binary {W : Set (Name P)} {n} {a b : Name P}
    {ρ : Fin n → Name P} (ha : a ∈ W) (hb : b ∈ W) (hρ : EnvIn W ρ) :
    EnvIn W (binaryEnv a b ρ) :=
  envIn_cons hb (envIn_cons ha hρ)

omit [Preorder P] in
private theorem val_binaryEnv (F : Set P) {n} (a b : Name P) (ρ : Fin n → Name P) :
    Name.val F ∘ binaryEnv a b ρ = binaryEnv (Name.val F a) (Name.val F b) (Name.val F ∘ ρ) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [binaryEnv, Function.comp_apply, Fin.cons_zero]
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [binaryEnv, Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
    · simp only [binaryEnv, Function.comp_apply, Fin.cons_succ]

/-- Exact valuation of the collection image: only related values occur,
and each input with a W-value witness has a related image element. -/
theorem val_image_sound_cover (W B : Set (Name P)) [Small.{u} B] (hBW : B ⊆ W) (F : Set P)
    (generic : GenericOver (FirstOrder.obligations W W) F)
    (closed : ∀ ⦃x y⦄, x ∈ W → Name.Child y x → y ∈ W)
    {n} (φ : Formula (n+2)) (ρ : Fin n → Name P) (hρ : EnvIn W ρ)
    {x : Name P} (hx : x ∈ W) (collection : WitnessCollection W B φ ρ x) :
    (∀ b ∈ Name.val F (imageName W B φ ρ x),
      ∃ a ∈ Name.val F x, Sat (values W F) φ (binaryEnv a b (Name.val F ∘ ρ))) ∧
    (∀ a ∈ Name.val F x,
      (∃ b ∈ values W F, Sat (values W F) φ (binaryEnv a b (Name.val F ∘ ρ))) →
      ∃ b ∈ Name.val F (imageName W B φ ρ x),
        Sat (values W F) φ (binaryEnv a b (Name.val F ∘ ρ))) := by
  constructor
  · intro b hb
    obtain ⟨p, hp, b', hpB, rfl⟩ := (Name.mem_val_iff F _ _).mp hb
    rw [entries_imageName] at hpB
    obtain ⟨hbB, r, a, hra, hpr, hf⟩ := hpB
    have ha := closed hx ⟨r, hra⟩
    have hE := envIn_binary ha (hBW hbB) hρ
    have ht := (truth_childClosed W F generic closed φ _ hE).mp ⟨p, hp, hf⟩
    rw [val_binaryEnv] at ht
    exact ⟨Name.val F a, (Name.mem_val_iff F _ _).mpr ⟨r, generic.up hp hpr, a, hra, rfl⟩, ht⟩
  · intro a ha hbe
    obtain ⟨r, hr, a', hra, rfl⟩ := (Name.mem_val_iff F _ _).mp ha
    obtain ⟨b, ⟨b', hb', rfl⟩, ht⟩ := hbe
    have ha' := closed hx ⟨r, hra⟩
    rw [← val_binaryEnv F a' b' ρ] at ht
    obtain ⟨p, hp, hf⟩ := (truth_childClosed W F generic closed φ _ (envIn_binary ha' hb' hρ)).mpr ht
    obtain ⟨q, hq, hqp, hqr⟩ := generic.directed hp hr
    obtain ⟨b'', hbB, hf'⟩ := collection r a' hra q hqr ⟨b', hb', forces_mono W φ hqp _ hf⟩
    have him : Name.val F b'' ∈ Name.val F (imageName W B φ ρ x) :=
      (Name.mem_val_iff F _ _).mpr
        ⟨q, hq, b'', (entries_imageName W B φ ρ x).symm ▸
          (show (q, b'') ∈ imageEntries W B φ ρ x from ⟨hbB, r, a', hra, hqr, hf'⟩), rfl⟩
    have ht' := (truth_childClosed W F generic closed φ _
      (envIn_binary ha' (hBW hbB) hρ)).mp ⟨q, hq, hf'⟩
    rw [val_binaryEnv] at ht'
    exact ⟨Name.val F b'', him, ht'⟩

variable {G : Type v} [Group G] [MulAction G P]

/-- Close a pool under translation by a subgroup, keeping it small when
both the pool and the subgroup are small in the name universe. -/
def orbitPool (K : Subgroup G) (B : Set (Name P)) : Set (Name P) :=
  ⋃ h : K, ((h : G) • ·) '' B

instance small_orbitPool (K : Subgroup G) [Small.{u} K] (B : Set (Name P)) [Small.{u} B] :
    Small.{u} (orbitPool K B) := by
  unfold orbitPool
  infer_instance

omit [Preorder P] in
theorem subset_orbitPool (K : Subgroup G) (B : Set (Name P)) : B ⊆ orbitPool K B := by
  intro b hb
  exact Set.mem_iUnion.mpr ⟨1, b, hb, by simp⟩

omit [Preorder P] in
theorem orbitPool_subset (K : Subgroup G) {B W : Set (Name P)} (hB : B ⊆ W)
    (invariant : ∀ (g : G) ⦃x : Name P⦄, x ∈ W → g • x ∈ W) :
    orbitPool K B ⊆ W := by
  intro a ha
  obtain ⟨g, b, hb, rfl⟩ := Set.mem_iUnion.mp ha
  exact invariant g (hB hb)

omit [Preorder P] in
theorem smul_mem_orbitPool_iff (K : Subgroup G) (B : Set (Name P)) (g : K) (a : Name P) :
    (g : G) • a ∈ orbitPool K B ↔ a ∈ orbitPool K B := by
  constructor
  · intro ha
    obtain ⟨h, b, hb, he⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_iUnion.mpr ⟨g⁻¹ * h, b, hb, ?_⟩
    change (h : G) • b = (g : G) • a at he
    change (((g⁻¹ * h : K) : G) • b) = a
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, he, inv_smul_smul]
  · intro ha
    obtain ⟨h, b, hb, rfl⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_iUnion.mpr ⟨g * h, b, hb, ?_⟩
    change (((g * h : K) : G) • b) = (g : G) • ((h : G) • b)
    rw [Subgroup.coe_mul, mul_smul]

omit [Preorder P] in
private theorem actEnv_binary (g : G) {n} (a b : Name P) (ρ : Fin n → Name P) :
    actEnv g (binaryEnv a b ρ) = binaryEnv (g • a) (g • b) (actEnv g ρ) := by
  simp only [binaryEnv, actEnv_cons]

omit [Preorder P] in
private theorem smul_entry_iff (g : G) (p : P) (a x : Name P) :
    (g • p, g • a) ∈ Name.entries (g • x) ↔ (p, a) ∈ Name.entries x := by
  rw [Name.entries_smul]
  constructor
  · rintro ⟨⟨r, b⟩, hb, h⟩
    have h₁ : r = p := by
      simpa only [inv_smul_smul] using congrArg (fun x : P × Name P ↦ g⁻¹ • x.1) h
    have h₂ : b = a := by
      simpa only [inv_smul_smul] using congrArg (fun x : P × Name P ↦ g⁻¹ • x.2) h
    exact h₁ ▸ h₂ ▸ hb
  · intro h
    exact ⟨(p, a), h, rfl⟩

/-- The image of the orbit-closed pool has the predicted uniform support. -/
theorem imageName_hs_orbit (V : GroundArena P) (H : ℕ → Subgroup G)
    (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (m : ℕ) [Small.{u} (H m)] (B : Set (Name P)) [Small.{u} B]
    (hB : B ⊆ admittedHS V (Generated H))
    {n} (φ : Formula (n+2)) (ρ : Fin n → Name P) (x : Name P)
    (hx : ∀ g ∈ H m, g • x = x) (hρ : ∀ g ∈ H m, actEnv g ρ = ρ) :
    Name.HS (Generated H) (imageName (admittedHS V (Generated H)) (orbitPool (H m) B) φ ρ x) := by
  let W := admittedHS V (Generated H)
  let C := orbitPool (H m) B
  have hW : ∀ (g : G) ⦃a : Name P⦄, a ∈ W → g • a ∈ W := by
    intro g a ha
    exact (admittedHS_generated_smul_iff V H normal groundAction g a).mpr ha
  have hC : C ⊆ W := orbitPool_subset (H m) hB hW
  refine (Name.hs_iff _ _).mpr ⟨symmetric_iff.mpr ⟨m, ?_⟩, ?_⟩
  · intro g hg
    have hm (p : P) (b : Name P) :
        (g • p, g • b) ∈ imageEntries W C φ ρ x ↔ (p, b) ∈ imageEntries W C φ ρ x := by
      have horb := smul_mem_orbitPool_iff (H m) B ⟨g, hg⟩ b
      constructor
      · rintro ⟨hb, r, a, hra, hpr, hf⟩
        have hq : g • (g⁻¹ • r) = r := smul_inv_smul g r
        have ha : g • (g⁻¹ • a) = a := smul_inv_smul g a
        have hEntry := smul_entry_iff g (g⁻¹ • r) (g⁻¹ • a) x
        rw [hq, ha, hx g hg] at hEntry
        have hf' : Forces W φ (g • p) (actEnv g (binaryEnv (g⁻¹ • a) b ρ)) := by
          simpa only [actEnv_binary, ha, hρ g hg] using hf
        exact ⟨horb.mp hb, g⁻¹ • r, g⁻¹ • a, hEntry.mp hra,
          (ord g _ _).mp (by simpa only [hq] using hpr),
          (symmetry W hW ord φ g p _).mp hf'⟩
      · rintro ⟨hb, r, a, hra, hpr, hf⟩
        have hEntry := smul_entry_iff g r a x
        rw [hx g hg] at hEntry
        refine ⟨horb.mpr hb, g • r, g • a, hEntry.mpr hra, (ord g _ _).mpr hpr, ?_⟩
        simpa only [actEnv_binary, hρ g hg] using (symmetry W hW ord φ g p _).mpr hf
    apply Name.eq_iff_entries.mpr
    rw [Name.entries_smul, entries_imageName]
    ext ⟨p, b⟩
    constructor
    · rintro ⟨⟨q, a⟩, ha, h⟩
      cases h
      exact (hm q a).mpr ha
    · intro h
      refine ⟨(g⁻¹ • p, g⁻¹ • b), ?_, Prod.ext (smul_inv_smul g p) (smul_inv_smul g b)⟩
      exact (hm _ _).mp (by simpa only [smul_inv_smul] using h)
  · rintro a ⟨p, ha⟩
    rw [entries_imageName] at ha
    exact (hC (show a ∈ C from ha.1)).2

/-- The ambient metatheory can collect a small pool by choosing one
witness per eligible immediate child and condition. This proves no
admission of that pool or any name assembled from it in the ground. -/
theorem exists_small_witnessCollection (W : Set (Name P))
    {n} (φ : Formula (n+2)) (ρ : Fin n → Name P) (x : Name P) :
    ∃ B : Set (Name P), Small.{u} B ∧ B ⊆ W ∧ WitnessCollection W B φ ρ x := by
  let I : Set (P × (P × Name P)) :=
    {z | z.2 ∈ Name.entries x ∧ z.1 ≤ z.2.1 ∧
      ∃ b ∈ W, Forces W φ z.1 (binaryEnv z.2.2 b ρ)}
  have hSmall : Small.{u} I := by
    refine small_of_injective (f := fun z : I ↦ (z.1.1, (⟨z.1.2, z.2.1⟩ : Name.entries x))) ?_
    intro a b h
    apply Subtype.ext
    exact Prod.ext (congrArg (Prod.fst : P × Name.entries x → P) h)
      (congrArg (fun z : P × Name.entries x ↦ z.2.1) h)
  let select (z : I) : Name P := z.2.2.2.choose
  let B := Set.range select
  refine ⟨B, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact z.2.2.2.choose_spec.1
  · intro r a ha p hp h
    let i : I := ⟨(p, (r, a)), ha, hp, h⟩
    exact ⟨select i, ⟨i, rfl⟩, i.2.2.2.choose_spec.2⟩

/-- Collection yields a Replacement instance. A single finite common
support is selected for the domain and parameters; its orbit closure
protects the image name without requiring individually chosen witnesses
to have uniform support. The ground hypothesis specifically admits the
syntactically constructed image name for each possible common support. -/
theorem replacement_from_collection (V : GroundArena P) (H : ℕ → Subgroup G) [Small.{u} G]
    (F : Set P) (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (generic : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    {n} (φ : Formula (n+2)) (ρ : Fin n → Name P) (x : Name P)
    (hρ : EnvIn (admittedHS V (Generated H)) ρ)
    (hx : x ∈ admittedHS V (Generated H))
    (B : Set (Name P)) [Small.{u} B] (hB : B ⊆ admittedHS V (Generated H))
    (collection : WitnessCollection (admittedHS V (Generated H)) B φ ρ x)
    (imageGround : ∀ m : ℕ, V.admits
      (imageName (admittedHS V (Generated H)) (orbitPool (H m) B) φ ρ x)) :
    let W := admittedHS V (Generated H)
    let R := fun (a b : ZFSet.{u}) ↦ Sat (values W F) φ (binaryEnv a b (Name.val F ∘ ρ))
    (∀ a ∈ Name.val F x, ∃ b ∈ values W F, R a b) →
    (∀ a ∈ Name.val F x, ∀ b ∈ values W F, ∀ c ∈ values W F, R a b → R a c → b = c) →
    ∃ z ∈ W, ∀ b ∈ values W F, b ∈ Name.val F z ↔ ∃ a ∈ Name.val F x, R a b := by
  let W := admittedHS V (Generated H)
  let R := fun (a b : ZFSet.{u}) ↦ Sat (values W F) φ (binaryEnv a b (Name.val F ∘ ρ))
  change (∀ a ∈ Name.val F x, ∃ b ∈ values W F, R a b) →
    (∀ a ∈ Name.val F x, ∀ b ∈ values W F, ∀ c ∈ values W F, R a b → R a c → b = c) →
    ∃ z ∈ W, ∀ b ∈ values W F, b ∈ Name.val F z ↔ ∃ a ∈ Name.val F x, R a b
  intro total single
  obtain ⟨k, hk⟩ := symmetric_iff.mp ((Name.hs_iff _ _).mp hx.2).1
  choose J hJ using fun i ↦ symmetric_iff.mp ((Name.hs_iff _ _).mp (hρ i).2).1
  let m := max k (Finset.univ.sup J)
  have hmx (g : G) (hg : g ∈ H m) : g • x = x :=
    hk g (hH (Nat.le_max_left k _) hg)
  have hmρ (g : G) (hg : g ∈ H m) : actEnv g ρ = ρ := by
    funext i
    have hj : J i ≤ Finset.univ.sup J := Finset.le_sup (Finset.mem_univ i)
    exact hJ i g (hH (hj.trans (Nat.le_max_right k _)) hg)
  let C := orbitPool (H m) B
  let z := imageName W C φ ρ x
  have hz : z ∈ W :=
    ⟨imageGround m, imageName_hs_orbit V H normal groundAction ord m B hB φ ρ x hmx hmρ⟩
  have hW : ∀ (g : G) ⦃a : Name P⦄, a ∈ W → g • a ∈ W := by
    intro g a ha
    exact (admittedHS_generated_smul_iff V H normal groundAction g a).mpr ha
  have hCW : C ⊆ W := orbitPool_subset (H m) hB hW
  have collC : WitnessCollection W C φ ρ x := collection.mono (subset_orbitPool (H m) B)
  obtain ⟨sound, cover⟩ := val_image_sound_cover W C hCW F generic
    (fun _ _ hx hy ↦ admittedHS_child hx hy) φ ρ hρ hx collC
  refine ⟨z, hz, fun b hb ↦ ⟨sound b, ?_⟩⟩
  rintro ⟨a, ha, hab⟩
  obtain ⟨c, hc, hac⟩ := cover a ha (total a ha)
  obtain ⟨p, _, y, hy, hval⟩ := (Name.mem_val_iff F z c).mp hc
  have hyW : y ∈ W := admittedHS_child hz ⟨p, hy⟩
  have hcW : c ∈ values W F := ⟨y, hyW, hval⟩
  exact (single a ha c hcW b hb hac hab) ▸ hc

omit [Preorder P] in
private theorem satW_binary_env (V : GroundArena P) (S : Set (Subgroup G)) (F : Set P)
    {n} (φ : Formula (n+2)) (ρ : Fin n → Name P) (hρ : EnvIn (admittedHS V S) ρ)
    (a b : WType V S F) :
    SatW V S F φ (binaryEnv a b (realizeEnv V S F ρ hρ)) ↔
    Sat (values (admittedHS V S) F) φ (binaryEnv a.1 b.1 (Name.val F ∘ ρ)) := by
  have he : (fun i ↦ ((binaryEnv a b (realizeEnv V S F ρ hρ) :
      Fin (n+2) → WType V S F) i).1) = binaryEnv a.1 b.1 (Name.val F ∘ ρ) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [binaryEnv, Fin.cons_zero]
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [binaryEnv, Fin.cons_succ, Fin.cons_zero]
      · simp only [binaryEnv, Fin.cons_succ]
        rfl
  rw [admittedHS_values]
  change Sat _ φ _ ↔ Sat _ φ _
  rw [he]

/-- The same Replacement scheme expressed directly with W objects and
satisfaction over W, not an ambient relation on all values. -/
theorem replacement_actualW (V : GroundArena P) (H : ℕ → Subgroup G) [Small.{u} G]
    (F : Set P) (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (generic : GenericOver
      (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    {n} (φ : Formula (n+2)) (ρ : Fin n → Name P) (x : Name P)
    (hρ : EnvIn (admittedHS V (Generated H)) ρ)
    (hx : x ∈ admittedHS V (Generated H))
    (B : Set (Name P)) [Small.{u} B] (hB : B ⊆ admittedHS V (Generated H))
    (collection : WitnessCollection (admittedHS V (Generated H)) B φ ρ x)
    (imageGround : ∀ m : ℕ, V.admits
      (imageName (admittedHS V (Generated H)) (orbitPool (H m) B) φ ρ x)) :
    let R := fun (a b : WType V (Generated H) F) ↦
      SatW V (Generated H) F φ (binaryEnv a b (realizeEnv V (Generated H) F ρ hρ))
    (∀ (a : WType V (Generated H) F), a.1 ∈ Name.val F x → ∃ b, R a b) →
    (∀ (a : WType V (Generated H) F), a.1 ∈ Name.val F x →
      ∀ b c, R a b → R a c → b = c) →
    ∃ z : WType V (Generated H) F, ∀ b : WType V (Generated H) F,
      WMem b z ↔ ∃ (a : WType V (Generated H) F), a.1 ∈ Name.val F x ∧ R a b := by
  let S := Generated H
  let W := admittedHS V S
  let R := fun (a b : WType V S F) ↦ SatW V S F φ (binaryEnv a b (realizeEnv V S F ρ hρ))
  let R' := fun (a b : ZFSet.{u}) ↦ Sat (values W F) φ (binaryEnv a b (Name.val F ∘ ρ))
  change (∀ (a : WType V S F), a.1 ∈ Name.val F x → ∃ b, R a b) →
    (∀ (a : WType V S F), a.1 ∈ Name.val F x → ∀ b c, R a b → R a c → b = c) →
    ∃ z : WType V S F, ∀ b : WType V S F,
      WMem b z ↔ ∃ (a : WType V S F), a.1 ∈ Name.val F x ∧ R a b
  intro total single
  have tr (a b : WType V S F) : R a b ↔ R' a.1 b.1 := satW_binary_env V S F φ ρ hρ a b
  have hxW : InW V S F (Name.val F x) := ⟨x, hx.1, hx.2, rfl⟩
  have htotal : ∀ a ∈ Name.val F x, ∃ b ∈ values W F, R' a b := by
    intro a ha
    let a' : WType V S F := ⟨a, transitive hxW ha⟩
    obtain ⟨b, hb⟩ := total a' ha
    exact ⟨b.1, (admittedHS_values V S F).symm ▸ b.2, (tr a' b).mp hb⟩
  have hsingle : ∀ a ∈ Name.val F x,
      ∀ b ∈ values W F, ∀ c ∈ values W F, R' a b → R' a c → b = c := by
    intro a ha b hb c hc hab hac
    let a' : WType V S F := ⟨a, transitive hxW ha⟩
    change b ∈ values (admittedHS V S) F at hb
    change c ∈ values (admittedHS V S) F at hc
    rw [admittedHS_values] at hb hc
    let b' : WType V S F := ⟨b, hb⟩
    let c' : WType V S F := ⟨c, hc⟩
    exact congrArg Subtype.val (single a' ha b' c' ((tr a' b').mpr hab) ((tr a' c').mpr hac))
  obtain ⟨z, hz, hr⟩ := replacement_from_collection V H F hH normal groundAction ord generic
    φ ρ x hρ hx B hB collection imageGround htotal hsingle
  refine ⟨⟨Name.val F z, ⟨z, hz.1, hz.2, rfl⟩⟩, ?_⟩
  intro b
  change b.1 ∈ Name.val F z ↔ _
  rw [hr b.1 (admittedHS_values V S F ▸ b.2)]
  constructor
  · rintro ⟨a, ha, hab⟩
    let a' : WType V S F := ⟨a, transitive hxW ha⟩
    exact ⟨a', ha, (tr a' b).mpr hab⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨a.1, ha, (tr a b).mp hab⟩

#print axioms val_image_sound_cover
#print axioms imageName_hs_orbit
#print axioms exists_small_witnessCollection
#print axioms replacement_from_collection
#print axioms replacement_actualW

end KYGroundModel
