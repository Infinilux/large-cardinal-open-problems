/-
Formalization of §2 of `problems/dense-menger-versus-scheepers/paper/DenseSubspaceIndependence.md`
in the repository Infinilux/xiaoti-kuangzuo: the ZFC three-way equivalence

  (a) some space has a dense Menger subspace but no dense Scheepers subspace;
  (b) some Menger space is not Scheepers;
  (c) some Menger space has no dense Scheepers subspace,

via the Alexandroff duplicate `D(X) = X × {0,1}` (here `X × Bool`, `true` = upper
copy, `false` = lower copy), in which upper points are isolated and a basic
neighbourhood of a lower point `(x, false)` contains
`(U × {0,1}) \ F` for `U` open in `X` containing `x` and `F` a finite set of
upper points.  The topology is defined directly by that neighbourhood
condition, which is all the two lemmas use; no separation axiom is assumed.

Scope: only §2 (the ZFC equivalence).  The CH construction of §3 and the
`𝔲 < 𝔤` consistency direction of §4 (which cites published theorems) are not
formalized.  Definitions of Menger and Scheepers are exactly the source's.
-/
import Mathlib.Topology.Basic
import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Countable

open Set

namespace DenseMengerScheepers

/-- Menger property, as in the source: from each of a sequence of open covers
choose finitely many members so that altogether they cover the space. -/
def IsMenger (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X),
    (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) →
    ∃ 𝒱 : ℕ → Finset (Set X),
      (∀ n, ↑(𝒱 n) ⊆ 𝒰 n) ∧ ⋃ n, ⋃₀ (𝒱 n : Set (Set X)) = univ

/-- Scheepers property, as in the source: the finite selections can be made so
that every finite subset of the space is contained in one selected union. -/
def IsScheepers (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X),
    (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) →
    ∃ 𝒱 : ℕ → Finset (Set X),
      (∀ n, ↑(𝒱 n) ⊆ 𝒰 n) ∧ ∀ K : Finset X, ∃ n, (K : Set X) ⊆ ⋃₀ (𝒱 n : Set (Set X))

/-- The space has a dense Menger subspace (with the subspace topology). -/
def HasDenseMengerSubspace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ Y : Set X, Dense Y ∧ IsMenger Y

/-- The space has a dense Scheepers subspace (with the subspace topology). -/
def HasDenseScheepersSubspace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ Y : Set X, Dense Y ∧ IsScheepers Y

/-- Statement (a) of the theorem. -/
def StatementA : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    HasDenseMengerSubspace X ∧ ¬ HasDenseScheepersSubspace X

/-- Statement (b) of the theorem. -/
def StatementB : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsMenger X ∧ ¬ IsScheepers X

/-- Statement (c) of the theorem. -/
def StatementC : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    IsMenger X ∧ ¬ HasDenseScheepersSubspace X

/-- Pulling a sequence of open covers back along a continuous map, and turning
finite selections from the pullbacks into finite selections from the original
covers.  Shared by the two preservation lemmas below. -/
private theorem exists_selections_of_continuous {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] {f : Y → X} (hf : Continuous f)
    (𝒰 : ℕ → Set (Set X))
    (h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ)
    (𝒱' : ℕ → Finset (Set Y))
    (h𝒱' : ∀ n, ↑(𝒱' n) ⊆ (fun U => f ⁻¹' U) '' 𝒰 n) :
    ∃ 𝒱 : ℕ → Finset (Set X), (∀ n, ↑(𝒱 n) ⊆ 𝒰 n) ∧
      ∀ n, ∀ V ∈ 𝒱' n, ∃ U ∈ 𝒱 n, f ⁻¹' U = V := by
  have hchoice : ∀ n, ∀ V ∈ 𝒱' n, ∃ U ∈ 𝒰 n, f ⁻¹' U = V := by
    intro n V hV
    obtain ⟨U, hU, hVU⟩ := h𝒱' n hV
    exact ⟨U, hU, hVU⟩
  choose! Uof hUof using hchoice
  refine ⟨fun n => (𝒱' n).image (Uof n), fun n U hU => ?_, fun n V hV => ?_⟩
  · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
    exact (hUof n V hV).1
  · exact ⟨Uof n V, Finset.mem_image.mpr ⟨V, hV, rfl⟩, (hUof n V hV).2⟩

/-- The pullback of a sequence of open covers along a continuous surjection is
again a sequence of open covers. -/
private theorem pullback_covers {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} (hf : Continuous f) (hsurj : Function.Surjective f)
    (𝒰 : ℕ → Set (Set X))
    (h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) :
    ∀ n, (∀ U ∈ (fun U => f ⁻¹' U) '' 𝒰 n, IsOpen U) ∧
      ⋃₀ ((fun U => f ⁻¹' U) '' 𝒰 n) = univ := by
  intro n
  constructor
  · rintro _ ⟨U, hU, rfl⟩
    exact (h𝒰 n).1 U hU |>.preimage hf
  · apply eq_univ_of_forall
    intro y
    have : f y ∈ ⋃₀ 𝒰 n := by rw [(h𝒰 n).2]; trivial
    obtain ⟨U, hU, hfy⟩ := mem_sUnion.mp this
    exact mem_sUnion.mpr ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, hfy⟩

/-- The Menger property is preserved by continuous surjections. -/
theorem IsMenger.of_continuous_surjective {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] {f : Y → X} (hf : Continuous f)
    (hsurj : Function.Surjective f) (h : IsMenger Y) : IsMenger X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱'sub, h𝒱'cover⟩ := h _ (pullback_covers hf hsurj 𝒰 h𝒰)
  obtain ⟨𝒱, h𝒱sub, h𝒱rel⟩ := exists_selections_of_continuous hf 𝒰 h𝒰 𝒱' h𝒱'sub
  refine ⟨𝒱, h𝒱sub, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj x
  have hy : y ∈ ⋃ n, ⋃₀ (𝒱' n : Set (Set Y)) := by rw [h𝒱'cover]; trivial
  obtain ⟨n, hyn⟩ := mem_iUnion.mp hy
  obtain ⟨V, hV, hyV⟩ := mem_sUnion.mp hyn
  obtain ⟨U, hU, hUV⟩ := h𝒱rel n V (Finset.mem_coe.mp hV)
  exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨U, hU, by rw [← hUV] at hyV; exact hyV⟩⟩

/-- The Scheepers property is preserved by continuous surjections. -/
theorem IsScheepers.of_continuous_surjective {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] {f : Y → X} (hf : Continuous f)
    (hsurj : Function.Surjective f) (h : IsScheepers Y) : IsScheepers X := by
  letI : DecidableEq Y := Classical.decEq Y
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱'sub, h𝒱'fin⟩ := h _ (pullback_covers hf hsurj 𝒰 h𝒰)
  obtain ⟨𝒱, h𝒱sub, h𝒱rel⟩ := exists_selections_of_continuous hf 𝒰 h𝒰 𝒱' h𝒱'sub
  refine ⟨𝒱, h𝒱sub, fun K => ?_⟩
  -- Choose an antecedent of each point of `K`.
  have hchoice : ∀ x : X, ∃ y, f y = x := fun x => hsurj x
  choose g hg using hchoice
  obtain ⟨n, hn⟩ := h𝒱'fin (K.image g)
  refine ⟨n, fun x hx => ?_⟩
  have hgx : g x ∈ ⋃₀ (𝒱' n : Set (Set Y)) :=
    hn (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  obtain ⟨V, hV, hgV⟩ := mem_sUnion.mp hgx
  obtain ⟨U, hU, hUV⟩ := h𝒱rel n V (Finset.mem_coe.mp hV)
  refine mem_sUnion.mpr ⟨U, hU, ?_⟩
  rw [← hUV] at hgV
  rw [← hg x]
  exact hgV

/-- The Alexandroff-duplicate topology on `X × Bool`: upper points `(x, true)`
are isolated, and a set containing a lower point `(x, false)` must contain
`(U ×ˢ univ) \ (F ×ˢ {true})` for some open `U ∋ x` and finite `F`. -/
@[instance_reducible]
def dupTopology (X : Type) [TopologicalSpace X] : TopologicalSpace (X × Bool) where
  IsOpen W := ∀ x : X, (x, false) ∈ W → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ F : Finset X, ∀ y ∈ U, (y, false) ∈ W ∧ ((y, true) ∈ W ∨ y ∈ F)
  isOpen_univ := fun x _ => ⟨univ, isOpen_univ, trivial, ∅,
    fun y _ => ⟨trivial, Or.inl trivial⟩⟩
  isOpen_inter := by
    letI : DecidableEq X := Classical.decEq X
    rintro W₁ W₂ h₁ h₂ x ⟨hx₁, hx₂⟩
    obtain ⟨U₁, hU₁, hxU₁, F₁, hF₁⟩ := h₁ x hx₁
    obtain ⟨U₂, hU₂, hxU₂, F₂, hF₂⟩ := h₂ x hx₂
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩, F₁ ∪ F₂, fun y hy => ?_⟩
    obtain ⟨hy₁, hy₂⟩ := hy
    refine ⟨⟨(hF₁ y hy₁).1, (hF₂ y hy₂).1⟩, ?_⟩
    rcases (hF₁ y hy₁).2 with h | h
    · rcases (hF₂ y hy₂).2 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Finset.mem_union_right _ h')
    · exact Or.inr (Finset.mem_union_left _ h)
  isOpen_sUnion := by
    rintro 𝒮 h𝒮 x hx
    obtain ⟨W, hW𝒮, hxW⟩ := mem_sUnion.mp hx
    obtain ⟨U, hU, hxU, F, hF⟩ := h𝒮 W hW𝒮 x hxW
    exact ⟨U, hU, hxU, F, fun y hy =>
      ⟨mem_sUnion.mpr ⟨W, hW𝒮, (hF y hy).1⟩,
        (hF y hy).2.elim (fun h => Or.inl (mem_sUnion.mpr ⟨W, hW𝒮, h⟩)) Or.inr⟩⟩

/-- The projection from the duplicate is continuous. -/
theorem continuous_fst_dup {X : Type} [TopologicalSpace X] :
    @Continuous (X × Bool) X (dupTopology X) _ Prod.fst := by
  rw [continuous_def]
  intro U hU x hx
  exact ⟨U, hU, hx, ∅, fun y hy => ⟨hy, Or.inl hy⟩⟩

/-- Lemma 1 of the source: if `X` is Menger, so is its duplicate `D(X)`. -/
theorem isMenger_duplicate {X : Type} [TopologicalSpace X] (hX : IsMenger X) :
    @IsMenger (X × Bool) (dupTopology X) := by
  letI := dupTopology X
  letI : DecidableEq X := Classical.decEq X
  letI : DecidableEq (Set (X × Bool)) := Classical.decEq _
  intro 𝒲 h𝒲
  by_cases hne : Nonempty X
  · -- At each lower point `(x, false)` pick a member of `𝒲 (2n)` and a basic
    -- neighbourhood inside it.
    have key : ∀ n : ℕ, ∀ x : X, ∃ W ∈ 𝒲 (2 * n), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ F : Finset X, ∀ y ∈ U, (y, false) ∈ W ∧ ((y, true) ∈ W ∨ y ∈ F) := by
      intro n x
      have hx : (x, false) ∈ ⋃₀ 𝒲 (2 * n) := by rw [(h𝒲 (2 * n)).2]; trivial
      obtain ⟨W, hWmem, hxW⟩ := mem_sUnion.mp hx
      obtain ⟨U, hU, hxU, F, hF⟩ := (h𝒲 (2 * n)).1 W hWmem x hxW
      exact ⟨W, hWmem, U, hU, hxU, F, hF⟩
    choose! Wf hWf Uf hUfopen hUfmem Ff hFf using key
    -- Apply the Menger property of `X` to the covers `{Uf n x | x}`.
    obtain ⟨𝒱', h𝒱'sub, h𝒱'cover⟩ := hX (fun n => range (Uf n)) (fun n =>
      ⟨fun _ ⟨x, hx⟩ => hx ▸ hUfopen n x,
       eq_univ_of_forall fun x =>
         mem_sUnion.mpr ⟨Uf n x, ⟨x, rfl⟩, hUfmem n x⟩⟩)
    -- For each selected `U` remember an index `idx n U` with `Uf n (idx n U) = U`.
    have hidxchoice : ∀ n, ∀ U ∈ 𝒱' n, ∃ x, Uf n x = U := by
      intro n U hU
      obtain ⟨x, hx⟩ := h𝒱'sub n (Finset.mem_coe.mpr hU)
      exact ⟨x, hx⟩
    choose! idx hidx using hidxchoice
    -- Even selections: the corresponding members of `𝒲 (2n)`.
    set 𝒱even : ℕ → Finset (Set (X × Bool)) :=
      fun n => (𝒱' n).image (fun U => Wf n (idx n U)) with h𝒱even
    -- Upper points missed by the even selections form a countable set: each
    -- missed `(y, true)` has `y` in one of the finitely many exceptional sets.
    set Missed : Set X := {y | (y, true) ∉ ⋃ n, ⋃₀ (𝒱even n : Set (Set (X × Bool)))} with hMissed
    have hMissed_sub : Missed ⊆
        ⋃ n, ↑((𝒱' n).biUnion (fun U => Ff n (idx n U))) := by
      intro y hy
      have hycover : y ∈ ⋃ n, ⋃₀ (𝒱' n : Set (Set X)) := by rw [h𝒱'cover]; trivial
      obtain ⟨n, hyn⟩ := mem_iUnion.mp hycover
      obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp hyn
      have hU' : U ∈ 𝒱' n := Finset.mem_coe.mp hU
      have hyUf : y ∈ Uf n (idx n U) := by rw [hidx n U hU']; exact hyU
      rcases (hFf n (idx n U) y hyUf).2 with h | h
      · exact absurd (mem_iUnion.mpr ⟨n, mem_sUnion.mpr
          ⟨Wf n (idx n U),
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨U, hU', rfl⟩), h⟩⟩) hy
      · exact mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨U, hU', h⟩)⟩
    have hMissed_count : Missed.Countable :=
      (countable_iUnion fun n => Finset.countable_toSet _).mono hMissed_sub
    -- Enumerate the missed points and cover them with the odd-indexed covers.
    obtain ⟨f, hf⟩ : ∃ f : ℕ → X, Missed ⊆ range f := by
      rcases Missed.eq_empty_or_nonempty with h | h
      · obtain ⟨x₀⟩ := hne
        exact ⟨fun _ => x₀, by rw [h]; exact empty_subset _⟩
      · obtain ⟨g, hg⟩ := hMissed_count.exists_surjective h
        refine ⟨fun n => (g n).1, fun y hy => ?_⟩
        obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
        exact ⟨n, by show (g n : X) = y; rw [hn]⟩
    have hoddchoice : ∀ n : ℕ, ∃ W ∈ 𝒲 (2 * n + 1), (f n, true) ∈ W := by
      intro n
      have hx : (f n, true) ∈ ⋃₀ 𝒲 (2 * n + 1) := by
        rw [(h𝒲 (2 * n + 1)).2]; trivial
      obtain ⟨W, hWmem, hxW⟩ := mem_sUnion.mp hx
      exact ⟨W, hWmem, hxW⟩
    choose! Wodd hWoddmem hWodd using hoddchoice
    -- Combine even and odd selections.
    set 𝒱 : ℕ → Finset (Set (X × Bool)) :=
      fun m => if m % 2 = 0 then 𝒱even (m / 2) else {Wodd (m / 2)} with h𝒱def
    have h𝒱_apply : ∀ m, 𝒱 m =
        if m % 2 = 0 then 𝒱even (m / 2) else {Wodd (m / 2)} := fun m => rfl
    refine ⟨𝒱, ?_, ?_⟩
    · intro m
      rw [h𝒱_apply m]
      by_cases hm : m % 2 = 0
      · have hm2 : m = 2 * (m / 2) := by omega
        conv_rhs => rw [hm2]
        rw [if_pos hm]
        intro W hW
        obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
        exact hWf (m / 2) (idx (m / 2) U)
      · have hm2 : m = 2 * (m / 2) + 1 := by omega
        conv_rhs => rw [hm2]
        rw [if_neg hm]
        intro W hW
        rw [Finset.mem_coe, Finset.mem_singleton] at hW
        rw [hW]
        exact hWoddmem (m / 2)
    · apply eq_univ_of_forall
      rintro ⟨y, b⟩
      cases b with
      | false =>
        have hycover : y ∈ ⋃ n, ⋃₀ (𝒱' n : Set (Set X)) := by rw [h𝒱'cover]; trivial
        obtain ⟨n, hyn⟩ := mem_iUnion.mp hycover
        obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp hyn
        have hU' : U ∈ 𝒱' n := Finset.mem_coe.mp hU
        have hyUf : y ∈ Uf n (idx n U) := by rw [hidx n U hU']; exact hyU
        refine mem_iUnion.mpr ⟨2 * n, ?_⟩
        rw [h𝒱_apply, if_pos (by omega : (2 * n) % 2 = 0), Nat.mul_div_cancel_left n (by omega : 0 < 2)]
        exact mem_sUnion.mpr ⟨Wf n (idx n U),
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨U, hU', rfl⟩),
          (hFf n (idx n U) y hyUf).1⟩
      | true =>
        by_cases hy : y ∈ Missed
        · obtain ⟨n, hn⟩ := hf hy
          refine mem_iUnion.mpr ⟨2 * n + 1, ?_⟩
          rw [h𝒱_apply, if_neg (by omega : ¬ (2 * n + 1) % 2 = 0),
            show (2 * n + 1) / 2 = n by omega]
          exact mem_sUnion.mpr ⟨Wodd n, Finset.mem_coe.mpr (Finset.mem_singleton_self _),
            hn ▸ hWodd n⟩
        · -- Already covered by an even selection.
          have hycov : (y, true) ∈ ⋃ n, ⋃₀ (𝒱even n : Set (Set (X × Bool))) := by
            by_contra h
            exact hy h
          obtain ⟨n, hyn⟩ := mem_iUnion.mp hycov
          refine mem_iUnion.mpr ⟨2 * n, ?_⟩
          rw [h𝒱_apply, if_pos (by omega : (2 * n) % 2 = 0), Nat.mul_div_cancel_left n (by omega : 0 < 2)]
          exact hyn
  · -- `X` is empty, so the duplicate is empty.
    exact ⟨fun _ => ∅, fun _ => by simp, eq_univ_of_forall
      fun ⟨x, _⟩ => (hne ⟨x⟩).elim⟩

/-- Lemma 2 of the source: if `X` is not Scheepers, then `D(X)` has no dense
Scheepers subspace.  Every dense subspace contains the whole upper copy, so the
projection restricts to a continuous surjection onto `X`. -/
theorem no_dense_scheepers_duplicate {X : Type} [TopologicalSpace X]
    (hX : ¬ IsScheepers X) :
    ¬ @HasDenseScheepersSubspace (X × Bool) (dupTopology X) := by
  letI := dupTopology X
  rintro ⟨Y, hYdense, hYsch⟩
  apply hX
  have hupper : ∀ x : X, (x, true) ∈ Y := by
    intro x
    have hopen : IsOpen ({(x, true)} : Set (X × Bool)) := by
      intro y hy
      rw [mem_singleton_iff] at hy
      have : (false : Bool) = true := congrArg Prod.snd hy
      cases this
    obtain ⟨z, hzsing, hzY⟩ :=
      hYdense.inter_open_nonempty {(x, true)} hopen ⟨(x, true), rfl⟩
    rw [mem_singleton_iff] at hzsing
    rw [← hzsing]
    exact hzY
  exact IsScheepers.of_continuous_surjective
    (f := fun y : Y => y.1.1)
    (continuous_fst_dup.comp continuous_subtype_val)
    (fun x => ⟨⟨(x, true), hupper x⟩, rfl⟩)
    hYsch

/-- (b) → (c): a Menger non-Scheepers space has a duplicate which is Menger
with no dense Scheepers subspace. -/
theorem statementB_imp_statementC : StatementB → StatementC := by
  rintro ⟨X, t, hXm, hXns⟩
  letI := t
  exact ⟨X × Bool, dupTopology X, isMenger_duplicate hXm,
    no_dense_scheepers_duplicate hXns⟩

/-- (c) → (a): a Menger space is a dense Menger subspace of itself. -/
theorem statementC_imp_statementA : StatementC → StatementA := by
  rintro ⟨X, t, hXm, hno⟩
  letI := t
  refine ⟨X, t, ⟨univ, dense_univ, ?_⟩, hno⟩
  exact IsMenger.of_continuous_surjective
    (f := fun x : X => (⟨x, trivial⟩ : ↥(univ : Set X)))
    (continuous_id.subtype_mk _)
    (fun ⟨x, _⟩ => ⟨x, rfl⟩)
    hXm

/-- (a) → (b): a dense Menger subspace of a space with no dense Scheepers
subspace is itself Menger and not Scheepers. -/
theorem statementA_imp_statementB : StatementA → StatementB := by
  rintro ⟨X, t, ⟨Y, hYdense, hYm⟩, hno⟩
  letI := t
  exact ⟨Y, inferInstance, hYm, fun hYs => hno ⟨Y, hYdense, hYs⟩⟩

/-- The ZFC three-way equivalence of §2 of the source. -/
theorem three_way_equivalence :
    (StatementA ↔ StatementB) ∧ (StatementB ↔ StatementC) :=
  ⟨⟨statementA_imp_statementB,
    fun h => statementC_imp_statementA (statementB_imp_statementC h)⟩,
   ⟨statementB_imp_statementC,
    fun h => statementA_imp_statementB (statementC_imp_statementA h)⟩⟩

end DenseMengerScheepers
