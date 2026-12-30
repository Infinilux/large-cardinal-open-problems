import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Maximal independent families: the elementary part

Formalization of the opening elementary facts from
`problems/schlutzenberg-definable-maximal-independent-family/PaperProof.md`
(the paper *Stabilization parity rules out simply definable maximal
independent families at every limit of measurables*).

Scope: only the two elementary consequences of maximality stated in the
paper's introduction and §1 are formalized here, for an arbitrary infinite
cardinal `κ` (no regularity, measurability, or definability hypotheses):

* if `ℱ` is a maximal independent family on `κ`, then `|ℱ| > κ`
  (`card_lt_of_maximalIndependent`);
* if `ℱ` is maximal independent, then for every `Y ⊆ κ` some finite Boolean
  cell `C_h` satisfies `C_h ⊆* Y` or `C_h ⊆* (κ ∖ Y)`, where `⊆*` is
  containment modulo sets of cardinality `< κ`
  (`exists_cell_almostSubset_or_compl`).

The measurable-cardinal iteration argument (§§1–3 of the paper) is **not**
formalized.

Encoding choices. The cardinal `κ` is represented by the type
`K κ := κ.ord.ToType`, the initial ordinal of `κ` as a type, so `#(K κ) = κ`
and subsets of `K κ` are the subsets of `κ`. A finite partial function
`h : ℱ → {0, 1}` is encoded by a finset `s` of members of `ℱ` together with
a sign function `ε` (only its values on `s` matter); the cell is
`cell s ε = {x | ∀ A ∈ s, (x ∈ A ↔ ε A = true)}`. Independence means every
such cell has cardinality exactly `κ`. Maximality is maximality under
inclusion among independent families, stated as: `ℱ` is independent and
every `Y` that can be adjoined keeping independence already lies in `ℱ`.
-/

open Cardinal Set Function Classical

namespace MaximalIndependentFamily

/-- The cardinal `κ` as a type: its initial ordinal. `#(K κ) = κ`. -/
abbrev K (κ : Cardinal) : Type :=
  κ.ord.ToType

/-- The finite Boolean cell determined by the finset `s` of sets and the
signs `ε`: points whose membership in each `A ∈ s` matches `ε A`. -/
def cell {κ : Cardinal} (s : Finset (Set (K κ))) (ε : Set (K κ) → Bool) :
    Set (K κ) :=
  {x | ∀ A ∈ s, (x ∈ A ↔ ε A = true)}

/-- `ℱ` is independent on `κ` if every finite Boolean cell has
cardinality exactly `κ`. -/
def Independent (κ : Cardinal) (F : Set (Set (K κ))) : Prop :=
  ∀ s : Finset (Set (K κ)), ↑s ⊆ F → ∀ ε : Set (K κ) → Bool, #(cell s ε) = κ

/-- `ℱ` is maximal independent: independent, and nothing outside `ℱ` can be
adjoined while keeping independence. -/
def MaximalIndependent (κ : Cardinal) (F : Set (Set (K κ))) : Prop :=
  Independent κ F ∧ ∀ Y : Set (K κ), Independent κ (insert Y F) → Y ∈ F

/-- `C ⊆* Y`: containment modulo sets of cardinality `< κ`. -/
def AlmostSubset (κ : Cardinal) (C Y : Set (K κ)) : Prop :=
  #(↥(C \ Y)) < κ

/-- A finset of signed members of `F` is functional if it never assigns both
signs to the same member; these are the finite partial functions
`h : F → {0, 1}` of the paper. -/
def Functional {κ : Cardinal} {F : Set (Set (K κ))}
    (t : Finset (↥F × Bool)) : Prop :=
  ∀ p q : ↥F × Bool, p ∈ t → q ∈ t → p.1 = q.1 → p.2 = q.2

/-- The cell cut out by a finset of signed members of `F`. -/
def cellOf {κ : Cardinal} {F : Set (Set (K κ))}
    (t : Finset (↥F × Bool)) : Set (K κ) :=
  {x | ∀ p ∈ t, (x ∈ p.1.1 ↔ p.2 = true)}

lemma mk_K (κ : Cardinal) : #(K κ) = κ :=
  mk_ord_toType κ

lemma two_lt_of_aleph0_le {κ : Cardinal} (hκ : ℵ₀ ≤ κ) : (2 : Cardinal) < κ :=
  lt_of_lt_of_le (by simp) hκ

lemma zero_lt_of_aleph0_le {κ : Cardinal} (hκ : ℵ₀ ≤ κ) : (0 : Cardinal) < κ :=
  lt_of_lt_of_le aleph0_pos hκ

lemma nonempty_K {κ : Cardinal} (hκ : ℵ₀ ≤ κ) : Nonempty (K κ) := by
  rw [← mk_ne_zero_iff, mk_K]
  exact (zero_lt_of_aleph0_le hκ).ne'

lemma cell_singleton {κ : Cardinal} (Y : Set (K κ)) :
    cell {Y} (fun _ => true) = Y := by
  ext x
  simp [cell]

/-- If `Y` splits every cell of an independent family `F` into two pieces of
size `κ`, then `Y` can be adjoined to `F` keeping independence. -/
lemma independent_insert_of_splits {κ : Cardinal} {F : Set (Set (K κ))}
    {Y : Set (K κ)} (hF : Independent κ F)
    (hsplit : ∀ s : Finset (Set (K κ)), ↑s ⊆ F → ∀ ε : Set (K κ) → Bool,
      #(↥(cell s ε ∩ Y)) = κ ∧ #(↥(cell s ε \ Y)) = κ) :
    Independent κ (insert Y F) := by
  intro s hs ε
  by_cases hY : Y ∈ s
  · set s' := s.erase Y with hs'
    have hs'F : ↑s' ⊆ F := by
      intro A hA
      simp only [hs', Finset.coe_erase, mem_sdiff, Finset.mem_coe,
        mem_singleton_iff] at hA
      rcases mem_insert_iff.mp (hs (Finset.mem_coe.mpr hA.1)) with rfl | h
      · exact absurd rfl hA.2
      · exact h
    have hcell : cell s ε =
        if ε Y = true then cell s' ε ∩ Y else cell s' ε \ Y := by
      ext x
      by_cases hε : ε Y = true
      · rw [ite_eq_left hε]
        constructor
        · intro hx
          refine ⟨fun A hA => hx A (Finset.mem_of_mem_erase hA), ?_⟩
          exact (hx Y hY).mpr hε
        · rintro ⟨hx, hxY⟩ A hA
          by_cases hAY : A = Y
          · subst hAY
            exact ⟨fun _ => hε, fun _ => hxY⟩
          · exact hx A (Finset.mem_erase.mpr ⟨hAY, hA⟩)
      · rw [ite_eq_right hε]
        constructor
        · intro hx
          refine ⟨fun A hA => hx A (Finset.mem_of_mem_erase hA), ?_⟩
          intro hxY
          exact hε ((hx Y hY).mp hxY)
        · rintro ⟨hx, hxY⟩ A hA
          by_cases hAY : A = Y
          · subst hAY
            exact ⟨fun h => absurd h hxY, fun h => absurd h hε⟩
          · exact hx A (Finset.mem_erase.mpr ⟨hAY, hA⟩)
    rw [hcell]
    by_cases hε : ε Y = true <;> simp [hε, (hsplit s' hs'F ε).1,
      (hsplit s' hs'F ε).2]
  · have hsF : ↑s ⊆ F := by
      intro A hA
      rcases mem_insert_iff.mp (hs hA) with rfl | h
      · exact absurd (Finset.mem_coe.mp hA) hY
      · exact h
    exact hF s hsF ε

/-- One step of the diagonal construction: at stage `ξ`, given the pairs
chosen at earlier stages, choose two fresh points in the indicated cell.
The existence of such a pair is proved in `exists_diag_pair`; the default
value is never used. -/
private noncomputable def diagStep {κ : Cardinal} {I : Type}
    (C : I → Set (K κ)) (enum : K κ → I × K κ) (ξ : K κ)
    (g : ∀ η, η < ξ → K κ × K κ) : K κ × K κ :=
  if h : ∃ a b, a ∈ C (enum ξ).1 ∧ b ∈ C (enum ξ).1 ∧ a ≠ b ∧
      (∀ η hη, a ≠ (g η hη).1 ∧ a ≠ (g η hη).2) ∧
      (∀ η hη, b ≠ (g η hη).1 ∧ b ≠ (g η hη).2)
  then (h.choose, h.choose_spec.choose)
  else (ξ, ξ)

/-- The pair of points chosen at stage `ξ` of the diagonal construction,
defined by well-founded recursion on the initial ordinal `K κ`. -/
private noncomputable def diagPair {κ : Cardinal} {I : Type}
    (C : I → Set (K κ)) (enum : K κ → I × K κ) (ξ : K κ) : K κ × K κ :=
  WellFounded.fix (C := fun _ => K κ × K κ) wellFounded_lt
    (diagStep C enum) ξ

private lemma diagPair_eq {κ : Cardinal} {I : Type} (C : I → Set (K κ))
    (enum : K κ → I × K κ) (ξ : K κ) :
    diagPair C enum ξ =
      diagStep C enum ξ (fun η _ => diagPair C enum η) :=
  WellFounded.fix_eq _ _ _

/-- At stage `ξ < κ` fewer than `κ` points have been used, so the cell
`C (enum ξ).1`, which has size `κ`, still contains two fresh points. This
holds also for singular `κ`, since the initial segment below `ξ` in the
initial ordinal has cardinality `< κ`. -/
private lemma exists_diag_pair {κ : Cardinal} (hκ : ℵ₀ ≤ κ) {I : Type}
    (C : I → Set (K κ)) (hC : ∀ i, #(C i) = κ) (enum : K κ → I × K κ)
    (ξ : K κ) (g : ∀ η, η < ξ → K κ × K κ) :
    ∃ a b, a ∈ C (enum ξ).1 ∧ b ∈ C (enum ξ).1 ∧ a ≠ b ∧
      (∀ η hη, a ≠ (g η hη).1 ∧ a ≠ (g η hη).2) ∧
      (∀ η hη, b ≠ (g η hη).1 ∧ b ≠ (g η hη).2) := by
  set used : Set (K κ) :=
    {x | ∃ η hη, x = (g η hη).1 ∨ x = (g η hη).2} with hused
  have hIio : #(Iio ξ) < κ := by
    have h := mk_Iio_lt ξ (α := K κ) (by rw [mk_K, Ordinal.type_toType])
    rwa [mk_K] at h
  have hused_card : #used < κ := by
    have hle : #used ≤ #(Iio ξ × Bool) := by
      apply mk_le_of_surjective (f := fun p : Iio ξ × Bool =>
        ⟨cond p.2 (g p.1.1 p.1.2).1 (g p.1.1 p.1.2).2, by
          rcases p with ⟨⟨η, hη⟩, b⟩
          cases b
          · exact ⟨η, hη, Or.inr rfl⟩
          · exact ⟨η, hη, Or.inl rfl⟩⟩)
      rintro ⟨x, η, hη, rfl | rfl⟩
      · exact ⟨(⟨η, hη⟩, true), rfl⟩
      · exact ⟨(⟨η, hη⟩, false), rfl⟩
    refine lt_of_le_of_lt hle ?_
    have hprod : #(Iio ξ × Bool) = #(Iio ξ) * 2 := by
      rw [mk_prod]
      simp
    rw [hprod]
    exact mul_lt_of_lt hκ hIio (two_lt_of_aleph0_le hκ)
  have hCξ : #(C (enum ξ).1) = κ := hC _
  obtain ⟨a, haC, haused⟩ : ∃ a, a ∈ C (enum ξ).1 ∧ a ∉ used := by
    by_contra h
    push Not at h
    have hle := mk_le_mk_of_subset h
    rw [hCξ] at hle
    exact not_lt.mpr hle hused_card
  obtain ⟨b, hbC, hbused, hba⟩ :
      ∃ b, b ∈ C (enum ξ).1 ∧ b ∉ used ∧ b ≠ a := by
    by_contra h
    push Not at h
    have hsub : C (enum ξ).1 ⊆ used ∪ {a} := by
      intro x hx
      by_cases hxused : x ∈ used
      · exact Or.inl hxused
      · exact Or.inr (mem_singleton_iff.mpr (h x hx hxused))
    have hle := mk_le_mk_of_subset hsub
    have hunion : #(↥(used ∪ {a})) ≤ #used + 1 := by
      refine le_trans (mk_union_le _ _) ?_
      simp
    rw [hCξ] at hle
    have hlt : κ < κ :=
      lt_of_le_of_lt (le_trans hle hunion)
        (add_lt_of_lt hκ hused_card (lt_of_lt_of_le one_lt_aleph0 hκ))
    exact lt_irrefl _ hlt
  refine ⟨a, b, haC, hbC, fun h => hba h.symm, ?_, ?_⟩ <;>
    intro η hη <;> constructor <;> intro heq
  · exact haused ⟨η, hη, Or.inl heq⟩
  · exact haused ⟨η, hη, Or.inr heq⟩
  · exact hbused ⟨η, hη, Or.inl heq⟩
  · exact hbused ⟨η, hη, Or.inr heq⟩

/-- The pair chosen at stage `ξ` lies in the indicated cell, its two points
are distinct, and both differ from all points chosen at earlier stages. -/
private lemma diagPair_spec {κ : Cardinal} (hκ : ℵ₀ ≤ κ) {I : Type}
    (C : I → Set (K κ)) (hC : ∀ i, #(C i) = κ) (enum : K κ → I × K κ)
    (ξ : K κ) :
    (diagPair C enum ξ).1 ∈ C (enum ξ).1 ∧
    (diagPair C enum ξ).2 ∈ C (enum ξ).1 ∧
    (diagPair C enum ξ).1 ≠ (diagPair C enum ξ).2 ∧
    (∀ η, η < ξ → (diagPair C enum ξ).1 ≠ (diagPair C enum η).1 ∧
      (diagPair C enum ξ).1 ≠ (diagPair C enum η).2) ∧
    (∀ η, η < ξ → (diagPair C enum ξ).2 ≠ (diagPair C enum η).1 ∧
      (diagPair C enum ξ).2 ≠ (diagPair C enum η).2) := by
  have hex := exists_diag_pair hκ C hC enum ξ
    (fun η _ => diagPair C enum η)
  have hval : diagPair C enum ξ = (hex.choose, hex.choose_spec.choose) := by
    rw [diagPair_eq]
    unfold diagStep
    rw [dite_eq_left hex]
  rw [hval]
  exact hex.choose_spec.choose_spec

/-- Diagonal splitting: given at most `κ` sets each of size `κ`, there is a
set `Y` splitting every one of them into two pieces of size `κ`. Each set
is listed `κ` times in a `κ`-sequence of stages; at each stage two fresh
points of the indicated set are taken, the first colored into `Y` and the
second out of `Y`. -/
lemma exists_splitting {κ : Cardinal} (hκ : ℵ₀ ≤ κ) {I : Type} [Nonempty I]
    (hI : #I ≤ κ) (C : I → Set (K κ)) (hC : ∀ i, #(C i) = κ) :
    ∃ Y : Set (K κ), ∀ i, #(↥(C i ∩ Y)) = κ ∧ #(↥(C i \ Y)) = κ := by
  haveI : Nonempty (K κ) := nonempty_K hκ
  have hprod : #(I × K κ) ≤ #(K κ) := by
    rw [mk_K, mk_prod]
    simp only [lift_id, mk_K]
    calc #I * κ ≤ κ * κ := mul_le_mul hI le_rfl zero_le zero_le
      _ = κ := mul_eq_self hκ
  obtain ⟨e⟩ := (le_def (I × K κ) (K κ)).mp hprod
  set enum : K κ → I × K κ := fun ξ =>
    if h : ∃ z, e z = ξ then h.choose
    else (Classical.arbitrary I, Classical.arbitrary (K κ)) with henum
  have henum_e : ∀ z, enum (e z) = z := by
    intro z
    have hex : ∃ w, e w = e z := ⟨z, rfl⟩
    simp only [henum, dite_eq_left hex]
    exact e.injective hex.choose_spec
  have hspec := fun ξ => diagPair_spec hκ C hC enum ξ
  have hdistinct : ∀ ξ η, ξ ≠ η →
      (diagPair C enum ξ).1 ≠ (diagPair C enum η).1 ∧
      (diagPair C enum ξ).1 ≠ (diagPair C enum η).2 ∧
      (diagPair C enum ξ).2 ≠ (diagPair C enum η).1 ∧
      (diagPair C enum ξ).2 ≠ (diagPair C enum η).2 := by
    intro ξ η hne
    rcases lt_trichotomy ξ η with h | h | h
    · obtain ⟨-, -, -, h1, h2⟩ := hspec η
      obtain ⟨ha1, ha2⟩ := h1 ξ h
      obtain ⟨hb1, hb2⟩ := h2 ξ h
      exact ⟨fun he => ha1 he.symm, fun he => hb1 he.symm,
        fun he => ha2 he.symm, fun he => hb2 he.symm⟩
    · exact absurd h hne
    · obtain ⟨-, -, -, h1, h2⟩ := hspec ξ
      obtain ⟨ha1, ha2⟩ := h1 η h
      obtain ⟨hb1, hb2⟩ := h2 η h
      exact ⟨ha1, ha2, hb1, hb2⟩
  refine ⟨range (fun ξ => (diagPair C enum ξ).1), fun i => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · calc #(↥(C i ∩ range (fun ξ => (diagPair C enum ξ).1)))
          ≤ #(C i) := mk_le_mk_of_subset inter_subset_left
        _ = κ := hC i
    · have hmem : ∀ t : K κ,
          (diagPair C enum (e (i, t))).1 ∈
            C i ∩ range (fun ξ => (diagPair C enum ξ).1) := by
        intro t
        constructor
        · simpa [henum_e] using (hspec (e (i, t))).1
        · exact ⟨e (i, t), rfl⟩
      have hinj : Injective (fun t : K κ =>
          (⟨(diagPair C enum (e (i, t))).1, hmem t⟩ :
            ↥(C i ∩ range (fun ξ => (diagPair C enum ξ).1)))) := by
        intro t₁ t₂ h
        have h1 : (diagPair C enum (e (i, t₁))).1 =
            (diagPair C enum (e (i, t₂))).1 :=
          congrArg Subtype.val h
        by_contra hne
        have hne' : e (i, t₁) ≠ e (i, t₂) := by
          intro he
          exact hne (congrArg Prod.snd (e.injective he))
        exact (hdistinct _ _ hne').1 h1
      have hle := mk_le_of_injective hinj
      rwa [mk_K] at hle
  · apply le_antisymm
    · calc #(↥(C i \ range (fun ξ => (diagPair C enum ξ).1)))
          ≤ #(C i) := mk_le_mk_of_subset sdiff_subset
        _ = κ := hC i
    · have hmem : ∀ t : K κ,
          (diagPair C enum (e (i, t))).2 ∈
            C i \ range (fun ξ => (diagPair C enum ξ).1) := by
        intro t
        constructor
        · simpa [henum_e] using (hspec (e (i, t))).2.1
        · rintro ⟨η, hη⟩
          by_cases hηξ : η = e (i, t)
          · subst hηξ
            exact (hspec (e (i, t))).2.2.1 hη
          · exact (hdistinct η (e (i, t)) hηξ).2.1 hη
      have hinj : Injective (fun t : K κ =>
          (⟨(diagPair C enum (e (i, t))).2, hmem t⟩ :
            ↥(C i \ range (fun ξ => (diagPair C enum ξ).1)))) := by
        intro t₁ t₂ h
        have h1 : (diagPair C enum (e (i, t₁))).2 =
            (diagPair C enum (e (i, t₂))).2 :=
          congrArg Subtype.val h
        by_contra hne
        have hne' : e (i, t₁) ≠ e (i, t₂) := by
          intro he
          exact hne (congrArg Prod.snd (e.injective he))
        exact (hdistinct _ _ hne').2.2.2 h1
      have hle := mk_le_of_injective hinj
      rwa [mk_K] at hle

/-- A functional finset of signed members cuts out a cell in the
`s, ε` encoding. -/
lemma cellOf_eq_cell {κ : Cardinal} {F : Set (Set (K κ))}
    {t : Finset (↥F × Bool)} (ht : Functional t) :
    cellOf t = cell (t.image (fun p => p.1.1))
      (fun A => decide (∃ p ∈ t, p.1.1 = A ∧ p.2 = true)) := by
  ext x
  constructor
  · intro hx A hA
    rw [Finset.mem_image] at hA
    obtain ⟨p, hpt, rfl⟩ := hA
    constructor
    · intro hxA
      simp only [decide_eq_true_eq]
      exact ⟨p, hpt, rfl, (hx p hpt).mp hxA⟩
    · intro hdec
      simp only [decide_eq_true_eq] at hdec
      obtain ⟨q, hqt, hqA, hq2⟩ := hdec
      have hqp : q.1 = p.1 := Subtype.ext hqA
      have hp2 : p.2 = true := by
        rw [← ht q p hqt hpt hqp]
        exact hq2
      exact (hx p hpt).mpr hp2
  · intro hx p hpt
    have hA : p.1.1 ∈ t.image (fun p => p.1.1) :=
      Finset.mem_image.mpr ⟨p, hpt, rfl⟩
    have h := hx p.1.1 hA
    simp only [decide_eq_true_eq] at h
    constructor
    · intro hxA
      obtain ⟨q, hqt, hqA, hq2⟩ := h.mp hxA
      have hqp : q.1 = p.1 := Subtype.ext hqA
      rw [← ht q p hqt hpt hqp]
      exact hq2
    · intro hp2
      exact h.mpr ⟨p, hpt, rfl, hp2⟩

/-- Every cell in the `s, ε` encoding with `s ⊆ F` is cut out by a
functional finset of signed members of `F`. -/
lemma exists_functional_cellOf_eq_cell {κ : Cardinal}
    {F : Set (Set (K κ))} {s : Finset (Set (K κ))} (hs : ↑s ⊆ F)
    (ε : Set (K κ) → Bool) :
    ∃ t : Finset (↥F × Bool), Functional t ∧ cellOf t = cell s ε := by
  refine ⟨s.attach.image
    (fun A => (⟨A.1, hs (Finset.mem_coe.mpr A.2)⟩, ε A.1)), ?_, ?_⟩
  · intro p q hp hq hpq
    rw [Finset.mem_image] at hp hq
    obtain ⟨A, -, rfl⟩ := hp
    obtain ⟨B, -, rfl⟩ := hq
    have hAB : A.1 = B.1 := congrArg (fun A : ↥F => A.1) hpq
    show ε A.1 = ε B.1
    rw [hAB]
  · ext x
    constructor
    · intro hx A hA
      have hmem : ((⟨A, hs (Finset.mem_coe.mpr hA)⟩ : ↥F), ε A) ∈
          s.attach.image
            (fun A : ↥s => ((⟨A.1, hs (Finset.mem_coe.mpr A.2)⟩ : ↥F),
              ε A.1)) :=
        Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach s ⟨A, hA⟩, rfl⟩
      exact hx _ hmem
    · intro hx p hp
      rw [Finset.mem_image] at hp
      obtain ⟨A, -, rfl⟩ := hp
      exact hx A.1 A.2

/-- If `|F| ≤ κ` then there are at most `κ` finite partial functions
`h : F → {0, 1}`, i.e. at most `κ` cells. -/
lemma mk_functional_le {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    {F : Set (Set (K κ))} (hF : #F ≤ κ) :
    #({t : Finset (↥F × Bool) // Functional t}) ≤ κ := by
  refine le_trans (mk_le_of_injective Subtype.val_injective) ?_
  by_cases hInf : ℵ₀ ≤ #↥F
  · haveI : Infinite ↥F := aleph0_le_mk_iff.mp hInf
    rw [mk_finset_of_infinite, mk_prod]
    simp only [lift_id]
    have hbool : #(Bool) = 2 := by simp
    rw [hbool]
    calc #F * 2 ≤ κ * κ :=
          mul_le_mul hF (le_of_lt (two_lt_of_aleph0_le hκ)) zero_le zero_le
      _ = κ := mul_eq_self hκ
  · haveI : Finite ↥F := mk_lt_aleph0_iff.mp (lt_of_not_ge hInf)
    have hlt : #(Finset (↥F × Bool)) < ℵ₀ := mk_lt_aleph0
    exact le_trans hlt.le hκ

/-- A maximal independent family on an infinite cardinal `κ` has more than
`κ` members: otherwise there are at most `κ` cells, and a diagonal `Y`
splitting every cell could be adjoined, but `Y ∈ F` is impossible since
the cell `{Y}` is not split by `Y`. -/
theorem card_lt_of_maximalIndependent {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    {F : Set (Set (K κ))} (hF : MaximalIndependent κ F) :
    κ < #F := by
  by_contra h
  push Not at h
  haveI : Nonempty {t : Finset (↥F × Bool) // Functional t} :=
    ⟨⟨∅, by simp [Functional]⟩⟩
  obtain ⟨Y, hY⟩ := exists_splitting hκ (mk_functional_le hκ h)
    (fun t : {t : Finset (↥F × Bool) // Functional t} => cellOf t.1)
    (by
      intro t
      rw [cellOf_eq_cell t.2]
      apply hF.1
      intro A hA
      obtain ⟨p, -, rfl⟩ :=
        Finset.mem_image.mp (Finset.mem_coe.mp hA)
      exact p.1.2)
  have hsplit : ∀ s : Finset (Set (K κ)), ↑s ⊆ F →
      ∀ ε : Set (K κ) → Bool,
        #(↥(cell s ε ∩ Y)) = κ ∧ #(↥(cell s ε \ Y)) = κ := by
    intro s hs ε
    obtain ⟨t, ht, hcell⟩ := exists_functional_cellOf_eq_cell hs ε
    have h := hY ⟨t, ht⟩
    rwa [hcell] at h
  have hYF : Y ∈ F := hF.2 Y (independent_insert_of_splits hF.1 hsplit)
  have hsing : ↑({Y} : Finset (Set (K κ))) ⊆ F := by simp [hYF]
  have h := (hsplit {Y} hsing (fun _ => true)).2
  rw [cell_singleton, sdiff_self] at h
  have h0 : (0 : Cardinal) = κ := by simpa using h
  exact (zero_lt_of_aleph0_le hκ).ne h0

/-- Maximality implies that every `Y ⊆ κ` almost contains a cell or almost
contains its complement: otherwise `Y` splits every cell into two pieces
of size `κ` and could be adjoined, but then the cell `{Y}` would satisfy
`{Y} ⊆* Y`, a contradiction. -/
theorem exists_cell_almostSubset_or_compl {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    {F : Set (Set (K κ))} (hF : MaximalIndependent κ F) (Y : Set (K κ)) :
    ∃ s : Finset (Set (K κ)), ↑s ⊆ F ∧ ∃ ε : Set (K κ) → Bool,
      AlmostSubset κ (cell s ε) Y ∨ AlmostSubset κ (cell s ε) Yᶜ := by
  by_contra h
  push Not at h
  have hsplit : ∀ s : Finset (Set (K κ)), ↑s ⊆ F →
      ∀ ε : Set (K κ) → Bool,
        #(↥(cell s ε ∩ Y)) = κ ∧ #(↥(cell s ε \ Y)) = κ := by
    intro s hs ε
    obtain ⟨h1, h2⟩ := h s hs ε
    have hcell : #(cell s ε) = κ := hF.1 s hs ε
    constructor
    · apply le_antisymm
      · calc #(↥(cell s ε ∩ Y)) ≤ #(cell s ε) :=
              mk_le_mk_of_subset inter_subset_left
          _ = κ := hcell
      · have hdiff : cell s ε \ Yᶜ = cell s ε ∩ Y := by
          ext x
          simp only [mem_sdiff, mem_compl_iff, not_not, mem_inter_iff]
        unfold AlmostSubset at h2
        rw [hdiff] at h2
        exact le_of_not_gt h2
    · apply le_antisymm
      · calc #(↥(cell s ε \ Y)) ≤ #(cell s ε) :=
              mk_le_mk_of_subset sdiff_subset
          _ = κ := hcell
      · unfold AlmostSubset at h1
        exact le_of_not_gt h1
  have hYF : Y ∈ F := hF.2 Y (independent_insert_of_splits hF.1 hsplit)
  obtain ⟨h1, -⟩ := h {Y} (by simp [hYF]) (fun _ => true)
  apply h1
  unfold AlmostSubset
  rw [cell_singleton, sdiff_self]
  simpa using zero_lt_of_aleph0_le hκ

end MaximalIndependentFamily
