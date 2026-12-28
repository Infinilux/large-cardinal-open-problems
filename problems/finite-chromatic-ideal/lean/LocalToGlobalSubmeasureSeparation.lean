import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Equiv.Nat
import Mathlib.Tactic.Choose

/-!
# Sobota–Żuchowski, Question 8.4

ArXiv:2510.19744v2, Definitions 6.1–6.2 and Question 8.4.
We construct the Fubini ideal Fin ⊗ Fin, prove (LGBPl), and
refute (LGBPs) by the count of infinite rows. The countable
base is explicitly transported back to ℕ; the finite-subset
supremum form of lower semicontinuity is proved equivalent to
the source's sequential limit on ℕ.
-/

open Set Filter Topology
open scoped ENNReal

namespace LocalToGlobalSubmeasureSeparation

universe u v

/-- The source's submeasure: finite on singletons, monotone,
zero on the empty set, and finitely subadditive. -/
structure Submeasure (α : Type u) where
  toFun : Set α → ℝ≥0∞
  empty : toFun ∅ = 0
  singleton_lt_top : ∀ x, toFun {x} < ⊤
  monotone : Monotone toFun
  union_le : ∀ A B, toFun (A ∪ B) ≤ toFun A + toFun B

instance {α : Type u} : CoeFun (Submeasure α) (fun _ => Set α → ℝ≥0∞) :=
  ⟨Submeasure.toFun⟩

def Submeasure.Fin {α : Type u} (φ : Submeasure α) : Set (Set α) :=
  {A | φ A < ⊤}

/-- Lower semicontinuity expressed by the finite-subset supremum. -/
def Submeasure.LscFinite {α : Type u} (φ : Submeasure α) : Prop :=
  ∀ A : Set α, φ A = ⨆ F : {F : Set α // F.Finite ∧ F ⊆ A}, φ F.val

/-- The sequential form used in the source, φ(A) = lim φ(A ∩ [0,n]). -/
def Submeasure.LscNat (φ : Submeasure ℕ) : Prop :=
  ∀ A : Set ℕ, Tendsto (fun n : ℕ => φ (A ∩ Iic n)) atTop (𝓝 (φ A))

/-- Definitions 6.1–6.2, generalized to an arbitrary base type. -/
def LGBPl {α : Type u} (I : Set (Set α)) : Prop :=
  ∀ φ : Submeasure α, φ.LscFinite → I ⊆ φ.Fin → φ univ < ⊤

def LGBPs {α : Type u} (I : Set (Set α)) : Prop :=
  ∀ φ : Submeasure α, I ⊆ φ.Fin →
    (⨆ A : {A : Set α // A ∈ I}, φ A.val) < ⊤

def LGBPlNat (I : Set (Set ℕ)) : Prop :=
  ∀ φ : Submeasure ℕ, φ.LscNat → I ⊆ φ.Fin → φ univ < ⊤

/-- A proper ideal containing all finite sets. -/
structure IsSetIdeal {α : Type u} (I : Set (Set α)) : Prop where
  finite_mem : ∀ {A : Set α}, A.Finite → A ∈ I
  downward : ∀ {A B : Set α}, A ⊆ B → B ∈ I → A ∈ I
  union_mem : ∀ {A B : Set α}, A ∈ I → B ∈ I → A ∪ B ∈ I
  proper : (univ : Set α) ∉ I

theorem Submeasure.lscFinite_iff_lscNat (φ : Submeasure ℕ) :
    φ.LscFinite ↔ φ.LscNat := by
  have hs (A : Set ℕ) :
      (⨆ F : {F : Set ℕ // F.Finite ∧ F ⊆ A}, φ F.val) =
        ⨆ n : ℕ, φ (A ∩ Iic n) := by
    apply le_antisymm
    · apply iSup_le
      intro F
      obtain ⟨n, hn⟩ := F.property.1.bddAbove
      have hsub : F.val ⊆ A ∩ Iic n := fun x hx => ⟨F.property.2 hx, hn hx⟩
      exact (φ.monotone hsub).trans (le_iSup (fun k : ℕ => φ (A ∩ Iic k)) n)
    · apply iSup_le
      intro n
      let F : {F : Set ℕ // F.Finite ∧ F ⊆ A} :=
        ⟨A ∩ Iic n, (finite_Iic n).subset inter_subset_right, inter_subset_left⟩
      exact le_iSup (fun G : {F : Set ℕ // F.Finite ∧ F ⊆ A} => φ G.val) F
  have ht (A : Set ℕ) :
      Tendsto (fun n : ℕ => φ (A ∩ Iic n)) atTop (𝓝 (⨆ n : ℕ, φ (A ∩ Iic n))) := by
    apply tendsto_atTop_iSup
    intro a b hab
    exact φ.monotone (inter_subset_inter_right A (Iic_subset_Iic.mpr hab))
  constructor
  · intro h A
    rw [h A, hs A]
    exact ht A
  · intro h A
    rw [hs A]
    exact tendsto_nhds_unique (h A) (ht A)

abbrev X := ℕ × ℕ

def row (A : Set X) (i : ℕ) : Set ℕ := {j | (i, j) ∈ A}

def badRows (A : Set X) : Set ℕ := {i | (row A i).Infinite}

def fubiniFin : Set (Set X) := {A | (badRows A).Finite}

def initialRows (n : ℕ) : Set X := {x | x.1 < n}

theorem row_mono {A B : Set X} (h : A ⊆ B) (i : ℕ) : row A i ⊆ row B i :=
  fun _ haj => h haj

theorem badRows_mono {A B : Set X} (h : A ⊆ B) : badRows A ⊆ badRows B :=
  fun i hi => hi.mono (row_mono h i)

theorem row_union (A B : Set X) (i : ℕ) : row (A ∪ B) i = row A i ∪ row B i := rfl

theorem badRows_union_subset (A B : Set X) :
    badRows (A ∪ B) ⊆ badRows A ∪ badRows B := by
  classical
  intro i hi
  by_contra hn
  have ha : (row A i).Finite := by
    apply Set.not_infinite.mp
    intro h
    exact hn (Or.inl h)
  have hb : (row B i).Finite := by
    apply Set.not_infinite.mp
    intro h
    exact hn (Or.inr h)
  change (row (A ∪ B) i).Infinite at hi
  rw [row_union] at hi
  exact hi (ha.union hb)

theorem row_finite_of_finite {A : Set X} (hA : A.Finite) (i : ℕ) :
    (row A i).Finite :=
  (hA.image Prod.snd).subset (fun j hj => ⟨(i,j), hj, rfl⟩)

theorem badRows_eq_empty_of_rows_finite {A : Set X} (hA : ∀ i, (row A i).Finite) :
    badRows A = ∅ := by
  ext i
  constructor
  · intro hi
    exact False.elim (hi (hA i))
  · exact False.elim

theorem badRows_eq_empty_of_finite {A : Set X} (hA : A.Finite) :
    badRows A = ∅ :=
  badRows_eq_empty_of_rows_finite (row_finite_of_finite hA)

theorem badRows_univ : badRows (univ : Set X) = univ := by
  ext i
  simp [badRows, row, Set.infinite_univ]

theorem fubiniFin_isIdeal : IsSetIdeal fubiniFin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    change (badRows A).Finite
    rw [badRows_eq_empty_of_finite hA]
    exact finite_empty
  · intro A B hAB hB
    exact hB.subset (badRows_mono hAB)
  · intro A B hA hB
    exact (hA.union hB).subset (badRows_union_subset A B)
  · change ¬ (badRows (univ : Set X)).Finite
    rw [badRows_univ]
    exact Set.infinite_univ

theorem badRows_initialRows (n : ℕ) : badRows (initialRows n) = {i | i < n} := by
  ext i
  by_cases hi : i < n
  · have hh : row (initialRows n) i = univ := by
      ext j
      simp [row, initialRows, hi]
    simp [badRows, hh, hi, Set.infinite_univ]
  · have hh : row (initialRows n) i = ∅ := by
      ext j
      simp [row, initialRows, hi]
    simp [badRows, hh, hi]

theorem initialRows_mem (n : ℕ) : initialRows n ∈ fubiniFin := by
  change (badRows (initialRows n)).Finite
  rw [badRows_initialRows]
  exact finite_Iio n

/-- The direct diagonal argument for the positive (LGBPl) property. -/
theorem fubiniFin_lgbpl : LGBPl fubiniFin := by
  classical
  intro ψ hLsc hfin
  by_contra h
  have htop : ψ univ = ⊤ := top_le_iff.mp (le_of_not_gt h)
  have htail (n : ℕ) : ψ (initialRows n)ᶜ = ⊤ := by
    have hb : ψ (initialRows n) < ⊤ := hfin (initialRows_mem n)
    have hs : (⊤ : ℝ≥0∞) ≤ ψ (initialRows n) + ψ (initialRows n)ᶜ := by
      calc
        ⊤ = ψ univ := htop.symm
        _ = ψ (initialRows n ∪ (initialRows n)ᶜ) := by rw [union_compl_self]
        _ ≤ _ := ψ.union_le _ _
    by_contra ht
    exact (not_lt_of_ge hs) (ENNReal.add_lt_top.mpr ⟨hb, lt_top_iff_ne_top.mpr ht⟩)
  have hex (n : ℕ) : ∃ F : Set X, F.Finite ∧ F ⊆ (initialRows n)ᶜ ∧
      (n : ℝ≥0∞) < ψ F := by
    have hn : (n : ℝ≥0∞) < ⨆ F :
        {F : Set X // F.Finite ∧ F ⊆ (initialRows n)ᶜ}, ψ F.val := by
      rw [← hLsc (initialRows n)ᶜ, htail n]
      exact ENNReal.natCast_lt_top n
    obtain ⟨F, hF⟩ := lt_iSup_iff.mp hn
    exact ⟨F.val, F.property.1, F.property.2, hF⟩
  choose F hFfin hFsub hFbig using hex
  let D : Set X := ⋃ n, F n
  have hrow (i : ℕ) : (row D i).Finite := by
    have hsub : row D i ⊆ ⋃ n ∈ Iic i, row (F n) i := by
      intro j hj
      change (i,j) ∈ ⋃ n, F n at hj
      obtain ⟨n, hn⟩ := mem_iUnion.mp hj
      have hni : n ≤ i := by
        have hnh : (i,j) ∉ initialRows n := hFsub n hn
        exact Nat.le_of_not_gt hnh
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hni, hn⟩⟩
    exact ((finite_Iic i).biUnion (fun n _ => row_finite_of_finite (hFfin n) i)).subset hsub
  have hD : D ∈ fubiniFin := by
    change (badRows D).Finite
    rw [badRows_eq_empty_of_rows_finite hrow]
    exact finite_empty
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfin hD).ne
  have hFD : ψ (F n) ≤ ψ D := ψ.monotone (subset_iUnion F n)
  exact (not_lt_of_ge hFD) (hn.trans (hFbig n))

/-- The submeasure counting the infinite rows. -/
noncomputable def rowCount : Submeasure X where
  toFun := fun A => (badRows A).encard.toENNReal
  empty := by simp [badRows_eq_empty_of_finite finite_empty]
  singleton_lt_top := by
    intro x
    simp [badRows_eq_empty_of_finite (finite_singleton x)]
  monotone := fun _ _ h => ENat.toENNReal_mono (encard_mono (badRows_mono h))
  union_le := by
    intro A B
    rw [← ENat.toENNReal_add]
    exact ENat.toENNReal_mono
      ((encard_mono (badRows_union_subset A B)).trans (encard_union_le _ _))

theorem rowCount_finite_iff (A : Set X) :
    rowCount A < ⊤ ↔ A ∈ fubiniFin := by
  change ((badRows A).encard : ℝ≥0∞) < ⊤ ↔ (badRows A).Finite
  rw [ENat.toENNReal_lt_top, encard_lt_top_iff]

theorem rowCount_initialRows (n : ℕ) : rowCount (initialRows n) = n := by
  change ((badRows (initialRows n)).encard : ℝ≥0∞) = n
  rw [badRows_initialRows, Nat.encard_range]
  exact ENat.toENNReal_coe n

theorem fubiniFin_not_lgbps : ¬ LGBPs fubiniFin := by
  intro h
  have hf : fubiniFin ⊆ rowCount.Fin := fun A hA => (rowCount_finite_iff A).mpr hA
  have hb := h rowCount hf
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
  have hle := le_iSup
    (fun A : {A : Set X // A ∈ fubiniFin} => rowCount A.val)
    ⟨initialRows n, initialRows_mem n⟩
  change rowCount (initialRows n) ≤ _ at hle
  rw [rowCount_initialRows] at hle
  exact (not_lt_of_ge hle) hn

/-- Strong concrete answer on the product base. -/
theorem fin_fubini_fin_separates :
    IsSetIdeal fubiniFin ∧ LGBPl fubiniFin ∧ ¬ LGBPs fubiniFin :=
  ⟨fubiniFin_isIdeal, fubiniFin_lgbpl, fubiniFin_not_lgbps⟩

/-! Transport along the standard pairing equivalence, so that the final
theorem has exactly the source's base ℕ. -/

def Submeasure.reindex {α : Type u} {β : Type v}
    (φ : Submeasure β) (e : α ≃ β) : Submeasure α where
  toFun := fun A => φ (e '' A)
  empty := by rw [image_empty]; exact φ.empty
  singleton_lt_top := by intro x; rw [image_singleton]; exact φ.singleton_lt_top _
  monotone := fun _ _ h => φ.monotone (image_mono h)
  union_le := by intro A B; rw [image_union]; exact φ.union_le _ _

theorem Submeasure.reindex_lsc {α : Type u} {β : Type v} (φ : Submeasure β)
    (hφ : φ.LscFinite) (e : α ≃ β) : (φ.reindex e).LscFinite := by
  intro A
  change φ (e '' A) = ⨆ F : {F : Set α // F.Finite ∧ F ⊆ A}, φ (e '' F.val)
  apply le_antisymm
  · rw [hφ (e '' A)]
    apply iSup_le
    intro B
    have hh : e.symm '' B.val ⊆ A := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨a, ha, rfl⟩ := B.property.2 hb
      simpa using ha
    let F : {F : Set α // F.Finite ∧ F ⊆ A} :=
      ⟨e.symm '' B.val, B.property.1.image e.symm, hh⟩
    have hi : e '' F.val = B.val := by
      simp [F, image_image]
    have hle := le_iSup
      (fun G : {F : Set α // F.Finite ∧ F ⊆ A} => φ (e '' G.val)) F
    rw [hi] at hle
    exact hle
  · apply iSup_le
    intro F
    exact φ.monotone (image_mono F.property.2)

def pairing : ℕ ≃ X := Nat.pairEquiv.symm

/-- The Fubini ideal on the source base ℕ via the explicit pairing map. -/
def natFubiniFin : Set (Set ℕ) := {A | pairing '' A ∈ fubiniFin}

theorem natFubiniFin_isIdeal : IsSetIdeal natFubiniFin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    exact fubiniFin_isIdeal.finite_mem (hA.image pairing)
  · intro A B hAB hB
    exact fubiniFin_isIdeal.downward (image_mono hAB) hB
  · intro A B hA hB
    change pairing '' (A ∪ B) ∈ fubiniFin
    rw [image_union]
    exact fubiniFin_isIdeal.union_mem hA hB
  · change pairing '' univ ∉ fubiniFin
    rw [image_univ_of_surjective pairing.surjective]
    exact fubiniFin_isIdeal.proper

theorem natFubiniFin_lgbpl : LGBPlNat natFubiniFin := by
  intro φ hφ hf
  have hφ' : φ.LscFinite := (φ.lscFinite_iff_lscNat).mpr hφ
  let ψ := φ.reindex pairing.symm
  have hψ := φ.reindex_lsc hφ' pairing.symm
  have hp : fubiniFin ⊆ ψ.Fin := by
    intro B hB
    have hh : pairing.symm '' B ∈ natFubiniFin := by
      change pairing '' (pairing.symm '' B) ∈ fubiniFin
      simpa [image_image] using hB
    exact hf hh
  have hh := fubiniFin_lgbpl ψ hψ hp
  change φ (pairing.symm '' univ) < ⊤ at hh
  rw [image_univ_of_surjective pairing.symm.surjective] at hh
  exact hh

noncomputable def natRowCount : Submeasure ℕ := rowCount.reindex pairing

theorem natFubiniFin_not_lgbps : ¬ LGBPs natFubiniFin := by
  intro h
  have hf : natFubiniFin ⊆ natRowCount.Fin := by
    intro A hA
    exact (rowCount_finite_iff (pairing '' A)).mpr hA
  have hb := h natRowCount hf
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
  let A := pairing.symm '' initialRows n
  have hA : A ∈ natFubiniFin := by
    change pairing '' (pairing.symm '' initialRows n) ∈ fubiniFin
    simpa [image_image] using initialRows_mem n
  have hv : natRowCount A = n := by
    change rowCount (pairing '' (pairing.symm '' initialRows n)) = n
    simpa [image_image] using rowCount_initialRows n
  have hle := le_iSup
    (fun B : {B : Set ℕ // B ∈ natFubiniFin} => natRowCount B.val) ⟨A, hA⟩
  change natRowCount A ≤ _ at hle
  rw [hv] at hle
  exact (not_lt_of_ge hle) hn

/-- Exact affirmative answer to Question 8.4 on the base ℕ. -/
theorem question_8_4 :
    ∃ I : Set (Set ℕ), IsSetIdeal I ∧ LGBPlNat I ∧ ¬ LGBPs I :=
  ⟨natFubiniFin, natFubiniFin_isIdeal, natFubiniFin_lgbpl, natFubiniFin_not_lgbps⟩

#print axioms fin_fubini_fin_separates
#print axioms question_8_4

end LocalToGlobalSubmeasureSeparation
