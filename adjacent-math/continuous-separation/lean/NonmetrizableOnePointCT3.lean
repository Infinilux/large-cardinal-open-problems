import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Pairing

open Set Filter Topology
open scoped Classical

namespace ContinuousSeparation.OnePoint

/-- The isolated points `(n,i)` (zero-based rows) together with the point `none`. -/
def X (ι : Type*) := Option (ℕ × ι)

variable {ι : Type*}

def apex : X ι := none
def point (n : ℕ) (i : ι) : X ι := some (n, i)

private theorem point_ne_apex (n : ℕ) (i : ι) : point n i ≠ apex := by
  intro h
  nomatch h

/-- The first `a` rows, together with the vertical branches in `C`. -/
def envelope (a : ℕ) (C : Set ι) : Set (X ι) :=
  {x | match x with
    | none => False
    | some (n, i) => n < a ∨ i ∈ C}

@[simp] theorem apex_not_mem_envelope (a : ℕ) (C : Set ι) :
    apex ∉ envelope a C := id

@[simp] theorem point_mem_envelope (n a : ℕ) (i : ι) (C : Set ι) :
    point n i ∈ envelope a C ↔ n < a ∨ i ∈ C := Iff.rfl

private theorem envelope_mono {a b : ℕ} {C D : Set ι} (hab : a ≤ b) (hCD : C ⊆ D) :
    envelope a C ⊆ envelope b D := by
  intro x hx
  cases x with
  | none => exact hx
  | some x =>
    rcases x with ⟨n, i⟩
    exact hx.elim (fun h => Or.inl (lt_of_lt_of_le h hab)) (fun h => Or.inr (hCD h))

instance : TopologicalSpace (X ι) where
  IsOpen U := apex ∈ U → ∃ a C, C.Finite ∧ (envelope a C)ᶜ ⊆ U
  isOpen_univ := fun _ => ⟨0, ∅, finite_empty, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV h
    obtain ⟨a, C, hC, hCU⟩ := hU h.1
    obtain ⟨b, D, hD, hDV⟩ := hV h.2
    refine ⟨max a b, C ∪ D, hC.union hD, fun x hx => ⟨?_, ?_⟩⟩
    · exact hCU (fun he => hx (envelope_mono (le_max_left _ _) subset_union_left he))
    · exact hDV (fun he => hx (envelope_mono (le_max_right _ _) subset_union_right he))
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, hUS, hU⟩ := mem_sUnion.mp h
    obtain ⟨a, C, hC, hCU⟩ := hS U hUS hU
    exact ⟨a, C, hC, hCU.trans (subset_sUnion_of_mem hUS)⟩

theorem isOpen_of_apex_not_mem {U : Set (X ι)} (h : apex ∉ U) : IsOpen U :=
  fun hU => (h hU).elim

theorem isClopen_envelope (a : ℕ) {C : Set ι} (hC : C.Finite) :
    IsClopen (envelope a C) :=
  ⟨⟨fun _ => ⟨a, C, hC, Subset.rfl⟩⟩,
    isOpen_of_apex_not_mem (apex_not_mem_envelope a C)⟩

theorem isClopen_of_subset_envelope {A : Set (X ι)} {a : ℕ} {C : Set ι} (hC : C.Finite)
    (hA : A ⊆ envelope a C) : IsClopen A :=
  ⟨⟨fun _ => ⟨a, C, hC, compl_subset_compl.mpr hA⟩⟩,
    isOpen_of_apex_not_mem (fun h => apex_not_mem_envelope a C (hA h))⟩

theorem singleton_isolated (n : ℕ) (i : ι) : IsClopen ({point n i} : Set (X ι)) :=
  isClopen_of_subset_envelope (a := n+1) (C := ∅) finite_empty
    (singleton_subset_iff.mpr ((point_mem_envelope _ _ _ _).mpr (Or.inl (Nat.lt_succ_self _))))

private theorem separate_isolated (n : ℕ) (i : ι) {y : X ι} (h : point n i ≠ y) :
    ∃ U V : Set (X ι), IsOpen U ∧ IsOpen V ∧ point n i ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  ⟨{point n i}, {point n i}ᶜ, (singleton_isolated n i).isOpen,
   (singleton_isolated n i).isClosed.isOpen_compl, rfl, fun hm => h hm.symm, disjoint_compl_right⟩

instance : T2Space (X ι) := by
  apply (t2Space_iff (X ι)).mpr
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => exact (h rfl).elim
    | some x =>
      rcases x with ⟨n, i⟩
      obtain ⟨U, V, hU, hV, hy, hx, hd⟩ := separate_isolated n i h.symm
      exact ⟨V, U, hV, hU, hx, hy, hd.symm⟩
  | some x =>
    rcases x with ⟨n, i⟩
    exact separate_isolated n i h

private theorem apex_nhds {U : Set (X ι)} (hU : U ∈ 𝓝 (apex : X ι)) :
    ∃ a C, C.Finite ∧ (envelope a C)ᶜ ⊆ U := by
  obtain ⟨V, hVU, hV, hp⟩ := mem_nhds_iff.mp hU
  obtain ⟨a, C, hC, hCV⟩ := hV hp
  exact ⟨a, C, hC, hCV.trans hVU⟩

/-- The apex has no countable neighborhood basis. -/
theorem not_firstCountable [Uncountable ι] : ¬ FirstCountableTopology (X ι) := by
  intro h
  obtain ⟨U, hU⟩ := (𝓝 (apex : X ι)).exists_antitone_basis
  choose a C hC hsub using fun n : ℕ => apex_nhds (show U n ∈ 𝓝 (apex : X ι) from
    hU.1.mem_of_mem (i := n) trivial)
  have hcount : (⋃ n, C n).Countable := countable_iUnion fun n => (hC n).countable
  have hne : (⋃ n, C n) ≠ univ := fun he => (not_countable_univ (α := ι)) (he ▸ hcount)
  obtain ⟨i, -, hi⟩ := not_subset.mp (fun h => hne (eq_univ_of_univ_subset h))
  have hN : (envelope 0 ({i} : Set ι))ᶜ ∈ 𝓝 (apex : X ι) :=
    (isClopen_envelope 0 (finite_singleton i)).isClosed.isOpen_compl.mem_nhds
      (apex_not_mem_envelope _ _)
  obtain ⟨n, -, hn⟩ := hU.1.mem_iff.mp hN
  have hx : point (a n) i ∈ (envelope (a n) (C n))ᶜ := by
    change ¬ (a n < a n ∨ i ∈ C n)
    exact fun hx => hx.elim (Nat.lt_irrefl _) (fun hx => hi (mem_iUnion.mpr ⟨n, hx⟩))
  exact (hn (hsub n hx)) ((point_mem_envelope _ _ _ _).mpr (Or.inr rfl))

theorem not_metrizable [Uncountable ι] : ¬ TopologicalSpace.MetrizableSpace (X ι) :=
  fun _h => not_firstCountable (ι := ι) inferInstance

theorem apex_not_isolated [Uncountable ι] : ¬ IsOpen ({apex} : Set (X ι)) := by
  intro hopen
  obtain ⟨a, C, hC, hsub⟩ := hopen (show apex ∈ ({apex} : Set (X ι)) from rfl)
  have hne : C ≠ univ := fun he => (not_countable_univ (α := ι)) (he ▸ hC.countable)
  obtain ⟨i, -, hi⟩ := not_subset.mp (fun h => hne (eq_univ_of_univ_subset h))
  have hx : point a i ∈ (envelope a C)ᶜ := by
    change ¬ (a < a ∨ i ∈ C)
    exact fun hx => hx.elim (Nat.lt_irrefl _) hi
  exact point_ne_apex a i (hsub hx)

/-- Exactly one nonisolated point. -/
theorem not_isolated_iff [Uncountable ι] (x : X ι) :
    ¬ IsOpen ({x} : Set (X ι)) ↔ x = apex := by
  cases x with
  | none => exact ⟨fun _ => rfl, fun _ => apex_not_isolated⟩
  | some x =>
    rcases x with ⟨n, i⟩
    exact ⟨fun h => (h (singleton_isolated n i).isOpen).elim, fun h => (point_ne_apex n i h).elim⟩

attribute [local instance] TopologicalSpace.vietoris

/-- Nonempty closed subsets of the one-point space with the full Vietoris topology. -/
def ClosedStar (ι : Type*) := {F : Set (X ι) // IsClosed F ∧ F.Nonempty}

instance : TopologicalSpace (ClosedStar ι) :=
  inferInstanceAs (TopologicalSpace {F : Set (X ι) // IsClosed F ∧ F.Nonempty})

/-- Point–closed-set separation domain. -/
def PointClosed (ι : Type*) := {p : X ι × ClosedStar ι // p.1 ∉ p.2.1}

instance : TopologicalSpace (PointClosed ι) :=
  inferInstanceAs (TopologicalSpace {p : X ι × ClosedStar ι // p.1 ∉ p.2.1})

/-- The point–closed-set continuous closed cover separation axiom CT₃. -/
def CT3 (ι : Type*) : Prop :=
  ∃ f : PointClosed ι → ClosedStar ι × ClosedStar ι,
    Continuous f ∧ ∀ p, p.1.1 ∉ (f p).1.1 ∧
      Disjoint p.1.2.1 (f p).2.1 ∧ (f p).1.1 ∪ (f p).2.1 = univ

private def upper (U : Set (X ι)) : Set (ClosedStar ι) := {F | F.1 ⊆ U}
private def lower (U : Set (X ι)) : Set (ClosedStar ι) := {F | (F.1 ∩ U).Nonempty}

private theorem isOpen_upper {U : Set (X ι)} (hU : IsOpen U) : IsOpen (upper U) :=
  hU.powerset_vietoris.preimage continuous_subtype_val

private theorem isOpen_lower {U : Set (X ι)} (hU : IsOpen U) : IsOpen (lower U) :=
  (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hU).preimage continuous_subtype_val

/-- Branches with at least one point in the set no earlier than row `a`. -/
def branches (a : ℕ) (F : Set (X ι)) : Set ι :=
  {i | ∃ n, a ≤ n ∧ point n i ∈ F}

private def tail (a : ℕ) (i : ι) : Set (X ι) :=
  {x | ∃ n, a ≤ n ∧ x = point n i}

private def band (a b : ℕ) (i : ι) : Set (X ι) :=
  {x | ∃ n, a ≤ n ∧ n < b ∧ x = point n i}

private theorem isOpen_tail (a : ℕ) (i : ι) : IsOpen (tail a i) := by
  refine isOpen_of_apex_not_mem ?_
  rintro ⟨n, -, h⟩
  exact point_ne_apex n i h.symm

private theorem clopen_band (a b : ℕ) (i : ι) : IsClopen (band a b i) := by
  apply isClopen_of_subset_envelope (a := b) (C := ∅) finite_empty
  rintro _ ⟨n, -, hn, rfl⟩
  exact (point_mem_envelope _ _ _ _).mpr (Or.inl hn)

private theorem mem_lower_tail_iff {a : ℕ} {i : ι} {F : ClosedStar ι} :
    F ∈ lower (tail a i) ↔ i ∈ branches a F.1 := by
  exact ⟨fun ⟨_, hx, n, ha, e⟩ => ⟨n, ha, e ▸ hx⟩,
    fun ⟨n, ha, hx⟩ => ⟨point n i, hx, n, ha, rfl⟩⟩

private theorem mem_lower_band_imp_branch {a b : ℕ} {i : ι} {F : ClosedStar ι}
    (h : F ∈ lower (band a b i)) : i ∈ branches a F.1 := by
  obtain ⟨_, hF, n, ha, -, rfl⟩ := h
  exact ⟨n, ha, hF⟩

private theorem branches_subset_of_subset_envelope {a : ℕ} {C : Set ι} {F : Set (X ι)}
    (h : F ⊆ envelope a C) : branches a F ⊆ C := by
  rintro i ⟨n, ha, hF⟩
  exact ((point_mem_envelope _ _ _ _).mp (h hF)).resolve_left (Nat.not_lt.mpr ha)

private theorem subset_envelope_branches {a : ℕ} {F : Set (X ι)} (hF : apex ∉ F) :
    F ⊆ envelope a (branches a F) := by
  intro x hx
  cases x with
  | none => exact (hF hx).elim
  | some y =>
    rcases y with ⟨n, i⟩
    exact (point_mem_envelope _ _ _ _).mpr
      (or_iff_not_imp_left.mpr fun h => ⟨n, Nat.le_of_not_gt h, hx⟩)

private theorem closed_avoiding_apex {F : ClosedStar ι} (hF : apex ∉ F.1) :
    ∃ a C, C.Finite ∧ F.1 ⊆ envelope a C := by
  obtain ⟨a, C, hC, hsub⟩ := F.2.1.isOpen_compl (show apex ∈ F.1ᶜ from hF)
  exact ⟨a, C, hC, compl_subset_compl.mp hsub⟩

/-- A hyperspace test bounds the number of tail branches and asks each to meet the band. -/
def test (a b m : ℕ) : Set (ClosedStar ι) :=
  {F | apex ∉ F.1 ∧ (branches a F.1).encard ≤ (m : ℕ∞) ∧
       ∀ i ∈ branches a F.1, F ∈ lower (band a b i)}

private theorem open_local_test {a b m : ℕ} {F : ClosedStar ι} (hF : F ∈ test a b m) :
    ∃ V : Set (ClosedStar ι), IsOpen V ∧ F ∈ V ∧
      ∀ G ∈ V, G ∈ test a b m ∧ branches a G.1 = branches a F.1 := by
  let C := branches a F.1
  have hC : C.Finite := finite_of_encard_le_coe hF.2.1
  let V := upper (envelope a C) ∩ ⋂ i ∈ C, lower (band a b i)
  have hV : IsOpen V := (isOpen_upper (isClopen_envelope _ hC).isOpen).inter
    (hC.isOpen_biInter fun i _ => isOpen_lower (clopen_band _ _ _).isOpen)
  have hFV : F ∈ V := ⟨subset_envelope_branches hF.1, mem_iInter₂.mpr hF.2.2⟩
  refine ⟨V, hV, hFV, fun G hGV => ?_⟩
  have hG1 : G.1 ⊆ envelope a C := hGV.1
  have hG2 : ∀ i ∈ C, G ∈ lower (band a b i) := mem_iInter₂.mp hGV.2
  have heq : branches a G.1 = C := Subset.antisymm (branches_subset_of_subset_envelope hG1)
    (fun _ hi => mem_lower_band_imp_branch (hG2 _ hi))
  refine ⟨⟨fun hp => apex_not_mem_envelope _ _ (hG1 hp), ?_, ?_⟩, heq⟩
  · rw [heq]
    exact hF.2.1
  · rw [heq]
    exact hG2

private theorem open_test (a b m : ℕ) : IsOpen (test (ι := ι) a b m) := by
  rw [isOpen_iff_mem_nhds]
  intro F hF
  obtain ⟨V, hV, hFV, hsub⟩ := open_local_test hF
  exact mem_of_superset (hV.mem_nhds hFV) (fun G hG => (hsub G hG).1)

private theorem not_test_nhds_too_many {a b m : ℕ} {F : ClosedStar ι}
    (h : ¬ (branches a F.1).encard ≤ (m : ℕ∞)) : (test a b m)ᶜ ∈ 𝓝 F := by
  have hh : ((m+1 : ℕ) : ℕ∞) ≤ (branches a F.1).encard := by
    cases henc : (branches a F.1).encard with
    | top => exact le_top
    | coe k =>
      have hk : m < k := by simpa [henc] using lt_of_not_ge h
      exact_mod_cast Nat.succ_le_of_lt hk
  obtain ⟨C, hCsub, hCC⟩ := exists_subset_encard_eq hh
  have hC := finite_of_encard_eq_coe hCC
  let V : Set (ClosedStar ι) := ⋂ i ∈ C, lower (tail a i)
  have hV : IsOpen V := hC.isOpen_biInter fun i _ => isOpen_lower (isOpen_tail _ _)
  have hFV : F ∈ V := mem_iInter₂.mpr fun i hi => mem_lower_tail_iff.mpr (hCsub hi)
  refine mem_of_superset (hV.mem_nhds hFV) (fun G hG hT => ?_)
  have hsub : C ⊆ branches a G.1 :=
    fun i hi => mem_lower_tail_iff.mp (mem_iInter₂.mp hG i hi)
  have hbad : ((m+1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hCC ▸ (encard_le_encard hsub).trans hT.2.1
  exact (Nat.not_succ_le_self _) (by exact_mod_cast hbad)

private theorem not_test_nhds_missing {a b m : ℕ} {F : ClosedStar ι} {i : ι}
    (hi : i ∈ branches a F.1) (h : F ∉ lower (band a b i)) :
    (test a b m)ᶜ ∈ 𝓝 F := by
  let V := lower (tail a i) ∩ upper (band a b i)ᶜ
  have hV : IsOpen V :=
    (isOpen_lower (isOpen_tail _ _)).inter (isOpen_upper (clopen_band _ _ _).isClosed.isOpen_compl)
  have hFV : F ∈ V :=
    ⟨mem_lower_tail_iff.mpr hi, fun _ hx hb => h ⟨_, hx, hb⟩⟩
  refine mem_of_superset (hV.mem_nhds hFV) (fun G hG hT => ?_)
  obtain ⟨x, hx, hb⟩ := hT.2.2 i (mem_lower_tail_iff.mp hG.1)
  exact hG.2 hx hb

private theorem not_test_nhds_apex {a b m : ℕ} {F : ClosedStar ι}
    (hp : apex ∈ F.1) (hcard : (branches a F.1).encard ≤ (m : ℕ∞)) : (test a b m)ᶜ ∈ 𝓝 F := by
  let C := branches a F.1
  let B : Set (X ι) := {x | ∃ n i, a ≤ n ∧ n < b ∧ i ∉ C ∧ x = point n i}
  have hC : C.Finite := finite_of_encard_le_coe hcard
  have hB : IsClosed B :=
    (isClopen_of_subset_envelope (a := b) (C := ∅) finite_empty (by
      rintro _ ⟨n, i, -, hn, -, rfl⟩
      exact (point_mem_envelope _ _ _ _).mpr (Or.inl hn))).isClosed
  let V := upper Bᶜ ∩ lower (envelope (max a b) C)ᶜ
  have hV : IsOpen V := (isOpen_upper hB.isOpen_compl).inter
    (isOpen_lower (isClopen_envelope _ hC).isClosed.isOpen_compl)
  have hFV : F ∈ V := ⟨fun x hx h => by
    obtain ⟨n, i, ha, -, hi, rfl⟩ := h
    exact hi ⟨n, ha, hx⟩,
    ⟨apex, hp, apex_not_mem_envelope _ _⟩⟩
  refine mem_of_superset (hV.mem_nhds hFV) (fun G hG hT => ?_)
  obtain ⟨x, hx, hxE⟩ := hG.2
  cases x with
  | none => exact hT.1 hx
  | some x =>
    rcases x with ⟨n, i⟩
    change ¬ (n < max a b ∨ i ∈ C) at hxE
    have ha : a ≤ n := (le_max_left _ _).trans (Nat.le_of_not_gt (fun h => hxE (Or.inl h)))
    have hi : i ∉ C := fun h => hxE (Or.inr h)
    obtain ⟨_, hG', k, hak, hkb, rfl⟩ := hT.2.2 i ⟨n, ha, hx⟩
    exact hG.1 hG' ⟨k, i, hak, hkb, hi, rfl⟩

private theorem closed_test (a b m : ℕ) : IsClosed (test (ι := ι) a b m) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro F hF
  by_cases hcard : (branches a F.1).encard ≤ (m : ℕ∞)
  · by_cases hp : apex ∈ F.1
    · exact not_test_nhds_apex hp hcard
    · have hbad : ¬ (∀ i ∈ branches a F.1, F ∈ lower (band a b i)) :=
        fun h => hF ⟨hp, hcard, h⟩
      push Not at hbad
      obtain ⟨i, hi, hbad⟩ := hbad
      exact not_test_nhds_missing hi hbad
  · exact not_test_nhds_too_many hcard

theorem isClopen_test (a b m : ℕ) : IsClopen (test (ι := ι) a b m) :=
  ⟨closed_test a b m, open_test a b m⟩

private theorem test_covers {F : ClosedStar ι} (hp : apex ∉ F.1) :
    ∃ a b m : ℕ, F ∈ test a b m := by
  obtain ⟨a, C, hC, hcont⟩ := closed_avoiding_apex hp
  let D := branches a F.1
  have hD : D.Finite := hC.subset (branches_subset_of_subset_envelope hcont)
  obtain ⟨m, hm⟩ := hD.exists_encard_eq_coe
  choose n hn hF using fun i : D => (show ∃ n, a ≤ n ∧ point n i.1 ∈ F.1 from i.2)
  let b := hD.toFinset.attach.sup (fun i => n ⟨i.1, hD.mem_toFinset.mp i.2⟩) + 1
  refine ⟨a, b, m, hp, hm.le, fun i hi => ?_⟩
  let j : D := ⟨i, hi⟩
  refine ⟨point (n j) i, hF j, n j, hn j, ?_, rfl⟩
  apply Nat.lt_succ_of_le
  apply Finset.le_sup (f := fun i : {i // i ∈ hD.toFinset} =>
    n ⟨i.1, hD.mem_toFinset.mp i.2⟩) (b := ⟨i, hD.mem_toFinset.mpr hi⟩)
  exact Finset.mem_attach _ _

/-- A surjective enumeration is enough: the apex argument excludes a finite cube,
so no monotonicity of this enumeration is required. -/
private def triple (n : ℕ) : ℕ × ℕ × ℕ :=
  ((Nat.unpair n).1, (Nat.unpair (Nat.unpair n).2).1, (Nat.unpair (Nat.unpair n).2).2)

private def trial (t : ℕ × ℕ × ℕ) : Set (ClosedStar ι) := test t.1 t.2.1 t.2.2

private def size (t : ℕ × ℕ × ℕ) := max t.1 (max t.2.1 t.2.2)

private theorem trial_cover {F : ClosedStar ι} (hp : apex ∉ F.1) :
    ∃ n, F ∈ trial (triple n) := by
  obtain ⟨a, b, m, h⟩ := test_covers hp
  exact ⟨Nat.pair a (Nat.pair b m), by simpa [trial, triple, Nat.unpair_pair] using h⟩

private noncomputable def index (F : ClosedStar ι) :=
  if hp : apex ∉ F.1 then Nat.find (trial_cover hp) else 0

private theorem index_success {F : ClosedStar ι} (hp : apex ∉ F.1) :
    F ∈ trial (triple (index F)) := by
  rw [index, dite_eq_left hp]
  exact Nat.find_spec (trial_cover hp)

private theorem index_min {F : ClosedStar ι} (hp : apex ∉ F.1) {n : ℕ}
    (hn : n < index F) : F ∉ trial (triple n) := by
  rw [index, dite_eq_left hp] at hn
  exact Nat.find_min (trial_cover hp) hn

private theorem index_eq {F : ClosedStar ι} {n : ℕ} (hF : F ∈ trial (triple n))
    (hmin : ∀ k < n, F ∉ trial (triple k)) : index F = n := by
  have hp : apex ∉ F.1 := hF.1
  apply Nat.le_antisymm
  · rw [index, dite_eq_left hp]
    exact Nat.find_min' (trial_cover hp) hF
  · by_contra! h
    exact hmin _ h (index_success hp)

/-- The clopen envelope selected for a closed set avoiding the apex. -/
private noncomputable def chosenEnvelope (F : ClosedStar ι) : Set (X ι) :=
  let t := triple (index F)
  envelope (size t) (branches t.1 F.1)

private theorem chosenEnvelope_clopen {F : ClosedStar ι} (hp : apex ∉ F.1) :
    IsClopen (chosenEnvelope F) :=
  isClopen_envelope _ (finite_of_encard_le_coe (index_success hp).2.1)

private theorem subset_chosenEnvelope {F : ClosedStar ι} (hp : apex ∉ F.1) :
    F.1 ⊆ chosenEnvelope F :=
  (subset_envelope_branches hp).trans (envelope_mono (le_max_left _ _) Subset.rfl)

private theorem chosenEnvelope_apex {F : ClosedStar ι} : apex ∉ chosenEnvelope F :=
  apex_not_mem_envelope _ _

private theorem chosenEnvelope_locally_constant {F : ClosedStar ι} (hp : apex ∉ F.1) :
    ∃ V : Set (ClosedStar ι), IsOpen V ∧ F ∈ V ∧
      ∀ G ∈ V, apex ∉ G.1 ∧ chosenEnvelope G = chosenEnvelope F := by
  let n := index F
  obtain ⟨W, hW, hFW, hWsub⟩ := open_local_test (index_success hp)
  let V := W ∩ ⋂ k : Fin n, (trial (triple k))ᶜ
  have hV : IsOpen V := hW.inter
    (isOpen_iInter_of_finite fun k => (closed_test _ _ _).isOpen_compl)
  have hFV : F ∈ V := ⟨hFW, mem_iInter.mpr fun k => index_min hp k.isLt⟩
  refine ⟨V, hV, hFV, fun G hG => ?_⟩
  obtain ⟨hGT, heq⟩ := hWsub G hG.1
  have hEq : index G = n := index_eq hGT (fun k hk => mem_iInter.mp hG.2 ⟨k, hk⟩)
  refine ⟨hGT.1, ?_⟩
  simp only [chosenEnvelope, hEq, heq, n]

private theorem exclude_small_tests {F : ClosedStar ι} (hp : apex ∈ F.1) (n : ℕ) :
    ∃ V : Set (ClosedStar ι), IsOpen V ∧ F ∈ V ∧
      ∀ G ∈ V, apex ∉ G.1 → ∀ i : ι, point n i ∈ chosenEnvelope G := by
  let I := Fin (n+1) × Fin (n+1) × Fin (n+1)
  let castT (t : I) : ℕ × ℕ × ℕ := (t.1, t.2.1, t.2.2)
  let V : Set (ClosedStar ι) := ⋂ t : I, (trial (castT t))ᶜ
  have hV : IsOpen V := isOpen_iInter_of_finite fun _ => (closed_test _ _ _).isOpen_compl
  have hFV : F ∈ V := mem_iInter.mpr (fun _ h => h.1 hp)
  refine ⟨V, hV, hFV, fun G hG hpG i => ?_⟩
  apply (point_mem_envelope _ _ _ _).mpr
  left
  let t := triple (index G)
  change n < size t
  by_contra! hle
  have h1 : t.1 < n+1 := Nat.lt_succ_of_le ((le_max_left _ _).trans hle)
  have h2 : t.2.1 < n+1 := Nat.lt_succ_of_le ((le_max_left _ _).trans
    ((le_max_right _ _).trans hle))
  have h3 : t.2.2 < n+1 := Nat.lt_succ_of_le ((le_max_right _ _).trans
    ((le_max_right _ _).trans hle))
  let t' : I := (⟨t.1, h1⟩, ⟨t.2.1, h2⟩, ⟨t.2.2, h3⟩)
  exact mem_iInter.mp hG t' (index_success hpG)

private theorem exists_point_of_ne {x : X ι} (hx : x ≠ apex) : ∃ n i, x = point n i := by
  cases x with
  | none => exact (hx rfl).elim
  | some x =>
    rcases x with ⟨n, i⟩
    exact ⟨n, i, rfl⟩

private def useEnvelope (p : PointClosed ι) :=
  apex ∉ p.1.2.1 ∧ p.1.1 ∉ chosenEnvelope p.1.2

private theorem isolated_of_not_useEnvelope {p : PointClosed ι} (h : ¬ useEnvelope p) :
    p.1.1 ≠ apex := by
  intro e
  exact h ⟨e ▸ p.2, e.symm ▸ chosenEnvelope_apex⟩

private noncomputable def chosenA (p : PointClosed ι) : Set (X ι) :=
  if useEnvelope p then chosenEnvelope p.1.2 else {p.1.1}ᶜ

private theorem chosenA_clopen (p : PointClosed ι) : IsClopen (chosenA p) := by
  unfold chosenA
  split_ifs with h
  · exact chosenEnvelope_clopen h.1
  · obtain ⟨n, i, e⟩ := exists_point_of_ne (isolated_of_not_useEnvelope h)
    rw [e]
    exact (singleton_isolated n i).compl

private theorem chosenA_avoids (p : PointClosed ι) : p.1.1 ∉ chosenA p := by
  unfold chosenA
  split_ifs with h
  · exact h.2
  · simp

private theorem subset_chosenA (p : PointClosed ι) : p.1.2.1 ⊆ chosenA p := by
  unfold chosenA
  split_ifs with h
  · exact subset_chosenEnvelope h.1
  · exact fun x hx h => p.2 ((mem_singleton_iff.mp h) ▸ hx)

private noncomputable def separator (p : PointClosed ι) : ClosedStar ι × ClosedStar ι :=
  (⟨chosenA p, (chosenA_clopen p).isClosed, p.1.2.2.2.mono (subset_chosenA p)⟩,
    ⟨(chosenA p)ᶜ, (chosenA_clopen p).isOpen.isClosed_compl, ⟨p.1.1, chosenA_avoids p⟩⟩)

private def rect (U : Set (X ι)) (V : Set (ClosedStar ι)) : Set (PointClosed ι) :=
  Subtype.val ⁻¹' (U ×ˢ V)

private theorem isOpen_rect {U : Set (X ι)} {V : Set (ClosedStar ι)}
    (hU : IsOpen U) (hV : IsOpen V) : IsOpen (rect U V) :=
  (hU.prod hV).preimage continuous_subtype_val

private theorem chosenA_locally_constant (p : PointClosed ι) :
    ∃ W : Set (PointClosed ι), IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, chosenA q = chosenA p := by
  by_cases hp : apex ∉ p.1.2.1
  · obtain ⟨V, hV, hFV, hVV⟩ := chosenEnvelope_locally_constant hp
    by_cases he : p.1.1 ∈ chosenEnvelope p.1.2
    · have hnot : ¬ useEnvelope p := fun h => h.2 he
      obtain ⟨n, i, e⟩ := exists_point_of_ne (isolated_of_not_useEnvelope hnot)
      let U : Set (X ι) := {p.1.1}
      have hU : IsOpen U := by
        change IsOpen ({p.1.1} : Set (X ι))
        rw [e]
        exact (singleton_isolated n i).isOpen
      refine ⟨rect U V, isOpen_rect hU hV, ⟨rfl, hFV⟩, fun q hq => ?_⟩
      have hqeq : q.1.1 = p.1.1 := hq.1
      have hqE := (hVV q.1.2 hq.2).2
      have hqnot : ¬ useEnvelope q := by
        intro h
        exact h.2 (by rwa [hqeq, hqE])
      simp only [chosenA, ite_eq_right hnot, ite_eq_right hqnot, hqeq]
    · have hu : IsOpen (chosenEnvelope p.1.2)ᶜ := (chosenEnvelope_clopen hp).isClosed.isOpen_compl
      refine ⟨rect (chosenEnvelope p.1.2)ᶜ V, isOpen_rect hu hV, ⟨he, hFV⟩, fun q hq => ?_⟩
      obtain ⟨hqn, hqE⟩ := hVV q.1.2 hq.2
      have hqnot : q.1.1 ∉ chosenEnvelope q.1.2 := hqE.symm ▸ hq.1
      simp only [chosenA, ite_eq_left (show useEnvelope p from ⟨hp, he⟩),
        ite_eq_left (show useEnvelope q from ⟨hqn, hqnot⟩), hqE]
  · have hp' : apex ∈ p.1.2.1 := Classical.not_not.mp hp
    have hnot : ¬ useEnvelope p := fun h => hp h.1
    obtain ⟨n, i, e⟩ := exists_point_of_ne (isolated_of_not_useEnvelope hnot)
    obtain ⟨V, hV, hFV, hVV⟩ := exclude_small_tests hp' n
    let U : Set (X ι) := {p.1.1}
    have hU : IsOpen U := by
      change IsOpen ({p.1.1} : Set (X ι))
      rw [e]
      exact (singleton_isolated n i).isOpen
    refine ⟨rect U V, isOpen_rect hU hV, ⟨rfl, hFV⟩, fun q hq => ?_⟩
    have hqeq : q.1.1 = p.1.1 := hq.1
    have hqnot : ¬ useEnvelope q := by
      intro h
      apply h.2
      rw [hqeq, e]
      exact hVV q.1.2 hq.2 h.1 i
    simp only [chosenA, ite_eq_right hnot, ite_eq_right hqnot, hqeq]

private theorem continuous_separator : Continuous (separator (ι := ι)) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨W, hW, hWp, hsub⟩ := chosenA_locally_constant p
  refine mem_of_superset (hW.mem_nhds hWp) (fun q hq => ?_)
  have he : separator q = separator p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp only [separator, hsub q hq]
  change separator p ∈ V at hp
  change separator q ∈ V
  rwa [he]

/-- The one-point space satisfies CT₃, regardless of the branch cardinality. -/
theorem ct3 : CT3 ι := by
  refine ⟨separator, continuous_separator, fun p => ⟨chosenA_avoids p, ?_, union_compl_self _⟩⟩
  · exact Set.disjoint_left.mpr (fun _ hz hc => hc (subset_chosenA p hz))

private theorem uncountable_sets_nat : Uncountable (Set ℕ) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hs
  obtain ⟨n, hn⟩ := hs {k | k ∉ f k}
  have he : n ∈ f n ↔ n ∉ f n := calc
    (n ∈ f n) ↔ n ∈ {k | k ∉ f k} := by rw [← hn]
    _ ↔ n ∉ f n := Iff.rfl
  by_cases h : n ∈ f n
  · exact (he.mp h) h
  · exact h (he.mpr h)

/-- Explicit Hausdorff nonmetrizable CT₃ witness with exactly one nonisolated point.
It answers the CT₃ part of Problem 9.3 and refutes the implication in Problem 9.4. -/
theorem concrete_counterexample :
    T2Space (X (Set ℕ)) ∧ ¬ TopologicalSpace.MetrizableSpace (X (Set ℕ)) ∧
      CT3 (Set ℕ) ∧ ∃! x : X (Set ℕ), ¬ IsOpen ({x} : Set (X (Set ℕ))) := by
  have : Uncountable (Set ℕ) := uncountable_sets_nat
  exact ⟨inferInstance, not_metrizable, ct3, apex, apex_not_isolated,
    fun _ h => (not_isolated_iff _).mp h⟩

#print axioms not_firstCountable
#print axioms isClopen_test
#print axioms ct3
#print axioms concrete_counterexample

end ContinuousSeparation.OnePoint
