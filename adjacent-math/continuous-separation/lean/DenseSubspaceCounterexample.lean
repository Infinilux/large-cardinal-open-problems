import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

open Set Topology

namespace ContinuousSeparation

/-- The dense real subspace `ℚ ∪ [0,1]`, with its subspace topology. -/
def rationalInterval : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∪ Icc 0 1

abbrev X := ↥rationalInterval
abbrev I := ↥(Icc (0 : ℝ) 1)

def embedI (x : I) : X := ⟨x.1, Or.inr x.2⟩

theorem continuous_embedI : Continuous embedI :=
  continuous_subtype_val.subtype_mk _

theorem dense_rationalInterval : Dense rationalInterval :=
  (Rat.denseRange_cast (𝕜 := ℝ)).mono Set.subset_union_left

attribute [local instance] TopologicalSpace.vietoris

/-- The space of nonempty closed subsets, with the topology induced by the full powerset
Vietoris topology (not the Hausdorff-metric topology). -/
def NonemptyClosed (Y : Type*) [TopologicalSpace Y] :=
  {s : Set Y // IsClosed s ∧ s.Nonempty}

instance (Y : Type*) [TopologicalSpace Y] : TopologicalSpace (NonemptyClosed Y) :=
  inferInstanceAs (TopologicalSpace {s : Set Y // IsClosed s ∧ s.Nonempty})

abbrev DistinctPairs (Y : Type*) := {p : Y × Y // p.1 ≠ p.2}

/-- Continuous separation by a pair of nonempty closed sets, each avoiding its input. -/
def CT2 (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ φ : DistinctPairs Y → NonemptyClosed Y × NonemptyClosed Y,
    Continuous φ ∧ ∀ p,
      p.1.1 ∉ (φ p).1.1 ∧ p.1.2 ∉ (φ p).2.1 ∧
        (φ p).1.1 ∪ (φ p).2.1 = Set.univ

private def realInterval (a b : ℝ) : Set X :=
  (Subtype.val : X → ℝ) ⁻¹' Ioo a b

private lemma height_not_mem (a : ℝ) (ha : Irrational a) (hout : a ∉ Icc (0 : ℝ) 1) :
    a ∉ rationalInterval := fun h => h.elim ha hout

private lemma clopen_realInterval (a b : ℝ) (ha : a ∉ rationalInterval)
    (hb : b ∉ rationalInterval) : IsClopen (realInterval a b) := by
  have eq : realInterval a b = (Subtype.val : X → ℝ) ⁻¹' Icc a b := by
    ext z
    change a < z.val ∧ z.val < b ↔ a ≤ z.val ∧ z.val ≤ b
    have hza : a ≠ z.val := fun h => ha (h.symm ▸ z.property)
    have hzb : z.val ≠ b := fun h => hb (h ▸ z.property)
    exact ⟨fun h => ⟨h.1.le, h.2.le⟩, fun h => ⟨lt_of_le_of_ne h.1 hza, lt_of_le_of_ne h.2 hzb⟩⟩
  exact ⟨eq ▸ isClosed_Icc.preimage continuous_subtype_val,
    isOpen_Ioo.preimage continuous_subtype_val⟩

private lemma outside_clopen_basis {z : X} (hz : z.val ∉ Icc (0 : ℝ) 1)
    {U : Set X} (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ C : Set X, IsClopen C ∧ z ∈ C ∧ C ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z.val hzU
  have hlow : z.val - ε < z.val := by linarith
  have hhigh : z.val < z.val + ε := by linarith
  have hor : z.val < 0 ∨ 1 < z.val := by
    by_contra hn
    push Not at hn
    exact hz hn
  suffices hs : ∃ a b : ℝ, a ∉ rationalInterval ∧ b ∉ rationalInterval ∧
      z.val - ε < a ∧ a < z.val ∧ z.val < b ∧ b < z.val + ε by
    rcases hs with ⟨a,b,ha,hb,ha',haz,hzb,hb'⟩
    refine ⟨realInterval a b, clopen_realInterval _ _ ha hb, ⟨haz,hzb⟩, ?_⟩
    intro w hw
    apply hball
    change a < w.val ∧ w.val < b at hw
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  rcases hor with hz0 | hz1
  · obtain ⟨a, ha, ha', haz⟩ := exists_irrational_btwn hlow
    obtain ⟨b, hb, hzb, hb'⟩ := exists_irrational_btwn (lt_min hhigh hz0)
    exact ⟨a,b,height_not_mem _ ha (fun h => (haz.trans hz0).not_ge h.1),
      height_not_mem _ hb (fun h => (hb'.trans_le (min_le_right _ _)).not_ge h.1),
      ha', haz, hzb, hb'.trans_le (min_le_left _ _)⟩
  · obtain ⟨a, ha, ha', haz⟩ := exists_irrational_btwn (max_lt hlow hz1)
    obtain ⟨b, hb, hzb, hb'⟩ := exists_irrational_btwn hhigh
    exact ⟨a,b,height_not_mem _ ha (fun h => ((le_max_right _ _).trans_lt ha').not_ge h.2),
      height_not_mem _ hb (fun h => (hz1.trans hzb).not_ge h.2),
      (le_max_left _ _).trans_lt ha', haz, hzb, hb'⟩

private instance : PreconnectedSpace I :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

private lemma constant_hit_clopen {H : I → Set X} (hH : Continuous H)
    {C : Set X} (hC : IsClopen C) (x y : I) :
    (H x ∩ C).Nonempty ↔ (H y ∩ C).Nonempty := by
  have hh : IsClopen (H ⁻¹' {s | (s ∩ C).Nonempty}) :=
    (show IsClopen {s : Set X | (s ∩ C).Nonempty} from
      ⟨TopologicalSpace.vietoris.isClosed_inter_nonempty_of_isClosed hC.1,
        TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hC.2⟩).preimage hH
  rcases isClopen_iff.mp hh with he | hu
  · have h (z : I) : ¬ (H z ∩ C).Nonempty := fun hz =>
      (show z ∉ (∅ : Set I) from notMem_empty z) (he ▸ hz)
    exact iff_of_false (h x) (h y)
  · have h (z : I) : (H z ∩ C).Nonempty := by
      change z ∈ H ⁻¹' {s | (s ∩ C).Nonempty}
      rw [hu]
      exact Set.mem_univ z
    exact iff_of_true (h x) (h y)

private lemma constant_outside {H : I → Set X} (hH : Continuous H)
    (hclosed : ∀ x, IsClosed (H x)) {z : X} (hz : z.val ∉ Icc (0 : ℝ) 1)
    (x y : I) (hx : z ∈ H x) : z ∈ H y := by
  by_contra hy
  obtain ⟨C, hC, hzC, hmiss⟩ := outside_clopen_basis hz (hclosed y).isOpen_compl hy
  obtain ⟨w, hw⟩ := (constant_hit_clopen hH hC x y).mp ⟨z, hx, hzC⟩
  exact hmiss hw.2 hw.1

private def iZero : I := ⟨0, by simp⟩
private def iOne : I := ⟨1, by simp⟩
private noncomputable def iMid : I := ⟨1/2, by constructor <;> norm_num⟩

private lemma no_interval_hit {H : I → Set X} (hH : Continuous H)
    (hclosed : ∀ x, IsClosed (H x)) (havoid : ∀ x, embedI x ∉ H x) :
    ∀ x y : I, embedI y ∉ H x := by
  classical
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp (hclosed iZero).isOpen_compl
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hclosed iOne).isOpen_compl
  have hu0 : (0 : ℝ) ∈ U := by
    change embedI iZero ∈ (Subtype.val : X → ℝ) ⁻¹' U
    rw [hUeq]
    exact havoid iZero
  have hv1 : (1 : ℝ) ∈ V := by
    change embedI iOne ∈ (Subtype.val : X → ℝ) ⁻¹' V
    rw [hVeq]
    exact havoid iOne
  obtain ⟨ε, hε, hUb⟩ := Metric.isOpen_iff.mp hU 0 hu0
  obtain ⟨δ, hδ, hVb⟩ := Metric.isOpen_iff.mp hV 1 hv1
  obtain ⟨a, ha, haε, ha0⟩ := exists_irrational_btwn (neg_lt_zero.mpr hε)
  obtain ⟨b, hb, hb1, hbδ⟩ := exists_irrational_btwn (lt_add_of_pos_right (1 : ℝ) hδ)
  let C : Set X := realInterval a b
  have hC : IsClopen C := clopen_realInterval _ _
    (height_not_mem a ha (fun h => ha0.not_ge h.1))
    (height_not_mem b hb (fun h => hb1.not_ge h.2))
  have hcI (y : I) : embedI y ∈ C :=
    ⟨ha0.trans_le y.2.1, y.2.2.trans_lt hb1⟩
  have hcut (x : I) {z : X} (hz : z ∈ H x ∩ C) : z.val ∈ Icc (0 : ℝ) 1 := by
    by_contra hn
    have hor : z.val < 0 ∨ 1 < z.val := by
      by_contra hh
      push Not at hh
      exact hn hh
    have hz' : a < z.val ∧ z.val < b := hz.2
    rcases hor with hz0 | hz1
    · have hzU : z.val ∈ U := by
        apply hUb
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz'.1]
      have hn0 : z ∉ H iZero := by
        change z ∈ (H iZero)ᶜ
        rw [← hUeq]
        exact hzU
      exact hn0 (constant_outside hH hclosed hn x iZero hz.1)
    · have hzV : z.val ∈ V := by
        apply hVb
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz'.2]
      have hn1 : z ∉ H iOne := by
        change z ∈ (H iOne)ᶜ
        rw [← hVeq]
        exact hzV
      exact hn1 (constant_outside hH hclosed hn x iOne hz.1)
  intro x y hy
  have hall (z : I) : (H z ∩ C).Nonempty :=
    (constant_hit_clopen hH hC x z).mp ⟨embedI y, hy, hcI y⟩
  let K (z : I) : Set ℝ := (Subtype.val : I → ℝ) '' (embedI ⁻¹' H z)
  have heq (z : I) : K z = (Subtype.val : X → ℝ) '' (H z ∩ C) := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨embedI w, ⟨hw, hcI w⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.val,hcut z hw⟩, show embedI ⟨w.val,hcut z hw⟩ ∈ H z from hw.1, rfl⟩
  have hKne (z : I) : (K z).Nonempty := by
    rw [heq]
    exact (hall z).image _
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hKcomp (z : I) : IsCompact (K z) :=
    ((hclosed z).preimage continuous_embedI).isCompact.image continuous_subtype_val
  choose m hm using fun z => (hKcomp z).exists_isLeast (hKne z)
  have hmContinuous : Continuous m := by
    apply OrderTopology.continuous_iff.mpr
    intro t
    constructor
    · have sEq : m ⁻¹' Ioi t = H ⁻¹' (Cᶜ ∪ ((Subtype.val : X → ℝ) ⁻¹' Ioi t)).powerset := by
        ext z
        change t < m z ↔ H z ⊆ Cᶜ ∪ ((Subtype.val : X → ℝ) ⁻¹' Ioi t)
        constructor
        · intro hz w hw
          by_cases wc : w ∈ C
          · apply Or.inr
            have ww : w.val ∈ K z := by rw [heq]; exact ⟨w, ⟨hw,wc⟩, rfl⟩
            exact hz.trans_le ((hm z).2 ww)
          · exact Or.inl wc
        · intro hz
          have hz' := (hm z).1
          rw [heq] at hz'
          obtain ⟨w, hw, he⟩ := hz'
          rw [← he]
          exact (hz hw.1).resolve_left (fun h => h hw.2)
      rw [sEq]
      exact (hC.1.isOpen_compl.union (isOpen_Ioi.preimage continuous_subtype_val)).powerset_vietoris.preimage hH
    · have sEq : m ⁻¹' Iio t = H ⁻¹' {s : Set X | (s ∩ (C ∩ ((Subtype.val : X → ℝ) ⁻¹' Iio t))).Nonempty} := by
        ext z
        change m z < t ↔ (H z ∩ (C ∩ ((Subtype.val : X → ℝ) ⁻¹' Iio t))).Nonempty
        constructor
        · intro h
          have hz' := (hm z).1
          rw [heq] at hz'
          obtain ⟨w, hw, he⟩ := hz'
          refine ⟨w, hw.1, hw.2, ?_⟩
          change w.val < t
          rwa [he]
        · rintro ⟨w, hw, hwC, hwt⟩
          have ww : w.val ∈ K z := by rw [heq]; exact ⟨w, ⟨hw,hwC⟩, rfl⟩
          exact ((hm z).2 ww).trans_lt hwt
      rw [sEq]
      exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen
        (hC.2.inter (isOpen_Iio.preimage continuous_subtype_val))).preimage hH
  have hmIn (z : I) : m z ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨w, _, he⟩ := (hm z).1
    exact he ▸ w.property
  have hmNoFix (z : I) : m z ≠ z.val := by
    intro hz
    obtain ⟨w, hw, he⟩ := (hm z).1
    have hwz : w = z := Subtype.ext (he.trans hz)
    exact havoid z (hwz ▸ hw)
  let g (z : I) : ℝ := m z - z.val
  have hg : Continuous g := hmContinuous.sub continuous_subtype_val
  have hg0 : 0 < g iZero := by
    change 0 < m iZero - 0
    have hn : m iZero ≠ 0 := hmNoFix iZero
    have h : 0 ≤ m iZero := (hmIn iZero).1
    exact sub_pos.mpr (lt_of_le_of_ne h hn.symm)
  have hg1 : g iOne < 0 := by
    change m iOne - 1 < 0
    have hn : m iOne ≠ 1 := hmNoFix iOne
    have h : m iOne ≤ 1 := (hmIn iOne).2
    exact sub_neg.mpr (lt_of_le_of_ne h hn)
  have hallconn : IsPreconnected (Set.univ : Set I) :=
    preconnectedSpace_iff_univ.mp inferInstance
  obtain ⟨w, _, hg_w⟩ := hallconn.intermediate_value (Set.mem_univ iOne) (Set.mem_univ iZero)
    hg.continuousOn (show (0 : ℝ) ∈ Icc (g iOne) (g iZero) from ⟨hg1.le, hg0.le⟩)
  exact hmNoFix w (sub_eq_zero.mp hg_w)

private lemma open_real_ball_in {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ ε > 0, ∀ z : X, dist z.val x.val < ε → z ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x.val hx
  exact ⟨ε, hε, fun z hz => hball hz⟩

theorem not_CT2_rationalInterval : ¬ CT2 X := by
  intro h
  obtain ⟨φ, hφ, hprop⟩ := h
  let F (p : DistinctPairs X) : Set X := (φ p).1.1
  have hF : Continuous F := continuous_subtype_val.comp hφ.fst
  have hmiss (y : X) (hy : y.val ∉ Icc (0 : ℝ) 1) (x z : I)
      (hxy : embedI x ≠ y) : embedI z ∉ F ⟨(embedI x,y),hxy⟩ := by
    let f (t : I) : DistinctPairs X := ⟨(embedI t,y), fun h =>
      hy ((congrArg Subtype.val h) ▸ t.property)⟩
    have hf : Continuous f :=
      (continuous_embedI.prodMk continuous_const).subtype_mk _
    exact no_interval_hit (hF.comp hf) (fun t => (φ (f t)).1.2.1)
      (fun t => (hprop (f t)).1) x z
  let x : X := embedI iMid
  let y0 : X := embedI iZero
  have hxval : x.val = 1/2 := rfl
  have hyval : y0.val = 0 := rfl
  have hxy : x ≠ y0 := by
    intro he
    have := congrArg Subtype.val he
    change (1 : ℝ) / 2 = 0 at this
    norm_num at this
  let p0 : DistinctPairs X := ⟨(x,y0),hxy⟩
  let U : Set X := (Subtype.val : X → ℝ) ⁻¹' Ioo 0 1
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hit0 : (F p0 ∩ U).Nonempty := by
    let G : Set X := (φ p0).2.1
    have hG : IsClosed G := (φ p0).2.2.1
    obtain ⟨ε, hε, hball⟩ := open_real_ball_in hG.isOpen_compl (hprop p0).2.1
    let r : ℝ := min (ε / 2) (1/2)
    have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
    have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
    let z : X := embedI ⟨r, hr0.le, hr1.le⟩
    have hzG : z ∉ G := hball z (by
      change dist r 0 < ε
      simpa [Real.dist_eq, abs_of_nonneg hr0.le] using hrε)
    have hzCover : z ∈ F p0 ∪ G := by
      change z ∈ (φ p0).1.1 ∪ (φ p0).2.1
      rw [(hprop p0).2.2]
      exact Set.mem_univ z
    exact ⟨z, hzCover.resolve_right hzG, hr0, hr1⟩
  have hopen : IsOpen (F ⁻¹' {s : Set X | (s ∩ U).Nonempty}) :=
    (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen hU).preimage hF
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hopen
  let W : Set X := (fun y : X => (x,y)) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const.prodMk continuous_id)
  have h0W : y0 ∈ W := by
    change p0 ∈ (Subtype.val : DistinctPairs X → X × X) ⁻¹' V
    rw [he]
    exact hit0
  obtain ⟨ε, hε, hball⟩ := open_real_ball_in hW h0W
  obtain ⟨q,hqε,hq0⟩ := exists_rat_btwn (neg_lt_zero.mpr hε)
  let y : X := ⟨(q : ℝ), Or.inl ⟨q,rfl⟩⟩
  have hy : y.val ∉ Icc (0 : ℝ) 1 := fun h => hq0.not_ge h.1
  have hxy' : x ≠ y := by
    intro hh
    have hh' := congrArg Subtype.val hh
    change (1 : ℝ) / 2 = (q : ℝ) at hh'
    linarith
  let p : DistinctPairs X := ⟨(x,y),hxy'⟩
  have hpV : p ∈ (Subtype.val : DistinctPairs X → X × X) ⁻¹' V := by
    change y ∈ W
    apply hball
    change dist (q : ℝ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hqε,hq0.trans hε⟩
  rw [he] at hpV
  obtain ⟨z,hzF,hzU⟩ := hpV
  have hzI : z.val ∈ Icc (0 : ℝ) 1 :=
    ⟨(show z.val ∈ Ioo (0 : ℝ) 1 from hzU).1.le,
      (show z.val ∈ Ioo (0 : ℝ) 1 from hzU).2.le⟩
  exact hmiss y hy iMid ⟨z.val,hzI⟩ hxy' hzF

abbrev PointClosedDomain (Y : Type*) [TopologicalSpace Y] :=
  {p : Y × NonemptyClosed Y // p.1 ∉ p.2.1}

/-- Continuous separation of a point and a nonempty closed set by two nonempty closed sets. -/
def CT3 (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ φ : PointClosedDomain Y → NonemptyClosed Y × NonemptyClosed Y,
    Continuous φ ∧ ∀ p,
      p.1.1 ∉ (φ p).1.1 ∧ Disjoint p.1.2.1 (φ p).2.1 ∧
        (φ p).1.1 ∪ (φ p).2.1 = Set.univ

theorem CT3_implies_CT2 {Y : Type*} [TopologicalSpace Y] [T1Space Y] (h : CT3 Y) :
    CT2 Y := by
  obtain ⟨φ, hφ, hspec⟩ := h
  let single (y : Y) : NonemptyClosed Y := ⟨{y}, isClosed_singleton, singleton_nonempty y⟩
  have hs : Continuous single := TopologicalSpace.vietoris.continuous_singleton.subtype_mk _
  let f (p : DistinctPairs Y) : PointClosedDomain Y :=
    ⟨(p.1.1,single p.1.2), fun he => p.2 (Set.mem_singleton_iff.mp he)⟩
  have hf : Continuous f :=
    (continuous_subtype_val.fst.prodMk (hs.comp continuous_subtype_val.snd)).subtype_mk _
  refine ⟨φ ∘ f, hφ.comp hf, fun p => ⟨(hspec (f p)).1, ?_, (hspec (f p)).2.2⟩⟩
  intro h₂
  exact (Set.disjoint_left.mp (hspec (f p)).2.1) (Set.mem_singleton _) h₂

/-- Yang–Wu v2 PDF Problem 9.1: not every dense subspace of the real line is CT₃. -/
theorem dense_real_not_CT3 : ∃ S : Set ℝ, Dense S ∧ ¬ CT3 ↥S :=
  ⟨rationalInterval, dense_rationalInterval, fun h =>
    not_CT2_rationalInterval (CT3_implies_CT2 h)⟩

#print axioms not_CT2_rationalInterval
#print axioms dense_real_not_CT3

end ContinuousSeparation

