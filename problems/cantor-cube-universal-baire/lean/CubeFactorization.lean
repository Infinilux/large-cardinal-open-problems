import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Instances.CantorSet
import Mathlib.SetTheory.Cardinal.Basic

open Set Filter Topology
namespace CantorCube
universe u v
abbrev Cube (I : Type u) := I → Bool

variable {I : Type u} {X : Type v} [MetricSpace X]

/-- Uniform control by finitely many coordinates, using compactness of the whole cube. -/
theorem finite_control {f : Cube I → X} (hf : Continuous f) (ε : ℝ) (he : 0 < ε) :
    ∃ J : Finset I, ∀ x y : Cube I, (∀ i ∈ J, x i = y i) → dist (f x) (f y) < ε := by
  classical
  have hb (x : Cube I) : IsOpen (f ⁻¹' Metric.ball (f x) (ε / 2)) :=
    Metric.isOpen_ball.preimage hf
  have hex (x : Cube I) : ∃ J : Finset I,
      (↑J : Set I).pi (fun i => {x i}) ⊆ f ⁻¹' Metric.ball (f x) (ε / 2) := by
    obtain ⟨J, U, hU, hs⟩ := isOpen_pi_iff.mp (hb x) x
      (Metric.mem_ball_self (half_pos he))
    refine ⟨J, fun y hy => hs ?_⟩
    intro i hi
    have h := hy i hi
    rw [mem_singleton_iff.mp h]
    exact (hU i hi).2
  choose J hJ using hex
  let V (x : Cube I) := (↑(J x) : Set I).pi (fun i => {x i})
  have hvo (x : Cube I) : IsOpen (V x) :=
    isOpen_set_pi (J x).finite_toSet fun i _ => isOpen_discrete _
  have hvc : (univ : Set (Cube I)) ⊆ ⋃ x, V x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hvo hvc
  refine ⟨F.biUnion J, ?_⟩
  intro x y hxy
  obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  have hy : y ∈ V z := by
    intro i hi
    rw [← hxy i (Finset.mem_biUnion.mpr ⟨z, hz, hi⟩)]
    exact hx i hi
  have hx' : dist (f x) (f z) < ε / 2 := hJ z hx
  have hy' : dist (f y) (f z) < ε / 2 := hJ z hy
  calc
    dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (f z)]; linarith

theorem countable_control {f : Cube I → X} (hf : Continuous f) :
    ∃ J : Set I, J.Countable ∧
      ∀ x y : Cube I, (∀ i ∈ J, x i = y i) → f x = f y := by
  classical
  choose F hF using fun n : ℕ => finite_control hf (1 / (n + 1)) (by positivity)
  let J : Set I := ⋃ n, (F n : Set I)
  refine ⟨J, countable_iUnion fun n => (F n).finite_toSet.countable, ?_⟩
  intro x y hxy
  apply dist_eq_zero.mp
  by_contra hne
  have hpos : 0 < dist (f x) (f y) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact (not_lt_of_ge hn.le) (hF n x y fun i hi => hxy i (mem_iUnion.mpr ⟨n, hi⟩))

def proj (J : Set I) : Cube I → Cube J := fun x j => x j

theorem continuous_proj (J : Set I) : Continuous (proj J) :=
  continuous_pi fun j => continuous_apply j.1

noncomputable def extend (J : Set I) (x : Cube J) : Cube I := by
  classical
  exact fun i => if hi : i ∈ J then x ⟨i, hi⟩ else false

theorem proj_extend (J : Set I) (x : Cube J) : proj J (extend J x) = x := by
  funext j
  simp [proj, extend]

theorem continuous_extend (J : Set I) : Continuous (extend J) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : i ∈ J
  · simpa [extend, hi] using (continuous_apply (⟨i, hi⟩ : J) :
      Continuous (fun x : Cube J => x ⟨i, hi⟩))
  · simpa [extend, hi] using (continuous_const : Continuous (fun _ : Cube J => false))

theorem open_proj (J : Set I) : IsOpenMap (proj J) := by
  classical
  intro U hU
  apply isOpen_pi_iff.mpr
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨F, V, hV, hFV⟩ := isOpen_pi_iff.mp hU x hx
  let F0 := F.filter (· ∈ J)
  let emb : (↥F0) ↪ J := ⟨fun i => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩,
    fun a b hab => Subtype.ext (congrArg (fun z : J => z.val) hab)⟩
  let F' : Finset J := F0.attach.map emb
  refine ⟨F', fun i => V i.1, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, _, heq⟩ := Finset.mem_map.mp hi
    have hk : k.1 ∈ F := (Finset.mem_filter.mp k.2).1
    rw [← heq]
    exact hV k.1 hk
  · intro y hy
    let z : Cube I := fun i => if hi : i ∈ J then y ⟨i, hi⟩ else x i
    have hz : z ∈ U := hFV (by
      intro i hi
      by_cases hij : i ∈ J
      · have hk : (⟨i, hij⟩ : J) ∈ F' := by
          apply Finset.mem_map.mpr
          exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩⟩, Finset.mem_attach _ _, rfl⟩
        simpa [z, hij] using hy ⟨i, hij⟩ hk
      · simpa [z, hij] using (hV i hi).2)
    exact ⟨z, hz, by funext j; simp [proj, z]⟩

theorem factor_countable {f : Cube I → X} (hf : Continuous f) :
    ∃ (J : Set I) (h : Cube J → X), J.Countable ∧ Continuous h ∧ f = h ∘ proj J := by
  obtain ⟨J, hJ, hc⟩ := countable_control hf
  refine ⟨J, f ∘ extend J, hJ, hf.comp (continuous_extend J), ?_⟩
  funext x
  exact hc x (extend J (proj J x)) (by
    intro i hi
    have hh := congrFun (proj_extend J (proj J x)) ⟨i, hi⟩
    exact hh.symm)

def NatTest (A : Set X) : Prop :=
  ∀ f : Cube ℕ → X, Continuous f → BaireMeasurableSet (f ⁻¹' A)

theorem all_cubes_of_nat {A : Set X} (hA : NatTest A) {f : Cube I → X} (hf : Continuous f) :
    BaireMeasurableSet (f ⁻¹' A) := by
  classical
  obtain ⟨J, h, hJ, hh, rfl⟩ := factor_countable hf
  have hcount : Countable J := hJ
  have hB : BaireMeasurableSet (h ⁻¹' A) := by
    cases finite_or_infinite J with
    | inl hfin =>
      let : Finite J := hfin
      exact (isOpen_discrete _).baireMeasurableSet
    | inr hinf =>
      let : Infinite J := hinf
      let : Denumerable J := Classical.choice (nonempty_denumerable_iff.mpr ⟨hcount, hinf⟩)
      let e : ℕ ≃ J := (Denumerable.eqv J).symm
      let H : Cube ℕ ≃ₜ Cube J := Homeomorph.piCongrLeft (Y := fun _ => Bool) e
      have htemp := hA (h ∘ H) (hh.comp H.continuous)
      have q := BaireMeasurableSet.preimage H.symm.continuous H.symm.isOpenMap htemp
      have hEq : H.symm ⁻¹' ((h ∘ H) ⁻¹' A) = h ⁻¹' A := by
        ext x; simp [Function.comp_def]
      rwa [hEq] at q
  exact BaireMeasurableSet.preimage (continuous_proj J) (open_proj J) hB

/-- The complete ZFC reduction, for cubes of arbitrary universe size. -/
theorem all_cubes_iff_nat (A : Set X) :
    (∀ (I : Type u) (f : Cube I → X), Continuous f → BaireMeasurableSet (f ⁻¹' A)) ↔ NatTest A := by
  refine ⟨?_, fun h _ _ hf => all_cubes_of_nat h hf⟩
  intro h f hf
  let E : Cube (ULift.{u} ℕ) ≃ₜ Cube ℕ :=
    Homeomorph.piCongrLeft (Y := fun _ => Bool) Equiv.ulift
  have ht := h _ (f ∘ E) (hf.comp E.continuous)
  have q := BaireMeasurableSet.preimage E.symm.continuous E.symm.isOpenMap ht
  have hEq : E.symm ⁻¹' ((f ∘ E) ⁻¹' A) = f ⁻¹' A := by
    ext x; simp [Function.comp_def]
  rwa [hEq] at q

end CantorCube
