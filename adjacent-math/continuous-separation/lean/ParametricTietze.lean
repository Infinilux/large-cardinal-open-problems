import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.TietzeExtension

open Set Filter Topology TopologicalSpace
open scoped Classical

namespace ContinuousSeparation.ParametricTietze

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty compact subset of X×ℝ with at most one value over each point of X.
The topology is exactly the subspace topology of the full Vietoris hyperspace. -/
def Graph (X : Type*) [TopologicalSpace X] :=
  {G : NonemptyCompacts (X × ℝ) //
    ∀ ⦃x : X⦄ ⦃r s : ℝ⦄, (x, r) ∈ G → (x, s) ∈ G → r = s}

instance : TopologicalSpace (Graph X) :=
  inferInstanceAs (TopologicalSpace
    {G : NonemptyCompacts (X × ℝ) // ∀ ⦃x : X⦄ ⦃r s : ℝ⦄, (x, r) ∈ G → (x, s) ∈ G → r = s})

/-- The universal evaluation domain: all graph–point pairs with the point in the graph's domain. -/
def EvalDomain (X : Type*) [TopologicalSpace X] : Set (Graph X × X) :=
  {p | ∃ r : ℝ, (p.2, r) ∈ p.1.1}

noncomputable def eval (p : EvalDomain X) : ℝ := p.2.choose

theorem eval_mem (p : EvalDomain X) : (p.1.2, eval p) ∈ p.1.1.1 :=
  p.2.choose_spec

private def upper (U : Set (X × ℝ)) : Set (Graph X) :=
  {G | (G.1 : Set (X × ℝ)) ⊆ U}

private theorem isOpen_upper {U : Set (X × ℝ)} (hU : IsOpen U) : IsOpen (upper U) :=
  (NonemptyCompacts.isOpen_subsets_of_isOpen hU).preimage continuous_subtype_val

/-- Over a regular Hausdorff space, the domain of all graphs is closed in the product. -/
theorem isClosed_evalDomain [T2Space X] [RegularSpace X] : IsClosed (EvalDomain X) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  let D := Prod.fst '' (p.1.1 : Set (X × ℝ))
  have hD : IsClosed D := (p.1.1.isCompact.image continuous_fst).isClosed
  have hx : p.2 ∈ Dᶜ := by
    rintro ⟨⟨x, r⟩, hG, e⟩
    exact hp ⟨r, e ▸ hG⟩
  obtain ⟨S, hSN, hS, hSD⟩ := exists_mem_nhds_isClosed_subset (hD.isOpen_compl.mem_nhds hx)
  let U : Set (X × ℝ) := Prod.fst ⁻¹' Sᶜ
  have hU : IsOpen U := hS.isOpen_compl.preimage continuous_fst
  have hW : IsOpen (upper U ×ˢ interior S) := (isOpen_upper hU).prod isOpen_interior
  have hp' : p ∈ upper U ×ˢ interior S := ⟨fun z hz hsz => hSD hsz ⟨z, hz, rfl⟩,
    mem_interior_iff_mem_nhds.mpr hSN⟩
  refine mem_of_superset (hW.mem_nhds hp') (fun q hq hqD => ?_)
  obtain ⟨r, hr⟩ := hqD
  have hqS : q.2 ∈ S := interior_subset hq.2
  exact hq.1 hr hqS

/-- Evaluation is continuous on the universal domain, with the graph and point varying jointly. -/
theorem continuous_eval [T2Space X] [RegularSpace X] : Continuous (eval (X := X)) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let D := Prod.fst '' ((p.1.1.1 : Set (X × ℝ)) ∩ Prod.snd ⁻¹' Vᶜ)
  have hD : IsClosed D := ((p.1.1.1.isCompact.inter_right
    (hV.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  have hx : p.1.2 ∈ Dᶜ := by
    rintro ⟨⟨x, r⟩, ⟨hG, hr⟩, e⟩
    have hr' : (p.1.2, r) ∈ p.1.1.1 := e ▸ hG
    have he : r = eval p := p.1.1.2 hr' (eval_mem p)
    exact hr (he.symm ▸ hp)
  obtain ⟨S, hSN, hS, hSD⟩ := exists_mem_nhds_isClosed_subset (hD.isOpen_compl.mem_nhds hx)
  let U : Set (X × ℝ) := ((Prod.fst ⁻¹' S) ∩ (Prod.snd ⁻¹' Vᶜ))ᶜ
  have hU : IsOpen U := ((hS.preimage continuous_fst).inter
    (hV.isClosed_compl.preimage continuous_snd)).isOpen_compl
  let W : Set (EvalDomain X) := Subtype.val ⁻¹' (upper U ×ˢ interior S)
  have hW : IsOpen W := ((isOpen_upper hU).prod isOpen_interior).preimage continuous_subtype_val
  have hp' : p ∈ W := ⟨fun z hz hbad => hSD hbad.1 ⟨z, ⟨hz, hbad.2⟩, rfl⟩,
    mem_interior_iff_mem_nhds.mpr hSN⟩
  refine mem_of_superset (hW.mem_nhds hp') (fun q hq => ?_)
  by_contra hq'
  have hqS : q.1.2 ∈ S := interior_subset hq.2
  exact hq.1 (eval_mem q) ⟨hqS, hq'⟩

/-- Ordinary Tietze on the entire product, not separate Tietze choices at each graph. -/
theorem parametric_tietze_of_normal [T2Space X] [RegularSpace X] [NormalSpace (Graph X × X)] :
    ∃ E : C(Graph X × X, ℝ), ∀ (G : Graph X) (x : X) (r : ℝ),
      (x, r) ∈ G.1 → E (G, x) = r := by
  let f : C(EvalDomain X, ℝ) := ⟨eval, continuous_eval⟩
  obtain ⟨E, hE⟩ := f.exists_restrict_eq isClosed_evalDomain
  refine ⟨E, fun G x r hr => ?_⟩
  let p : EvalDomain X := ⟨(G, x), ⟨r, hr⟩⟩
  exact (DFunLike.congr_fun hE p).trans (G.2 (eval_mem p) hr)

/-- Jointly continuous Tietze extension for actual Vietoris compact graph data over any
metrizable space. Compact input domains are not required to be fixed across parameters. -/
theorem parametric_tietze [MetrizableSpace X] :
    ∃ E : C(Graph X × X, ℝ), ∀ (G : Graph X) (x : X) (r : ℝ),
      (x, r) ∈ G.1 → E (G, x) = r := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ : MetricSpace (Graph X) := by
    change MetricSpace {G : NonemptyCompacts (X × ℝ) //
      ∀ ⦃x : X⦄ ⦃r s : ℝ⦄, (x, r) ∈ G → (x, s) ∈ G → r = s}
    infer_instance
  let _ : MetricSpace (Graph X × X) := inferInstance
  have hpar : ParacompactSpace (Graph X × X) := Metric.instParacompactSpace
  have : RegularSpace (Graph X × X) := @UniformSpace.to_regularSpace _ inferInstance
  have hReg : R1Space (Graph X × X) := inferInstance
  have : NormalSpace (Graph X × X) := @NormalSpace.of_paracompactSpace_r1Space _ _ hReg hpar
  exact parametric_tietze_of_normal

/-- Restricting the parameter graphs to values in a closed interval, the jointly continuous
extensions can be kept in that same interval, uniformly for all graph inputs. -/
theorem parametric_tietze_Icc [MetrizableSpace X] {a b : ℝ} (hab : a ≤ b) :
    ∃ E : C(Graph X × X, Set.Icc a b), ∀ (G : Graph X) (x : X) (r : ℝ),
      (x, r) ∈ G.1 → r ∈ Set.Icc a b → (E (G, x)).1 = r := by
  obtain ⟨F, hF⟩ := parametric_tietze (X := X)
  let clamp (p : Graph X × X) := min b (max a (F p))
  have hclamp (p : Graph X × X) : clamp p ∈ Set.Icc a b :=
    ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩
  have hc : Continuous clamp := continuous_const.min (continuous_const.max F.continuous)
  refine ⟨⟨fun p => ⟨clamp p, hclamp p⟩, hc.subtype_mk _⟩, fun G x r hr hbound => ?_⟩
  change min b (max a (F (G, x))) = r
  rw [hF G x r hr, max_eq_right hbound.1, min_eq_right hbound.2]

/-- A continuous map on any nonempty compact domain supplies a compact-graph parameter.
In particular this applies to any nonempty closed domain of a compact base space. -/
def graphOf {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) (f : C(A, ℝ)) : Graph X := by
  let g (x : A) : X × ℝ := (x.1, f x)
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hg : Continuous g := continuous_subtype_val.prodMk f.continuous
  let S : Set (X × ℝ) := Set.range g
  have hS : IsCompact S := isCompact_range hg
  have hneS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨g ⟨x, hx⟩, mem_range_self _⟩
  refine ⟨⟨⟨S, hS⟩, hneS⟩, fun y r s hr hs => ?_⟩
  obtain ⟨u, hu⟩ := hr
  obtain ⟨v, hv⟩ := hs
  have e : u = v := Subtype.ext ((congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm)
  exact (congrArg Prod.snd hu).symm.trans ((congrArg f e).trans (congrArg Prod.snd hv))

theorem graphOf_mem {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) (f : C(A, ℝ)) (x : A) :
    (x.1, f x) ∈ (graphOf hA hne f).1 := ⟨x, rfl⟩

#print axioms isClosed_evalDomain
#print axioms continuous_eval
#print axioms parametric_tietze
#print axioms parametric_tietze_Icc
#print axioms graphOf_mem

end ContinuousSeparation.ParametricTietze
