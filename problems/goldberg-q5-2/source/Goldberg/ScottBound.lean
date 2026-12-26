import Goldberg.ClosureReflection
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType

/-! The fixed-spectrum part of Goldberg's Lemma 2.11. All injections and
surjections used below are sets of the ZF model, not metatheoretic functions. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- No set which is fully covered by an elementary graph can surject onto
its critical point by a graph belonging to that same source segment. -/
theorem no_critical_onto_of_full
    {ω c d V W g S S' k k' f f' : M.Domain}
    (tr : M.TransitiveSet V) (map : Smap_d J ω c d V W g)
    (bounded : GraphDelta0 g) (s : Rd_entry_d S S' g)
    (crit : Rd_entry_d k k' g) (moved : M.mem k k') (ok : M.IsOrdinal k)
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g)
    (full : GraphFull (M := M) S S' g)
    (edge : Rd_entry_d f f' g) (fn : Fn0_d S k f)
    (onto : Onto0 (M := M) S k f) : False := by
  have all := graphFull_of_smap_surjection z tr map bounded s crit edge fn onto full
  obtain ⟨x,hx,xk⟩ := all k moved
  have eq := (fn0_function_l (ZF.modelsKP z) (fn0_of_function_l (ZF.modelsKP z) map.1.1)).1.2
    x x k (fixed x hx) xk
  have hkk : M.mem k k := eq ▸ hx
  exact ok.wellOrder.linear.irrefl k hkk hkk

/-- Full coverage forbids even an internal injection of the critical point
into a set in the source. Reverse the injection in the ambient ZF model
and use limit-rank closure to put that actual surjection back in the source. -/
theorem no_critical_injection_of_full
    {ω c d α V W g S S' k k' f : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (map : Smap_d J ω c d V W g) (bounded : GraphDelta0 g)
    (s : Rd_entry_d S S' g) (crit : Rd_entry_d k k' g) (moved : M.mem k k') (ok : M.IsOrdinal k)
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g)
    (em : ∀ P : Prop, P ∨ ¬P) (nonzero : ∃ x, M.mem x k)
    (full : GraphFull (M := M) S S' g)
    (inj : M.IsSetInjectionFromTo J f k S) : False := by
  obtain ⟨p,hp,fn,onto⟩ := surjection_mem_limit_rank z em
    hv lim (map.1.1.input_mem_of_pairMember crit)
    (map.1.1.input_mem_of_pairMember s) inj nonzero
  obtain ⟨p',_,edge⟩ := map.1.1.2.2 p hp
  exact no_critical_onto_of_full z (v_transitive_l J hv) map bounded s crit moved ok fixed full edge
    (fn0_of_function_l (ZF.modelsKP z) fn) onto

/-- A cofinal subset of an ordinal of cofinality at least k admits an
internal injection from k. The collapse of the inherited membership order
is the witness; no arbitrary choices on the cofinal set are made. -/
theorem injection_of_cofinal_subset
    {κ cf k T : M.Domain}
    (cof : M.IsCofinality J cf κ) (sub : M.IsCofinalSubset T κ)
    (kcf : M.MemberSubset k cf) : ∃ f, M.IsSetInjectionFromTo J f k T := by
  obtain ⟨r,o,hr,ord,ot⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal z J sub.1.1 sub.2.1
  have ocf := sub.cofinality_le_orderType z J hr ord ot cof
  have osub : M.MemberSubset cf o := by
    rcases ocf with rfl | lt
    · exact fun _ h => h
    · exact (ot.isOrdinal z J ord).transitive cf lt
  obtain ⟨collapse,hCollapse,hRange⟩ := ot
  have fn : M.IsSetFunctionFromTo J collapse T o := by
    refine ⟨hCollapse.1,hCollapse.2.1,?_⟩
    intro x hx
    obtain ⟨y,xy⟩ := (hCollapse.2.1 x).mp hx
    exact ⟨y,(hRange y).mpr ⟨x,xy⟩,xy⟩
  have bij : M.IsSetBijectionFromTo J collapse T o :=
    ⟨⟨fn,hCollapse.isSetInjective z J ord⟩,fun y hy => by
      obtain ⟨x,xy⟩ := (hRange y).mp hy
      exact ⟨x,fn.input_mem_of_pairMember xy,xy⟩⟩
  obtain ⟨back,backBij⟩ := ZF.exists_inverseBijection z J bij
  obtain ⟨inc,incInj⟩ := ZF.exists_inclusionInjection z J (fun x hx => osub x (kcf x hx))
  exact ZF.exists_compositionInjection z J incInj backBij.1

/-- This is the actual boundedness calculation of Lemma 2.11, with the
Scott-spectrum set S as parameter. If cf(κ) ≥ k, S∩κ is bounded strictly
below κ. Both the intersection and its order-type collapse are internal. -/
theorem full_spectrum_bounded
    {ω c d α V W g S S' k k' κ cf : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (map : Smap_d J ω c d V W g) (bounded : GraphDelta0 g)
    (s : Rd_entry_d S S' g) (crit : Rd_entry_d k k' g) (moved : M.mem k k') (ok : M.IsOrdinal k)
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g)
    (em : ∀ P : Prop, P ∨ ¬P) (nonzero : ∃ x, M.mem x k)
    (full : GraphFull (M := M) S S' g)
    (cof : M.IsCofinality J cf κ) (kcf : M.MemberSubset k cf) :
    ∃ ξ, M.mem ξ κ ∧ ∀ ν, M.mem ν S → M.mem ν κ → M.mem ν ξ := by
  obtainₛ T,hT := ⟪x ∈ S | x ∈ κ⟫
  have hκ : M.IsLimitOrdinal κ := by
    obtain ⟨f,hf⟩ := cof.hasCofinalSequence
    exact hf.isLimitOrdinal
  have sub : M.MemberSubset T κ := fun x hx => ((hT x).mp hx).2
  rcases Structure.bounded_or_cofinalSubset z hκ sub with hb | hc
  · obtain ⟨b,hb,upper⟩ := hb.exists_bound
    obtain ⟨ξ,hξ,bξ⟩ := hκ.2.2 b hb
    exact ⟨ξ,hξ,fun ν hν hνκ => (upper ν ((hT ν).mpr ⟨hν,hνκ⟩)).elim
      (fun h => h ▸ bξ) (fun h => (hκ.1.mem hξ).transitive b bξ ν h)⟩
  · obtain ⟨inj,hi⟩ := injection_of_cofinal_subset z cof hc kcf
    obtain ⟨inc,hinc⟩ := ZF.exists_inclusionInjection z J (fun x hx => ((hT x).mp hx).1)
    obtain ⟨f,hf⟩ := ZF.exists_compositionInjection z J hi hinc
    exact (no_critical_injection_of_full z hv lim map bounded s crit moved ok fixed em nonzero full hf).elim

end Goldberg.Internal

