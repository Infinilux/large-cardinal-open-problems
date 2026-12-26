import Goldberg.ScottType

/-! Full closure on a set gives full closure on its power set and on its
actual Scott spectrum. The proof uses pullback by the internal graph and
a definable surjection, never metatheoretic selection of subset witnesses. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- A graph preserving bounded formula truth preserves membership on
actual pairs of its entries. -/
theorem graphMember_iff {g a a' b b' : M.Domain}
    (bounded : GraphDelta0 g) (aedge : Rd_entry_d a a' g)
    (bedge : Rd_entry_d b b' g) : M.mem a b ↔ M.mem a' b' := by
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  let η : Env M 2 := ⟨Fin.cases a' (fun _ => b'),fun _ => a'⟩
  have hh := bounded (.mem (.bound 0) (.bound 1))
    (.mem ..) (by decide) ρ η (Fin.cases aedge (fun _ => bedge))
  simp only [Formula.satisfies_mem_iff] at hh
  exact hh

/-- For actual elementary set graphs, full coverage of A gives full
coverage of P(A), as long as both powersets are available. Pull back the
given single target subset through g by Separation. -/
theorem graphFull_power {ω c d V W g A A' P P' : M.Domain}
    (tr : M.TransitiveSet V) (map : Smap_d J ω c d V W g)
    (bounded : GraphDelta0 g)
    (_a : Rd_entry_d A A' g) (p : Rd_entry_d P P' g)
    (power : M.IsPowerSetOf P A) (power' : M.IsPowerSetOf P' A')
    (full : GraphFull (M := M) A A' g) : GraphFull (M := M) P P' g := by
  intro C hC
  have sub := (power' C).mp hC
  obtainₛ B,hB := ⟪x ∈ A | ∃ y ∈ C, rd_entry0_sat_l(x,y,g)⟫
  have hBP := (power B).mpr (fun x hx => ((hB x).mp hx).1)
  obtain ⟨D,_,bd⟩ := map.1.1.2.2 B (tr P (map.1.1.input_mem_of_pairMember p) B hBP)
  have hDP := (graphMember_iff bounded bd p).mp hBP
  have dsub := (power' D).mp hDP
  have eq : D = C := z.1.eq_of_same_members D C (fun y => by
    constructor
    · intro hy
      obtain ⟨x,hx,xy⟩ := full y (dsub y hy)
      have xb := (graphMember_iff bounded xy bd).mpr hy
      obtain ⟨v,hv,xv⟩ := ((hB x).mp xb).2
      exact (map.1.1.1.2 x v y xv xy) ▸ hv
    · intro hy
      obtain ⟨x,hx,xy⟩ := full y (sub y hy)
      have xb := (hB x).mpr ⟨hx,y,hy,xy⟩
      exact (graphMember_iff bounded xy bd).mp xb)
  exact ⟨B,hBP,eq ▸ bd⟩

/-- The real Scott-spectrum surjection belongs to the source limit rank
if its domain and codomain do. Thus once closure on the parameter A has
been established, closure on its full Scott spectrum follows. -/
theorem graphFull_scottSpectrum
    {ω c d α V W g A A' P P' S S' : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (map : Smap_d J ω c d V W g) (bounded : GraphDelta0 g)
    (a : Rd_entry_d A A' g) (p : Rd_entry_d P P' g) (s : Rd_entry_d S S' g)
    (power : M.IsPowerSetOf P A) (power' : M.IsPowerSetOf P' A')
    (spec : ScottSpectrum J A S) (full : GraphFull (M := M) A A' g) :
    GraphFull (M := M) S S' g := by
  obtain ⟨f,fn,onto,_⟩ := scottSpectrum_surjection J z power spec
  obtain ⟨R,hR,pR,sR⟩ := v_joint_bound_l J hv
    (map.1.1.input_mem_of_pairMember p) (map.1.1.input_mem_of_pairMember s)
  have hf : M.mem f V := v_relation_mem_l J hv lim hR (fun t ht => by
    obtain ⟨x,y,xy⟩ := fn.1.1 t ht
    have e : M.PairMember J x y f := ⟨t,xy,ht⟩
    exact ⟨x,pR x (fn.input_mem_of_pairMember e),y,sR y (fn.output_mem_of_pairMember e),xy⟩)
  obtain ⟨f',_,edge⟩ := map.1.1.2.2 f hf
  have tr := v_transitive_l J hv
  exact graphFull_of_smap_surjection z tr map bounded p s edge
    (fn0_of_function_l (ZF.modelsKP z) fn) onto
    (graphFull_power z tr map bounded a p power power' full)

/-- The strict bound in 2.11 now applies to the actual Scott spectrum of
A, not to an arbitrarily supplied set of ordinals. Remaining inputs are
an actual graph closed on A and a sufficiently high rank containing
its powerset and spectrum. -/
theorem scottSpectrum_bounded_of_full
    {ω c d α V W g A A' P P' S S' k k' κ cf : M.Domain}
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (map : Smap_d J ω c d V W g) (bounded : GraphDelta0 g)
    (a : Rd_entry_d A A' g) (p : Rd_entry_d P P' g) (s : Rd_entry_d S S' g)
    (power : M.IsPowerSetOf P A) (power' : M.IsPowerSetOf P' A')
    (spec : ScottSpectrum J A S) (full : GraphFull (M := M) A A' g)
    (crit : Rd_entry_d k k' g) (moved : M.mem k k') (ok : M.IsOrdinal k)
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g)
    (em : ∀ P : Prop, P ∨ ¬P) (nonzero : ∃ x, M.mem x k)
    (cof : M.IsCofinality J cf κ) (kcf : M.MemberSubset k cf) :
    ∃ ξ, M.mem ξ κ ∧ ∀ B ν, M.MemberSubset B A → ScottRank J B ν →
      M.mem ν κ → M.mem ν ξ := by
  obtain ⟨ξ,hξ,upper⟩ := full_spectrum_bounded z hv lim map bounded s crit moved ok fixed em nonzero
    (graphFull_scottSpectrum z hv lim map bounded a p s power power' spec full) cof kcf
  exact ⟨ξ,hξ,fun B ν sub r hν => upper ν ((spec ν).mpr ⟨B,sub,r⟩) hν⟩

end Goldberg.Internal

