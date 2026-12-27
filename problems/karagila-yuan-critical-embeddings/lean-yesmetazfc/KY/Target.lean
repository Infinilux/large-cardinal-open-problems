import KY.Lower

/-! Closure of a class target cannot in general be inferred from the closure
of one rank segment. Here the graph itself is a subset of j(Vκ). -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ X P Y Q j k V A C O : M.Domain}
  (hw : M.IsOmega ω) (e : Spred_emb_d I ω X P Y Q j)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (crit : Wd_crit_d I X j κ k)

set_predicate PairClosed / pairCode (V) in M :=
  ⟪∀ x ∈ V, ∀ y ∈ V, ∃ p ∈ V, kpair0_sat_l(p,x,y)⟫

theorem pairDelta {n} (V : Term n) : (pairCode V).IsDelta0 :=
  .forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..)))

include Z hw e tx ty crit

theorem smallMissingGraph (rank : V_d I κ V) (data : OrbitData ω κ X V A C O) :
    ∃ W w, Rd_entry_d V W j ∧ Fn0_d ω W w ∧ M.MemberSubset w W ∧ ¬ M.mem w Y := by
  obtain ⟨W,w,jv,fn,miss⟩ := missesSequence Z hw e tx ty crit data
  have lim := limit Z hw e tx ty crit
  have tr := spred_delta_l I Z hw e tx ty (n := 1) (pairCode .newest)
    (by simp -implicitDefEqProofs) (pairDelta ..)
    ⟨fun _ => V,fun _ => V⟩ ⟨fun _ => W,fun _ => W⟩ (fun _ => jv)
  simp only [pairCode_sat_l Z.1] at tr
  have pc : PairClosed V := by
    intro a av b bv
    obtain ⟨p,hp⟩ := I.total a b
    exact ⟨p,ZF.v_kpair_mem_l Z lim rank av bv hp,hp⟩
  refine ⟨W,w,jv,fn,?_,miss⟩
  intro p hp
  obtain ⟨n,hn,x,hx,np⟩ := fn.1 p hp
  have nk := crit.ordinal.transitive ω (ed_critical_omega_l I Z hw e tx ty crit) n hn
  have nw := (ed_member_l I Z hw e tx ty (crit.fixed n nk) jv).mp
    (ZF.v_ordinal_subset_l I Z rank n nk)
  obtain ⟨q,hq,qn⟩ := tr.mp pc n nw x hx
  exact (I.unique qn np) ▸ hq

/-- If Y is the power set of j(Vκ) relative to T, the same witness is
missing from T. Only the indicated direction of the power-set law is used. -/
theorem classMiss (rank : V_d I κ V) (data : OrbitData ω κ X V A C O)
    (T : M.Domain → Prop) (inside : ∀ x, M.mem x Y → T x)
    (cut : ∀ W, Rd_entry_d V W j → ∀ w, T w → M.MemberSubset w W → M.mem w Y) :
    ∃ W w, Rd_entry_d V W j ∧ Fn0_d ω W w ∧ (∀ x, M.mem x W → T x) ∧ ¬ T w := by
  obtain ⟨W,w,jv,fn,sub,miss⟩ := smallMissingGraph Z hw e tx ty crit rank data
  have hj : M.IsSetFunctionFromTo I j X Y := by
    obtain ⟨_,_,_,_,_,_,h⟩ := e
    exact h.1.1
  exact ⟨W,w,jv,fn,fun x hx => inside x (ty W (hj.output_mem_of_pairMember jv) x hx),
    fun tw => miss (cut W jv w tw sub)⟩

end KY
