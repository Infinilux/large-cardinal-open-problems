import KY.Supports
/-! Saturate a set of admitted names under the ground-coded group.
The hull uses ground collection for Nmap, with the guard evaluated
before taking orbits. It is independent of the generic. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel
universe u
variable {M : Structure.{u}} {K : Guard} {P : Order M}
variable (A : Pool K P) {G : M.Domain → Prop} (Z : M.Models ZF)
  (g : Generic_d M P.B P.R P.z G)
local_alias "W" => model A G

namespace System
variable {H : M.Domain} (sys : System K P H)

include Z in
theorem admittedPart (K : Guard) (P : Order M) (S : M.Domain) :
    ∃ T, ∀ t, M.mem t T ↔ M.mem t S ∧ Allowed K P t := by
  let ψ : UnarySchema 4 := ⟨Definitional.ClosedFormula.of_open (test K) (testClosed K)⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => S⟩
  obtain ⟨T,eq⟩ := ZF.separation_exists_d Z ψ (fenv_l ρ P.B P.R P.z P.z) S
  refine ⟨T,fun t => (eq t).trans (and_congr_right fun _ => ?_)⟩
  exact (UnarySchema.read_open _ _ _ _).trans (testRead K M Z.1 _ _ _ ρ _ _)

include Z in
theorem orbit (S H : M.Domain) :
    ∃ T, ∀ t, M.mem t T ↔ ∃ a, M.mem a S ∧ ∃ F, M.mem F H ∧ Nmap_d M F a t := by
  let ψ : UnarySchema 2 := ⟨Definitional.ClosedFormula.of_open
    (nmap_m (.bound 2) (.bound 1) .newest) (nmap_m_freeClosed _ _ _ rfl rfl rfl)⟩
  obtainₛ D,hD := ⟪S ∪ H⟫
  obtainₛ ω,hw := ⟪ωₛ[M]⟫
  obtain ⟨Y,bound⟩ := ZF.lr_bound_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw D ψ
  obtainₛ T,hT := ⟪t ∈ Y | ∃ a ∈ S, ∃ F ∈ H, nmap_sat_l(F,a,t)⟫
  refine ⟨T,fun t => (hT t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨a,ha,F,hf,map⟩ := h
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => F),fun _ => H⟩
  have read x : ψ.denote ρ x ↔ Nmap_d M F a x := by
    simp only [ψ,UnarySchema.read_open,nmap_sat_l M Z.1]
    rfl
  obtain ⟨v,hv,rv⟩ := bound ρ (Fin.cases ((hD a).mpr (.inl ha))
    (fun _ => (hD F).mpr (.inr hf))) ⟨t,(read t).mpr map⟩
  exact nmap_unique_l M Z.1 (check_ind_l M Z) F a v t ((read v).mp rv) map ▸ hv

include Z sys
theorem covers : Covers K P := by
  intro S
  obtain ⟨D,hD⟩ := admittedPart Z K P S
  obtain ⟨T,hT⟩ := orbit Z D H
  have ok t (ht : M.mem t T) : Allowed K P t := by
    obtain ⟨a,ha,F,hf,map⟩ := (hT t).mp ht
    have aa := ((hD a).mp ha).2
    exact ((sys.acts F hf).stable aa.1 map).mp aa
  let ψ : BinarySchema 0 := ⟨Definitional.ClosedFormula.of_open .truth True.intro⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => T⟩
  obtain ⟨q,nq,_,rows⟩ := name_comp_l M Z ψ ρ P.B T (fun a ha => (ok a ha).1)
  have yes a p : ψ.denote ρ a p := by
    simp only [ψ,BinarySchema.read_open,Formula.satisfies_truth_iff]
  refine ⟨q,?_,?_⟩
  · apply sys.byRows Z (n := 0) Fin.elim0 (fun i => i.elim0) nq
      (fun a p ap => ok a ((rows a p).mp ap).1)
    intro J hj _ a p b r ap ab pr
    obtain ⟨x,hx,F,hf,xa⟩ := (hT a).mp ((rows a p).mp ap).1
    obtain ⟨L,hl,comp⟩ := sys.compose F hf J hj
    exact (rows b r).mpr ⟨(hT b).mpr ⟨x,hx,L,hl,nmap_comp_l Z comp xa ab⟩,
      ((sys.acts J hj).aut.domain _ _ pr).2,yes b r⟩
  · intro a ha adm p hp
    obtain ⟨F,hf,id⟩ := sys.ident
    exact (rows a p).mpr ⟨(hT a).mpr ⟨a,(hD a).mpr ⟨ha,adm⟩,F,hf,nmap_identity_l Z id adm.1⟩,
      hp,yes a p⟩
end System
end KY.Guarded
