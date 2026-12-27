import KY.OrbitHull
import KY.SplitTransfer

/-! Full ZF for a hereditary symmetric pool. The induction proving
admission of checks is carried out in the ground's own language. -/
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

private def skipOne : Fin 5 → Fin 6 := Fin.cases 0 (fun i => i.succ.succ)

include Z sys
theorem checks : Checks K P := by
  obtain ⟨b,top,fixed⟩ := sys.top
  let ψ : UnarySchema 4 := ⟨Definitional.ClosedFormula.of_open
    (.forallE (.imp (check_m (.bound 2) (.bound 1) .newest)
      ((test K (n := 0)).rename skipOne)))
    ⟨check_m_freeClosed _ _ _ rfl rfl rfl,by simp -implicitDefEqProofs [testClosed]⟩⟩
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => b.val⟩
  let ρ := fenv_l σ P.B P.R P.z b.val
  have read a : ψ.denote ρ a ↔ ∀ t, Check_d M b.val a t → Allowed K P t := by
    simp only [ψ,UnarySchema.read_open,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      check_sat_l M Z.1,Formula.satisfies_rename]
    refine forall_congr' fun t => imp_congr_right fun _ => ?_
    have eq : (((ρ.push a).push t).reindex skipOne) = ρ.push t := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
    rw [eq]
    exact testRead K M Z.1 _ _ _ σ _ _
  refine ⟨b,top,fun a => (read a).mp (check_ind_l M Z ψ ρ ?_ a)⟩
  intro a ih
  apply (read a).mpr
  intro t ht
  apply sys.supported (n := 0) Fin.elim0 (fun i => i.elim0) t
    (check_name_l M (check_range_l M Z) b.property.1 ht)
  · intro s p edge
    obtain ⟨_,x,hx,cs⟩ := (check_entry_l M Z.1 (check_ind_l M Z)
      (KP.exists_pair (ZF.modelsKP Z)) ht s p).mp edge
    exact (read x).mp (ih x hx) s cs
  · exact fun F hf _ => aut_check_fixed_l Z (sys.acts F hf).aut (fixed F hf) ht

include g in
theorem zf (A : Pool K P) : (model A G).Models ZF :=
  modelsZF A Z g (sys.covers Z) (sys.stable Z A) (sys.checks Z)

theorem forcesZF (A : Pool K P) (e : Nat → M.Domain) (he : Function.Surjective e)
    (p : P.Pos) : ∀ σ, ZF σ → forcesSentence K P σ p.val := by
  intro σ ax
  exact (forcingIff A Z e he p σ).mpr (fun _ gen _ => (sys.zf Z gen A).2 σ ax)
end System

/-- Uses a concrete relative head filter and the normal ultrapower of
the same ground. Both restricted quotients satisfy all ZF schemas. -/
theorem symmetricPair (C : M.Models ZFC) {κ U : M.Domain}
    (m : LargeCardinal.Nm_measure_d κ U) (e : Nat → M.Domain) (he : Function.Surjective e)
    (cc : P.ChainCondition (ZFC.models_zf_l C) κ) {H : M.Domain} (sys : System K P H)
    (p : P.Pos) :
    let N := ultrapowerGround C m
    let D := LargeCardinal.nu_models_zfc_l C m.ultra
    let j := diag C m
    let el : Pe_d (M := M) (N := N) j := diagElementary C m
    ∃ G J, Generic_d M P.B P.R P.z G ∧ Generic_d N (j P.B) (j P.R) (j P.z) J ∧
      G p.val ∧ (model A G).Models ZF ∧ (model (imagePool C D j el A) J).Models ZF ∧
      ∃ a : ∀ q, G q → J (j q), Pe_d (M := model A G)
        (N := model (imagePool C D j el A) J) (lift C D j el A a) := by
  obtain ⟨G,J,g,h,hp,a,all⟩ := measuredGeneric C m e he cc p
  have z := sys.zf (ZFC.models_zf_l C) g A
  have w := elementaryZF (all K A) z
    (ext _ (ZFC.models_zf_l (LargeCardinal.nu_models_zfc_l C m.ultra)) h)
  exact ⟨G,J,g,h,hp,z,w,a,all K A⟩
end KY.Guarded
