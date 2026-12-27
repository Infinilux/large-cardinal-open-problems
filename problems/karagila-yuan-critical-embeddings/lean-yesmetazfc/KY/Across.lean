import KY.Main
/-! Across arbitrary elementary maps, including the raw ultrapower.
All formulas are transferred between structures, without a collapse. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

structure Map (E : M.Domain → N.Domain → Prop) : Prop where
  total : ∀ a, ∃ b, E a b
  transfer : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env M n) (η : Env N n),
    (∀ i, E (ρ.bound i) (η.bound i)) → (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

set_predicate Above / highCode (κ A) in M :=
  ⟪∀ α ∈ κ, ∃ a ∈ A, ∀ γ ∈ α, γ ∈ a⟫

variable (Z : M.Models ZF) (WN : N.Models ZF)
  {E : M.Domain → N.Domain → Prop} (emb : Map E)
include emb
theorem highAcross {κ A : M.Domain} {κ' A' : N.Domain}
    (hκ : E κ κ') (hA : E A A') :
    Above κ A → Above κ' A' := by
  let φ : Formula 1 2 := highCode (.bound 0) (.bound 1)
  have tr := emb.transfer φ
    (by simp -implicitDefEqProofs [φ])
    ⟨(Fin.cases κ (fun _ => A)), fun _ => κ⟩
    ⟨(Fin.cases κ' (fun _ => A')), fun _ => κ'⟩
    (Fin.cases hκ (fun _ => hA))
  simp only [φ, highCode_sat_l] at tr
  exact tr.mp

include Z WN
theorem tailAcross {A V γ f g : M.Domain} {A' V' γ' f' g' : N.Domain}
    (hA : E A A') (hV : E V V') (hγ : E γ γ') (hf : E f f') (hg : E g g') :
    Tail A V γ f g → Tail A' V' γ' f' g' := by
  let φ : Formula 1 5 := tailCode (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have tr := emb.transfer φ
    (by simp -implicitDefEqProofs [φ])
    ⟨(Fin.cases A (Fin.cases V (Fin.cases γ (Fin.cases f (fun _ => g))))), fun _ => A⟩
    ⟨(Fin.cases A' (Fin.cases V' (Fin.cases γ' (Fin.cases f' (fun _ => g'))))), fun _ => A'⟩
    (Fin.cases hA (Fin.cases hV (Fin.cases hγ (Fin.cases hf (fun _ => hg)))))
  simp only [φ, tailCode_sat_l Z.1, tailCode_sat_l WN.1] at tr
  exact tr.mp

theorem selAcross {A V C i f : M.Domain} {A' V' C' i' f' : N.Domain}
    (hA : E A A') (hV : E V V') (hC : E C C') (hi : E i i') (hf : E f f') :
    Selects A V C i f → Selects A' V' C' i' f' := by
  let φ : Formula 1 5 := selCode (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have tr := emb.transfer φ
    (by simp -implicitDefEqProofs [φ])
    ⟨(Fin.cases A (Fin.cases V (Fin.cases C (Fin.cases i (fun _ => f))))), fun _ => A⟩
    ⟨(Fin.cases A' (Fin.cases V' (Fin.cases C' (Fin.cases i' (fun _ => f'))))), fun _ => A'⟩
    (Fin.cases hA (Fin.cases hV (Fin.cases hC (Fin.cases hi (fun _ => hf)))))
  simp only [φ, selCode_sat_l Z.1, selCode_sat_l WN.1] at tr
  exact tr.mp

theorem bansAcross {A V C W : M.Domain} {A' V' C' W' : N.Domain}
    (hA : E A A') (hV : E V V') (hC : E C C') (hW : E W W') :
    (∀ w, Bans A V C W w) → (∀ w, Bans A' V' C' W' w) := by
  let φ : Formula 1 4 := .forallE <| bansCode (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have tr := emb.transfer φ
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    ⟨(Fin.cases A (Fin.cases V (Fin.cases C (fun _ => W)))), fun _ => A⟩
    ⟨(Fin.cases A' (Fin.cases V' (Fin.cases C' (fun _ => W')))), fun _ => A'⟩
    (Fin.cases hA (Fin.cases hV (Fin.cases hC (fun _ => hW))))
  simp only [φ, Formula.satisfies_forall_iff, bansCode_sat_l Z.1, bansCode_sat_l WN.1] at tr
  exact tr.mp

theorem fnAcross {A V f : M.Domain} {A' V' f' : N.Domain}
    (hA : E A A') (hV : E V V') (hf : E f f') :
    Fn0_d A V f → Fn0_d A' V' f' := by
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have tr := emb.transfer φ
    (by simp -implicitDefEqProofs [φ])
    ⟨(Fin.cases A (Fin.cases V (fun _ => f))), fun _ => A⟩
    ⟨(Fin.cases A' (Fin.cases V' (fun _ => f'))), fun _ => A'⟩
    (Fin.cases hA (Fin.cases hV (fun _ => hf)))
  simp only [φ, fn0_sat_l Z.1, fn0_sat_l WN.1] at tr
  exact tr.mp

end KY
