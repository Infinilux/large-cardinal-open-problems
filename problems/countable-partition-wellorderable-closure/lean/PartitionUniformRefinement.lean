import PartitionRegroup

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α : Type u} {θ : Cardinal.{u}}

/-- For any one block, a single uniform labelled partition suffices to
refine every permitted partition after a suitable conjugation. -/
theorem local_uniform (D : SizeList θ) (hθ : ℵ₀≤θ)
    (hcover : ∀c : Cardinal.{u}, ℵ₀≤c → c≤#α → ∃ i : D.Idx,D.val i=c) :
    ∃ R : Support α θ, ∀ Q : Support α θ, ∃ pi : Perm α,
      ∀ g : Perm α, Preserves R.lab g → Preserves Q.lab (pi⁻¹*g*pi) := by
  by_cases hα : θ<#α
  · have hc := pool_card D #α hθ hα (hcover _ (hθ.trans hα.le) le_rfl)
    let e : α≃PoolUniverse D #α := (Cardinal.eq.mp hc.symm).some
    let R : Support α θ := ⟨PoolLabel D #α,fun x => (e x).1,poolLabel_bound D #α hθ⟩
    refine ⟨R,?_⟩
    intro Q
    obtain ⟨pi,hpi⟩ := pool_regroup Q.lab D hθ Q.bound hα hcover e
    refine ⟨pi,?_⟩
    intro g hg x
    change Q.lab (pi⁻¹ (g (pi x)))=Q.lab x
    rw [← hpi (pi⁻¹ (g (pi x))),← hpi x]
    rw [show pi (pi⁻¹ (g (pi x)))=g (pi x) from pi.apply_symm_apply _]
    have hh := hg (pi x)
    change (e (g (pi x))).1=(e (pi x)).1 at hh
    rw [hh]
  · let R : Support α θ := ⟨α,id,le_of_not_gt hα⟩
    refine ⟨R,fun Q => ⟨1,?_⟩⟩
    intro g hg x
    have h : g x=x := hg x
    simpa using congrArg Q.lab h

/-- Uniform refinement construction over *all* original blocks,
simultaneously, with the support bound θ preserved. -/
theorem uniform_refinement (D : SizeList θ) (P : Support α θ) (hθ : ℵ₀≤θ)
    (hcover : ∀c : Cardinal.{u}, ℵ₀≤c → c≤#α → ∃ i : D.Idx,D.val i=c) :
    ∃ R : Support α θ, (∀ g : Perm α, Preserves R.lab g → Preserves P.lab g) ∧
      ∀ Q : Support α θ, ∃ pi : Perm α, Preserves P.lab pi ∧
        ∀ g : Perm α, Preserves R.lab g → Preserves Q.lab (pi⁻¹*g*pi) := by
  let AR := fun i : P.Labels => local_uniform (α:=Fiber P.lab i) D hθ
    (fun c hc hci => hcover c hc (hci.trans (mk_subtype_le _)))
  let S (i : P.Labels) : Support (Fiber P.lab i) θ := (AR i).choose
  have hS (i : P.Labels) := (AR i).choose_spec
  let RL : Type u := Σ i : P.Labels, (S i).Labels
  have hRL : #RL≤θ := by
    change #(Σ i : P.Labels, (S i).Labels)≤θ
    rw [Cardinal.mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' P.bound (ciSup_le' fun i => (S i).bound)).trans (mul_eq_self hθ).le)
  let R : Support α θ := ⟨RL,fun x => ⟨P.lab x,(S (P.lab x)).lab ⟨x,rfl⟩⟩,hRL⟩
  have hR_P (g : Perm α) (hg : Preserves R.lab g) : Preserves P.lab g :=
    fun x => congrArg (fun z : RL => z.1) (hg x)
  have hRlab (i : P.Labels) (x : Fiber P.lab i) : R.lab x.val=Sigma.mk i ((S i).lab x) := by
    obtain ⟨x,hx⟩ := x
    subst i
    rfl
  refine ⟨R,hR_P,?_⟩
  intro Q
  let Q' (i : P.Labels) : Support (Fiber P.lab i) θ := ⟨Q.Labels,Q.lab ∘ Subtype.val,Q.bound⟩
  have hlocal (i : P.Labels) : ∃ pi : Perm (Fiber P.lab i), ∀ g : Perm (Fiber P.lab i),
      Preserves (S i).lab g → Preserves (Q' i).lab (pi⁻¹*g*pi) := hS i (Q' i)
  choose p hp using hlocal
  let pi := assemble P.lab p
  refine ⟨pi,assemble_preserves P.lab p,?_⟩
  intro g hgR
  have hgP := hR_P g hgR
  let G := restrictFiber P.lab hgP
  have hGlab (i : P.Labels) : Preserves (S i).lab (G i) := by
    intro x
    have hh := hgR x.val
    change R.lab (G i x).val=R.lab x.val at hh
    rw [hRlab i (G i x),hRlab i x] at hh
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hG := assemble_restrict P.lab hgP
  rw [← hG]
  have hpi : pi=assemble P.lab p := rfl
  rw [hpi,← assemble_inv,← assemble_mul,← assemble_mul]
  intro x
  rw [assemble_apply]
  exact hp (P.lab x) (G (P.lab x)) (hGlab (P.lab x)) ⟨x,rfl⟩

/-- Uniform refinement for the full allowed support family under the
exact cardinal threshold in the source. -/
theorem threshold_uniform (P : Support α θ) (hθ : ℵ₀≤θ) (hα : θ<#α)
    (hsmall : #α<ℵ_ (Order.succ θ).ord) :
    ∃ R : Support α θ, (∀ g : Perm α, Preserves R.lab g → Preserves P.lab g) ∧
      ∀ Q : Support α θ, ∃ pi : Perm α, Preserves P.lab pi ∧
        ∀ g : Perm α, Preserves R.lab g → Preserves Q.lab (pi⁻¹*g*pi) := by
  obtain ⟨D,hD⟩ := existsSizeList_below θ #α hθ (hθ.trans hα.le) hsmall
  exact uniform_refinement D P hθ hD

end Venkataramani

#print axioms Venkataramani.threshold_uniform
