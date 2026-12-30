import CographFinal

open Set Function SimpleGraph
open scoped Classical
namespace CographJump
noncomputable section
namespace Pat
variable {r : ℕ}

/-- The paper's original list of immediate one-step degenerations:
delete one vertex with any root at that vertex, or forget one marking. -/
def Deg.Direct {T : Pat r} (d : Deg T) : Prop :=
  (d.vert.card+1=T.n ∧ d.roots=Finset.univ.filter (fun i => T.root i∈d.vert)) ∨
  (d.vert=Finset.univ ∧ d.roots.card+1=r)

theorem Deg.ve_embed {T : Pat r} (d : Deg T) (i : Fin d.vert.card) :
    (d.ve i).val=d.embed i := rfl

theorem Deg.re_eq {T : Pat r} (d : Deg T) (i : Fin d.roots.card) :
    (d.roots.orderIsoOfFin rfl i).val=d.re i := rfl

/-- Every strict degeneration is contained in a direct one, respecting
the selected vertex and ordered-root subsets. -/
theorem Deg.contained_direct {T : Pat r} (d : Deg T) :
    ∃ d' : Deg T, d'.Direct ∧ d.vert⊆d'.vert ∧ d.roots⊆d'.roots := by
  by_cases hv : d.vert=Finset.univ
  · have hR : d.roots ≠ Finset.univ := by
      intro hr
      have hs := d.strict
      rw [hv,hr,Finset.card_univ,Fintype.card_fin,Finset.card_univ,Fintype.card_fin] at hs
      omega
    obtain ⟨i,hi⟩ : ∃ i : Fin r, i∉d.roots := by
      by_contra! h; exact hR (Finset.eq_univ_of_forall h)
    let R := Finset.univ.erase i
    have hcard : R.card+1=r := by have hi0 := i.isLt; simp [R,Finset.card_erase_of_mem]; omega
    let d' : Deg T := ⟨Finset.univ,R,by simp,by simp only [Finset.card_univ,Fintype.card_fin]; omega⟩
    exact ⟨d',Or.inr ⟨rfl,hcard⟩,Finset.subset_univ _,fun j hj => Finset.mem_erase.mpr ⟨fun h=>hi (h ▸ hj),Finset.mem_univ _⟩⟩
  · obtain ⟨x,hx⟩ : ∃ x : Fin T.n, x∉d.vert := by
      by_contra! h; exact hv (Finset.eq_univ_of_forall h)
    let V := Finset.univ.erase x
    let R := Finset.univ.filter (fun i => T.root i∈V)
    have hVc : V.card+1=T.n := by have hx0 := x.isLt; simp [V,Finset.card_erase_of_mem]; omega
    have hRc : R.card≤r := by
      calc
        R.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
        _ = r := by simp
    let d' : Deg T := ⟨V,R,fun i hi => (Finset.mem_filter.mp hi).2,by omega⟩
    have hsub : d.vert⊆V := fun y hy => Finset.mem_erase.mpr ⟨fun he=>hx (he ▸ hy),Finset.mem_univ _⟩
    refine ⟨d',Or.inl ⟨hVc,rfl⟩,hsub,?_⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub (d.good i hi)⟩

/-- Monotonicity under the actual deletion data, not an abstract
implication between arbitrary template predicates. -/
theorem Deg.monotone_realizes {T : Pat r} (d d' : Deg T) (hv : d.vert⊆d'.vert) (hr : d.roots⊆d'.roots)
    {A : Type} (G : SimpleGraph A) (a : Fin r→A)
    (h : d'.pat.Realizes G (a ∘ d'.re)) : d.pat.Realizes G (a ∘ d.re) := by
  let v : Fin d.vert.card↪Fin d'.vert.card := {
    toFun := fun i => d'.ve.symm ⟨d.embed i,hv (d.ve i).property⟩
    inj' := fun _ _ h => by apply d.embed.injective; simpa using congrArg (fun x => (d'.ve x).val) h }
  let j : Fin d.roots.card→Fin d'.roots.card := fun i =>
    (d'.roots.orderIsoOfFin rfl).symm ⟨d.re i,hr (d.re_mem i)⟩
  have hv' (i : Fin d.vert.card) : d'.embed (v i)=d.embed i := by
    change (d'.ve (d'.ve.symm ⟨d.embed i,hv (d.ve i).property⟩)).val=d.embed i
    rw [Equiv.apply_symm_apply]
  have hj (i : Fin d.roots.card) : d'.re (j i)=d.re i := by
    change ((d'.roots.orderIsoOfFin rfl) ((d'.roots.orderIsoOfFin rfl).symm ⟨d.re i,hr (d.re_mem i)⟩)).val=d.re i
    exact congrArg Subtype.val ((d'.roots.orderIsoOfFin rfl).apply_symm_apply _)
  have hroot (i : Fin d.roots.card) : v (d.pat.root i)=d'.pat.root (j i) := by
    apply d'.embed.injective
    exact (hv' (d.pat.root i)).trans ((d.root_eq i).trans ((congrArg T.root (hj i).symm).trans (d'.root_eq (j i)).symm))
  obtain ⟨e,he,her⟩ := h
  refine ⟨v.trans e,?_,?_⟩
  · intro x y
    change G.Adj (e (v x)) (e (v y)) ↔ d.pat.G.Adj x y
    exact (he (v x) (v y)).trans (Iff.of_eq (congrArg₂ T.G.Adj (hv' x) (hv' y)))
  · intro i
    change e (v (d.pat.root i))=a (d.re i)
    rw [hroot,her]
    change a (d'.re (j i))=a (d.re i)
    rw [hj]

/-- Testing all strict degenerations is exactly equivalent to testing
only the paper's direct one-step list. -/
theorem direct_equiv {T : Pat r} {A : Type} (G : SimpleGraph A) (a : Fin r→A) :
    (∀ d : Deg T, d.pat.Realizes G (a ∘ d.re)) ↔
      ∀ d : Deg T, d.Direct → d.pat.Realizes G (a ∘ d.re) := by
  refine ⟨fun h d _ => h d,?_⟩
  intro h d
  obtain ⟨d',hD,hv,hr⟩ := d.contained_direct
  exact d.monotone_realizes d' hv hr G a (h d' hD)

/-- The family used by the actual jump is exactly the essential family
defined with immediate deletion/forgetting degenerations. -/
theorem essential_direct (T : Pat r) : T.Essential ↔
    ∃ (A : Type) (G : SimpleGraph A) (a : Fin r→A), P4Free G ∧
      (∀ d : Deg T, d.Direct → d.pat.Realizes G (a ∘ d.re)) ∧ ¬T.Realizes G a := by
  unfold Essential
  exact exists_congr (fun A => exists_congr (fun G => exists_congr (fun a =>
    and_congr_right (fun _ => and_congr_left (fun _ => direct_equiv G a)))))

#print axioms essential_direct
end Pat
end
end CographJump
