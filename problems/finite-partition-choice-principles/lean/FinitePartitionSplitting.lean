import ModFinitePoset

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

abbrev Block (P : FinSupport α) (i : P.Labels) : Set α := {x | P.lab x=i}

/-- A set that does not split any block is, modulo finite error, a union
of whole blocks. The finiteness of the original partition is essential. -/
theorem nonsplit_is_union (P : FinSupport α) (S : Set α)
    (h : ∀ i, (S∩Block P i).Finite ∨ (Block P i\S).Finite) :
    ∃ J : Set P.Labels, cls S=cls (P.lab ⁻¹' J) := by
  let _ := P.finite
  let J : Set P.Labels := {i | (Block P i\S).Finite}
  let U := P.lab ⁻¹' J
  have hf (i : P.Labels) : ((S\U)∩Block P i).Finite := by
    by_cases hi : i∈J
    · have he : (S\U)∩Block P i=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        apply hx.1.2
        change P.lab x∈J
        rwa [hx.2]
      simp [he]
    · exact ((h i).resolve_right hi).subset (fun x hx => ⟨hx.1.1,hx.2⟩)
  have hg (i : P.Labels) : ((U\S)∩Block P i).Finite := by
    by_cases hi : i∈J
    · exact hi.subset (fun x hx => ⟨hx.2,hx.1.2⟩)
    · have he : (U\S)∩Block P i=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hi (hx.2 ▸ hx.1.1)
      simp [he]
  have h1 : (S\U).Finite := (Set.finite_iUnion hf).subset (fun x hx => mem_iUnion.mpr ⟨P.lab x,hx,rfl⟩)
  have h2 : (U\S).Finite := (Set.finite_iUnion hg).subset (fun x hx => mem_iUnion.mpr ⟨P.lab x,hx,rfl⟩)
  exact ⟨J,(cls_eq _ _).mpr ⟨h1,h2⟩⟩

/-- Any infinite family of modulo-finite classes contains a representative
splitting some block of every prescribed finite partition. -/
theorem exists_split (P : FinSupport α) {Y : Set (ModFin α)} (hY : Y.Infinite) :
    ∃ (S : Set α) (i : P.Labels), cls S∈Y ∧ (S∩Block P i).Infinite ∧ (Block P i\S).Infinite := by
  classical
  let _ := P.finite
  by_contra! h
  have hsub : Y⊆Set.range (fun J : Set P.Labels => cls (P.lab ⁻¹' J)) := by
    intro q hq
    obtain ⟨S,rfl⟩ := Quotient.exists_rep q
    have hh : ∀ i, (S∩Block P i).Finite ∨ (Block P i\S).Finite := by
      intro i
      by_cases hf : (S∩Block P i).Finite
      · exact Or.inl hf
      · exact Or.inr (h S i hq hf)
    obtain ⟨J,hJ⟩ := nonsplit_is_union P S hh
    exact ⟨J,hJ.symm⟩
  exact hY ((Set.finite_range _).subset hsub)

/-- A local two-way rearrangement of a countable set. Each pair of
infinite colour classes has an ambient bijection, used separately on
that class and its complement. -/
theorem countable_subset_permutation {B : Type u} [Countable B] {R T : Set B}
    (hR : R.Infinite) (hRc : Rᶜ.Infinite) (hT : T.Infinite) (hTc : Tᶜ.Infinite) :
    ∃ p : Perm B, p '' R=T := by
  let _ : Infinite R := Set.infinite_coe_iff.mpr hR
  let _ : Infinite (Rᶜ : Set B) := Set.infinite_coe_iff.mpr hRc
  let _ : Infinite T := Set.infinite_coe_iff.mpr hT
  let _ : Infinite (Tᶜ : Set B) := Set.infinite_coe_iff.mpr hTc
  let eR : R≃T := (Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 R).trans (Cardinal.mk_eq_aleph0 T).symm)).some
  let eC : (Rᶜ : Set B)≃(Tᶜ : Set B) := (Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 _).trans (Cardinal.mk_eq_aleph0 _).symm)).some
  let p := (Equiv.Set.sumCompl R).symm.trans ((Equiv.sumCongr eR eC).trans (Equiv.Set.sumCompl T))
  have hp (x : R) : p x.val=(eR x).val := by
    have h : x.val = Equiv.Set.sumCompl R (Sum.inl x) := rfl
    rw [h]
    simp [p]
  refine ⟨p,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [hp ⟨y,hy⟩]
    exact (eR ⟨y,hy⟩).property
  · intro hx
    obtain ⟨y,hy⟩ := eR.surjective ⟨x,hx⟩
    exact ⟨y.val,y.property,(hp y).trans (congrArg Subtype.val hy)⟩

/-- Split an infinite countable set into two infinite sets; here the
ambient choice is used only to build external permutations. -/
theorem split_infinite_set {B : Type u} {R : Set B} (hR : R.Infinite) :
    ∃ D : Set B, D⊆R ∧ D.Infinite ∧ (R\D).Infinite := by
  let _ : Infinite R := Set.infinite_coe_iff.mpr hR
  let e := equivBoolProd R (Cardinal.aleph0_le_mk R)
  let D : Set B := {x | ∃ hx : x∈R, (e ⟨x,hx⟩).2=false}
  let f : R→B := fun x => (e.symm (x,false)).val
  let g : R→B := fun x => (e.symm (x,true)).val
  have hf : Injective f := fun _ _ h => congrArg Prod.fst (e.symm.injective (Subtype.ext h))
  have hg : Injective g := fun _ _ h => congrArg Prod.fst (e.symm.injective (Subtype.ext h))
  have hfD : Set.range f⊆D := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(e.symm (x,false)).property,by change (e (e.symm (x,false))).2=false; simp⟩
  have hgD : Set.range g⊆R\D := by
    rintro _ ⟨x,rfl⟩
    refine ⟨(e.symm (x,true)).property,?_⟩
    rintro ⟨hx,hh⟩
    change (e (e.symm (x,true))).2=false at hh
    simp at hh
  exact ⟨D,fun _ h => h.choose,(Set.infinite_range_of_injective hf).mono hfD,(Set.infinite_range_of_injective hg).mono hgD⟩

/-- Extend an actual permutation on one block by identity on all the
other blocks. Its inverse preserves the same partition. -/
noncomputable def localize (P : FinSupport α) (i : P.Labels) (p : Perm (Fiber P.lab i)) : Perm α :=
  assemble P.lab (fun j => if h : j=i then h.symm ▸ p else 1)

theorem localize_preserves (P : FinSupport α) (i : P.Labels) (p : Perm (Fiber P.lab i)) :
    Preserves P.lab (localize P i p) := assemble_preserves _ _

theorem localize_inside (P : FinSupport α) (i : P.Labels) (p : Perm (Fiber P.lab i)) (x : Fiber P.lab i) :
    localize P i p x.val=(p x).val := by
  unfold localize
  rw [assemble_on_fiber]
  simp

theorem localize_outside (P : FinSupport α) (i : P.Labels) (p : Perm (Fiber P.lab i)) {x : α} (hx : P.lab x≠i) :
    localize P i p x=x := by
  unfold localize
  rw [assemble_apply]
  simp [hx]

/-- Inside the chosen block, image membership is exactly image membership
of the restriction; outside the block the image is unchanged. -/
theorem localized_image_inside (P : FinSupport α) (i : P.Labels) (p : Perm (Fiber P.lab i))
    (S : Set α) (x : Fiber P.lab i) :
    x.val∈localize P i p '' S ↔ x∈p '' {y : Fiber P.lab i | y.val∈S} := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hyi : P.lab y=i := (localize_preserves P i p y).symm.trans ((congrArg P.lab he).trans x.property)
    refine ⟨⟨y,hyi⟩,hy,Subtype.ext ?_⟩
    rw [← localize_inside P i p ⟨y,hyi⟩]
    exact he
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.val,hy,localize_inside P i p y⟩

theorem localized_image_outside (P : FinSupport α) (i : P.Labels) (p : Perm (Fiber P.lab i))
    (S : Set α) {x : α} (hx : P.lab x≠i) : x∈localize P i p '' S ↔ x∈S := by
  constructor
  · rintro ⟨y,hy,he⟩
    have h : P.lab y=P.lab x := (localize_preserves P i p y).symm.trans (congrArg P.lab he)
    rw [localize_outside P i p (fun he' => hx (h.symm.trans he'))] at he
    exact he ▸ hy
  · intro h
    exact ⟨x,h,localize_outside P i p hx⟩

end Banerjee
