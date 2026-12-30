import FinPowers
import Mathlib.Basic.Denumerable

/-! Actual injective and bijective Katětov witnesses for nonzero
countable Fubini powers. The duplication lemma gives a co-small
domain on which each point can absorb countably many distinct copies.
For the dense powers a small infinite reserve completes an injection
to a bijection. This proves the needed 2013 Kat property rather than
assuming it. -/
open Set Ordinal
namespace ShelahFilters

theorem pow_one_finite : ∀ A : Set (pow 1).X, (pow 1).small A ↔ A.Finite := by
  rw [show (1:Ordinal.{0}) = 0+1 by simp,pow_succ,pow_zero]
  intro B
  change ({i : ℕ | ¬sec B i = ∅}).Finite ↔ B.Finite
  have es : {i : ℕ | ¬sec B i = ∅} = Sigma.fst '' B := by
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hi
      exact ⟨⟨i,x⟩,hx,rfl⟩
    · rintro ⟨⟨j,x⟩,hj,rfl⟩
      exact Set.nonempty_iff_ne_empty.mp ⟨x,hj⟩
  rw [es]
  exact ⟨fun h => h.of_finite_image (fun ⟨i,x⟩ _ ⟨j,y⟩ _ h => by
    change i=j at h
    subst j
    cases x; cases y; rfl), fun h => h.image _⟩

structure Bump (D : Data) where
  good : Set D.X
  coSmall : D.small goodᶜ
  embed : good × ℕ ↪ D.X
  pullProject : ∀ A, D.small A →
    D.small {x | ∃ hx : x∈good, ∃ n, embed (⟨x,hx⟩,n) ∈ A}

theorem bump_fin {D : Data} (hD : IsIdeal D)
    (hfin : ∀ A : Set D.X, D.small A ↔ A.Finite)
    [Countable D.X] [Infinite D.X] : Nonempty (Bump D) := by
  classical
  let G : Set D.X := Set.univ
  have _ : Infinite G := Set.infinite_coe_iff.mpr Set.infinite_univ
  obtain ⟨e⟩ : Nonempty (G × ℕ ≃ D.X) := nonempty_equiv_of_countable
  refine ⟨⟨G,by simpa [G] using hD.1,e.toEmbedding,?_⟩⟩
  intro A hA
  apply (hfin _).mpr
  have hf := ((hfin _).mp hA).preimage_embedding e.toEmbedding
  refine ((hf.image Prod.fst).image Subtype.val).subset ?_
  rintro x ⟨hx,n,hn⟩
  exact ⟨⟨x,hx⟩,⟨(⟨x,hx⟩,n),hn,rfl⟩,rfl⟩

/-- Absorption of countable fibers passes through the genuine Fubini
sum; fibers with no absorption witness can be ignored only on a small
outer set. -/
theorem bump_sum {D : Data} {F : D.X → Data}
    (hD : IsIdeal D) (bad : Set D.X) (hbad : D.small bad)
    (hF : ∀ i∉bad, Nonempty (Bump (F i))) : Nonempty (Bump (Sum D F)) := by
  classical
  let B (i : {i : D.X // i∉bad}) : Bump (F i.val) := Classical.choice (hF i.val i.prop)
  let G : Set (Sum D F).X := {x | ∃ h : x.1∉bad, x.2 ∈ (B ⟨x.1,h⟩).good}
  have coSmall : (Sum D F).small Gᶜ := by
    apply hD.2.1 _ _ _ hbad
    intro i hi
    by_contra hn
    apply hi
    change (F i).small (sec Gᶜ i)
    have e : sec Gᶜ i = (B ⟨i,hn⟩).goodᶜ := by
      ext x
      change (¬∃ h : i∉bad, x∈(B ⟨i,h⟩).good) ↔ x ∉ (B ⟨i,hn⟩).good
      exact ⟨fun h hx => h ⟨hn,hx⟩,fun h ⟨_,hx⟩ => h hx⟩
    rw [e]
    exact (B ⟨i,hn⟩).coSmall
  let e (x : G × ℕ) : (Sum D F).X :=
    ⟨x.1.val.1,
      (B ⟨x.1.val.1,x.1.prop.choose⟩).embed
        (⟨x.1.val.2,x.1.prop.choose_spec⟩,x.2)⟩
  have ei : Function.Injective e := by
    rintro ⟨⟨⟨i,x⟩,hx⟩,n⟩ ⟨⟨⟨j,y⟩,hy⟩,m⟩ he
    have hij : i=j := congrArg Sigma.fst he
    subst j
    have hev :
        (B ⟨i,hx.choose⟩).embed (⟨x,hx.choose_spec⟩,n) =
        (B ⟨i,hx.choose⟩).embed (⟨y,hy.choose_spec⟩,m) := by
      exact eq_of_heq (Sigma.mk.inj he).2
    have eq := (B ⟨i,hx.choose⟩).embed.injective hev
    have ex : x=y := congrArg (fun z => z.1.val) eq
    have en : n=m := congrArg Prod.snd eq
    subst y; subst m; rfl
  refine ⟨⟨G,coSmall,⟨e,ei⟩,?_⟩⟩
  intro A hA
  let P : Set (Sum D F).X := {x | ∃ hx : x∈G, ∃ n, e (⟨x,hx⟩,n)∈A}
  change (Sum D F).small P
  apply hD.2.1 _ _ _ (hD.2.2.1 _ _ hbad hA)
  intro i hi
  by_cases hb : i∈bad
  · exact Or.inl hb
  · right
    intro hsmall
    apply hi
    change (F i).small (sec P i)
    have h := (B ⟨i,hb⟩).pullProject (sec A i) hsmall
    -- In a good row the projected section is precisely a fiber
    -- projection through its chosen bump map.
    -- We use the downward closure of the fiber ideal below.
    have eq : sec P i = {x | ∃ hx : x∈(B ⟨i,hb⟩).good, ∃ n, (B ⟨i,hb⟩).embed (⟨x,hx⟩,n)∈sec A i} := by
      ext x
      constructor
      · rintro ⟨hx,n,hn⟩
        exact ⟨hx.choose_spec,n,hn⟩
      · rintro ⟨hx,n,hn⟩
        exact ⟨⟨hb,hx⟩,n,hn⟩
    rw [eq]
    exact h

theorem pow_bump {α : Ordinal.{0}} (hα : α<ω₁) (hp : 0<α) : Nonempty (Bump (pow α)) := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ hp).elim
  | add_one α ih =>
    by_cases h : α=0
    · subst α
      simp only [zero_add] at hα hp ⊢
      have _ : Countable (pow 1).X := pow_countable hα
      have _ : Infinite (pow 1).X := pow_infinite hp
      exact bump_fin (pow_ideal _) pow_one_finite
    · rw [pow_succ]
      refine bump_sum finNat_ideal ∅ Set.finite_empty fun _ _ =>
        ih ((show α<α+1 by simp).trans hα) (lt_of_le_of_ne zero_le (Ne.symm h))
  | limit α hl ih =>
    rw [pow_limit hl]
    let i0 : α.ToType := Ordinal.ToType.mk ⟨0,hl.pos⟩
    refine bump_sum (boundedOrd_ideal hl) {i0} (boundedOrd_fin hl _ (Set.finite_singleton _)) ?_
    intro i hi
    have hpos : 0 < i.toOrd.val := by
      by_contra hn
      have e : i.toOrd.val=0 := le_antisymm (le_of_not_gt hn) zero_le
      apply hi
      apply Ordinal.ToType.mk.symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext e
    exact ih i.toOrd.val i.toOrd.prop (i.toOrd.prop.trans hα) hpos

#print axioms pow_bump

/-- Katětov preimage preservation from the domain ideal E to the
target ideal D, with the conventional direction D ≤_K E. -/
def KatMap (D E : Data) (f : E.X → D.X) : Prop :=
  ∀ A, D.small A → E.small (f ⁻¹' A)

/-- An actual injective map on a subset can be completed to a bijection
when both leftover sets are countably infinite. -/
theorem patch_bijection {A B : Type} [Countable A] [Countable B]
    (K : Set A) (g : K ↪ B) (hK : Kᶜ.Infinite) (hR : (Set.range g)ᶜ.Infinite) :
    ∃ e : A ≃ B, ∀ x : K, e x.val=g x := by
  classical
  let R := Set.range g
  have _ : Infinite (Kᶜ : Set A) := Set.infinite_coe_iff.mpr hK
  have _ : Infinite (Rᶜ : Set B) := Set.infinite_coe_iff.mpr hR
  obtain ⟨e₀⟩ : Nonempty ((Kᶜ : Set A) ≃ (Rᶜ : Set B)) := nonempty_equiv_of_countable
  let e := (Equiv.Set.sumCompl K).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective g g.injective) e₀).trans (Equiv.Set.sumCompl R))
  exact ⟨e,fun x => by simp [e]⟩

/-- A Katětov witness to a dense target with countable-fiber absorption
can always be upgraded to an actual bijection, not just an injection
or an isomorphic copy on a proper subset. -/
theorem bump_katetov_bijective {D E : Data}
    [Countable D.X] [Countable E.X] [Infinite E.X]
    (hD : DenseSmall D) (bump : Bump D) (hE : IsIdeal E) (hfin : FinSmall E)
    {f : E.X → D.X} (hf : KatMap D E f) :
    ∃ e : E.X ≃ D.X, KatMap D E e := by
  classical
  obtain ⟨code,hcode⟩ := Countable.exists_injective_nat E.X
  let G : Set E.X := f ⁻¹' bump.good
  have hG : E.small Gᶜ := hf _ bump.coSmall
  let g (x : G) : D.X := bump.embed (⟨f x.val,x.prop⟩,code x.val)
  have gi : Function.Injective g := by
    intro x y eq
    apply Subtype.ext
    exact hcode (congrArg Prod.snd (bump.embed.injective eq))
  let pull (A : Set D.X) : Set E.X := {x | ∃ hx : x∈G, g ⟨x,hx⟩∈A}
  have pullSmall (A) (hA : D.small A) : E.small (pull A) := by
    apply hE.2.1 _ _ _ (hf _ (bump.pullProject A hA))
    rintro x ⟨hx,ha⟩
    exact ⟨hx,code x,ha⟩
  have hGinf : G.Infinite := by
    intro h
    exact hE.2.2.2 (by simpa using hE.2.2.1 _ _ (hfin G h) hG)
  have _ : Infinite G := Set.infinite_coe_iff.mpr hGinf
  obtain ⟨R,hR,hinf,hsmall⟩ := hD (Set.range g) (Set.infinite_range_of_injective gi)
  let K : Set E.X := {x | ∃ hx : x∈G, g ⟨x,hx⟩∉R}
  have hKsmall : E.small Kᶜ := by
    apply hE.2.1 _ _ _ (hE.2.2.1 _ _ hG (pullSmall R hsmall))
    intro x hx
    by_cases hg : x∈G
    · right
      refine ⟨hg,?_⟩
      by_contra hn
      exact hx ⟨hg,hn⟩
    · exact Or.inl hg
  let kmap : K ↪ D.X :=
    ⟨fun x => g ⟨x.val,x.prop.choose⟩,fun x y he => Subtype.ext (congrArg (fun z : G => z.val) (gi he))⟩
  have leftInf : Kᶜ.Infinite := by
    have hpre : (g ⁻¹' R).Infinite := hinf.preimage hR
    have hsub : Subtype.val '' (g ⁻¹' R) ⊆ Kᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      rintro ⟨hg,hg'⟩
      exact hg' hx
    exact (hpre.image (fun x _ y _ e => Subtype.ext e)).mono hsub
  have rightInf : (Set.range kmap)ᶜ.Infinite := by
    apply hinf.mono
    intro y hy
    rintro ⟨x,e⟩
    apply x.prop.choose_spec
    change kmap x ∈ R
    exact e.symm ▸ hy
  obtain ⟨e,he⟩ := patch_bijection K kmap leftInf rightInf
  refine ⟨e,?_⟩
  intro A hA
  apply hE.2.1 _ _ _ (hE.2.2.1 _ _ hKsmall (pullSmall A hA))
  intro x hx
  by_cases hk : x∈K
  · right
    refine ⟨hk.choose,?_⟩
    change kmap ⟨x,hk⟩ ∈ A
    rw [← he ⟨x,hk⟩]
    exact hx
  · exact Or.inl hk

/-- The needed property Kat for every nonzero countable Fin power. -/
theorem fin_katetov_bijective {α : Ordinal.{0}} (hα : α<ω₁) (hpos : 0<α)
    {E : Data} [Countable E.X] [Infinite E.X] (hE : IsIdeal E) (hfin : FinSmall E)
    {f : E.X → (pow α).X} (hf : KatMap (pow α) E f) :
    ∃ e : E.X ≃ (pow α).X, KatMap (pow α) E e := by
  have _ : Countable (pow α).X := pow_countable hα
  have _ : Infinite (pow α).X := pow_infinite hpos
  rcases lt_trichotomy α 1 with h|rfl|h
  · have e : α=0 := by simpa using h
    exact (not_lt_zero (e ▸ hpos)).elim
  · obtain ⟨e⟩ : Nonempty (E.X ≃ (pow 1).X) := nonempty_equiv_of_countable
    exact ⟨e,fun A hA => hfin _ ((pow_one_finite A).mp hA |>.preimage_embedding e.toEmbedding)⟩
  · obtain ⟨B⟩ := pow_bump hα hpos
    exact bump_katetov_bijective (pow_dense h) B hE hfin hf

/-- Monotonicity of the ordinal powers in the Katětov order, with
genuine maps given by projections and sectionwise ordinal induction. -/
theorem pow_katetov {θ : Ordinal.{0}} (η : Ordinal.{0}) (h : η≤θ) :
    ∃ f : (pow θ).X → (pow η).X, KatMap (pow η) (pow θ) f := by
  induction θ using Ordinal.limitRecOn generalizing η with
  | zero =>
    have e := le_antisymm h zero_le
    subst η
    exact ⟨id,fun A ha => ha⟩
  | add_one θ ih =>
    rcases eq_or_lt_of_le h with rfl|hlt
    · exact ⟨id,fun A ha => ha⟩
    · have hle : η≤θ := by simpa using hlt
      obtain ⟨f,hf⟩ := ih η hle
      rw [pow_succ]
      refine ⟨fun x => f x.2,fun A ha => ?_⟩
      change ({i : ℕ | ¬(pow θ).small (f ⁻¹' A)}).Finite
      simp [hf A ha]
  | limit θ hl ih =>
    by_cases e : η=θ
    · subst η
      exact ⟨id,fun A ha => ha⟩
    have hlt : η<θ := lt_of_le_of_ne h e
    rw [pow_limit hl]
    classical
    obtain ⟨a⟩ := pow_nonempty η
    choose g hg using fun i : θ.ToType => show ∃ f : (pow i.toOrd.val).X → (pow η).X,
        (η ≤ i.toOrd.val → KatMap (pow η) (pow i.toOrd.val) f) from by
      by_cases hle : η ≤ i.toOrd.val
      · obtain ⟨f,hf⟩ := ih i.toOrd.val i.toOrd.prop η hle
        exact ⟨f,fun _ => hf⟩
      · exact ⟨fun _ => a,fun hh => (hle hh).elim⟩
    refine ⟨fun x => g x.1 x.2,?_⟩
    intro A hA
    refine ⟨Ordinal.ToType.mk ⟨η,hlt⟩,?_⟩
    intro i hi
    change ¬(pow i.toOrd.val).small (g i ⁻¹' A) at hi
    have hh : ¬(η ≤ i.toOrd.val) := fun hle => hi (hg i hle A hA)
    have e : i.toOrd.val<η := lt_of_not_ge hh
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt,OrderIso.symm_apply_apply]
    exact e

theorem pow_katetov_bijective {η θ : Ordinal.{0}} (heta : 0<η)
    (hle : η≤θ) (hθ : θ<ω₁) :
    ∃ e : (pow θ).X ≃ (pow η).X, KatMap (pow η) (pow θ) e := by
  have _ : Countable (pow θ).X := pow_countable hθ
  have _ : Infinite (pow θ).X := pow_infinite (heta.trans_le hle)
  obtain ⟨f,hf⟩ := pow_katetov η hle
  exact fin_katetov_bijective (hle.trans_lt hθ) heta (pow_ideal _) (pow_fin (heta.trans_le hle)) hf

#print axioms pow_katetov_bijective
end ShelahFilters
