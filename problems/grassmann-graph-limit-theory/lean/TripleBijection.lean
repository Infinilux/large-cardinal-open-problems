/-
Grassmann graph limit theory, §1 finite-coordinate component
(`problems/grassmann-graph-limit-theory/paper/LimitModelsAndMorleyRank.md`).

Formalized here: the triple parametrization of §1.  Fix a field `F` and
finite-dimensional `F`-vector spaces `U` (the distinguished vertex, `dim U = k`
in the paper) and `B`.  A `Triple` is `S ≤ U*`, `C ≤ B` with
`finrank S = finrank C`, together with a bilinear form `f : S × C → F`
(bundled as `S →ₗ[F] C →ₗ[F] F`).  We prove:

* `toW t`, the set of `(u, c)` with `c ∈ C` and `s u = f s c` for all `s ∈ S`,
  is a submodule of `U × B` of finrank `finrank U` (`finrank_toW`);
* every submodule `W ≤ U × B` of finrank `finrank U` arises this way from
  `S = ann(W ∩ U)`, `C = proj_B W` and `f s c = s u` for `(u, c) ∈ W`
  (`fromW`, `toW_fromW`);
* the two constructions are inverse: `grassmannEquiv` is a bijection between
  submodules of `U × B` of finrank `finrank U` and triples.  In particular
  every triple occurs, as asserted in the paper.

Not formalized: the distance formula `d(x, y) = dim(S + T) - dim K`, the
graph `G(E, B)`, vertex-transitivity, and everything from §2 onwards
(completeness, model extraction, ω-stability, Morley rank, monadic
dependence).  The paper works over a finite field; the bijection itself
needs only a field and finite dimensionality, which is what is assumed.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module Submodule LinearMap

variable {F U B : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup B] [Module F B] [FiniteDimensional F U] [FiniteDimensional F B]

/-- A triple `(S, C, f)` as in §1: `S ≤ U*`, `C ≤ B`, `dim S = dim C`,
and a bilinear form `f : S × C → F`. -/
structure Triple (F U B : Type*) [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup B] [Module F B] where
  S : Submodule F (Dual F U)
  C : Submodule F B
  f : S →ₗ[F] C →ₗ[F] F
  dim_eq : finrank F S = finrank F C

namespace GrassmannTriple

variable (t : Triple F U B)

/-- The submodule of `U × B` recovered from a triple: `(u, c)` with
`c ∈ C` and `s u = f s c` for every `s ∈ S`. -/
def toW : Submodule F (U × B) where
  carrier := {p | p.2 ∈ t.C ∧ ∀ s : t.S, ∀ h : p.2 ∈ t.C, s.1 p.1 = t.f s ⟨p.2, h⟩}
  add_mem' := by
    rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ ⟨h₁, hf₁⟩ ⟨h₂, hf₂⟩
    refine ⟨t.C.add_mem h₁ h₂, fun s h => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    have hsum : (⟨c₁ + c₂, h⟩ : t.C) = ⟨c₁, h₁⟩ + ⟨c₂, h₂⟩ := Subtype.ext rfl
    rw [hf₁ s h₁, hf₂ s h₂, hsum, map_add]
  zero_mem' := ⟨t.C.zero_mem, fun s h => by
    simp only [Prod.fst_zero, map_zero]
    exact (map_zero (t.f s)).symm⟩
  smul_mem' := by
    rintro a ⟨u, c⟩ ⟨h, hf⟩
    refine ⟨t.C.smul_mem a h, fun s h' => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
    have hsmul : (⟨a • c, h'⟩ : t.C) = a • ⟨c, h⟩ := Subtype.ext rfl
    rw [hf s h, hsmul, map_smul, smul_eq_mul]

theorem mem_toW {p : U × B} :
    p ∈ toW t ↔ p.2 ∈ t.C ∧ ∀ s : t.S, ∀ h : p.2 ∈ t.C, s.1 p.1 = t.f s ⟨p.2, h⟩ :=
  Iff.rfl

/-- Every `c ∈ C` has a lift `(u, c) ∈ toW t`: the functional
`s ↦ f s c` on `S ≤ U*` extends to `U**`, hence is evaluation at some `u`. -/
theorem exists_lift (c : t.C) : ∃ u : U, (u, c.1) ∈ toW t := by
  obtain ⟨Ψ, hΨ⟩ := (Subspace.dualRestrict_surjective (W := t.S)) ((LinearMap.flip t.f) c)
  refine ⟨(Module.evalEquiv F U).symm Ψ, c.2, fun s _ => ?_⟩
  have h1 : s.1 ((Module.evalEquiv F U).symm Ψ) = Ψ s.1 :=
    Module.apply_evalEquiv_symm_apply F U s.1 Ψ
  have h2 : Ψ s.1 = t.f s c := by
    have := LinearMap.congr_fun hΨ s
    simpa [Submodule.dualRestrict_apply, LinearMap.flip_apply] using this
  rw [h1, h2]

/-- `toW t` has finrank `finrank U`: projection to `B` maps it onto `C`,
with kernel `S.dualCoannihilator`, of finrank `finrank U - finrank S`. -/
theorem finrank_toW : finrank F (toW t) = finrank F U := by
  classical
  -- Projection `toW t → C` is surjective with kernel `≃ S.dualCoannihilator`.
  set π : (toW t) →ₗ[F] t.C :=
    (LinearMap.snd F U B).comp (toW t).subtype |>.codRestrict t.C
      (fun p => p.2.1) with hπ
  have hπ_apply : ∀ p : toW t, (π p : B) = p.1.2 := fun _ => rfl
  have hsurj : Function.Surjective π := by
    intro c
    obtain ⟨u, hu⟩ := exists_lift t c
    exact ⟨⟨(u, c.1), hu⟩, Subtype.ext rfl⟩
  have hker : finrank F (LinearMap.ker π) = finrank F t.S.dualCoannihilator := by
    refine LinearEquiv.finrank_eq ?_
    refine
      { toFun := fun p => ⟨p.1.1.1, ?_⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨⟨(u.1, 0), ?_⟩, ?_⟩
        left_inv := fun p => by
          apply Subtype.ext; apply Subtype.ext
          have hp : p.1.1.2 = 0 := by
            have := p.2
            rw [LinearMap.mem_ker] at this
            have := congrArg Subtype.val this
            exact this
          exact Prod.ext rfl hp.symm
        right_inv := fun _ => rfl }
    · -- `p.1.1.1` is annihilated by every `s ∈ S`
      rw [Submodule.mem_dualCoannihilator]
      intro s hs
      have hmem := p.1.2
      rw [mem_toW] at hmem
      have hp : p.1.1.2 = 0 := by
        have hkerp := p.2
        rw [LinearMap.mem_ker] at hkerp
        have := congrArg Subtype.val hkerp
        exact this
      have h := hmem.2 ⟨s, hs⟩ hmem.1
      have h0 : (⟨p.1.1.2, hmem.1⟩ : t.C) = 0 := Subtype.ext hp
      rw [h0, map_zero] at h
      exact h
    · refine ⟨t.C.zero_mem, fun s _ => ?_⟩
      have hu := u.2
      rw [Submodule.mem_dualCoannihilator] at hu
      rw [hu s.1 s.2]
      exact (map_zero (t.f s)).symm
    · rw [LinearMap.mem_ker]
      exact Subtype.ext rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hsurj] at h1
  have h2 : finrank F (⊤ : Submodule F t.C) = finrank F t.C :=
    (LinearEquiv.ofTop _ rfl).finrank_eq
  have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := F) (V := U) t.S
  have hd := t.dim_eq
  omega

/-- `W ∩ U`, identified with a submodule of `U`: `{u | (u, 0) ∈ W}`. -/
def kerU (W : Submodule F (U × B)) : Submodule F U :=
  W.comap (LinearMap.inl F U B)

theorem mem_kerU {W : Submodule F (U × B)} {u : U} : u ∈ kerU W ↔ (u, 0) ∈ W := by
  simp [kerU, LinearMap.inl_apply]

/-- Projection `W → proj_B W`. -/
def projMap (W : Submodule F (U × B)) : W →ₗ[F] W.map (LinearMap.snd F U B) :=
  (LinearMap.snd F U B).comp W.subtype |>.codRestrict _ (fun p => ⟨p.1, p.2, rfl⟩)

theorem projMap_surjective (W : Submodule F (U × B)) :
    Function.Surjective (projMap W) := by
  intro c
  obtain ⟨p, hp, hpc⟩ := c.2
  exact ⟨⟨p, hp⟩, Subtype.ext hpc⟩

/-- A linear section of the projection `W → proj_B W` (choice). -/
noncomputable def sectionOf (W : Submodule F (U × B)) :
    W.map (LinearMap.snd F U B) →ₗ[F] W :=
  Classical.choose ((projMap W).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (projMap_surjective W)))

theorem sectionOf_spec (W : Submodule F (U × B))
    (c : W.map (LinearMap.snd F U B)) : (sectionOf W c).1.2 = c.1 := by
  have hspec : (projMap W).comp (sectionOf W) = LinearMap.id :=
    Classical.choose_spec ((projMap W).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (projMap_surjective W)))
  have h1 := LinearMap.congr_fun hspec c
  have h2 := congrArg Subtype.val h1
  exact h2

/-- The triple of a submodule `W ≤ U × B` of finrank `finrank U`:
`S = ann(W ∩ U)`, `C = proj_B W`, `f s c = s u` for any lift `(u, c) ∈ W`
(the value is independent of the lift since `s` annihilates `W ∩ U`;
implemented via a linear section of the projection `W → C`). -/
noncomputable def fromW (W : Submodule F (U × B)) (hW : finrank F W = finrank F U) :
    Triple F U B where
  S := (kerU W).dualAnnihilator
  C := W.map (LinearMap.snd F U B)
  f :=
    { toFun := fun s =>
        { toFun := fun c => s.1 (sectionOf W c).1.1
          map_add' := fun c₁ c₂ => by simp [map_add]
          map_smul' := fun a c => by simp [map_smul, smul_eq_mul] }
      map_add' := fun s₁ s₂ => by
        ext c
        simp [map_add]
      map_smul' := fun a s => by
        ext c
        simp [map_smul, smul_eq_mul] }
  dim_eq := by
    classical
    -- `dim S = dim U - dim (W ∩ U)` and `dim W = dim (W ∩ U) + dim C`.
    set π := projMap W with hπ
    have hsurj : Function.Surjective π := projMap_surjective W
    have hker : finrank F (LinearMap.ker π) = finrank F (kerU W) := by
      refine LinearEquiv.finrank_eq ?_
      refine
        { toFun := fun p => ⟨p.1.1.1, ?_⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun u => ⟨⟨(u.1, 0), mem_kerU.mp u.2⟩, ?_⟩
          left_inv := fun p => by
            apply Subtype.ext; apply Subtype.ext
            have hp : p.1.1.2 = 0 := by
              have hkerp := p.2
              rw [LinearMap.mem_ker] at hkerp
              have := congrArg Subtype.val hkerp
              exact this
            exact Prod.ext rfl hp.symm
          right_inv := fun _ => rfl }
      · rw [mem_kerU]
        have hp : p.1.1.2 = 0 := by
          have hkerp := p.2
          rw [LinearMap.mem_ker] at hkerp
          have := congrArg Subtype.val hkerp
          exact this
        have hmem := p.1.2
        have hprod : ((p.1.1.1, 0) : U × B) = p.1.1 := Prod.ext rfl hp.symm
        rw [hprod]
        exact hmem
      · rw [LinearMap.mem_ker]
        exact Subtype.ext rfl
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hsurj] at h1
    have h2 : finrank F (⊤ : Submodule F (W.map (LinearMap.snd F U B))) =
        finrank F (W.map (LinearMap.snd F U B)) :=
      (LinearEquiv.ofTop _ rfl).finrank_eq
    have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := F) (V := U) (kerU W)
    omega

/-- Recovering `W` from its triple gives `W` back. -/
theorem toW_fromW (W : Submodule F (U × B)) (hW : finrank F W = finrank F U) :
    toW (fromW W hW) = W := by
  classical
  apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
  · -- `W ≤ toW (fromW W)`: for `(u, c) ∈ W` and `s ∈ ann(W ∩ U)`,
    -- `s u = s (lift c)` since the difference lies in `W ∩ U`.
    intro p hp
    rw [mem_toW]
    refine ⟨⟨p, hp, rfl⟩, fun s h => ?_⟩
    set g := sectionOf W with hg
    have hgc : (g ⟨p.2, h⟩).1.2 = p.2 := sectionOf_spec W ⟨p.2, h⟩
    have hdiff : (p.1 - (g ⟨p.2, h⟩).1.1, 0) ∈ W := by
      have h1 : p - (g ⟨p.2, h⟩).1 ∈ W := W.sub_mem hp (g ⟨p.2, h⟩).2
      have h2 : p - (g ⟨p.2, h⟩).1 = (p.1 - (g ⟨p.2, h⟩).1.1, 0) := by
        ext <;> simp [hgc]
      rwa [h2] at h1
    have hs : s.1 (p.1 - (g ⟨p.2, h⟩).1.1) = 0 := by
      have hmem : p.1 - (g ⟨p.2, h⟩).1.1 ∈ kerU W := mem_kerU.mpr hdiff
      have hsS : s.1 ∈ (kerU W).dualAnnihilator := s.2
      rw [Submodule.mem_dualAnnihilator] at hsS
      exact hsS _ hmem
    have : s.1 p.1 = s.1 (g ⟨p.2, h⟩).1.1 := by
      have := hs
      rw [map_sub, sub_eq_zero] at this
      exact this
    exact this
  · rw [finrank_toW, hW]

/-- Extensionality for triples, with the form compared after transporting
along the equalities of `S` and `C`. -/
theorem Triple.ext' {t₁ t₂ : Triple F U B} (hS : t₁.S = t₂.S) (hC : t₁.C = t₂.C)
    (hf : ∀ (s : t₁.S) (c : t₁.C) (hs : s.1 ∈ t₂.S) (hc : c.1 ∈ t₂.C),
      t₁.f s c = t₂.f ⟨s.1, hs⟩ ⟨c.1, hc⟩) : t₁ = t₂ := by
  obtain ⟨S₁, C₁, f₁, h₁⟩ := t₁
  obtain ⟨S₂, C₂, f₂, h₂⟩ := t₂
  simp only at hS hC
  subst hS; subst hC
  have hf' : f₁ = f₂ := by
    ext s c
    exact hf s c s.2 c.2
  subst hf'
  rfl

/-- The triple of `toW t` is `t` itself. -/
theorem fromW_toW (t : Triple F U B) :
    fromW (toW t) (finrank_toW t) = t := by
  classical
  have hker : kerU (toW t) = t.S.dualCoannihilator := by
    ext u
    rw [mem_kerU, mem_toW, Submodule.mem_dualCoannihilator]
    constructor
    · rintro ⟨-, hf⟩ s hs
      have h := hf ⟨s, hs⟩ t.C.zero_mem
      rw [h]
      exact map_zero _
    · intro hu
      refine ⟨t.C.zero_mem, fun s _ => ?_⟩
      rw [hu s.1 s.2]
      exact (map_zero (t.f s)).symm
  have hS : (fromW (toW t) (finrank_toW t)).S = t.S := by
    show (kerU (toW t)).dualAnnihilator = t.S
    rw [hker]
    exact Subspace.dualCoannihilator_dualAnnihilator_eq
  have hC : (fromW (toW t) (finrank_toW t)).C = t.C := by
    show (toW t).map (LinearMap.snd F U B) = t.C
    apply le_antisymm
    · rintro c ⟨p, hp, hpc⟩
      rw [← hpc]
      exact ((mem_toW t).mp hp).1
    · intro c hc
      obtain ⟨u, hu⟩ := exists_lift t ⟨c, hc⟩
      exact ⟨(u, c), hu, rfl⟩
  refine Triple.ext' hS hC (fun s c hs hc => ?_)
  -- Both forms send `(s, c)` to `s u` for a lift `(u, c) ∈ toW t`.
  set g := sectionOf (toW t) with hg
  have hgc : (g ⟨c.1, c.2⟩).1.2 = c.1 := sectionOf_spec (toW t) ⟨c.1, c.2⟩
  have hmem := (g ⟨c.1, c.2⟩).2
  rw [mem_toW] at hmem
  have h := hmem.2 ⟨s.1, hs⟩ hmem.1
  have h0 : (⟨(g ⟨c.1, c.2⟩).1.2, hmem.1⟩ : t.C) = ⟨c.1, hc⟩ := Subtype.ext hgc
  rw [h0] at h
  show s.1 (g c).1.1 = t.f ⟨s.1, hs⟩ ⟨c.1, hc⟩
  exact h

/-- **Main theorem (§1 triple parametrization).**  Submodules `W ≤ U × B`
of finrank `finrank U` (the `k`-spaces of the paper, `k = dim U`) are in
bijection with triples `(S, C, f)`, `S ≤ U*`, `C ≤ B`, `dim S = dim C`,
`f : S × C → F` bilinear.  Forward: `S = ann(W ∩ U)`, `C = proj_B W`,
`f s c = s u` for `(u, c) ∈ W`.  Backward: `W = {(u, c) : c ∈ C,
∀ s ∈ S, s u = f s c}`.  In particular every triple occurs. -/
noncomputable def grassmannEquiv :
    {W : Submodule F (U × B) // finrank F W = finrank F U} ≃ Triple F U B where
  toFun := fun W => fromW W.1 W.2
  invFun := fun t => ⟨toW t, finrank_toW t⟩
  left_inv := fun W => Subtype.ext (toW_fromW W.1 W.2)
  right_inv := fun t => fromW_toW t

end GrassmannTriple
