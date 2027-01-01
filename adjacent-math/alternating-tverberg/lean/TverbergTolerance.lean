import Tverberg32

namespace AlternatingTverberg
open scoped Classical

/-- The color hulls meet after any deletion of at most t vertices. -/
def TolerantCommonPoint {r d N : ℕ} (x : Fin N → Point d) (c : Fin N → Fin r)
    (t : ℕ) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ t →
    ∃ y : Point d, ∀ j,
      y ∈ convexHull ℝ (x '' {i | c i = j ∧ i ∉ S})

/-- Delete up to t points: at most t ordered rainbow blocks can be hit.
The other blocks remain ordered in the restricted point sequence. -/
-- 容忍版的通用形式：任一 k*d 块界的主定理都给出 k*d+t 块的容忍版。
theorem ordered_rainbow_tolerant_of {k r d m N t : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hmain : ∀ (m' N' : ℕ), 0 < r → 0 < d → ∀ (x' : Fin N' → Point d) (σ : ℝ),
      sameOrientation (homogeneous x') σ → ∀ (c' : Fin N' → Fin r)
      (B' : Fin m' → Fin r → Fin N'), orderedBlocks B' → rainbowBlocks c' B' →
      k*d ≤ m' → CommonPoint x' c')
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N)
    (ho : orderedBlocks B) (hc : rainbowBlocks c B) (hm : k*d+t ≤ m) :
    TolerantCommonPoint x c t := by
  classical
  intro S hS
  let bad : Finset (Fin m) := Finset.univ.filter (fun i => ∃ j, B i j ∈ S)
  let good : Finset (Fin m) := Finset.univ \ bad
  let kept : Finset (Fin N) := Finset.univ \ S
  let z0 : Fin r := ⟨0,hr⟩
  let hit (i : Fin m) : Fin r := if h : ∃ j, B i j∈S then Classical.choose h else z0
  have hh (i : Fin m) (hi : i ∈ bad) : B i (hit i) ∈ S := by
    have he := (Finset.mem_filter.mp hi).2
    dsimp [hit]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  have hbad : bad.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun i => B i (hit i)) hh
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (ne_of_lt (ho i j h _ _) he).elim
    · exact h
    · exact (ne_of_gt (ho j i h _ _) he).elim
  have hgood : good.card + bad.card = m := by
    simpa only [good,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_sdiff_add_card_eq_card (s := bad) (t := Finset.univ) (Finset.subset_univ bad))
  have hM : k*d ≤ good.card := by omega
  let f := kept.orderEmbOfFin rfl
  let g := good.orderEmbOfFin rfl
  have hkeep (i : Fin good.card) (j : Fin r) : B (g i) j ∈ kept := by
    have hg : g i∈good := good.orderEmbOfFin_mem rfl i
    have hb : g i∉bad := (Finset.mem_sdiff.mp hg).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro he
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,he⟩)
  let lift (i : Fin N) (hi : i∈kept) : Fin kept.card :=
    (kept.orderIsoOfFin rfl).symm ⟨i,hi⟩
  have hfl (i : Fin N) (hi : i∈kept) : f (lift i hi) = i := by
    change (((kept.orderIsoOfFin rfl) ((kept.orderIsoOfFin rfl).symm ⟨i,hi⟩)) : Fin N) = i
    rw [OrderIso.apply_symm_apply]
  let B' (i : Fin good.card) (j : Fin r) := lift (B (g i) j) (hkeep i j)
  let x' := x ∘ f
  let c' := c ∘ f
  have ho' : orderedBlocks B' := by
    intro i j hij a b
    apply f.strictMono.lt_iff_lt.mp
    simp only [B',hfl]
    exact ho _ _ (g.strictMono hij) _ _
  have hc' : rainbowBlocks c' B' := by
    intro i j
    simp only [c',Function.comp_apply,B',hfl]
    exact hc _ _
  have hx' : sameOrientation (homogeneous x') σ := by
    intro u hu
    exact hx (f ∘ u) (f.strictMono.comp hu)
  obtain ⟨y,hy⟩ := hmain good.card kept.card hr hd x' σ hx' c' B' ho' hc' hM
  refine ⟨y,fun j => ?_⟩
  apply convexHull_mono ?_ (hy j)
  rintro p ⟨i,hi,rfl⟩
  exact ⟨f i,⟨hi,(Finset.mem_sdiff.mp (kept.orderEmbOfFin_mem rfl i)).2⟩,rfl⟩

theorem ordered_rainbow_tolerant_32 {r d m N t : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N)
    (ho : orderedBlocks B) (hc : rainbowBlocks c B) (hm : 32*d+t ≤ m) :
    TolerantCommonPoint x c t :=
  ordered_rainbow_tolerant_of hr hd
    (fun m' N' hr hd => ordered_rainbow_common_point_32 hr hd) x σ hx c B ho hc hm

theorem alternating_tolerant_32 {r d N t : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (hN : (32*d+t)*r ≤ N) :
    TolerantCommonPoint x (cyclicColor hr) t :=
  ordered_rainbow_tolerant_32 hr hd x σ hx (cyclicColor hr) (cyclicBlocks hN)
    (cyclicBlocks_ordered hN) (cyclicBlocks_rainbow hr hN) le_rfl

end AlternatingTverberg

#print axioms AlternatingTverberg.alternating_tolerant_32

