import TverbergComposition
import TverbergBlockProbability
import Mathlib.Data.Fintype.Card

namespace AlternatingTverberg
open scoped BigOperators Classical

/-- The same finite signed law works for every block: put all absolute
normalized coefficients into the threshold grid before choosing a tuple. -/
theorem finite_grid_uniform_block_law : UniformBlockLaw := by
  classical
  intro r m N hr c B hB u hu hz hp
  cases r with
  | zero => omega
  | succ n =>
    let S : Finset ℝ := Finset.univ.image (fun ji : Fin N × Fin (n+1) => |u ji.1 ji.2|)
    have hS i j : |u i j| ∈ S := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    let p := gridMass S
    let Ω := Fin (n+1) → GridState S
    let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
    let μ : Fin (Fintype.card Ω) → ℝ := fun i => productWeight p (e i)
    let X : Fin (Fintype.card Ω) → Fin (n+1) → ℝ :=
      fun i j => gridValue S (e i j)
    refine ⟨Fintype.card Ω,μ,X,fun i => productWeight_nonneg p (gridMass_nonneg S) _,?_,?_⟩
    · calc
        (∑ i, μ i) = ∑ y : Ω, productWeight p y := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = 1 := productWeight_sum p (gridMass_total S)
    · intro b
      let g := u (B b 0)
      let v := fun j => u (B b j)
      have hV (j : Fin (n+1)) : 0<v j j := by
        have h := hp (B b j)
        rwa [hB b j] at h
      have hl := gridBlock_probability S g v (hu _) (hz _) (hS _) hV
      let Q : Ω → Prop := fun y => successful (dotRows u (fun j => gridValue S (y j))) (B b)
      have hmono : productProb p (fun y : Ω =>
          ∃ j, oppositeSigns (gridDot S g y) (gridDot S (v j) y)) ≤ productProb p Q := by
        apply productProb_mono p (gridMass_nonneg S)
        rintro y ⟨j, h | h⟩
        · exact ⟨⟨j,h.2⟩,⟨0,h.1⟩⟩
        · exact ⟨⟨0,h.1⟩,⟨j,h.2⟩⟩
      apply hl.trans_le (hmono.trans_eq ?_)
      calc
        productProb p Q = ∑ y : Ω, if Q y then productWeight p y else 0 := by
          unfold productProb productExpect
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : Q y <;> simp [eventIndicator,h]
        _ = ∑ ω, if successful (dotRows u (X ω)) (B b) then μ ω else 0 := by
          symm
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- A concrete 32d ordered-rainbow-block bound, with no probabilistic or
separation assumption left over. -/
theorem ordered_rainbow_common_point_32
    {r d m N : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (c : Fin N → Fin r) (B : Fin m → Fin r → Fin N)
    (ho : orderedBlocks B) (hc : rainbowBlocks c B) (hm : 32*d ≤ m) :
    CommonPoint x c :=
  common_point_with_block_law finite_grid_uniform_block_law hr hd x σ hx c B ho hc hm

/-- Full affirmative answer to the universal linear bound question. -/
theorem alternating_common_point_32
    {r d N : ℕ} (hr : 0 < r) (hd : 0 < d)
    (x : Fin N → Point d) (σ : ℝ) (hx : sameOrientation (homogeneous x) σ)
    (hN : (32*d)*r ≤ N) : CommonPoint x (cyclicColor hr) :=
  alternating_common_point_with_block_law finite_grid_uniform_block_law hr hd x σ hx hN

end AlternatingTverberg

#print axioms AlternatingTverberg.alternating_common_point_32

