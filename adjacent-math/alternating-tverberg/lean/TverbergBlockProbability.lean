import HeavyTailGrid
import TverbergFiniteProbability

namespace AlternatingTverberg
open scoped BigOperators
noncomputable section

def gridDot {n : Nat} (S : Finset ℝ) (u : Fin n → ℝ) (X : Fin n → GridState S) : ℝ :=
  ∑ j, gridValue S (X j) * u j

def oppositeSigns (a b : ℝ) : Prop :=
  (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

def gridSmall {n : Nat} (S : Finset ℝ) (u : Fin n → ℝ) (Y : Fin n → GridState S) : Prop :=
  (∀ j, |u j*gridValue S (Y j)| < 4) ∧
    |∑ j, trunc (u j) (gridValue S (Y j))| < 4

theorem gridSmall_actual {n : Nat} (S : Finset ℝ) (u : Fin n → ℝ)
    (Y : Fin n → GridState S) (h : gridSmall S u Y) : |gridDot S u Y| < 4 := by
  have he : gridDot S u Y = ∑ j, trunc (u j) (gridValue S (Y j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [trunc,ite_eq_left (h.1 j),mul_comm]
  exact he ▸ h.2

theorem gridDot_flip {n : Nat} (S : Finset ℝ) (u : Fin n → ℝ) (Y : Fin n → GridState S) :
    gridDot S u (fun i => gridFlip S (Y i)) = -gridDot S u Y := by
  simp only [gridDot,gridFlip_value,neg_mul,Finset.sum_neg_distrib]

theorem gridSmall_flip {n : Nat} (S : Finset ℝ) (u : Fin n → ℝ)
    (Y : Fin n → GridState S) :
    gridSmall S u (fun i => gridFlip S (Y i)) ↔ gridSmall S u Y := by
  simp only [gridSmall,gridFlip_value,mul_neg,abs_neg,trunc_neg,Finset.sum_neg_distrib]

theorem gridDot_split {n : Nat} (S : Finset ℝ) (u : Fin (n+1) → ℝ) (X : Fin (n+1) → GridState S)
    (j : Fin (n+1)) :
    gridDot S u X = gridValue S (X j) * u j +
      gridDot S (u ∘ j.succAbove) (j.removeNth X) := by
  simp only [gridDot,Fin.sum_univ_succAbove _ j,Function.comp_apply,Fin.removeNth]

theorem dot_opposite_from_dominance {x u v U V L : ℝ}
    (hu : u<0) (hv : 0<v) (hL : L≤|u*x|) (hU : |U|<L)
    (hV : 0≤x*V) : oppositeSigns (x*u+U) (x*v+V) := by
  have hx : x≠0 := by
    intro he; rw [he,mul_zero,abs_zero] at hL
    linarith [abs_nonneg U]
  have hpos : 0 < x*(x*v+V) := by
    have hh := mul_pos (sq_pos_of_ne_zero hx) hv
    nlinarith
  rcases lt_or_gt_of_ne hx with hn | hp
  · have hpu := mul_pos_of_neg_of_neg hu hn
    rw [abs_of_pos hpu] at hL
    have hU' := (abs_lt.mp hU).1
    refine Or.inr ⟨by nlinarith,?_⟩
    exact (mul_pos_iff.mp hpos).resolve_left (fun h => (not_lt_of_ge hn.le) h.1) |>.2
  · have hnu := mul_neg_of_neg_of_pos hu hp
    rw [abs_of_neg hnu] at hL
    have hU' := (abs_lt.mp hU).2
    refine Or.inl ⟨by nlinarith,?_⟩
    exact (mul_pos_iff.mp hpos).resolve_right (fun h => (not_lt_of_ge hp.le) h.1) |>.2

theorem neg_abs_mass {n : Nat} (u : Fin n → ℝ)
    (hz : ∑ i, u i = 0) (hn : ∑ i, |u i| = 1) :
    (∑ i, if u i < 0 then |u i| else 0) = 1/2 := by
  classical
  have hpoint (i : Fin n) : |u i| =
      u i + 2*(if u i<0 then |u i| else 0) := by
    by_cases hi : u i<0
    · rw [ite_eq_left hi,abs_of_neg hi]; ring
    · rw [ite_eq_right hi,abs_of_nonneg (le_of_not_gt hi)]; ring
  rw [Finset.sum_congr rfl (fun i _ => hpoint i)] at hn
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hz,zero_add] at hn
  linarith


theorem gridSmall_probability {n : Nat} (S : Finset ℝ) (u : Fin n → ℝ)
    (hm : ∀ i, |u i|∈S) :
    1 - (∑ i, |u i|)/2 ≤ productProb (gridMass S) (gridSmall S u) := by
  classical
  let p := gridMass S
  let Q := fun (i : Fin n) (Y : Fin n → GridState S) => 4≤|u i*gridValue S (Y i)|
  let R := fun (Y : Fin n → GridState S) =>
    4 ≤ |∑ i, trunc (u i) (gridValue S (Y i))|
  have hQ i : productProb p (Q i) ≤ |u i|/4 := by
    change productProb p (fun Y : Fin n → GridState S => 4≤|u i*gridValue S (Y i)|) ≤ _
    rw [productProb_coord p (gridMass_total S) i (fun t => 4≤|u i * gridValue S t|)]
    change (∑ x, gridMass S x*(if 4≤|u i*gridValue S x| then 1 else 0)) ≤ _
    rw [grid_tail S _ (hm i)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith [abs_nonneg (u i)])
  have hsumQ : productProb p (fun Y => ∃ i, Q i Y) ≤ (∑ i, |u i|)/4 := by
    apply (productProb_union_le p (gridMass_nonneg S) Q).trans
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => hQ i)
  have hR : productProb p R ≤ (∑ i, |u i|)/4 := by
    have h₁ := productProb_abs_ge_le p (gridMass_nonneg S)
      (fun Y : Fin n → GridState S => ∑ i, trunc (u i) (gridValue S (Y i))) 4 (by norm_num)
    have h₀ (i : Fin n) : atomExpect p (fun t => trunc (u i) (gridValue S t)) = 0 :=
      grid_centered S (u i)
    rw [productExpect_sum_sq_of_centered p (gridMass_total S) _ h₀] at h₁
    apply h₁.trans
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4^2)).mpr
    have h₂ : (∑ i, atomExpect p (fun t => (trunc (u i) (gridValue S t))^2)) ≤
        ∑ i, 4*|u i| := Finset.sum_le_sum (fun i _ => grid_truncated_second S _ (hm i))
    rw [← Finset.mul_sum] at h₂
    linarith
  let bad := fun (b : Bool) (Y : Fin n → GridState S) =>
    if b then R Y else (∃ i, Q i Y)
  have he : (fun Y => ¬ gridSmall S u Y) = (fun Y => ∃ b, bad b Y) := by
    funext Y
    apply propext
    simp only [gridSmall,not_and_or,not_forall,not_lt]
    constructor
    · rintro (h | h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
  have hb := productProb_union_le p (gridMass_nonneg S) bad
  rw [← he,productProb_compl p (gridMass_total S),Fintype.sum_bool] at hb
  change 1-productProb p (gridSmall S u) ≤
    productProb p R + productProb p (fun Y => ∃ i, Q i Y) at hb
  linarith

def gridWitness {n : Nat} (S : Finset ℝ) (u : Fin (n+1) → ℝ)
    (v : Fin (n+1) → Fin (n+1) → ℝ) (j : Fin (n+1))
    (X : Fin (n+1) → GridState S) : Prop :=
  u j < 0 ∧ 4≤|u j*gridValue S (X j)| ∧
    gridSmall S (u ∘ j.succAbove) (j.removeNth X) ∧
    0≤gridValue S (X j)*gridDot S (v j ∘ j.succAbove) (j.removeNth X)

theorem gridWitness_opposite {n : Nat} (S : Finset ℝ) (u : Fin (n+1) → ℝ)
    (v : Fin (n+1) → Fin (n+1) → ℝ) (hV : ∀ j, 0<v j j)
    (j : Fin (n+1)) (X : Fin (n+1) → GridState S)
    (h : gridWitness S u v j X) :
    oppositeSigns (gridDot S u X) (gridDot S (v j) X) := by
  obtain ⟨hu,hL,hG,hA⟩ := h
  rw [gridDot_split S u X j,gridDot_split S (v j) X j]
  exact dot_opposite_from_dominance hu (hV j) hL (gridSmall_actual _ _ _ hG) hA

theorem gridWitness_disj {n : Nat} (S : Finset ℝ) (u : Fin (n+1) → ℝ)
    (v : Fin (n+1) → Fin (n+1) → ℝ) (X : Fin (n+1) → GridState S)
    (i j : Fin (n+1)) (hne : i≠j) (hi : gridWitness S u v i X) :
    ¬ gridWitness S u v j X := by
  intro hj
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hne.symm
  have hsmall := hi.2.2.1.1 k
  change |u (i.succAbove k)*gridValue S (X (i.succAbove k))| < 4 at hsmall
  rw [hk] at hsmall
  exact (not_le_of_gt hsmall) hj.2.1

theorem gridWitness_probability {n : Nat} (S : Finset ℝ) (u : Fin (n+1) → ℝ)
    (v : Fin (n+1) → Fin (n+1) → ℝ)
    (hu : ∑ i, |u i| = 1) (hm : ∀ i, |u i|∈S)
    (j : Fin (n+1)) (hj : u j<0) :
    |u j|/16 < productProb (gridMass S) (gridWitness S u v j) := by
  classical
  let p := gridMass S
  let w := |u j|
  let Q := gridSmall S (u ∘ j.succAbove)
  let L := fun x : GridState S => 4≤|u j*gridValue S x|
  have hw : 0<w := abs_pos.mpr (ne_of_lt hj)
  have ht : (∑ i, |u (j.succAbove i)|) = 1-w := by
    rw [Fin.sum_univ_succAbove _ j] at hu
    dsimp [w]
    linarith
  have hgood := gridSmall_probability S (u ∘ j.succAbove) (fun i => hm _)
  change 1-(∑ i, |u (j.succAbove i)|)/2 ≤ productProb p Q at hgood
  rw [ht] at hgood
  have hlow (t : GridState S) (hL : L t) :
      (1+w)/4 ≤ productProb p (fun Y => gridWitness S u v j (j.insertNth t Y)) := by
    let R := fun Y : Fin n → GridState S =>
      0≤gridValue S t * gridDot S (v j ∘ j.succAbove) Y
    have hh := productProb_half_of_symmetry p (gridMass_nonneg S) (gridFlip S)
      (gridFlip_mass S) Q R
      (fun Y => gridSmall_flip S (u ∘ j.succAbove) Y) (fun Y _ => by
        dsimp [R]
        rw [gridDot_flip,mul_neg]
        by_cases h : 0≤gridValue S t * gridDot S (v j ∘ j.succAbove) Y
        · exact Or.inl h
        · exact Or.inr (by linarith))
    have hmono : productProb p (fun Y => Q Y ∧ R Y) ≤
        productProb p (fun Y => gridWitness S u v j (j.insertNth t Y)) := by
      apply productProb_mono p (gridMass_nonneg S)
      intro Y hY
      have hL' : 4≤|u j*gridValue S t| := hL
      simpa [gridWitness,Q,R] using And.intro hj (And.intro hL' hY)
    linarith
  have hh := productProb_slice_lower p (gridMass_nonneg S) j L (gridWitness S u v j)
    ((1+w)/4) hlow
  have htail : atomProb p L = w/(4+w) := grid_tail S _ (hm j)
  rw [htail] at hh
  apply (show w/16 < (1+w)/4*(w/(4+w)) from ?_).trans_le hh
  have hpos : 0<4+w := by linarith
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hpos).mpr
  nlinarith [sq_pos_of_pos hw]

theorem gridBlock_probability {n : Nat} (S : Finset ℝ) (u : Fin (n+1) → ℝ)
    (v : Fin (n+1) → Fin (n+1) → ℝ)
    (hzero : ∑ j, u j = 0) (hu : ∑ j, |u j| = 1) (hm : ∀ j, |u j|∈S)
    (hV : ∀ j, 0 < v j j) :
    1/32 < productProb (gridMass S) (fun X =>
      ∃ j, oppositeSigns (gridDot S u X) (gridDot S (v j) X)) := by
  classical
  let p := gridMass S
  have hmass := neg_abs_mass u hzero hu
  have hex : ∃ j, u j<0 := by
    by_contra h
    have H : ∀ j, ¬ u j<0 := not_exists.mp h
    simp only [ite_eq_right (H _),Finset.sum_const_zero] at hmass
    norm_num at hmass
  have hsum : (∑ j, (if u j<0 then |u j| else 0)/16) <
      ∑ j, productProb p (gridWitness S u v j) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : u j<0
      · rw [ite_eq_left hj]
        exact (gridWitness_probability S u v hu hm j hj).le
      · rw [ite_eq_right hj,zero_div]
        exact productProb_nonneg p (gridMass_nonneg S) _
    · obtain ⟨j,hj⟩ := hex
      refine ⟨j,Finset.mem_univ _,?_⟩
      rw [ite_eq_left hj]
      exact gridWitness_probability S u v hu hm j hj
  rw [← Finset.sum_div,hmass] at hsum
  have hdis := productProb_disjoint_sum p (gridWitness S u v) (gridWitness_disj S u v)
  have hmono := productProb_mono p (gridMass_nonneg S)
    (fun X (h : ∃ j, gridWitness S u v j X) => h.imp (fun j => gridWitness_opposite S u v hV j X))
  rw [← hdis] at hsum
  exact (by norm_num : (1/32:ℝ)=(1/2)/16) ▸ hsum.trans_le hmono

end
end AlternatingTverberg

#print axioms AlternatingTverberg.gridBlock_probability

