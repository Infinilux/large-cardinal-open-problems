import SquareTailDifferences
import Mathlib.Data.Finset.Max

/-! Exact separation constraints, residue progressions and maximality. -/
namespace Subfactors
open Set

def squareCompatible (r : ℕ) (x y : ℤ) : Prop :=
  (x%4=y%4 → |x-y| ≤ (4*r : ℤ)) ∧
  (x%2 ≠ y%2 → |x-y| ≤ (2*r-1 : ℤ))

theorem squareCompatible_self (r : ℕ) (x : ℤ) : squareCompatible r x x := by
  constructor
  · intro _
    simp
  · simp

theorem squareCompatible_symm {r : ℕ} {x y : ℤ} (h : squareCompatible r x y) :
    squareCompatible r y x := by
  obtain ⟨h1,h2⟩ := h
  constructor
  · intro he
    rw [abs_sub_comm]
    exact h1 he.symm
  · intro he
    rw [abs_sub_comm]
    exact h2 he.symm

theorem squareCompatible_iff {r : ℕ} {x y : ℤ} :
    squareCompatible r x y ↔ x ≠ y → x-y ∉ difference (squareTail r) := by
  rw [squareTail_difference]
  change (_ ∧ _) ↔ x ≠ y → ¬ (x-y=0 ∨ ((x-y)%2=1 ∧ (2*r+1:ℤ) ≤ |x-y|) ∨
    ((x-y)%4=0 ∧ (4*r+4:ℤ) ≤ |x-y|))
  have h2 : (x-y)%2=1 ↔ x%2≠y%2 := by omega
  have h4 : (x-y)%4=0 ↔ x%4=y%4 := by omega
  constructor
  · rintro ⟨hA,hB⟩ hn h
    rcases h with h|⟨hm,h⟩|⟨hm,h⟩
    · omega
    · have := hB (h2.mp hm)
      omega
    · have := hA (h4.mp hm)
      omega
  · intro h
    by_cases he : x=y
    · subst y
      exact squareCompatible_self r x
    have hn := h he
    constructor
    · intro hm
      have hdiv : 4 ∣ x-y := Int.dvd_iff_emod_eq_zero.mpr (h4.mpr hm)
      have habs : 4 ∣ |x-y| := by
        rcases hdiv with ⟨k,hk⟩
        rcases abs_choice (x-y) with habs|habs
        · exact ⟨k, habs.trans hk⟩
        · exact ⟨-k, by rw [habs,hk]; ring⟩
      obtain ⟨k,hk⟩ := habs
      by_contra! hlarge
      apply hn
      right; right
      exact ⟨h4.mpr hm, by omega⟩
    · intro hm
      by_contra! hlarge
      have hh : |x-y|%2=1 := by
        rcases abs_choice (x-y) with h'|h' <;> rw [h'] <;> omega
      apply hn
      right; left
      exact ⟨h2.mpr hm, by omega⟩

theorem squareDirect_iff (r : ℕ) (B : Set ℤ) :
    Direct (squareTail r) B ↔ ∀ x ∈ B, ∀ y ∈ B, squareCompatible r x y := by
  simp only [direct_iff, squareCompatible_iff]

theorem squareMaximal_iff (r : ℕ) (B : Set ℤ) :
    Subfactor (squareTail r) B ↔
      (∀ x ∈ B, ∀ y ∈ B, squareCompatible r x y) ∧
      (∀ z, (∀ b ∈ B, squareCompatible r z b) → z ∈ B) := by
  rw [maximal_iff, squareDirect_iff]
  simp only [squareCompatible_iff]

def residueClass (B : Set ℤ) (q c : ℤ) : Set ℤ :=
  {x | x ∈ B ∧ x % q = c % q}

def progression (q l n : ℤ) : Set ℤ := (fun j : ℤ => l+q*j) '' Icc 0 n

theorem progression_finite (q l n : ℤ) : (progression q l n).Finite :=
  (Set.finite_Icc 0 n).image _

theorem progression_ncard {q l n : ℤ} (hq : 0 < q) :
    (progression q l n).ncard = (n+1).toNat := by
  rw [progression, Set.ncard_image_of_injective _ (show Function.Injective
    (fun j : ℤ => l+q*j) from by
      intro x y h
      exact mul_left_cancel₀ hq.ne' (add_left_cancel h))]
  rw [Set.ncard_Icc, Int.card_Icc]
  simp

theorem mem_progression4 {l n z : ℤ} :
    z ∈ progression 4 l n ↔ z%4=l%4 ∧ l ≤ z ∧ z ≤ l+4*n := by
  constructor
  · rintro ⟨j,⟨h0,hn⟩,rfl⟩
    change (l+4*j)%4=l%4 ∧ l≤l+4*j ∧ l+4*j≤l+4*n
    omega
  · rintro ⟨hm,hl,hu⟩
    exact ⟨(z-l)/4,⟨by omega,by omega⟩,by change l+4*((z-l)/4)=z;omega⟩

theorem mem_progression2 {l n z : ℤ} :
    z ∈ progression 2 l n ↔ z%2=l%2 ∧ l ≤ z ∧ z ≤ l+2*n := by
  constructor
  · rintro ⟨j,⟨h0,hn⟩,rfl⟩
    change (l+2*j)%2=l%2 ∧ l≤l+2*j ∧ l+2*j≤l+2*n
    omega
  · rintro ⟨hm,hl,hu⟩
    exact ⟨(z-l)/2,⟨by omega,by omega⟩,by change l+2*((z-l)/2)=z;omega⟩

theorem finite_extrema (C : Set ℤ) (hf : C.Finite) (hn : C.Nonempty) :
    ∃ l u, l ∈ C ∧ u ∈ C ∧ ∀ z ∈ C, l ≤ z ∧ z ≤ u := by
  classical
  let s := hf.toFinset
  have hs : s.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,by simpa [s] using hx⟩
  refine ⟨s.min' hs, s.max' hs, ?_, ?_, ?_⟩
  · simpa [s] using s.min'_mem hs
  · simpa [s] using s.max'_mem hs
  · intro z hz
    have hz' : z ∈ s := by simpa [s] using hz
    exact ⟨s.min'_le _ hz', s.le_max' _ hz'⟩

theorem single_residue_finite {r : ℕ} {B : Set ℤ}
    (hD : ∀ x ∈ B, ∀ y ∈ B, squareCompatible r x y) {x : ℤ} (hx : x ∈ B) :
    (residueClass B 4 x).Finite := by
  apply (Set.finite_Icc (x-4*r) (x+4*r)).subset
  rintro y ⟨hy,hy'⟩
  have hd := abs_le.mp ((hD y hy x hx).1 hy')
  exact ⟨by omega,by omega⟩

theorem single_residue_full {r : ℕ} {B : Set ℤ}
    (h : Subfactor (squareTail r) B) {x : ℤ} (hx : x ∈ B)
    (hpar : ∀ b ∈ B, b%2=x%2) :
    ∃ l, l%4=x%4 ∧ residueClass B 4 x = progression 4 l r := by
  obtain ⟨hD,hM⟩ := (squareMaximal_iff r B).mp h
  obtain ⟨l,u,hl,hu,hex⟩ := finite_extrema _ (single_residue_finite hD hx)
    ⟨x,hx,rfl⟩
  refine ⟨l,hl.2,?_⟩
  ext z
  rw [mem_progression4]
  constructor
  · intro hz
    have hdist := abs_le.mp ((hD z hz.1 l hl.1).1 (hz.2.trans hl.2.symm))
    exact ⟨hz.2.trans hl.2.symm,(hex z hz).1,by omega⟩
  · rintro ⟨hm,hlo,hhi⟩
    refine ⟨hM z ?_,hm.trans hl.2⟩
    intro b hb
    have hbp := hpar b hb
    have hzp : z%2=x%2 := by
      have hx4 := hl.2
      omega
    constructor
    · intro he
      have hb' : b ∈ residueClass B 4 x := ⟨hb,he.symm.trans (hm.trans hl.2)⟩
      have hbl := (hex b hb').1
      have hbu := abs_le.mp ((hD b hb l hl.1).1 (hb'.2.trans hl.2.symm))
      exact abs_le.mpr ⟨by omega,by omega⟩
    · omega

end Subfactors
