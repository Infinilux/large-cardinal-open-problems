import RationalCirclePacking
import Mathlib.Data.Finset.Sort

/-! Every separated circle packing is finite; maximal gaps are at most twice
the separation, and the wrap gap satisfies the same exact bound. -/
namespace Subfactors
open Set

theorem normalized_finite {a : ℚ} {C : Set ℚ} (h : NormalizedPacking a C)
    {k : ℕ} (hk : 0 < k) (hka : 1 ≤ (k:ℚ)*a) : C.Finite := by
  let f : ℚ → ℤ := fun x => ⌊(k:ℚ)*x⌋
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have hrange : f '' C ⊆ Ico (0:ℤ) k := by
    rintro _ ⟨x,hx,rfl⟩
    have hs := h.1 hx
    change 0 ≤ x ∧ x < 1 at hs
    change 0 ≤ ⌊(k:ℚ)*x⌋ ∧ ⌊(k:ℚ)*x⌋ < (k:ℤ)
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg hkq.le hs.1)
    · apply Int.floor_lt.mpr
      simpa only [Int.cast_natCast,mul_one] using mul_lt_mul_of_pos_left hs.2 hkq
  have hmono : ∀ x ∈ C, ∀ y ∈ C, x < y → f x ≠ f y := by
    intro x hx y hy hxy he
    have hsx := h.1 hx
    have hsy := h.1 hy
    change 0 ≤ x ∧ x < 1 at hsx
    change 0 ≤ y ∧ y < 1 at hsy
    have hsep := h.2.1 y hy x hx (ne_of_gt hxy)
    have hsep' := (circleSep_positive_diff (a:=a) (x:=y) (y:=x) (by linarith) (by linarith)).mp hsep
    have hlt := mul_lt_mul_of_pos_left hsep'.1 hkq
    have hf1 := Int.floor_le ((k:ℚ)*x)
    have hf2 := Int.lt_floor_add_one ((k:ℚ)*y)
    change ⌊(k:ℚ)*x⌋=⌊(k:ℚ)*y⌋ at he
    rw [←he] at hf2
    nlinarith
  apply ((Set.finite_Ico (0:ℤ) (k:ℤ)).subset hrange).of_finite_image
  intro x hx y hy he
  rcases lt_trichotomy x y with hlt|hEq|hgt
  · exact False.elim (hmono x hx y hy hlt he)
  · exact hEq
  · exact False.elim (hmono y hy x hx hgt he.symm)

theorem internal_gap_upper {a x y : ℚ} {C : Set ℚ}
    (h : NormalizedPacking a C) (ha : 0 ≤ a)
    (hx : x∈C) (hy : y∈C) (hxy : x < y)
    (hgap : ∀ b∈C, b ≤ x ∨ y ≤ b) : y-x ≤ 2*a := by
  by_contra! hlarge
  let z : ℚ := (x+y)/2
  have hz1 : x < z := by dsimp [z]; linarith
  have hz2 : z < y := by dsimp [z]; linarith
  have hsx := h.1 hx
  have hsy := h.1 hy
  change 0 ≤ x ∧ x < 1 at hsx
  change 0 ≤ y ∧ y < 1 at hsy
  have hzC : z ∈ C := h.2.2 z ⟨by linarith,by linarith⟩ (by
    intro b hb _
    have hsb := h.1 hb
    change 0 ≤ b ∧ b < 1 at hsb
    rcases hgap b hb with hbx|hyb
    · have hsep := h.2.1 y hy b hb (by linarith)
      have hsep' := (circleSep_positive_diff (a:=a) (x:=y) (y:=b) (by linarith) (by linarith)).mp hsep
      apply (circleSep_positive_diff (a:=a) (x:=z) (y:=b) (by linarith) (by linarith)).mpr
      constructor <;> dsimp [z] at * <;> linarith [hsep'.2]
    · have hsep := h.2.1 b hb x hx (by linarith)
      have hsep' := (circleSep_positive_diff (a:=a) (x:=b) (y:=x) (by linarith) (by linarith)).mp hsep
      apply circleSep_symm ha
      apply (circleSep_positive_diff (a:=a) (x:=b) (y:=z) (by linarith) (by linarith)).mpr
      constructor <;> dsimp [z] at * <;> linarith [hsep'.2])
  rcases hgap z hzC with ht|ht <;> linarith

theorem wrap_gap_upper {a x y : ℚ} {C : Set ℚ}
    (h : NormalizedPacking a C) (ha : 0 ≤ a)
    (hminmax : ∀ b∈C, x ≤ b ∧ b ≤ y) :
    1+x-y ≤ 2*a := by
  by_contra! hlarge
  let t : ℚ := (y+(x+1))/2
  let z : ℚ := Int.fract t
  have hsep : ∀ b∈C, CircleSep a z b := by
    intro b hb
    obtain ⟨hxb,hby⟩ := hminmax b hb
    apply (circleSep_fract_left a t b).mpr
    have h1 : a < t-b := by dsimp [t]; linarith
    have h2 : t-b < 1-a := by dsimp [t]; linarith
    exact (circleSep_positive_diff (a:=a) (x:=t) (y:=b) (by linarith) (by linarith)).mpr ⟨h1,h2⟩
  have hz : z∈C := h.2.2 z ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ (fun b hb _ => hsep b hb)
  exact circleSep_not_self ha (hsep z hz)

theorem step_bounds {n : ℕ} (f : Fin (n+1) → ℚ) (a : ℚ)
    (hstep : ∀ i (hi : i < n),
      a ≤ f ⟨i+1,by omega⟩-f ⟨i,by omega⟩ ∧
      f ⟨i+1,by omega⟩-f ⟨i,by omega⟩ ≤ 2*a) :
    ∀ i (hi : i ≤ n), (i:ℚ)*a ≤ f ⟨i,by omega⟩-f 0 ∧
      f ⟨i,by omega⟩-f 0 ≤ (i:ℚ)*(2*a) := by
  intro i
  induction i with
  | zero =>
    intro hi
    simp
  | succ i ih =>
    intro hi
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨h1,h2⟩ := hstep i (by omega)
    push_cast
    constructor <;> linarith

theorem normalized_size_bounds {a : ℚ} {C : Set ℚ} (h : NormalizedPacking a C)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hf : C.Finite) :
    2 ≤ C.ncard ∧ (C.ncard:ℚ)*a < 1 ∧ 1 ≤ (C.ncard:ℚ)*(2*a) := by
  classical
  let s := hf.toFinset
  have hs : s.card=C.ncard := (Set.ncard_eq_toFinset_card C hf).symm
  have hcpos : 0 < C.ncard := (Set.ncard_pos hf).mpr (normalized_nonempty h)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hcpos)
  have hcard : s.card=n+1 := hs.trans hn
  let f := s.orderEmbOfFin hcard
  have hmem : ∀ j, f j ∈ C := by
    intro j
    exact hf.mem_toFinset.mp (s.orderEmbOfFin_mem hcard j)
  have hrange : ∀ b ∈ C, ∃ j, f j=b := by
    intro b hb
    have hrr : b∈Set.range f := by
      change b∈Set.range (s.orderEmbOfFin hcard)
      rw [Finset.range_orderEmbOfFin]
      exact hf.mem_toFinset.mpr hb
    exact hrr
  have hstep : ∀ i (hi : i < n),
      a ≤ f ⟨i+1,by omega⟩-f ⟨i,by omega⟩ ∧
      f ⟨i+1,by omega⟩-f ⟨i,by omega⟩ ≤ 2*a := by
    intro i hi
    let j : Fin (n+1) := ⟨i,by omega⟩
    let k : Fin (n+1) := ⟨i+1,by omega⟩
    have hxy : f j < f k := f.strictMono (show j < k by
      change i < i+1; omega)
    have hsx := h.1 (hmem j)
    have hsy := h.1 (hmem k)
    change 0 ≤ f j ∧ f j < 1 at hsx
    change 0 ≤ f k ∧ f k < 1 at hsy
    have hsep := h.2.1 _ (hmem k) _ (hmem j) (ne_of_gt hxy)
    have hsep' := (circleSep_positive_diff (a:=a) (x:=f k) (y:=f j)
      (by linarith) (by linarith)).mp hsep
    change a ≤ f k-f j ∧ f k-f j ≤ 2*a
    refine ⟨hsep'.1.le,internal_gap_upper h ha (hmem j) (hmem k) hxy ?_⟩
    intro b hb
    obtain ⟨l,rfl⟩ := hrange b hb
    have hcase : l ≤ j ∨ k ≤ l := by
      change l.val ≤ i ∨ i+1 ≤ l.val
      omega
    exact hcase.imp (fun hh => f.monotone hh) (fun hh => f.monotone hh)
  have hb := step_bounds (fun i => f i) a hstep n le_rfl
  let bot : Fin (n+1) := 0
  let top : Fin (n+1) := ⟨n,by omega⟩
  change (n:ℚ)*a ≤ f top-f bot ∧ f top-f bot ≤ (n:ℚ)*(2*a) at hb
  have hminmax : ∀ b∈C, f bot ≤ b ∧ b ≤ f top := by
    intro b hb
    obtain ⟨l,rfl⟩ := hrange b hb
    exact ⟨f.monotone (Fin.zero_le l),f.monotone (show l ≤ top by
      change l.val ≤ n; omega)⟩
  have hwrapupper := wrap_gap_upper h ha hminmax
  have hwraplower : a < 1+f bot-f top := by
    by_cases hn0 : n=0
    · have he : bot=top := Fin.ext (by change 0=n; omega)
      rw [←he]
      linarith
    · have hbt : f bot < f top := f.strictMono (show bot < top by
        change 0 < n; omega)
      have hsx := h.1 (hmem bot)
      have hsy := h.1 (hmem top)
      change 0 ≤ f bot ∧ f bot < 1 at hsx
      change 0 ≤ f top ∧ f top < 1 at hsy
      have hsep := h.2.1 _ (hmem top) _ (hmem bot) (ne_of_gt hbt)
      have hsep' := (circleSep_positive_diff (a:=a) (x:=f top) (y:=f bot)
        (by linarith) (by linarith)).mp hsep
      linarith [hsep'.2]
  have hlow : 1 ≤ ((n:ℚ)+1)*(2*a) := by linarith [hb.2]
  have hupp : ((n:ℚ)+1)*a < 1 := by linarith [hb.1]
  have hnpos : 0 < n := by
    by_contra! hzero
    have hzero' : n=0 := by omega
    rw [hzero'] at hlow
    norm_num at hlow
    linarith
  rw [hn]
  push_cast
  exact ⟨by omega,hupp,hlow⟩

end Subfactors
