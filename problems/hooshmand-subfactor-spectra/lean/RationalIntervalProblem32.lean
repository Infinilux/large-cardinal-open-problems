import RationalCircleGaps
import RationalCircleEquallySpaced
import SquareTailProblem322

/-! Hooshmand Problem 3.2: exact spectrum and subindices of all the closed
periodic rational interval unions. -/
namespace Subfactors
open Set Cardinal
open scoped Cardinal

theorem rationalIntervals_radius (k : ℕ) :
    rationalIntervals k = periodicIntervals ((2/(k:ℚ))/2) := by
  unfold rationalIntervals
  congr 1
  ring

theorem halfSep_singleton {a : ℚ} (ha : 1/2 ≤ a) {B : Set ℚ}
    (h : Subfactor (periodicIntervals (a/2)) B) :
    ∃ b, B={b} := by
  obtain ⟨b,hb⟩ := subfactor_nonempty h
  refine ⟨b,?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    have hxy : x≠b := by simpa using hn
    have hsep := (period_maximal_iff.mp h).1 x hx b hb hxy
    exact False.elim (by linarith [hsep.1,hsep.2])
  · intro hx
    have he : x=b := by simpa using hx
    rwa [he]

theorem halfSep_singleton_maximal {a : ℚ} (ha : 1/2 ≤ a) (b : ℚ) :
    Subfactor (periodicIntervals (a/2)) {b} := by
  apply period_maximal_iff.mpr
  constructor
  · intro x hx y hy hn
    have h1 : x=b := by simpa using hx
    have h2 : y=b := by simpa using hy
    exact False.elim (hn (h1.trans h2.symm))
  · intro z hz
    by_contra hn
    have hne : z≠b := by simpa using hn
    have hsep := hz b (mem_singleton b) hne
    linarith [hsep.1,hsep.2]

theorem rationalIntervals_large_sizes {k : ℕ} (hk : 5 ≤ k) {B : Set ℚ}
    (h : Subfactor (rationalIntervals k) B) :
    B.Finite ∧ 2 ≤ B.ncard ∧ k ≤ 4*B.ncard ∧ 2*B.ncard < k := by
  let a : ℚ := 2/(k:ℚ)
  have hkQ : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk5 : (5:ℚ) ≤ k := by exact_mod_cast hk
  have ha : 0 ≤ a := by positivity
  have ha' : a < 1/2 := by
    dsimp [a]
    apply (div_lt_iff₀ hkQ).mpr
    linarith
  have hka : 1 ≤ (k:ℚ)*a := by
    have he : (k:ℚ)*a=2*((k:ℚ)/(k:ℚ)) := by dsimp [a]; ring
    rw [he,div_self hkQ.ne']
    norm_num
  rw [rationalIntervals_radius] at h
  obtain ⟨hn,hi⟩ := normalize_packing (a:=a) ha h
  have hfC := normalized_finite hn (show 0 < k by omega) hka
  have hfB := hfC.of_finite_image hi
  have hcard := hi.ncard_image
  obtain ⟨hm,hup,hlow⟩ := normalized_size_bounds hn ha ha' hfC
  rw [hcard] at hm hup hlow
  have hu : (B.ncard:ℚ)*2 < (k:ℚ) := by
    dsimp [a] at hup
    rw [←mul_div_assoc] at hup
    have hh := (div_lt_iff₀ hkQ).mp hup
    linarith
  have hl : (k:ℚ) ≤ 4*(B.ncard:ℚ) := by
    have he : (B.ncard:ℚ)*(2*a)=((B.ncard:ℚ)*4)/(k:ℚ) := by dsimp [a];ring
    rw [he] at hlow
    have hh := (le_div_iff₀ hkQ).mp hlow
    linarith
  refine ⟨hfB,hm,?_,?_⟩
  · exact_mod_cast hl
  · have h' : (2:ℚ)*(B.ncard:ℚ) < k := by linarith
    exact_mod_cast h'

theorem rationalIntervals_large_attain {k m : ℕ} (hk : 5 ≤ k)
    (hm : 2 ≤ m) (hlow : k ≤ 4*m) (hupp : 2*m < k) :
    ∃ B : Set ℚ, Subfactor (rationalIntervals k) B ∧ B.Finite ∧ B.ncard=m := by
  let a : ℚ := 2/(k:ℚ)
  have hkQ : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha : 0 ≤ a := by positivity
  have hU : (m:ℚ)*a < 1 := by
    dsimp [a]
    rw [←mul_div_assoc,div_lt_iff₀ hkQ]
    have hh : (2:ℚ)*(m:ℚ) < k := by exact_mod_cast hupp
    linarith
  have hL : 1 ≤ (m:ℚ)*(2*a) := by
    have he : (m:ℚ)*(2*a)=((m:ℚ)*4)/(k:ℚ) := by dsimp [a];ring
    rw [he,le_div_iff₀ hkQ]
    have hh : (k:ℚ) ≤ 4*(m:ℚ) := by exact_mod_cast hlow
    linarith
  have hmp : 0 < m := by omega
  refine ⟨equallySpaced m,?_,equallySpaced_finite m,equallySpaced_ncard m hmp⟩
  rw [rationalIntervals_radius]
  exact normalized_subfactor ha (equallySpaced_normalized ha hmp hU hL)

noncomputable def rationalLower (k : ℕ) : Cardinal :=
  if k ≤ 4 then 1 else (((k+3)/4:ℕ):Cardinal)

noncomputable def rationalUpper (k : ℕ) : Cardinal :=
  if k ≤ 4 then 1 else (((k-1)/2:ℕ):Cardinal)

theorem rationalIntervals_spectrum (k : ℕ) (hk : 0 < k) :
    spectrum (rationalIntervals k) = if k ≤ 4 then {1} else
      {c : Cardinal | ∃ m : ℕ, 2 ≤ m ∧ k ≤ 4*m ∧ 2*m < k ∧ c=(m:Cardinal)} := by
  by_cases hsmall : k ≤ 4
  · have ha : (1:ℚ)/2 ≤ 2/(k:ℚ) := by
      have hkQ : (0:ℚ) < k := by exact_mod_cast hk
      have hk4 : (k:ℚ) ≤ 4 := by exact_mod_cast hsmall
      rw [le_div_iff₀ hkQ]
      linarith
    rw [ite_eq_left hsmall]
    ext c
    constructor
    · rintro ⟨B,hB,hc⟩
      rw [rationalIntervals_radius] at hB
      obtain ⟨b,rfl⟩ := halfSep_singleton ha hB
      rw [←hc,finite_cardinal_eq_ncard (Set.finite_singleton b),Set.ncard_singleton]
      simp
    · intro hc
      have he : c=1 := by simpa using hc
      refine ⟨{0},?_,?_⟩
      · rw [rationalIntervals_radius]
        exact halfSep_singleton_maximal ha 0
      · rw [he,finite_cardinal_eq_ncard (Set.finite_singleton (0:ℚ)),Set.ncard_singleton]
        simp
  · rw [ite_eq_right hsmall]
    have hk5 : 5 ≤ k := by omega
    ext c
    constructor
    · rintro ⟨B,hB,hc⟩
      obtain ⟨hf,hm,hl,hu⟩ := rationalIntervals_large_sizes hk5 hB
      exact ⟨B.ncard,hm,hl,hu,hc.symm.trans (finite_cardinal_eq_ncard hf)⟩
    · rintro ⟨m,hm,hl,hu,rfl⟩
      obtain ⟨B,hB,hf,he⟩ := rationalIntervals_large_attain hk5 hm hl hu
      exact ⟨B,hB,by rw [finite_cardinal_eq_ncard hf,he]⟩

theorem rationalIntervals_subindices (k : ℕ) (hk : 0 < k) :
    IsLeast (spectrum (rationalIntervals k)) (rationalLower k) ∧
    IsGreatest (spectrum (rationalIntervals k)) (rationalUpper k) := by
  rw [rationalIntervals_spectrum k hk]
  by_cases hsmall : k ≤ 4
  · simp [rationalLower,rationalUpper,hsmall]
  · have hk5 : 5 ≤ k := by omega
    rw [ite_eq_right hsmall]
    unfold rationalLower rationalUpper
    rw [ite_eq_right hsmall,ite_eq_right hsmall]
    constructor
    · refine ⟨⟨(k+3)/4,by omega,by omega,by omega,rfl⟩,?_⟩
      rintro c ⟨m,hm,hl,hu,rfl⟩
      exact_mod_cast (show (k+3)/4 ≤ m by omega)
    · refine ⟨⟨(k-1)/2,by omega,by omega,by omega,rfl⟩,?_⟩
      rintro c ⟨m,hm,hl,hu,rfl⟩
      exact_mod_cast (show m ≤ (k-1)/2 by omega)

theorem rationalIntervals_stability (k : ℕ) (hk : 0 < k) :
    rationalLower k=rationalUpper k ↔ k ≤ 6 := by
  by_cases hsmall : k ≤ 4
  · have hh : k ≤ 6 := by omega
    simp [rationalLower,rationalUpper,hsmall,hh]
  · unfold rationalLower rationalUpper
    rw [ite_eq_right hsmall,ite_eq_right hsmall]
    constructor
    · intro he
      have he' : (k+3)/4=(k-1)/2 := by exact_mod_cast he
      omega
    · intro h6
      have he : (k+3)/4=(k-1)/2 := by omega
      rw [he]

/-- The requested values of the rational lower and upper subindices, including
the actual set of attained cardinalities and the exact index-stability boundary.
The closed endpoints in the source are essential to the strict packing bound. -/
theorem problem32 (k : ℕ) (hk : 0 < k) :
    spectrum (rationalIntervals k) = (if k ≤ 4 then {1} else
      {c : Cardinal | ∃ m : ℕ, 2 ≤ m ∧ k ≤ 4*m ∧ 2*m < k ∧ c=(m:Cardinal)}) ∧
    sInf (spectrum (rationalIntervals k))=rationalLower k ∧
    sSup (spectrum (rationalIntervals k))=rationalUpper k ∧
    (sInf (spectrum (rationalIntervals k))=sSup (spectrum (rationalIntervals k)) ↔ k ≤ 6) := by
  obtain ⟨hl,hu⟩ := rationalIntervals_subindices k hk
  refine ⟨rationalIntervals_spectrum k hk,hl.csInf_eq,hu.csSup_eq,?_⟩
  rw [hl.csInf_eq,hu.csSup_eq]
  exact rationalIntervals_stability k hk

#print axioms problem32

end Subfactors
