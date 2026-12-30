import SubfactorDefinitions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! Periodic closed rational intervals and reduction to the rational unit circle. -/
namespace Subfactors
open Set

def periodicIntervals (a : ℚ) : Set ℚ := {x | ∃ j : ℤ, |x-(j:ℚ)| ≤ a}

def rationalIntervals (k : ℕ) : Set ℚ := periodicIntervals (1/(k:ℚ))

theorem periodicIntervals_eq_iUnion (a : ℚ) :
    periodicIntervals a = ⋃ j : ℤ, Icc ((j:ℚ)-a) (j+a) := by
  ext x
  simp only [periodicIntervals, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨j,h1,h2⟩
    exact ⟨j,by linarith,by linarith⟩
  · rintro ⟨j,h1,h2⟩
    exact ⟨j,by linarith,by linarith⟩

theorem periodicIntervals_difference (a : ℚ) :
    difference (periodicIntervals a) = periodicIntervals (2*a) := by
  ext z; constructor
  · rintro ⟨x,⟨j,hj⟩,y,⟨l,hl⟩,rfl⟩
    refine ⟨j-l,abs_le.mpr ?_⟩
    push_cast
    have h1 := abs_le.mp hj
    have h2 := abs_le.mp hl
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨j,hj⟩
    let t : ℚ := (z-j)/2
    have h1 := abs_le.mp hj
    refine ⟨(j:ℚ)+t,⟨j,abs_le.mpr ?_⟩,-t,⟨0,abs_le.mpr ?_⟩,?_⟩
    · dsimp [t]
      exact ⟨by linarith,by linarith⟩
    · dsimp [t]
      exact ⟨by linarith,by linarith⟩
    · dsimp [t]; ring

theorem periodic_mem_iff_fract (a z : ℚ) :
    z ∈ periodicIntervals a ↔ Int.fract z ≤ a ∨ 1-a ≤ Int.fract z := by
  have hf := Int.fract_nonneg z
  have hf' := Int.fract_lt_one z
  have he := Int.floor_add_fract z
  constructor
  · rintro ⟨j,hj⟩
    have hh := abs_le.mp hj
    by_cases hj' : j ≤ ⌊z⌋
    · left
      have hh' : (j:ℚ) ≤ ⌊z⌋ := by exact_mod_cast hj'
      linarith
    · right
      have hj'' : ⌊z⌋+1 ≤ j := by omega
      have hh' : (⌊z⌋:ℚ)+1 ≤ j := by exact_mod_cast hj''
      linarith
  · rintro (h|h)
    · exact ⟨⌊z⌋,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · refine ⟨⌊z⌋+1,abs_le.mpr ?_⟩
      push_cast
      exact ⟨by linarith,by linarith⟩

def CircleSep (a x y : ℚ) : Prop :=
  a < Int.fract (x-y) ∧ Int.fract (x-y) < 1-a

theorem circleSep_iff {a x y : ℚ} :
    CircleSep a x y ↔ x-y ∉ periodicIntervals a := by
  rw [periodic_mem_iff_fract, not_or]
  exact and_congr not_le not_le |>.symm

theorem circleSep_symm {a x y : ℚ} (ha : 0 ≤ a) (h : CircleSep a x y) :
    CircleSep a y x := by
  have hn : Int.fract (x-y) ≠ 0 := ne_of_gt (ha.trans_lt h.1)
  have he : y-x = -(x-y) := by ring
  unfold CircleSep at *
  rw [he,Int.fract_neg hn]
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem circleSep_fract_fract (a x y : ℚ) :
    CircleSep a (Int.fract x) (Int.fract y) ↔ CircleSep a x y := by
  simp only [CircleSep,Int.fract_fract_sub_fract]

theorem circleSep_fract_left (a x y : ℚ) :
    CircleSep a (Int.fract x) y ↔ CircleSep a x y := by
  simp only [CircleSep,Int.fract_fract_sub]

theorem circleSep_positive_diff {a x y : ℚ} (hd0 : 0 ≤ x-y) (hd1 : x-y < 1) :
    CircleSep a x y ↔ a < x-y ∧ x-y < 1-a := by
  unfold CircleSep
  rw [Int.fract_eq_self.mpr ⟨hd0,hd1⟩]

theorem circleSep_not_self {a x : ℚ} (ha : 0 ≤ a) : ¬ CircleSep a x x := by
  simp only [CircleSep,sub_self,Int.fract_zero]
  exact fun h => (not_lt_of_ge ha) h.1

theorem circleSep_fract_ne {a x y : ℚ} (ha : 0 ≤ a) (h : CircleSep a x y) :
    Int.fract x ≠ Int.fract y := by
  intro he
  have hh := (circleSep_fract_fract a x y).mpr h
  rw [he] at hh
  exact circleSep_not_self ha hh

theorem period_direct_iff {a : ℚ} {B : Set ℚ} :
    Direct (periodicIntervals (a/2)) B ↔
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → CircleSep a x y := by
  rw [direct_iff, periodicIntervals_difference,show (2:ℚ)*(a/2)=a by ring]
  simp only [circleSep_iff]

theorem period_maximal_iff {a : ℚ} {B : Set ℚ} :
    Subfactor (periodicIntervals (a/2)) B ↔
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → CircleSep a x y) ∧
      ∀ z, (∀ b ∈ B, z ≠ b → CircleSep a z b) → z ∈ B := by
  rw [maximal_iff,period_direct_iff,periodicIntervals_difference,show (2:ℚ)*(a/2)=a by ring]
  simp only [circleSep_iff]

def NormalizedPacking (a : ℚ) (C : Set ℚ) : Prop :=
  C ⊆ Ico 0 1 ∧
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → CircleSep a x y) ∧
  ∀ z ∈ Ico (0:ℚ) 1, (∀ b ∈ C, z ≠ b → CircleSep a z b) → z ∈ C

theorem normalize_packing {a : ℚ} {B : Set ℚ} (ha : 0≤a)
    (h : Subfactor (periodicIntervals (a/2)) B) :
    NormalizedPacking a (Int.fract '' B) ∧ Set.InjOn Int.fract B := by
  obtain ⟨hD,hM⟩ := period_maximal_iff.mp h
  constructor
  · refine ⟨?_,?_,?_⟩
    · rintro z ⟨b,_,rfl⟩
      exact ⟨Int.fract_nonneg b,Int.fract_lt_one b⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
      exact (circleSep_fract_fract a x y).mpr (hD x hx y hy (fun he => hn (congrArg Int.fract he)))
    · intro z hz hsep
      by_contra hn
      have hz' : Int.fract z=z := Int.fract_eq_self.mpr hz
      have hzB : z ∈ B := hM z (by
        intro b hb _
        have hn' : z ≠ Int.fract b := fun he => hn ⟨b,hb,he.symm⟩
        apply (circleSep_fract_fract a z b).mp
        rw [hz']
        exact hsep _ ⟨b,hb,rfl⟩ hn')
      exact hn ⟨z,hzB,hz'⟩
  · intro x hx y hy he
    by_contra hn
    exact circleSep_fract_ne ha (hD _ hx _ hy hn) he

theorem normalized_subfactor {a : ℚ} {C : Set ℚ} (ha : 0≤a)
    (h : NormalizedPacking a C) : Subfactor (periodicIntervals (a/2)) C := by
  obtain ⟨hsub,hD,hM⟩ := h
  apply period_maximal_iff.mpr
  refine ⟨hD,?_⟩
  intro z hz
  have hfr : Int.fract z ∈ C := hM _ ⟨Int.fract_nonneg z,Int.fract_lt_one z⟩ (by
    intro b hb hne
    have hneq : z ≠ b := by
      intro he
      apply hne
      rw [he,Int.fract_eq_self.mpr (hsub hb)]
    exact (circleSep_fract_left a z b).mpr (hz b hb hneq))
  by_cases he : z=Int.fract z
  · rwa [he]
  · have hh := hz _ hfr he
    exact False.elim (circleSep_fract_ne ha hh (Int.fract_fract z).symm)

theorem normalized_nonempty {a : ℚ} {C : Set ℚ} (h : NormalizedPacking a C) :
    C.Nonempty := by
  by_contra hn
  have h0 := h.2.2 0 (by norm_num : (0:ℚ) ∈ Ico 0 1)
    (fun b hb _ => False.elim (hn ⟨b,hb⟩))
  exact hn ⟨0,h0⟩

end Subfactors
