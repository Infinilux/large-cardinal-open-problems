import RationalCirclePacking
import Mathlib.Data.Set.Finite.Range

/-! The rational equally spaced points attain every allowable maximal size. -/
namespace Subfactors
open Set

def equallySpaced (m : ℕ) : Set ℚ :=
  Set.range (fun i : Fin m => (i.val:ℚ)/(m:ℚ))

theorem equallySpaced_finite (m : ℕ) : (equallySpaced m).Finite := Set.finite_range _

theorem equallySpaced_ncard (m : ℕ) (hm : 0 < m) :
    (equallySpaced m).ncard=m := by
  have hmQ : (0:ℚ) < m := by exact_mod_cast hm
  rw [equallySpaced,Set.ncard_range_of_injective (show Function.Injective
    (fun i : Fin m => (i.val:ℚ)/(m:ℚ)) from by
      intro i j h
      have he : (i.val:ℚ)=(j.val:ℚ) := (div_left_inj₀ hmQ.ne').mp h
      exact Fin.ext (by exact_mod_cast he))]
  simp

theorem equallySpaced_normalized {a : ℚ} {m : ℕ} (ha : 0 ≤ a) (hm : 0 < m)
    (hU : (m:ℚ)*a < 1) (hL : 1 ≤ (m:ℚ)*(2*a)) :
    NormalizedPacking a (equallySpaced m) := by
  have hmQ : (0:ℚ) < m := by exact_mod_cast hm
  have hs : a < 1/(m:ℚ) := (lt_div_iff₀ hmQ).mpr (by linarith)
  have hw : 1/(m:ℚ) ≤ 2*a := (div_le_iff₀ hmQ).mpr (by linarith)
  let f : Fin m → ℚ := fun i => (i.val:ℚ)/(m:ℚ)
  have hf : ∀ i, f i ∈ Ico (0:ℚ) 1 := by
    intro i
    have hi : (i.val:ℚ) < m := by exact_mod_cast i.isLt
    change 0 ≤ (i.val:ℚ)/(m:ℚ) ∧ (i.val:ℚ)/(m:ℚ) < 1
    exact ⟨by positivity,(div_lt_iff₀ hmQ).mpr (by rw [one_mul]; exact hi)⟩
  have hsepPos : ∀ i j, j.val < i.val → CircleSep a (f i) (f j) := by
    intro i j hj
    have hi : (i.val:ℚ)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hji : (j.val:ℚ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have hj0 : (0:ℚ) ≤ j.val := by positivity
    have hl : 1/(m:ℚ) ≤ f i-f j := by
      change 1/(m:ℚ) ≤ (i.val:ℚ)/m-(j.val:ℚ)/m
      rw [←sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hmQ.le
    have hu : f i-f j ≤ 1-1/(m:ℚ) := by
      change (i.val:ℚ)/m-(j.val:ℚ)/m ≤ 1-1/(m:ℚ)
      calc
        _ = ((i.val:ℚ)-(j.val:ℚ))/(m:ℚ) := by rw [sub_div]
        _ ≤ ((m:ℚ)-1)/(m:ℚ) := div_le_div_of_nonneg_right (by linarith) hmQ.le
        _ = 1-1/(m:ℚ) := by rw [sub_div,div_self hmQ.ne']
    apply (circleSep_positive_diff (a:=a) (x:=f i) (y:=f j) (by linarith) (by linarith)).mpr
    exact ⟨by linarith,by linarith⟩
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨i,rfl⟩
    exact hf i
  · rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ hn
    change CircleSep a (f i) (f j)
    rcases lt_trichotomy j.val i.val with hj|he|hi
    · exact hsepPos i j hj
    · exact False.elim (hn (congrArg f (Fin.ext he.symm)))
    · exact circleSep_symm ha (hsepPos j i hi)
  · intro z hz hsep
    change 0 ≤ z ∧ z < 1 at hz
    let q : ℤ := ⌊(m:ℚ)*z⌋
    have hq0 : 0 ≤ q := Int.floor_nonneg.mpr (mul_nonneg hmQ.le hz.1)
    have hq1 : q < (m:ℤ) := Int.floor_lt.mpr (by
      simpa only [Int.cast_natCast,mul_one] using mul_lt_mul_of_pos_left hz.2 hmQ)
    have hqn : (q.toNat:ℤ)=q := Int.toNat_of_nonneg hq0
    have hqN : q.toNat < m := by exact_mod_cast (show (q.toNat:ℤ) < m by rwa [hqn])
    have hqQ : (q.toNat:ℚ)=(q:ℚ) := by exact_mod_cast hqn
    let i : Fin m := ⟨q.toNat,hqN⟩
    let x := f i
    have hx : x∈equallySpaced m := ⟨i,rfl⟩
    have hfloor := Int.floor_le ((m:ℚ)*z)
    have hceil := Int.lt_floor_add_one ((m:ℚ)*z)
    change (q:ℚ) ≤ (m:ℚ)*z at hfloor
    change (m:ℚ)*z < (q:ℚ)+1 at hceil
    have hxl : x ≤ z := by
      change (q.toNat:ℚ)/(m:ℚ) ≤ z
      rw [div_le_iff₀ hmQ,hqQ]
      linarith
    have hx0 := (hf i).1
    have hxr : z < ((q.toNat:ℚ)+1)/(m:ℚ) := by
      rw [lt_div_iff₀ hmQ,hqQ]
      linarith
    by_cases he : z=x
    · rwa [he]
    have hzsep := hsep x hx he
    have hdist := (circleSep_positive_diff (a:=a) (x:=z) (y:=x)
      (by linarith) (by linarith)).mp hzsep
    by_cases hnext : q.toNat+1 < m
    · let j : Fin m := ⟨q.toNat+1,hnext⟩
      let y := f j
      have hy : y∈equallySpaced m := ⟨j,rfl⟩
      have hya : y=((q.toNat:ℚ)+1)/(m:ℚ) := by
        change ((q.toNat+1:ℕ):ℚ)/(m:ℚ)=_
        push_cast
        rfl
      have hzy : z < y := hya ▸ hxr
      have hylt := (hf j).2
      have hdist' := (circleSep_positive_diff (a:=a) (x:=y) (y:=z)
        (by linarith) (by linarith)).mp (circleSep_symm ha (hsep y hy (ne_of_lt hzy)))
      have heq : y-x=1/(m:ℚ) := by
        change y-(q.toNat:ℚ)/(m:ℚ)=_
        rw [hya,←sub_div]
        ring
      linarith [hdist.1,hdist'.1]
    · have hend : q.toNat+1=m := by omega
      have hendQ : (q.toNat:ℚ)+1=m := by exact_mod_cast hend
      have h0 : (0:ℚ)∈equallySpaced m := by
        exact ⟨⟨0,hm⟩,by simp⟩
      have hzpos : 0 < z := by linarith [hdist.1]
      have hdist' := (circleSep_positive_diff (a:=a) (x:=z) (y:=0)
        (by linarith) (by linarith)).mp (hsep 0 h0 (ne_of_gt hzpos))
      have heq : 1-x=1/(m:ℚ) := by
        change 1-(q.toNat:ℚ)/(m:ℚ)=_
        calc
          _ = ((m:ℚ)-(q.toNat:ℚ))/(m:ℚ) := by rw [sub_div,div_self hmQ.ne']
          _ = 1/(m:ℚ) := by congr 1; linarith
      linarith [hdist.1,hdist'.2]

end Subfactors
