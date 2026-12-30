import Std
namespace Frechet
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def countR : Nat → R
  | 0 => 0
  | n+1 => countR n+1

def Archimedean : Prop := ∀ a : R, ∃ n, a < countR (R := R) n

def diff (f : Nat → R) (n : Nat) := f (n+1)-f n

def diffN : Nat → (Nat → R) → Nat → R
  | 0,f => f
  | m+1,f => diffN m (diff f)

def bounded (f : Nat → R) : Prop := ∃ C : R, ∀ n, -C ≤ f n ∧ f n ≤ C

theorem diff_bounded {f : Nat → R} (h : bounded f) : bounded (diff f) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+C,fun n => ?_⟩
  have h₁ := hC n
  have h₂ := hC (n+1)
  unfold diff
  grind

theorem affine_of_diff {f : Nat → R} {c : R} (h : ∀ n,diff f n=c) (n : Nat) :
    f n=f 0+countR n*c := by
  induction n with
  | zero => simp [countR]; grind
  | succ n ih =>
    have hn := h n
    unfold diff at hn
    simp only [countR]
    grind

theorem bounded_affine_constant (ha : Archimedean (R := R)) {f : Nat → R} {c : R}
    (hb : bounded f) (h : ∀ n,diff f n=c) : c=0 := by
  obtain ⟨C,hC⟩ := hb
  by_cases hpos : 0<c
  · obtain ⟨n,hn⟩ := ha ((C-f 0)/c)
    have h₁ := affine_of_diff h n
    have h₂ := (hC n).2
    have hm := OrderedRing.mul_lt_mul_of_pos_right hn hpos
    have he : ((C-f 0)/c)*c=C-f 0 := by grind
    rw [he] at hm
    grind
  · by_cases hneg : c<0
    · obtain ⟨n,hn⟩ := ha ((C+f 0)/(-c))
      have h₁ := affine_of_diff h n
      have h₂ := (hC n).1
      have hnp : 0 < -c := by grind
      have hm := OrderedRing.mul_lt_mul_of_pos_right hn hnp
      have he : ((C+f 0)/(-c))*(-c)=C+f 0 := by grind
      rw [he] at hm
      have he2 : countR n*(-c) = -(countR n*c) := by grind
      rw [he2] at hm
      grind
    · grind

/-- The bounded-polynomial-sequence step of the exact coset remainder
argument requires no interpolation theorem. -/
theorem bounded_zero_diff_constant (ha : Archimedean (R := R)) (m : Nat)
    (f : Nat → R) (hb : bounded f) (hz : ∀ n,diffN m f n=0) : ∀ n,f n=f 0 := by
  induction m generalizing f with
  | zero => intro n; exact (hz n).trans (hz 0).symm
  | succ m ih =>
    have h := ih (diff f) (diff_bounded hb) hz
    have hc := bounded_affine_constant ha hb h
    intro n
    rw [affine_of_diff h n,hc]
    grind

#print axioms bounded_zero_diff_constant

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem diffN_add (m : Nat) (f g : Nat → R) :
    diffN m (fun n => f n+g n) = fun n => diffN m f n+diffN m g n := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    have h : diff (fun n => f n+g n) = fun n => diff f n+diff g n := by
      funext n; unfold diff; grind
    simp only [diffN,h,ih]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem diffN_zero (m : Nat) : diffN m (fun _ => (0 : R)) = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : diff (fun _ => (0 : R)) = fun _ => 0 := by
      funext n; unfold diff; grind
    simp only [diffN,h,ih]

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem diffN_mul (m : Nat) (c : R) (f : Nat → R) :
    diffN m (fun n => c*f n) = fun n => c*diffN m f n := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have h : diff (fun n => c*f n) = fun n => c*diff f n := by
      funext n; unfold diff; grind
    simp only [diffN,h,ih]

def finiteSum : List (Nat → R) → Nat → R
  | [] => fun _ => 0
  | f::fs => fun n => f n+finiteSum fs n

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem finiteSum_diffN (m : Nat) (fs : List (Nat → R))
    (h : ∀ f ∈ fs, ∀ n, diffN m f n=0) : ∀ n,diffN m (finiteSum fs) n=0 := by
  induction fs with
  | nil => intro n; simp only [finiteSum,diffN_zero]
  | cons f fs ih =>
    intro n
    have hf := h f (by simp) n
    have hs := ih (fun g hg => h g (by simp [hg])) n
    simp only [finiteSum,diffN_add,hf,hs]
    grind

end Frechet
