import SubfactorDefinitions

/-! All iterated differences of the integer tails of squares (Hooshmand Problem 3.22). -/
namespace Subfactors
open Set

def squareTail (r : ℕ) : Set ℤ := {x | ∃ t : ℤ, (r : ℤ) ≤ t ∧ t^2 = x}

def squareDif (r : ℕ) : Set ℤ :=
  {d | d = 0 ∨ (d % 2 = 1 ∧ (2*r+1 : ℤ) ≤ |d|) ∨
    (d % 4 = 0 ∧ (4*r+4 : ℤ) ≤ |d|)}

private theorem positive_difference_bounds {r : ℕ} {u v : ℤ}
    (hr : (r : ℤ) ≤ v) (hu : v < u) :
    u^2-v^2 ∈ squareDif r := by
  have hv0 : 0 ≤ v := le_trans (Int.natCast_nonneg r) hr
  have hp : 0 < (u-v)*(u+v) := mul_pos (by omega) (by omega)
  have he : u^2-v^2 = (u-v)*(u+v) := by ring
  have hpos : 0 < u^2-v^2 := he ▸ hp
  have hmod : (u^2-v^2)%2 = (u-v)%2 := by
    have h1 : u^2%2 = u%2 := by
      rw [pow_two, Int.mul_emod]
      have h : u%2=0 ∨ u%2=1 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    have h2 : v^2%2 = v%2 := by
      rw [pow_two, Int.mul_emod]
      have h : v%2=0 ∨ v%2=1 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    rw [Int.sub_emod, h1, h2, ← Int.sub_emod]
  change u^2-v^2 = 0 ∨ _ ∨ _
  rw [abs_of_pos hpos]
  by_cases hodd : (u-v)%2=1
  · right; left
    refine ⟨hmod.trans hodd, ?_⟩
    have h1 : 1 ≤ u-v := by omega
    have h2 : (2*r+1 : ℤ) ≤ u+v := by omega
    nlinarith [mul_nonneg (show 0 ≤ u-v-1 by omega) (show 0 ≤ u+v by omega)]
  · right; right
    have h1 : (u-v)%2=0 := by omega
    have h2 : (u+v)%2=0 := by omega
    have ha : 2 ≤ u-v := by omega
    have hb : (2*r+2 : ℤ) ≤ u+v := by omega
    refine ⟨?_, ?_⟩
    · have he1 : u-v=2*((u-v)/2) := by omega
      have he2 : u+v=2*((u+v)/2) := by omega
      rw [he, he1, he2]
      have hh : (2*((u-v)/2))*(2*((u+v)/2)) =
        4*(((u-v)/2)*((u+v)/2)) := by ring
      rw [hh]; omega
    · nlinarith [mul_nonneg (show 0 ≤ u-v-2 by omega) (show 0 ≤ u+v by omega)]

theorem squareDif_neg (r : ℕ) (z : ℤ) : -z ∈ squareDif r ↔ z ∈ squareDif r := by
  simp only [squareDif, Set.mem_ofPred_eq, abs_neg]
  omega

private theorem squareDif_positive_mem {r : ℕ} {d : ℤ} (hd : 0 < d)
    (h : d ∈ squareDif r) : d ∈ difference (squareTail r) := by
  change d=0 ∨ (d%2=1 ∧ (2*r+1 : ℤ) ≤ |d|) ∨
    (d%4=0 ∧ (4*r+4 : ℤ) ≤ |d|) at h
  rw [abs_of_pos hd] at h
  rcases h with h|⟨hm,hr⟩|⟨hm,hr⟩
  · omega
  · let v : ℤ := (d-1)/2
    refine ⟨(v+1)^2,⟨v+1,by dsimp [v]; omega,rfl⟩,
      v^2,⟨v,by dsimp [v]; omega,rfl⟩,?_⟩
    have he : d = 2*v+1 := by dsimp [v]; omega
    rw [he]; ring
  · let w : ℤ := d/4
    refine ⟨(w+1)^2,⟨w+1,by dsimp [w]; omega,rfl⟩,
      (w-1)^2,⟨w-1,by dsimp [w]; omega,rfl⟩,?_⟩
    have he : d=4*w := by dsimp [w]; omega
    rw [he]; ring

theorem squareTail_difference (r : ℕ) : difference (squareTail r) = squareDif r := by
  ext d
  constructor
  · rintro ⟨a,⟨u,hu,rfl⟩,b,⟨v,hv,rfl⟩,rfl⟩
    rcases lt_trichotomy v u with h|rfl|h
    · exact positive_difference_bounds hv h
    · simp [squareDif]
    · have h' := positive_difference_bounds (r:=r) hu h
      apply (squareDif_neg r (u^2-v^2)).mp
      rwa [neg_sub]
  · intro h
    rcases lt_trichotomy d 0 with hn|rfl|hp
    · exact (difference_symm (A:=squareTail r) (z:=d)).mp
        (squareDif_positive_mem (by omega) ((squareDif_neg r d).mpr h))
    · exact ⟨(r:ℤ)^2,⟨r,le_rfl,rfl⟩,(r:ℤ)^2,⟨r,le_rfl,rfl⟩,sub_self _⟩
    · exact squareDif_positive_mem hp h

theorem squareDif_difference (r : ℕ) : difference (squareDif r) = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  let n : ℤ := (r : ℤ) + |z| + 2
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hz1 : z ≤ |z| := le_abs_self _
  have hz2 : -z ≤ |z| := neg_le_abs _
  by_cases he : z%2=0
  · let t : ℤ := 4*n+1
    refine ⟨t, ?_,t-z,?_,by ring⟩
    · change t=0 ∨ (t%2=1 ∧ (2*r+1 : ℤ) ≤ |t|) ∨ _
      right; left
      rw [abs_of_nonneg (by dsimp [t]; omega)]
      dsimp [t,n]; omega
    · change t-z=0 ∨ ((t-z)%2=1 ∧ (2*r+1 : ℤ) ≤ |t-z|) ∨ _
      right; left
      rw [abs_of_nonneg (by dsimp [t,n]; omega)]
      dsimp [t,n]; omega
  · let t : ℤ := 4*n
    refine ⟨t, ?_,t-z,?_,by ring⟩
    · change t=0 ∨ _ ∨ (t%4=0 ∧ (4*r+4 : ℤ) ≤ |t|)
      right; right
      rw [abs_of_nonneg (by dsimp [t]; omega)]
      dsimp [t,n]; omega
    · change t-z=0 ∨ ((t-z)%2=1 ∧ (2*r+1 : ℤ) ≤ |t-z|) ∨ _
      right; left
      rw [abs_of_nonneg (by dsimp [t,n]; omega)]
      dsimp [t,n]; omega

theorem squareTail_differences (r : ℕ) :
    differences (squareTail r) 0 = squareTail r ∧
    differences (squareTail r) 1 = squareDif r ∧
    ∀ n ≥ 2, differences (squareTail r) n = Set.univ := by
  refine ⟨rfl, squareTail_difference r, ?_⟩
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (show 2 ≤ n+1 from hn) with h|h
    · have he : n=1 := by omega
      subst n
      simp only [differences, squareTail_difference, squareDif_difference]
    · rw [differences,ih (by omega),difference_univ]

theorem squareTail_length (r : ℕ) : DifferenceLength (squareTail r) 2 := by
  have h := squareTail_differences r
  refine ⟨(h.2.2 2 (by decide)).trans (h.2.2 3 (by decide)).symm,?_⟩
  intro m hm
  have hcases : m=0 ∨ m=1 := by omega
  rcases hcases with rfl|rfl
  · rw [h.1,h.2.1]
    intro he
    have hc : -(2*r+1 : ℤ) ∈ squareDif r := by
      apply (squareDif_neg r _).mpr
      change _ ∨ ((2*r+1 : ℤ)%2=1 ∧ (2*r+1 : ℤ) ≤ |(2*r+1 : ℤ)|) ∨ _
      exact Or.inr (Or.inl ⟨by omega, le_abs_self _⟩)
    rw [←he] at hc
    obtain ⟨t,ht,he'⟩ := hc
    have := sq_nonneg t
    omega
  · rw [h.2.1,h.2.2 2 (by decide)]
    intro he
    have hx : (2 : ℤ) ∈ squareDif r := by rw [he]; trivial
    change (2:ℤ)=0 ∨ (2%2=1 ∧ _) ∨ (2%4=0 ∧ _) at hx
    omega

end Subfactors
