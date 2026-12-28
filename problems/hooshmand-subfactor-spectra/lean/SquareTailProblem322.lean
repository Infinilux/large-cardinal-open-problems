import SquareTailClassification
import Mathlib.SetTheory.Cardinal.Basic

/-! Hooshmand Problem 3.22 in full, including attained cardinal subindices. -/
namespace Subfactors
open Set Cardinal
open scoped Cardinal

def evenPacking (r : ℕ) : Set ℤ := progression 4 0 r ∪ progression 4 2 r

theorem evenPacking_maximal (r : ℕ) : Subfactor (squareTail r) (evenPacking r) := by
  rw [squareMaximal_iff]
  have hmem : ∀ z, z ∈ evenPacking r ↔
      (z%4=0 ∧ 0≤z ∧ z≤4*r) ∨ (z%4=2 ∧ 2≤z ∧ z≤2+4*r) := by
    intro z; simp only [evenPacking,Set.mem_union,mem_progression4]; norm_num
  constructor
  · intro x hx y hy
    rw [hmem] at hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    all_goals constructor
    all_goals try omega
    all_goals intro _; exact abs_le.mpr ⟨by omega,by omega⟩
  · intro z hz
    have h0 : (0:ℤ) ∈ evenPacking r := (hmem _).mpr (Or.inl ⟨by decide,by decide,by omega⟩)
    have h4 : (4*r:ℤ) ∈ evenPacking r := (hmem _).mpr (Or.inl ⟨by omega,by omega,le_rfl⟩)
    have h2 : (2:ℤ) ∈ evenPacking r := (hmem _).mpr (Or.inr ⟨by decide,by decide,by omega⟩)
    have h42 : (2+4*r:ℤ) ∈ evenPacking r := (hmem _).mpr (Or.inr ⟨by omega,by omega,le_rfl⟩)
    have hp : z%2=0 := by
      by_contra hn
      have h1 := abs_le.mp ((hz 0 h0).2 (by omega))
      have h2' := abs_le.mp ((hz _ h4).2 (by omega))
      omega
    apply (hmem _).mpr
    have hh : z%4=0 ∨ z%4=2 := by omega
    rcases hh with hh|hh
    · have h1 := abs_le.mp ((hz 0 h0).1 (by omega))
      have h2' := abs_le.mp ((hz _ h4).1 (by omega))
      exact Or.inl ⟨hh,by omega,by omega⟩
    · have h1 := abs_le.mp ((hz 2 h2).1 (by omega))
      have h2' := abs_le.mp ((hz _ h42).1 (by omega))
      exact Or.inr ⟨hh,by omega,by omega⟩

theorem evenPacking_size (r : ℕ) : (evenPacking r).Finite ∧ (evenPacking r).ncard=2*r+2 := by
  apply one_parity_size (evenPacking_maximal r)
  refine ⟨0, Or.inl (mem_progression4.mpr ⟨by decide,by decide,by omega⟩),?_⟩
  intro b hb
  rcases hb with hb|hb
  · have hh := mem_progression4.mp hb; omega
  · have hh := mem_progression4.mp hb; omega

def mixedPacking (r : ℕ) : Set ℤ :=
  {0} ∪ {z | z % 2=1 ∧ -(2*r-1:ℤ) ≤ z ∧ z ≤ (2*r-1:ℤ)}

theorem mixedPacking_maximal {r : ℕ} (hr : 1 ≤ r) :
    Subfactor (squareTail r) (mixedPacking r) := by
  rw [squareMaximal_iff]
  let a : ℤ := 2*r-1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hao : a%2=1 := by dsimp [a]; omega
  have hmem : ∀ z, z ∈ mixedPacking r ↔ z=0 ∨ z%2=1 ∧ -a≤z ∧ z≤a := by
    intro z; rfl
  constructor
  · intro x hx y hy
    rw [hmem] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · exact squareCompatible_self r 0
    · constructor
      · omega
      · intro _; exact abs_le.mpr ⟨by omega,by omega⟩
    · constructor
      · omega
      · intro _; exact abs_le.mpr ⟨by omega,by omega⟩
    · constructor
      · intro _
        exact abs_le.mpr ⟨by dsimp [a] at *;omega,by dsimp [a] at *;omega⟩
      · omega
  · intro z hz
    have h0 : (0:ℤ) ∈ mixedPacking r := (hmem _).mpr (Or.inl rfl)
    have ha1 : a ∈ mixedPacking r := (hmem _).mpr (Or.inr ⟨hao,by omega,le_rfl⟩)
    have ha2 : -a ∈ mixedPacking r := (hmem _).mpr (Or.inr ⟨by omega,le_rfl,by omega⟩)
    apply (hmem _).mpr
    by_cases hp : z%2=0
    · left
      have h1 := abs_le.mp ((hz a ha1).2 (by omega))
      have h2 := abs_le.mp ((hz (-a) ha2).2 (by omega))
      dsimp [a] at *
      omega
    · right
      have h1 := abs_le.mp ((hz 0 h0).2 (by omega))
      exact ⟨by omega,by dsimp [a] at *;omega,by dsimp [a] at *;omega⟩

theorem mixedPacking_size {r : ℕ} (hr : 1≤r) :
    (mixedPacking r).Finite ∧ (mixedPacking r).ncard=2*r+1 := by
  have h0 : (0:ℤ) ∈ mixedPacking r := Or.inl rfl
  have h1 : (1:ℤ) ∈ mixedPacking r := Or.inr ⟨by decide,by omega,by omega⟩
  have hh := both_parity_size (mixedPacking_maximal hr)
    ⟨0,h0,by decide⟩ ⟨1,h1,by decide⟩
  exact ⟨hh.2.1,hh.2.2⟩

def spectrum {G : Type*} [AddCommGroup G] (A : Set G) : Set Cardinal :=
  {c | ∃ B : Set G, Subfactor A B ∧ #B = c}

theorem finite_cardinal_eq_ncard {X : Type*} {B : Set X} (h : B.Finite) :
    #B = (B.ncard : Cardinal) := by
  let _ : Fintype B := h.fintype
  rw [Cardinal.mk_fintype, Set.ncard_eq_toFinset_card']
  simp

theorem squareTail_spectrum (r : ℕ) :
    spectrum (squareTail r) = {c : Cardinal | c=((2*r+2:ℕ):Cardinal) ∨ (1≤r ∧ c=((2*r+1:ℕ):Cardinal))} := by
  ext c
  change (∃ B, Subfactor (squareTail r) B ∧ #B=c) ↔ _
  constructor
  · rintro ⟨B,hB,hc⟩
    obtain ⟨hf,h⟩ := squareSubfactor_sizes hB
    rw [←hc, finite_cardinal_eq_ncard hf]
    rcases h with h|⟨hr,h⟩
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨hr,by rw [h]⟩
  · rintro (rfl|⟨hr,rfl⟩)
    · obtain ⟨hf,hn⟩ := evenPacking_size r
      exact ⟨evenPacking r,evenPacking_maximal r,by rw [finite_cardinal_eq_ncard hf,hn]⟩
    · obtain ⟨hf,hn⟩ := mixedPacking_size hr
      exact ⟨mixedPacking r,mixedPacking_maximal hr,by rw [finite_cardinal_eq_ncard hf,hn]⟩

theorem squareTail_subindices (r : ℕ) :
    IsLeast (spectrum (squareTail r)) (if r=0 then 2 else ((2*r+1:ℕ):Cardinal)) ∧
    IsGreatest (spectrum (squareTail r)) ((2*r+2:ℕ):Cardinal) := by
  rw [squareTail_spectrum]
  by_cases hr : r=0
  · subst r
    norm_num
  · have hpos : 1≤r := by omega
    have hc : ((2*r+1:ℕ):Cardinal) ≤ ((2*r+2:ℕ):Cardinal) := by
      exact_mod_cast (show 2*r+1 ≤ 2*r+2 by omega)
    simp only [ite_eq_right hr]
    constructor
    · refine ⟨Or.inr ⟨hpos,rfl⟩,?_⟩
      rintro c (rfl|⟨_,rfl⟩)
      · exact hc
      · exact le_rfl
    · refine ⟨Or.inl rfl,?_⟩
      rintro c (rfl|⟨_,rfl⟩)
      · exact le_rfl
      · exact hc

theorem squareTail_subindices_inf_sup (r : ℕ) :
    sInf (spectrum (squareTail r)) = (if r=0 then 2 else ((2*r+1:ℕ):Cardinal)) ∧
    sSup (spectrum (squareTail r)) = ((2*r+2:ℕ):Cardinal) :=
  ⟨(squareTail_subindices r).1.csInf_eq, (squareTail_subindices r).2.csSup_eq⟩

/-- The full original numbered problem: all iterates, exact stabilization, and attained
lower/upper subindices. The exact spectrum is included, stronger than just endpoints. -/
theorem problem322 (r : ℕ) :
    differences (squareTail r) 0 = squareTail r ∧
    differences (squareTail r) 1 = squareDif r ∧
    (∀ n ≥ 2, differences (squareTail r) n = Set.univ) ∧
    DifferenceLength (squareTail r) 2 ∧
    spectrum (squareTail r) = {c : Cardinal | c=((2*r+2:ℕ):Cardinal) ∨ (1≤r ∧ c=((2*r+1:ℕ):Cardinal))} ∧
    IsLeast (spectrum (squareTail r)) (if r=0 then 2 else ((2*r+1:ℕ):Cardinal)) ∧
    IsGreatest (spectrum (squareTail r)) ((2*r+2:ℕ):Cardinal) ∧
    sInf (spectrum (squareTail r)) = (if r=0 then 2 else ((2*r+1:ℕ):Cardinal)) ∧
    sSup (spectrum (squareTail r)) = ((2*r+2:ℕ):Cardinal) := by
  obtain ⟨h0,h1,h2⟩ := squareTail_differences r
  exact ⟨h0,h1,h2,squareTail_length r,squareTail_spectrum r,
    (squareTail_subindices r).1,(squareTail_subindices r).2,
    (squareTail_subindices_inf_sup r).1,(squareTail_subindices_inf_sup r).2⟩

#print axioms problem322
end Subfactors
