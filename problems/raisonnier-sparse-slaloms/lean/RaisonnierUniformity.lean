import EvasionBinaryCoding
set_option autoImplicit false
namespace Raisonnier
open Set Cardinal

theorem whole_product_not_predictable {h : ℕ → ℕ} (hh : ValidAlphabet h) :
    ¬ Predictable (Set.univ : Set (DigitSeq h)) := by
  classical
  rintro ⟨D,hD,p,hp⟩
  let z (i : ℕ) : Fin (h i) := ⟨0,by have := hh i; omega⟩
  let o (i : ℕ) : Fin (h i) := ⟨1,by have := hh i; omega⟩
  have hne (i : ℕ) : z i ≠ o i := by
    intro e
    have he : (z i).val = (o i).val := congrArg Fin.val e
    change 0 = 1 at he
    omega
  let r (i : ℕ) (g : ∀ j : ℕ, j < i → Fin (h j)) : Fin (h i) :=
    if p i (fun j => g j j.isLt) = z i then o i else z i
  let x (i : ℕ) : Fin (h i) := Nat.strongRecOn i r
  have hx (i : ℕ) :
      x i = if p i (hist i x) = z i then o i else z i := Nat.strongRecOn_eq r i
  obtain ⟨N,hN⟩ := hp x (Set.mem_univ _)
  obtain ⟨i,hi,hiD⟩ := (infinite_nat_iff D).mp hD N
  have he := hN i hiD hi
  have hf := hx i
  rw [he] at hf
  by_cases hz : x i = z i
  · simp only [hz,ite_true] at hf
    exact hne i hf
  · simp only [hz,ite_false] at hf

def evasionCards (h : ℕ → ℕ) : Set Cardinal :=
  {κ | ∃ F : Set (DigitSeq h), ¬ Predictable F ∧ #F = κ}

noncomputable def evasion (h : ℕ → ℕ) : Cardinal := sInf (evasionCards h)

def allEvasionCards : Set Cardinal :=
  {κ | ∃ h : ℕ → ℕ, ValidAlphabet h ∧ κ ∈ evasionCards h}

/-- Brendle's unbounded evasion number, the minimum of the e_h
over all sequences of finite alphabets of size at least two. -/
noncomputable def evasionUnbounded : Cardinal :=
  sInf {κ | ∃ h : ℕ → ℕ, ValidAlphabet h ∧ evasion h = κ}

def raisonnierCards : Set Cardinal :=
  {κ | ∃ X : Set Cantor, ¬ FilterUnbounded (raisFilter X) ∧ #X = κ}

/-- Uniformity of the ideal R_u, exactly the minimum size of a nonmember. -/
noncomputable def nonRaisonnier : Cardinal := sInf raisonnierCards

theorem evasionCards_nonempty {h : ℕ → ℕ} (hh : ValidAlphabet h) :
    (evasionCards h).Nonempty :=
  ⟨_,Set.univ,whole_product_not_predictable hh,rfl⟩

theorem evasion_mem {h : ℕ → ℕ} (hh : ValidAlphabet h) :
    evasion h ∈ evasionCards h := csInf_mem (evasionCards_nonempty hh)

theorem allEvasionCards_nonempty : allEvasionCards.Nonempty :=
  ⟨_,fun _ => 2,fun _ => le_rfl,evasion_mem (fun _ => le_rfl)⟩

theorem evasionUnbounded_eq_sInf :
    evasionUnbounded = sInf allEvasionCards := by
  apply le_antisymm
  · apply le_csInf allEvasionCards_nonempty
    intro κ hκ
    obtain ⟨h,hh,hκ⟩ := hκ
    exact (csInf_le' (show evasion h ∈ {κ | ∃ h : ℕ → ℕ,
      ValidAlphabet h ∧ evasion h = κ} from ⟨h,hh,rfl⟩)).trans (csInf_le' hκ)
  · apply le_csInf
    · exact ⟨_,fun _ => 2,fun _ => le_rfl,rfl⟩
    · rintro κ ⟨h,hh,rfl⟩
      exact csInf_le' (show evasion h ∈ allEvasionCards from ⟨h,hh,evasion_mem hh⟩)

theorem raisonnierCards_nonempty : raisonnierCards.Nonempty := by
  obtain ⟨h,hh,F,hF,_⟩ :
      ∃ h : ℕ → ℕ, ValidAlphabet h ∧ ∃ F : Set (DigitSeq h),
        ¬ Predictable F ∧ #F = #F := by
    exact ⟨fun _ => 2,fun _ => le_rfl,Set.univ,
      whole_product_not_predictable (fun _ => le_rfl),rfl⟩
  obtain ⟨X,hX,_⟩ := upper_evasion hh F hF
  exact ⟨_,X,mt (rUnbounded_iff_actual X).mpr hX,rfl⟩

/-- The precise uniformity part of Dialiatsis–Khomskii Question 8.1(b).
This does not assert formulas for additivity, covering, or cofinality. -/
theorem question81b_uniformity : nonRaisonnier = evasionUnbounded := by
  rw [evasionUnbounded_eq_sInf]
  apply le_antisymm
  · apply le_csInf allEvasionCards_nonempty
    rintro κ ⟨h,hh,F,hF,rfl⟩
    obtain ⟨X,hX,hcard⟩ := upper_evasion hh F hF
    exact (csInf_le' (show #X ∈ raisonnierCards from
      ⟨X,mt (rUnbounded_iff_actual X).mpr hX,rfl⟩)).trans hcard
  · apply le_csInf raisonnierCards_nonempty
    rintro κ ⟨X,hX,rfl⟩
    obtain ⟨h,hh,F,hF,hcard⟩ := lower_evasion X (mt (rUnbounded_iff_actual X).mp hX)
    exact (csInf_le' (show #F ∈ allEvasionCards from ⟨h,hh,F,hF,rfl⟩)).trans hcard

theorem nonRaisonnier_attained : nonRaisonnier ∈ raisonnierCards :=
  csInf_mem raisonnierCards_nonempty

theorem evasionUnbounded_attained : evasionUnbounded ∈ allEvasionCards := by
  rw [evasionUnbounded_eq_sInf]; exact csInf_mem allEvasionCards_nonempty

end Raisonnier

#print axioms Raisonnier.question81b_uniformity
#print axioms Raisonnier.nonRaisonnier_attained
#print axioms Raisonnier.evasionUnbounded_attained
