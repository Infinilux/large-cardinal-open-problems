import SquareTailPackings

/-! Saturation of the residue classes and the two possible subfactor sizes. -/
namespace Subfactors
open Set

theorem one_parity_size {r : ℕ} {B : Set ℤ} (h : Subfactor (squareTail r) B)
    (hpar : ∃ x ∈ B, ∀ b ∈ B, b%2=x%2) :
    B.Finite ∧ B.ncard=2*r+2 := by
  obtain ⟨x,hx,hp⟩ := hpar
  obtain ⟨hD,hM⟩ := (squareMaximal_iff r B).mp h
  have hy : ∃ y ∈ B, y%4=(x+2)%4 := by
    by_contra hn
    push Not at hn
    have hmem := hM (x+2) (by
      intro b hb
      have hp' := hp b hb
      have h4 := hn b hb
      constructor <;> omega)
    exact hn (x+2) hmem rfl
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨l,hl,he⟩ := single_residue_full h hx hp
  obtain ⟨l',hl',he'⟩ := single_residue_full h hy (by
    intro b hb; have hb' := hp b hb; omega)
  let C := residueClass B 4 x
  let C' := residueClass B 4 y
  have hdis : Disjoint C C' := by
    apply Set.disjoint_left.mpr
    rintro z ⟨_,h1⟩ ⟨_,h2⟩
    omega
  have hB : B = C ∪ C' := by
    ext b
    constructor
    · intro hb
      have hpb := hp b hb
      have he4 : b%4=x%4 ∨ b%4=y%4 := by omega
      rcases he4 with h4|h4
      · exact Or.inl ⟨hb,h4⟩
      · exact Or.inr ⟨hb,h4⟩
    · rintro (⟨hb,_⟩|⟨hb,_⟩) <;> exact hb
  have hC : C.Finite := by
    change (residueClass B 4 x).Finite
    rw [he]; exact progression_finite _ _ _
  have hC' : C'.Finite := by
    change (residueClass B 4 y).Finite
    rw [he']; exact progression_finite _ _ _
  refine ⟨by rw [hB]; exact hC.union hC',?_⟩
  rw [hB, Set.ncard_union_eq hdis hC hC']
  change (residueClass B 4 x).ncard + (residueClass B 4 y).ncard = _
  rw [he,he',progression_ncard (by decide),progression_ncard (by decide)]
  omega

theorem parity_interval_full {r : ℕ} {B : Set ℤ}
    (h : Subfactor (squareTail r) B) (hr : 1 ≤ r)
    {p : ℤ} {o₀ o₁ : ℤ}
    (ho0 : o₀ ∈ residueClass B 2 (p+1)) (ho1 : o₁ ∈ residueClass B 2 (p+1))
    (hoxt : ∀ o ∈ residueClass B 2 (p+1), o₀ ≤ o ∧ o ≤ o₁) :
    residueClass B 2 p =
      {z | z%2=p%2 ∧ o₁-(2*r-1:ℤ) ≤ z ∧ z ≤ o₀+(2*r-1:ℤ)} := by
  obtain ⟨hD,hM⟩ := (squareMaximal_iff r B).mp h
  let a : ℤ := 2*r-1
  have ha : 0 < a := by dsimp [a]; omega
  have hcross : ∀ e ∈ residueClass B 2 p, ∀ o ∈ residueClass B 2 (p+1),
      |e-o| ≤ a := by
    rintro e ⟨he,hp⟩ o ⟨ho,hp'⟩
    exact (hD e he o ho).2 (by omega)
  ext z
  constructor
  · intro hz
    have h1 := abs_le.mp (hcross z hz o₁ ho1)
    have h2 := abs_le.mp (hcross z hz o₀ ho0)
    exact ⟨hz.2,by dsimp [a] at *; omega,by dsimp [a] at *; omega⟩
  · rintro ⟨hz,hlo,hhi⟩
    refine ⟨hM z ?_,hz⟩
    intro b hb
    by_cases hbp : b%2=p%2
    · have hbE : b ∈ residueClass B 2 p := ⟨hb,hbp⟩
      have h1 := abs_le.mp (hcross b hbE o₁ ho1)
      have h2 := abs_le.mp (hcross b hbE o₀ ho0)
      have ho : o₀ ≤ o₁ := (hoxt o₀ ho0).2
      constructor
      · intro _
        apply abs_le.mpr
        dsimp [a] at *
        omega
      · omega
    · have hbo : b ∈ residueClass B 2 (p+1) := ⟨hb,by omega⟩
      have hh := hoxt b hbo
      constructor
      · omega
      · intro _
        exact abs_le.mpr ⟨by dsimp [a] at *;omega,by dsimp [a] at *;omega⟩

theorem both_parity_size {r : ℕ} {B : Set ℤ} (h : Subfactor (squareTail r) B)
    (he : (residueClass B 2 0).Nonempty) (ho : (residueClass B 2 1).Nonempty) :
    1 ≤ r ∧ B.Finite ∧ B.ncard=2*r+1 := by
  obtain ⟨hD,hM⟩ := (squareMaximal_iff r B).mp h
  let E := residueClass B 2 0
  let O := residueClass B 2 1
  obtain ⟨e,he⟩ := he
  obtain ⟨o,ho⟩ := ho
  let a : ℤ := 2*r-1
  have hcross : ∀ e ∈ E, ∀ o ∈ O, |e-o| ≤ a := by
    rintro e ⟨he,hme⟩ o ⟨ho,hmo⟩
    exact (hD e he o ho).2 (by omega)
  have hr : 1 ≤ r := by
    have hle := hcross e he o ho
    have hnon := abs_nonneg (e-o)
    dsimp [a] at *
    omega
  have hfE : E.Finite := (Set.finite_Icc (o-a) (o+a)).subset (by
    intro z hz
    exact ⟨by have := (abs_le.mp (hcross z hz o ho)).1;omega,
      by have := (abs_le.mp (hcross z hz o ho)).2;omega⟩)
  have hfO : O.Finite := (Set.finite_Icc (e-a) (e+a)).subset (by
    intro z hz
    exact ⟨by have := (abs_le.mp (hcross e he z hz)).2;omega,
      by have := (abs_le.mp (hcross e he z hz)).1;omega⟩)
  obtain ⟨em,eM,hem,heM,hext⟩ := finite_extrema E hfE ⟨e,he⟩
  obtain ⟨om,oM,hom,hoM,hoxt⟩ := finite_extrema O hfO ⟨o,ho⟩
  have hEeq : E = {z | z%2=0 ∧ oM-a ≤ z ∧ z ≤ om+a} := by
    exact parity_interval_full (p:=0) h hr hom hoM hoxt
  have ho2 : residueClass B 2 (1+1) = E := by
    ext z; simp [residueClass,E]
  have hOeq : O = {z | z%2=1 ∧ eM-a ≤ z ∧ z ≤ em+a} := by
    have hh := parity_interval_full (p:=1) h hr
      (show em ∈ residueClass B 2 (1+1) by rwa [ho2])
      (show eM ∈ residueClass B 2 (1+1) by rwa [ho2])
      (show ∀ z ∈ residueClass B 2 (1+1), em ≤ z ∧ z ≤ eM by rw [ho2]; exact hext)
    exact hh
  have hme : em%2=0 := hem.2
  have hMe : eM%2=0 := heM.2
  have hmo : om%2=1 := hom.2
  have hMo : oM%2=1 := hoM.2
  have hElo : em=oM-a := by
    have h1 : oM-a ≤ em := by
      have hz := hem; rw [hEeq] at hz; exact hz.2.1
    have h2 : em ≤ om+a := by
      have hz := hem; rw [hEeq] at hz; exact hz.2.2
    have hz : oM-a ∈ E := by
      rw [hEeq]
      refine ⟨?_,le_rfl,?_⟩ <;> dsimp [a] at * <;> omega
    exact le_antisymm (hext _ hz).1 h1
  have hEhi : eM=om+a := by
    have h1 : eM ≤ om+a := by
      have hz := heM; rw [hEeq] at hz; exact hz.2.2
    have hz : om+a ∈ E := by
      rw [hEeq]
      have h2 : oM-a ≤ em := by
        have hz := hem; rw [hEeq] at hz; exact hz.2.1
      have hemeM := (hext em hem).2
      refine ⟨?_,?_,le_rfl⟩ <;> dsimp [a] at * <;> omega
    exact le_antisymm h1 (hext _ hz).2
  have hOlo : om=eM-a := by omega
  have hOhi : oM=em+a := by omega
  have hEprog : E = progression 2 em ((eM-em)/2) := by
    ext z
    rw [hEeq,mem_progression2]
    change (z%2=0 ∧ oM-a ≤ z ∧ z ≤ om+a) ↔ _
    omega
  have hOprog : O = progression 2 om ((oM-om)/2) := by
    ext z
    rw [hOeq,mem_progression2]
    change (z%2=1 ∧ eM-a ≤ z ∧ z ≤ em+a) ↔ _
    omega
  have hB : B = E ∪ O := by
    ext z; constructor
    · intro hz
      have hh : z%2=0 ∨ z%2=1 := by omega
      rcases hh with h|h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    · rintro (⟨hz,_⟩|⟨hz,_⟩) <;> exact hz
  have hdis : Disjoint E O := Set.disjoint_left.mpr (by
    rintro z ⟨_,hz⟩ ⟨_,hz'⟩; omega)
  refine ⟨hr, by rw [hB]; exact hfE.union hfO, ?_⟩
  rw [hB,Set.ncard_union_eq hdis hfE hfO,hEprog,hOprog,
    progression_ncard (by decide), progression_ncard (by decide)]
  have hemeM := (hext em hem).2
  have homoM := (hoxt om hom).2
  dsimp [a] at *
  omega

theorem squareSubfactor_sizes {r : ℕ} {B : Set ℤ} (h : Subfactor (squareTail r) B) :
    B.Finite ∧ (B.ncard=2*r+2 ∨ (1 ≤ r ∧ B.ncard=2*r+1)) := by
  by_cases he : (residueClass B 2 0).Nonempty
  · by_cases ho : (residueClass B 2 1).Nonempty
    · obtain ⟨hr,hf,hn⟩ := both_parity_size h he ho
      exact ⟨hf,Or.inr ⟨hr,hn⟩⟩
    · obtain ⟨x,hx,hmx⟩ := he
      have hh := one_parity_size h ⟨x,hx,by
        intro b hb
        by_contra hn
        exact ho ⟨b,hb,by omega⟩⟩
      exact ⟨hh.1,Or.inl hh.2⟩
  · obtain ⟨x,hx⟩ := subfactor_nonempty h
    have hh := one_parity_size h ⟨x,hx,by
      intro b hb
      have h1 : x%2≠0 := fun hm => he ⟨x,hx,hm⟩
      have h2 : b%2≠0 := fun hm => he ⟨b,hb,hm⟩
      omega⟩
    exact ⟨hh.1,Or.inl hh.2⟩

end Subfactors
