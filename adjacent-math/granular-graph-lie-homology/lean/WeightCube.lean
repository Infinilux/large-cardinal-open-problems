import SignedCube

namespace Granular

attribute [local instance] Classical.propDecidable

def bitNat (b : Bool) : Nat := if b then 1 else 0

theorem bitNat_le_one (b : Bool) : bitNat b≤1 := by cases b <;> decide

def setBit {n : Nat} (s : Bits n) (i : Fin n) (v : Bool) : Bits n :=
  fun j => if j=i then v else s j

theorem set_same {n : Nat} (s : Bits n) (i : Fin n) (v : Bool) : setBit s i v i=v := by simp [setBit]
theorem set_other {n : Nat} (s : Bits n) {i j : Fin n} (h : j≠i) (v : Bool) :
    setBit s i v j=s j := by simp [setBit,h]

theorem clear_set_true {n : Nat} (s : Bits n) {i : Fin n} (h : s i=false) :
    clear (setBit s i true) i=s := by
  funext j
  by_cases he : j=i
  · subst j; rw [clear_same,h]
  · rw [clear_other _ he,set_other _ he]

theorem clear_le {n : Nat} (s : Bits n) (i j : Fin n) :
    bitNat (clear s i j)≤bitNat (s j) := by
  by_cases h : j=i
  · subst j; simp [clear_same,bitNat]
  · rw [clear_other s h]; exact Nat.le_refl _

structure Constraint (n : Nat) where
  a : Fin n
  b : Fin n
  weight : Nat

def incident {n : Nat} (c : Constraint n) (s : Bits n) : Nat :=
  bitNat (s c.a)+bitNat (s c.b)

def Admissible {n : Nat} (c : Constraint n) (s : Bits n) : Prop :=
  incident c s≤c.weight ∧ c.weight≤incident c s+1

def WeightValid {n : Nat} (C : List (Constraint n)) (s : Bits n) : Prop :=
  ∀ c∈C, Admissible c s

theorem incident_clear_le {n : Nat} (c : Constraint n) (s : Bits n) (i : Fin n) :
    incident c (clear s i)≤incident c s :=
  Nat.add_le_add (clear_le s i c.a) (clear_le s i c.b)

theorem weight_convex {n : Nat} (C : List (Constraint n)) : CubeConvex (WeightValid C) := by
  intro s i j hne hi hj hs hlow
  have hlow' : WeightValid C (clear (clear s j) i) := clear_swap s i j ▸ hlow
  constructor
  · intro c hc
    obtain ⟨h1,h2⟩ := hs c hc
    obtain ⟨h3,h4⟩ := hlow c hc
    have he1 := incident_clear_le c s i
    have he2 := incident_clear_le c (clear s i) j
    exact ⟨by omega,by omega⟩
  · intro c hc
    obtain ⟨h1,h2⟩ := hs c hc
    obtain ⟨h3,h4⟩ := hlow' c hc
    have he1 := incident_clear_le c s j
    have he2 := incident_clear_le c (clear s j) i
    exact ⟨by omega,by omega⟩

theorem residual_iff {n : Nat} (c : Constraint n) (s : Bits n) :
    Admissible c s ↔ ∃ v : Bool, c.weight=incident c s+bitNat v := by
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := h
    by_cases he : c.weight=incident c s
    · exact ⟨false,by simp [bitNat,he]⟩
    · exact ⟨true,by simp only [bitNat,ite_true]; omega⟩
  · rintro ⟨v,hv⟩
    have h := bitNat_le_one v
    exact ⟨by omega,by omega⟩

theorem residual_unique {n : Nat} (c : Constraint n) (s : Bits n) {u v : Bool}
    (hu : c.weight=incident c s+bitNat u) (hv : c.weight=incident c s+bitNat v) : u=v := by
  cases u <;> cases v <;> simp [bitNat] at hu hv ⊢ <;> omega

def cyclePrev {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val=0 then ⟨n-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by have := i.isLt; omega⟩

def cycleConstraints {n : Nat} (mu : Fin n → Nat) : List (Constraint n) :=
  (List.finRange n).map (fun i => ⟨cyclePrev i,i,mu i⟩)

def cycleWeight {n : Nat} (e v : Bits n) (i : Fin n) : Nat :=
  bitNat (e (cyclePrev i))+bitNat (e i)+bitNat (v i)

theorem cycle_valid_iff {n : Nat} (mu : Fin n → Nat) (e : Bits n) :
    WeightValid (cycleConstraints mu) e ↔ ∃ v : Bits n, ∀ i, cycleWeight e v i=mu i := by
  classical
  constructor
  · intro h
    have he : ∀ i : Fin n, ∃ v : Bool, mu i=bitNat (e (cyclePrev i))+bitNat (e i)+bitNat v := by
      intro i
      have hh := h ⟨cyclePrev i,i,mu i⟩ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
      exact (residual_iff _ _).mp hh
    exact ⟨fun i => Classical.choose (he i),fun i => (Classical.choose_spec (he i)).symm⟩
  · rintro ⟨v,hv⟩ c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact (residual_iff _ _).mpr ⟨v i,(hv i).symm⟩

theorem cycle_vertex_unique {n : Nat} (mu : Fin n → Nat) (e u v : Bits n)
    (hu : ∀ i, cycleWeight e u i=mu i) (hv : ∀ i, cycleWeight e v i=mu i) : u=v := by
  funext i
  exact residual_unique ⟨cyclePrev i,i,mu i⟩ e (hu i).symm (hv i).symm

theorem admissible_one {n : Nat} (a b : Fin n) (s : Bits n) :
    Admissible ⟨a,b,1⟩ s ↔ ¬(s a=true ∧ s b=true) := by
  unfold Admissible incident
  cases ha : s a <;> cases hb : s b <;> simp [bitNat]

theorem admissible_two {n : Nat} (a b : Fin n) (s : Bits n) :
    Admissible ⟨a,b,2⟩ s ↔ ¬(s a=false ∧ s b=false) := by
  unfold Admissible incident
  cases ha : s a <;> cases hb : s b <;> simp [bitNat]

theorem admissible_zero {n : Nat} (a b : Fin n) (s : Bits n) :
    Admissible ⟨a,b,0⟩ s ↔ s a=false ∧ s b=false := by
  unfold Admissible incident
  cases ha : s a <;> cases hb : s b <;> simp [bitNat]

theorem admissible_three {n : Nat} (a b : Fin n) (s : Bits n) :
    Admissible ⟨a,b,3⟩ s ↔ s a=true ∧ s b=true := by
  unfold Admissible incident
  cases ha : s a <;> cases hb : s b <;> simp [bitNat]

noncomputable def cycleDiff {K : Type} [Coeff K] {n : Nat} (mu : Fin n → Nat) : Diff K (Bits n) :=
  cubeDiff (WeightValid (cycleConstraints mu)) (weight_convex _)

#print axioms cycle_valid_iff
#print axioms cycleDiff
end Granular
