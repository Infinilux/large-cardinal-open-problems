import WeightCube

namespace Granular

attribute [local instance] Classical.propDecidable

def firstBit (m : Nat) : Fin (m+3) := ⟨0,by omega⟩
def middleBit (m : Nat) : Fin (m+3) := ⟨1,by omega⟩
def thirdBit (m : Nat) : Fin (m+3) := ⟨2,by omega⟩

def patL {m : Nat} (s : Bits (m+3)) : Prop :=
  s (firstBit m)=false ∧ s (middleBit m)=false ∧ s (thirdBit m)=true

def patU {m : Nat} (s : Bits (m+3)) : Prop :=
  s (firstBit m)=false ∧ s (middleBit m)=true ∧ s (thirdBit m)=true

def patB {m : Nat} (s : Bits (m+3)) : Prop :=
  s (firstBit m)=false ∧ s (middleBit m)=true ∧ s (thirdBit m)=false

def patA {m : Nat} (s : Bits (m+3)) : Prop :=
  s (firstBit m)=true ∧ s (middleBit m)=false ∧ s (thirdBit m)=true

def mixedConstraints (m : Nat) (R : List (Constraint (m+3))) : List (Constraint (m+3)) :=
  ⟨firstBit m,middleBit m,1⟩::⟨middleBit m,thirdBit m,2⟩::R

def OutsideMiddle (m : Nat) (R : List (Constraint (m+3))) : Prop :=
  ∀ c∈R, c.a≠middleBit m ∧ c.b≠middleBit m

theorem first_ne_middle (m : Nat) : firstBit m≠middleBit m := by
  intro h; have hh := congrArg Fin.val h; change 0=1 at hh; omega

theorem third_ne_middle (m : Nat) : thirdBit m≠middleBit m := by
  intro h; have hh := congrArg Fin.val h; change 2=1 at hh; omega

theorem local_patterns (m : Nat) (R : List (Constraint (m+3))) (s : Bits (m+3))
    (h : WeightValid (mixedConstraints m R) s) : patL s ∨ patU s ∨ patB s ∨ patA s := by
  have h1 := (admissible_one _ _ _).mp (h ⟨firstBit m,middleBit m,1⟩ (by simp [mixedConstraints]))
  have h2 := (admissible_two _ _ _).mp (h ⟨middleBit m,thirdBit m,2⟩ (by simp [mixedConstraints]))
  unfold patL patU patB patA
  cases ha : s (firstBit m) <;> cases hb : s (middleBit m) <;> cases hc : s (thirdBit m) <;>
    simp_all

theorem mixed_raise_valid (m : Nat) (R : List (Constraint (m+3))) (hR : OutsideMiddle m R)
    {s : Bits (m+3)} (hL : patL s) (h : WeightValid (mixedConstraints m R) s) :
    WeightValid (mixedConstraints m R) (setBit s (middleBit m) true) := by
  intro c hc
  rcases List.mem_cons.mp hc with he | hc
  · subst c
    apply (admissible_one _ _ _).mpr
    rw [set_other _ (first_ne_middle m),set_same,hL.1]
    simp
  rcases List.mem_cons.mp hc with he | hc
  · subst c
    apply (admissible_two _ _ _).mpr
    rw [set_same]
    simp
  · have hh := hR c hc
    have h' := h c (by simp [mixedConstraints,hc])
    unfold Admissible incident at *
    simpa only [set_other s hh.1,set_other s hh.2] using h'

theorem countBeforeOn_zero {n : Nat} (s : Bits n) (j : Fin n) (L : List (Fin n))
    (h : ∀ i∈L, i<j → s i=false) : countBeforeOn s j L=0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [countBeforeOn,ih (fun i hi => h i (by simp [hi]))]
    by_cases ha : a<j
    · rw [h a (by simp) ha]
      simp
    · simp [ha]

theorem before_middle_zero {m : Nat} (s : Bits (m+3)) (h : s (firstBit m)=false) :
    beforeCount s (middleBit m)=0 := by
  apply countBeforeOn_zero
  intro i hi hlt
  have he : i=firstBit m := by
    apply Fin.ext
    change i.val<1 at hlt
    change i.val=0
    omega
  rw [he,h]

theorem sumK_single {K X : Type} [Coeff K] [DecidableEq X] (L : List X) (f : X → K)
    (hL : L.Nodup) {a : X} (ha : a∈L)
    (h : ∀ b∈L, b≠a → f b=0) : sumK f L=f a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    obtain ⟨hb,hL'⟩ := List.nodup_cons.mp hL
    rcases List.mem_cons.mp ha with rfl | ha
    · have hh : sumK f L=0 := by
        rw [sumK_congr (f := f) (g := fun _ => (0:K)) L
          (fun x hx => h x (by simp [hx]) (fun he => hb (he ▸ hx))),sumK_zero]
      rw [sumK,hh,Coeff.add_zero]
    · have he : b≠a := fun h' => hb (h'.symm ▸ ha)
      rw [sumK,h b (by simp) he,Coeff.zeroAdd,ih hL' ha (fun x hx => h x (by simp [hx]))]

noncomputable def mixedH {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (x : ModuleVec K (Bits (m+3))) : ModuleVec K (Bits (m+3)) :=
  fun s => if patL s ∧ WeightValid (mixedConstraints m R) s then
    x (setBit s (middleBit m) true) else 0

noncomputable def mixedHLinear {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3))) :
    MapLin K (Bits (m+3)) (Bits (m+3)) where
  toFun := mixedH m R
  mapZero := by
    funext s; unfold mixedH; split <;> rfl
  mapSub := by
    intro x y
    funext s
    by_cases h : patL s ∧ WeightValid (mixedConstraints m R) s
    · simp [mixedH,vsub,h]
    · simp [mixedH,vsub,h,Coeff.minus_self]

theorem mixed_h_square {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (x : ModuleVec K (Bits (m+3))) : mixedH m R (mixedH m R x)=vzero := by
  funext s
  unfold mixedH
  split
  · have hh : ¬patL (setBit s (middleBit m) true) := by
      intro h; have he := h.2.1; rw [set_same] at he; contradiction
    simp [hh,vzero]
  · rfl

-- The unit pivot L→U of the actual signed cube is not merely a
-- matrix hypothesis: H D H=H follows from the unique removable bit.
theorem mixed_hdh {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) (x : ModuleVec K (Bits (m+3))) :
    mixedH m R (cubeD (WeightValid (mixedConstraints m R)) (mixedH m R x))=mixedH m R x := by
  funext s
  unfold mixedH
  split
  · rename_i hs
    let u := setBit s (middleBit m) true
    change cubeD (WeightValid (mixedConstraints m R)) (mixedH m R x) u=x u
    have hu : WeightValid (mixedConstraints m R) u := mixed_raise_valid m R hR hs.1 hs.2
    have hclear : clear u (middleBit m)=s := clear_set_true s hs.1.2.1
    have hu1 : u (firstBit m)=false := by change setBit s (middleBit m) true (firstBit m)=false; rw [set_other s (first_ne_middle m) true,hs.1.1]
    unfold cubeD
    rw [sumK_single _ _ (List.nodup_finRange _) (List.mem_finRange (middleBit m))]
    · unfold term
      have hu2 : u (middleBit m)=true := set_same s _ _
      rw [ite_eq_left ⟨hu,hu2,by rw [hclear]; exact hs.2⟩,hclear,before_middle_zero u hu1]
      simp only [signAct,Nat.zero_mod,ite_true,mixedH,ite_eq_left hs]
      rfl
    · intro j hj hne
      unfold term
      split
      · have hn : ¬patL (clear u j) := by
          intro h
          have he := h.2.1
          rw [clear_other u (Ne.symm hne)] at he
          change setBit s (middleBit m) true (middleBit m)=false at he
          rw [set_same] at he
          contradiction
        simp [mixedH,hn,sign_zero]
      · rfl
  · rfl

noncomputable def mixedCancellation {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) :
    ContractPair K (Bits (m+3)) (cubeDiff (WeightValid (mixedConstraints m R)) (weight_convex _)) where
  h := mixedHLinear m R
  hSquare := mixed_h_square m R
  hdh := mixed_hdh m R hR

#print axioms mixed_hdh
#print axioms mixedCancellation
end Granular
