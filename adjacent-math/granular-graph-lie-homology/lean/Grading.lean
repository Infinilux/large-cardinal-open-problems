import MixedElimination

namespace Granular

attribute [local instance] Classical.propDecidable

def onesOn {n : Nat} (s : Bits n) : List (Fin n) → Nat
  | [] => 0
  | i::L => bitNat (s i)+onesOn s L

def edgeDegree {n : Nat} (s : Bits n) : Nat := onesOn s (List.finRange n)

theorem ones_clear_missing {n : Nat} (s : Bits n) (i : Fin n) (L : List (Fin n))
    (h : i∉L) : onesOn (clear s i) L=onesOn s L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h' : a≠i := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    simp only [onesOn,clear_other s h',ih (fun e => h (List.mem_cons.mpr (Or.inr e)))]

theorem ones_clear_present {n : Nat} (s : Bits n) (i : Fin n) (L : List (Fin n))
    (hL : L.Nodup) (hm : i∈L) (hi : s i=true) :
    onesOn s L=onesOn (clear s i) L+1 := by
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    obtain ⟨ha,hL'⟩ := List.nodup_cons.mp hL
    rcases List.mem_cons.mp hm with he | hm
    · subst a
      rw [onesOn,onesOn,clear_same,ones_clear_missing s i L ha]
      simp [hi,bitNat]
      omega
    · have hne : a≠i := fun he => ha (he.symm ▸ hm)
      simp only [onesOn,clear_other s hne,ih hL' hm]
      omega

theorem degree_clear {n : Nat} (s : Bits n) (i : Fin n) (hi : s i=true) :
    edgeDegree s=edgeDegree (clear s i)+1 :=
  ones_clear_present s i _ (List.nodup_finRange n) (List.mem_finRange i) hi

theorem degree_raise {n : Nat} (s : Bits n) (i : Fin n) (hi : s i=false) :
    edgeDegree (setBit s i true)=edgeDegree s+1 := by
  have he := degree_clear (setBit s i true) i (set_same s i true)
  rwa [clear_set_true s hi] at he

def Supported {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x : ModuleVec K (Bits n)) : Prop := ∀ s, ¬P s → x s=0

def Homogeneous {K : Type} [Coeff K] {n : Nat} (d : Nat)
    (x : ModuleVec K (Bits n)) : Prop := ∀ s, edgeDegree s≠d → x s=0

theorem supported_sub {K : Type} [Coeff K] {n : Nat} {P : Bits n → Prop}
    {x y : ModuleVec K (Bits n)} (hx : Supported P x) (hy : Supported P y) :
    Supported P (vsub x y) := by
  intro s hs; unfold vsub; rw [hx s hs,hy s hs,Coeff.minus_self]

theorem d_supported {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop)
    (x : ModuleVec K (Bits n)) : Supported P (cubeD P x) := by
  intro s hs
  unfold cubeD
  rw [sumK_congr (g := fun _ => (0:K)) _ (fun i _ => by unfold term; simp [hs]),sumK_zero]

theorem d_homogeneous {K : Type} [Coeff K] {n d : Nat} (P : Bits n → Prop)
    {x : ModuleVec K (Bits n)} (hx : Homogeneous d x) :
    Homogeneous (d+1) (cubeD P x) := by
  intro s hs
  unfold cubeD
  rw [sumK_congr (g := fun _ => (0:K)) _]
  · exact sumK_zero _
  · intro i _
    unfold term
    split
    · rename_i hi
      have hd := degree_clear s i hi.2.1
      rw [hx _ (by omega),sign_zero]
    · rfl

theorem h_supported {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (x : ModuleVec K (Bits (m+3))) :
    Supported (WeightValid (mixedConstraints m R)) (mixedH m R x) := by
  intro s hs; simp [mixedH,hs]

theorem h_rank {K : Type} [Coeff K] {m d : Nat} (R : List (Constraint (m+3)))
    {x : ModuleVec K (Bits (m+3))} (hx : Homogeneous d x) :
    ∀ s, edgeDegree s+1≠d → mixedH m R x s=0 := by
  intro s hs
  unfold mixedH
  split
  · rename_i he
    have h := degree_raise s (middleBit m) he.1.2.1
    exact hx _ (by omega)
  · rfl

theorem project_supported {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : Supported (WeightValid (mixedConstraints m R)) x) :
    Supported (WeightValid (mixedConstraints m R)) ((mixedCancellation m R hR).proj x) := by
  change Supported _ (vsub (vsub x (cubeD _ (mixedH m R x))) (mixedH m R (cubeD _ x)))
  exact supported_sub (supported_sub hx (d_supported _ _)) (h_supported _ _ _)

theorem project_homogeneous {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {d : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : Homogeneous d x) :
    Homogeneous d ((mixedCancellation m R hR).proj x) := by
  intro s hs
  have h1 : cubeD (WeightValid (mixedConstraints m R)) (mixedH m R x) s=0 := by
    unfold cubeD
    rw [sumK_congr (g := fun _ => (0:K)) _]
    · exact sumK_zero _
    · intro i hi
      unfold term
      split
      · rename_i h
        have he := degree_clear s i h.2.1
        rw [h_rank R hx _ (by omega),sign_zero]
      · rfl
  have h2 : mixedH m R (cubeD (WeightValid (mixedConstraints m R)) x) s=0 :=
    h_rank R (d_homogeneous _ hx) _ (by omega)
  change Coeff.minus (Coeff.minus (x s) (cubeD _ (mixedH m R x) s)) (mixedH m R (cubeD _ x) s)=0
  rw [hx s hs,h1,h2,Coeff.minus_self,Coeff.minus_self]

theorem graded_representative {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {d : Nat} {x : ModuleVec K (Bits (m+3))}
    (hx : Supported (WeightValid (mixedConstraints m R)) x) (hg : Homogeneous d x)
    (hc : cubeD (WeightValid (mixedConstraints m R)) x=vzero) :
    ∃ y, Supported (WeightValid (mixedConstraints m R)) y ∧ Homogeneous d y ∧
      (mixedCancellation m R hR).Reduced y ∧ cubeD (WeightValid (mixedConstraints m R)) y=vzero ∧
      ∃ z, Supported (WeightValid (mixedConstraints m R)) z ∧
        (∀ s, edgeDegree s+1≠d → z s=0) ∧ vsub x y=cubeD (WeightValid (mixedConstraints m R)) z := by
  let C : ContractPair K (Bits (m+3)) (cubeDiff _ (weight_convex (mixedConstraints m R))) :=
    mixedCancellation m R hR
  refine ⟨C.proj x,project_supported m R hR hx,project_homogeneous m R hR hg,
    C.proj_reduced x,C.proj_cycle hc,mixedH m R x,h_supported _ _ _,h_rank R hg,?_⟩
  change vsub x (vsub (vsub x (cubeD _ (mixedH m R x))) (mixedH m R (cubeD _ x))) = cubeD _ (mixedH m R x)
  rw [hc]
  have he : mixedH m R (vzero : ModuleVec K (Bits (m+3)))=vzero := (mixedHLinear m R).mapZero
  rw [he]
  funext s
  simp only [vsub,vzero,Coeff.minus_zero,Coeff.minus_minus_cancel]

#print axioms graded_representative
end Granular
