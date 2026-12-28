import CubeGameRecursion
import Mathlib.Data.Set.Card

namespace CubeGames
open Set Function Cardinal
open scoped Cardinal
noncomputable section
attribute [local instance] Classical.decEq

def diffCoords {I : Type*} (a b : I→Bool) : Set I := {i | a i≠b i}

def finiteFlipSetoid (I : Type*) : Setoid (I→Bool) where
  r a b := (diffCoords a b).Finite
  iseqv := ⟨fun a => by simp [diffCoords],fun {a b} h => by
    apply h.subset
    intro i hi
    exact Ne.symm hi,
    fun {a b c} h₁ h₂ => by
      apply (h₁.union h₂).subset
      intro i hi
      change a i ≠ c i at hi
      by_cases he : a i=b i
      · exact Or.inr (fun h => hi (he.trans h))
      · exact Or.inl he⟩

def representative {I : Type*} (x : I→Bool) : I→Bool :=
  Quotient.out (Quotient.mk (finiteFlipSetoid I) x)

lemma representative_finite {I : Type*} (x : I→Bool) :
    (diffCoords x (representative x)).Finite := by
  exact (finiteFlipSetoid I).symm
    (Quotient.exact (Quotient.out_eq (Quotient.mk (finiteFlipSetoid I) x)))

def flip {I : Type*} (i : I) (x : I→Bool) : I→Bool :=
  fun j => if j=i then !(x j) else x j

lemma flip_self {I : Type*} (i : I) (x : I→Bool) : flip i x i = !(x i) := by
  simp [flip]

lemma flip_of_ne {I : Type*} {i j : I} (h : j≠i) (x : I→Bool) :
    flip i x j = x j := by
  simp [flip,h]

lemma flip_ne {I : Type*} (i : I) (x : I→Bool) : flip i x≠x := by
  intro h
  have h' := congrFun h i
  rw [flip_self,Bool.not_eq_self] at h'
  exact h'

lemma flip_finite {I : Type*} (i : I) (x : I→Bool) :
    (diffCoords x (flip i x)).Finite := by
  apply (finite_singleton i).subset
  intro j hj
  by_contra h
  exact hj (flip_of_ne h x).symm

lemma flip_representative {I : Type*} (i : I) (x : I→Bool) :
    representative (flip i x)=representative x := by
  unfold representative
  have h : Quotient.mk (finiteFlipSetoid I) x =
      Quotient.mk (finiteFlipSetoid I) (flip i x) :=
    Quotient.sound (flip_finite i x)
  rw [← h]

/-- A single target independent of the Seeker strategy. It uses parity
relative to a chosen representative of each finite-flip class. -/
def parityTarget (I : Type*) : Set (I→Bool) :=
  {x | (diffCoords x (representative x)).ncard % 2=0}

lemma flip_target {I : Type*} (i : I) (x : I→Bool) :
    flip i x ∈ parityTarget I ↔ x∉parityTarget I := by
  classical
  change (diffCoords (flip i x) (representative (flip i x))).ncard % 2=0 ↔
    ¬((diffCoords x (representative x)).ncard % 2=0)
  rw [flip_representative]
  let A := diffCoords x (representative x)
  let B := diffCoords (flip i x) (representative x)
  have hA : A.Finite := representative_finite x
  have hB : B.Finite := by
    change (diffCoords (flip i x) (representative x)).Finite
    rw [← flip_representative i x]
    exact representative_finite (flip i x)
  change B.ncard % 2=0 ↔ ¬(A.ncard % 2=0)
  by_cases h : i∈A
  · have he : B=A\{i} := by
      ext j
      by_cases hj : j=i
      · subst j
        change flip i x i ≠ representative x i ↔ i∈A∧i∉{i}
        simp only [flip_self,mem_singleton_iff,not_true_eq_false,and_false,iff_false,not_not]
        exact Bool.not_eq_iff.2 h
      · change flip i x j ≠ representative x j ↔ j∈A∧j∉{i}
        simp only [flip_of_ne hj,mem_singleton_iff,hj,not_false_eq_true,and_true]
        rfl
    rw [he]
    have hc := ncard_sdiff_singleton_add_one h hA
    omega
  · have he : B=insert i A := by
      ext j
      by_cases hj : j=i
      · subst j
        change flip i x i ≠ representative x i ↔ i∈insert i A
        simp only [mem_insert_iff,true_or,iff_true,flip_self]
        exact fun he => h (Bool.not_eq_iff.1 he)
      · change flip i x j ≠ representative x j ↔ j∈insert i A
        simp only [flip_of_ne hj,mem_insert_iff,hj,false_or]
        rfl
    rw [he,ncard_insert_of_notMem h hA]
    omega

universe u v
variable {X : Type u} {I J : Type v} [TopologicalSpace X] [CompactSpace X]
  [LinearOrder J] [WellFoundedLT J]

/-- Every actual well-ordered game of length having cardinality below
continuum admits a mixed terminal outcome for this fixed target. -/
theorem cube_lower {q : X→(I→Bool)} (hq : Continuous q) (hqs : Surjective q)
    (hI : #I=𝔠) (hJ : #J<𝔠) (σ : Strategy X J) :
    ¬ WinsMembership σ (q ⁻¹' parityTarget I) := by
  have : Nonempty X := ⟨(hqs fun _=>false).choose⟩
  obtain ⟨x,hx⟩ := terminal_nonempty hq σ
  obtain ⟨i,hi⟩ := unlocked (fun j => (run q σ j).locks) hI hJ
  have hz : ∀ j, q x∈cylinder (run q σ j).locks (run q σ j).values := by
    intro j
    have hx' : q x ∈ q '' (run q σ j).carrier := ⟨x,mem_iInter.1 hx j,rfl⟩
    rw [(run_good hq σ j).2.2.2.2] at hx'
    exact hx'.2
  have hz' : ∀ j, flip i (q x)∈cylinder (run q σ j).locks (run q σ j).values := by
    intro j k hk
    have hki : k≠i := fun he => hi j (he ▸ hk)
    rw [flip_of_ne hki]
    exact hz j k hk
  obtain ⟨y,hy,hye⟩ := terminal_image_of_locks hq hqs σ hz'
  have hxout := terminal_outcome hq σ hx
  have hyout := terminal_outcome hq σ hy
  intro hw
  rcases hw (fun j => (run q σ j).answer) with hyes | hno
  · have hxT : q x∈parityTarget I := hyes hxout
    have hyT : q y∈parityTarget I := hyes hyout
    rw [hye,flip_target] at hyT
    exact hyT hxT
  · have hxT : q x∉parityTarget I := hno hxout
    have hyT : q y∉parityTarget I := hno hyout
    rw [hye] at hyT
    exact hyT ((flip_target i (q x)).2 hxT)

omit [CompactSpace X] [WellFoundedLT J] in
lemma separation_wins_membership (σ : Strategy X J) (h : WinsSeparation σ)
    (Y : Set X) : WinsMembership σ Y := by
  intro r
  by_cases hyes : outcome σ r ⊆ Y
  · exact Or.inl hyes
  · rw [Set.not_subset] at hyes
    obtain ⟨x,hx,hxY⟩ := hyes
    exact Or.inr (fun y hy => (h r hy hx).symm ▸ hxY)

theorem cube_lower_separation {q : X→(I→Bool)} (hq : Continuous q) (hqs : Surjective q)
    (hI : #I=𝔠) (hJ : #J<𝔠) (σ : Strategy X J) : ¬ WinsSeparation σ :=
  fun h => cube_lower hq hqs hI hJ σ (separation_wins_membership σ h _)

end
end CubeGames
