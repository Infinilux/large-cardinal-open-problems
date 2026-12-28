import ActualRaisonnierFilter
import Mathlib.SetTheory.Cardinal.Basic
set_option autoImplicit false
namespace Raisonnier
open Set Cardinal

abbrev Seq (α : ℕ → Type) := ∀ i, α i
abbrev History (α : ℕ → Type) (i : ℕ) := ∀ j : Fin i, α j.val

def hist {α : ℕ → Type} (i : ℕ) (x : Seq α) : History α i := fun j => x j

def Predictable {α : ℕ → Type} (F : Set (Seq α)) : Prop :=
  ∃ D : Set ℕ, D.Infinite ∧ ∃ p : ∀ i, History α i → α i,
    ∀ x ∈ F, ∃ N, ∀ i ∈ D, N ≤ i → p i (hist i x) = x i

theorem predictable_equiv {α β : ℕ → Type} (e : ∀ i, α i ≃ β i) (F : Set (Seq α)) :
    Predictable ((fun x i => e i (x i)) '' F) ↔ Predictable F := by
  constructor
  · rintro ⟨D,hD,p,hp⟩
    refine ⟨D,hD,fun i s => (e i).symm (p i (fun j => e j (s j))),?_⟩
    intro x hx
    obtain ⟨N,hN⟩ := hp (fun i => e i (x i)) ⟨x,hx,rfl⟩
    refine ⟨N,fun i hi hNi => ?_⟩
    have hh := hN i hi hNi
    change p i (fun j => e j (x j)) = e i (x i) at hh
    change (e i).symm (p i (fun j => e j (x j))) = x i
    rw [hh, Equiv.symm_apply_apply]
  · rintro ⟨D,hD,p,hp⟩
    refine ⟨D,hD,fun i s => e i (p i (fun j => (e j).symm (s j))),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨N,hN⟩ := hp x hx
    refine ⟨N,fun i hi hNi => ?_⟩
    have hh := hN i hi hNi
    change p i (fun j => x j) = x i at hh
    simpa only [hist,Equiv.symm_apply_apply] using congrArg (e i) hh

def ValidAlphabet (h : ℕ → ℕ) : Prop := ∀ i, 2 ≤ h i
abbrev DigitSeq (h : ℕ → ℕ) := Seq (fun i => Fin (h i))

/-- Real coding by consecutive finite binary blocks. -/
abbrev CoarseDigit (D : Partition) (i : ℕ) := Fin (D.d (i+1) - D.d i) → Bool

def coarseRead (D : Partition) (x : Cantor) : Seq (CoarseDigit D) :=
  fun i j => x (D.d i + j.val)

def coarseHistory (D : Partition) (m : ℕ) (s : Fin (D.d m) → Bool) :
    History (CoarseDigit D) m := fun j v => s ⟨D.d j.val + v.val, by
      have hj := D.strict.monotone (show j.val+1 ≤ m by omega)
      have hv := v.isLt
      have h := D.strict (Nat.lt_succ_self j.val)
      omega⟩

theorem coarseHistory_pref (D : Partition) (m : ℕ) (x : Cantor) :
    coarseHistory D m (pref (D.d m) x) = hist m (coarseRead D x) := rfl

theorem coarseCard (D : Partition) (i : ℕ) :
    2 ≤ Fintype.card (CoarseDigit D i) := by
  have h : D.d i < D.d (i+1) := D.strict (Nat.lt_succ_self i)
  have hh : 1 ≤ D.d (i+1) - D.d i := by omega
  simp only [CoarseDigit,Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) hh)

/-- If the prescribed coarse-block code is predictable, the narrow
slalom captures the family on one common infinite subsequence. -/
theorem prediction_gives_slalom (X : Set Cantor) (d : Partition)
    (k n : ℕ → ℕ) (hk : StrictMono k) (hn : StrictMono n)
    (hk0 : k 0 = 0) (hkn : ∀ m, k m ≤ n m ∧ n m < k (m+1))
    (hwidth : ∀ m, 2^(d.d (k m)) ≤ n m + 1)
    (D : Partition) (hD : ∀ m, D.d m = d.d (k m))
    (hpred : Predictable (coarseRead D '' X)) :
    ∃ A : Set ℕ, A.Infinite ∧ ∃ S : ℕ → Finset Cantor,
      (∀ n, (S n).card ≤ n+1 ∧ ∀ w ∈ S n, Supported d n w) ∧
      ∀ x ∈ X, ∃ N, ∀ n ∈ A, N ≤ n → blockRestr d n x ∈ S n := by
  classical
  -- hk and hk0 witness that the prescribed coarse intervals are a coarsening.
  have _ := hk
  have _ := hk0
  obtain ⟨J,hJ,p,hp⟩ := hpred
  have hsub (m : ℕ) : Block d (n m) ⊆ Block D m := by
    intro i hi
    have hh := block_contain (d := d) (hkn m).1 (hkn m).2 hi
    exact ⟨(hD m).symm ▸ hh.1,(hD (m+1)).symm ▸ hh.2⟩
  let fromWord (m : ℕ) (w : CoarseDigit D m) : Cantor :=
    fun i => if hi : i ∈ Block d (n m) then
      w ⟨i-D.d m,by have ha := (hsub m hi).1; have hb := (hsub m hi).2; omega⟩ else false
  let W (m : ℕ) : Finset Cantor :=
    Finset.univ.image fun s : Fin (D.d m) → Bool =>
      fromWord m (p m (coarseHistory D m s))
  have hwcard (m : ℕ) : (W m).card ≤ n m+1 := by
    have hle : (W m).card ≤ (Finset.univ : Finset (Fin (D.d m) → Bool)).card :=
      Finset.card_image_le
    apply hle.trans
    simpa [Fintype.card_pi,hD m] using hwidth m
  have hwsupp (m : ℕ) : ∀ w ∈ W m, Supported d (n m) w := by
    intro w hw
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
    intro i hi
    simp [fromWord,hi]
  have hhit (m : ℕ) (x : Cantor)
      (hh : p m (hist m (coarseRead D x)) = coarseRead D x m) :
      blockRestr d (n m) x ∈ W m := by
    apply Finset.mem_image.mpr
    refine ⟨pref (D.d m) x, Finset.mem_univ _, ?_⟩
    rw [coarseHistory_pref,hh]
    funext i
    by_cases hi : i ∈ Block d (n m)
    · have hiD := hsub m hi
      simp only [fromWord,hi,dite_true,blockRestr,ite_true,coarseRead]
      congr 1
      exact Nat.add_sub_of_le hiD.1
    · simp [fromWord,blockRestr,hi]
  let A := n '' J
  let S (i : ℕ) : Finset Cantor := if H : ∃ m, n m = i then W H.choose else ∅
  have hS (m : ℕ) : S (n m) = W m := by
    have H : ∃ j, n j = n m := ⟨m,rfl⟩
    simp only [S,H,dite_true]
    rw [hn.injective H.choose_spec]
  refine ⟨A,hJ.image hn.injective.injOn,S,?_,?_⟩
  · intro i
    by_cases H : ∃ m, n m = i
    · obtain ⟨m,rfl⟩ := H
      rw [hS]
      exact ⟨hwcard m,hwsupp m⟩
    · simp [S,H]
  · intro x hx
    obtain ⟨N,hN⟩ := hp (coarseRead D x) ⟨x,hx,rfl⟩
    refine ⟨n N,?_⟩
    rintro i ⟨m,hm,rfl⟩ hle
    rw [hS]
    exact hhit m x (hN m hm (hn.le_iff_le.mp hle))

/-- From an unbounded-Raisonnier counterexample construct an evasion family
of cardinality no larger, in an actual product of finite ordinals. -/
theorem lower_evasion (X : Set Cantor) (hX : ¬ RUnbounded X) :
    ∃ h : ℕ → ℕ, ValidAlphabet h ∧ ∃ F : Set (DigitSeq h),
      ¬ Predictable F ∧ #F ≤ #X := by
  classical
  have hnot := mt (question81a_linear X).mpr hX
  unfold SparseCapture at hnot
  push Not at hnot
  obtain ⟨d,hd⟩ := hnot
  let k : ℕ → ℕ := Nat.rec 0 (fun _ k => max k (2^(d.d k)) + 1)
  let n (m : ℕ) := max (k m) (2^(d.d (k m)))
  have hnk (m : ℕ) : k (m+1) = n m+1 := rfl
  have hkn (m : ℕ) : k m ≤ n m := le_max_left _ _
  have hk : StrictMono k := strictMono_nat_of_lt_succ (fun m => by
    rw [hnk]; have := hkn m; omega)
  have hn : StrictMono n := strictMono_nat_of_lt_succ (fun m => by
    have := hkn (m+1); rw [hnk] at this; omega)
  let D : Partition := ⟨d.d ∘ k,d.strict.comp hk,by simp [k,d.zero]⟩
  have hbad : ¬ Predictable (coarseRead D '' X) := by
    intro hp
    obtain ⟨A,hA,S,hS,hcap⟩ :=
      prediction_gives_slalom X d k n hk hn rfl
        (fun m => ⟨hkn m,by rw [hnk]; omega⟩)
        (fun m => (le_max_right _ _).trans (Nat.le_succ _))
        D (fun _ => rfl) hp
    obtain ⟨x,hx,hxN⟩ := hd A hA S hS
    obtain ⟨N,hN⟩ := hcap x hx
    obtain ⟨i,hi,hNi,hbad⟩ := hxN N
    exact hbad (hN i hi hNi)
  let h (i : ℕ) := Fintype.card (CoarseDigit D i)
  let e (i : ℕ) : CoarseDigit D i ≃ Fin (h i) := Fintype.equivFin _
  let f (x : Cantor) : DigitSeq h := fun i => e i (coarseRead D x i)
  refine ⟨h,coarseCard D,f '' X,?_,mk_image_le⟩
  intro hp
  apply hbad
  apply (predictable_equiv e _).mp
  have hEq : ((fun x i => e i (x i)) '' (coarseRead D '' X)) = f '' X := by
    rw [image_image]
  rwa [hEq]

end Raisonnier

#print axioms Raisonnier.lower_evasion
