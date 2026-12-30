import RandomIdeal
import FiniteRamsey

namespace Chromatic

def PairColor (k d : Nat) := (Fin d → Nat) → (Fin d → Nat) → Fin k

def BlockPattern {d : Nat} (j : Nat) (x y : Fin d → Nat) : Prop :=
  TupleIncreasing x ∧ TupleIncreasing y ∧
    (∀ i, i.val < j → x i = y i) ∧
    (∀ i l, j ≤ i.val → j ≤ l.val → x i < y l)

theorem pattern_map {d j : Nat} {x y : Fin d → Nat}
    (h : BlockPattern j x y) {H : Nat → Nat} (hH : Increasing H) :
    BlockPattern j (fun i => H (x i)) (fun i => H (y i)) :=
  ⟨fun i l hil => hH _ _ (h.1 i l hil),fun i l hil => hH _ _ (h.2.1 i l hil),
    fun i hi => congrArg H (h.2.2.1 i hi),fun i l hi hl => hH _ _ (h.2.2.2 i l hi hl)⟩

def mergeTuples {d : Nat} (j : Nat) (hj : j < d) (x y : Fin d → Nat) :
    Fin (2*d-j) → Nat :=
  fun i => if hi : i.val < d then x ⟨i.val,hi⟩ else y ⟨i.val-d+j,by have := i.isLt; omega⟩

theorem merge_increasing {d j : Nat} (hj : j < d) {x y : Fin d → Nat}
    (h : BlockPattern j x y) : TupleIncreasing (mergeTuples j hj x y) := by
  intro i l hil
  by_cases hi : i.val < d
  · by_cases hl : l.val < d
    · simp only [mergeTuples,dite_eq_left hi,dite_eq_left hl]
      exact h.1 _ _ hil
    · simp only [mergeTuples,dite_eq_left hi,dite_eq_right hl]
      by_cases hij : j ≤ i.val
      · exact h.2.2.2 _ _ hij (by change j ≤ l.val-d+j; omega)
      · have hxy := h.2.2.1 ⟨i.val,hi⟩ (by change i.val < j; omega)
        rw [hxy]
        exact h.2.1 _ _ (by change i.val < l.val-d+j; omega)
  · have hl : ¬ l.val < d := by
      have hlt := Fin.lt_def.mp hil
      omega
    simp only [mergeTuples,dite_eq_right hi,dite_eq_right hl]
    exact h.2.1 _ _ (by change i.val-d+j < l.val-d+j; have := Fin.lt_def.mp hil; omega)

def firstBlock {d j : Nat} (hj : j < d) (z : Fin (2*d-j) → Nat) (i : Fin d) : Nat :=
  z ⟨i.val,by have := i.isLt; omega⟩

def secondBlock {d j : Nat} (hj : j < d) (z : Fin (2*d-j) → Nat) (i : Fin d) : Nat :=
  if hi : i.val < j then z ⟨i.val,by omega⟩ else z ⟨d+i.val-j,by have := i.isLt; omega⟩

theorem merge_first {d j : Nat} (hj : j < d) (x y : Fin d → Nat) :
    firstBlock hj (mergeTuples j hj x y) = x := by
  funext i
  simp only [firstBlock,mergeTuples,dite_eq_left i.isLt]

theorem merge_second {d j : Nat} (hj : j < d) {x y : Fin d → Nat}
    (h : BlockPattern j x y) : secondBlock hj (mergeTuples j hj x y) = y := by
  funext i
  by_cases hi : i.val < j
  · simp only [secondBlock,dite_eq_left hi,mergeTuples,dite_eq_left i.isLt]
    exact h.2.2.1 i hi
  · simp only [secondBlock,dite_eq_right hi,mergeTuples]
    have hh : ¬ d+i.val-j < d := by omega
    rw [dite_eq_right hh]
    congr


    omega

def PatternHom {k d : Nat} (C : PairColor k d) (j : Nat)
    (H : Nat → Nat) (c : Fin k) : Prop :=
  ∀ x y, BlockPattern j x y → C (fun i => H (x i)) (fun i => H (y i)) = c

theorem pattern_ramsey {k d j : Nat} (hj : j < d) (C : PairColor k d) :
    ∃ H, Increasing H ∧ ∃ c, PatternHom C j H c := by
  obtain ⟨H,hH,c,hc⟩ := finite_ramsey (2*d-j)
    (fun z => C (firstBlock hj z) (secondBlock hj z))
  refine ⟨H,hH,c,fun x y h => ?_⟩
  have h' := hc (mergeTuples j hj x y) (merge_increasing hj h)
  have he1 : firstBlock hj (fun i => H (mergeTuples j hj x y i)) = fun i => H (x i) := by
    funext i
    exact congrArg H (congrFun (merge_first hj x y) i)
  have he2 : secondBlock hj (fun i => H (mergeTuples j hj x y i)) = fun i => H (y i) := by
    funext i
    by_cases hi : i.val < j
    · simp only [secondBlock,dite_eq_left hi]
      exact congrArg H (congrFun (merge_second hj h) i |> fun he => by simpa only [secondBlock,dite_eq_left hi] using he)
    · simp only [secondBlock,dite_eq_right hi]
      exact congrArg H (congrFun (merge_second hj h) i |> fun he => by simpa only [secondBlock,dite_eq_right hi] using he)
  change C (firstBlock hj _) (secondBlock hj _) = c at h'
  rw [he1,he2] at h'
  exact h'

theorem three_patterns {k : Nat} (C : PairColor k 3) :
    ∃ H, Increasing H ∧ ∃ c : Fin 3 → Fin k,
      ∀ j, PatternHom C j.val H (c j) := by
  obtain ⟨h0,hh0,c0,hc0⟩ := pattern_ramsey (j := 0) (d := 3) (by decide) C
  let C1 : PairColor k 3 := fun x y => C (fun i => h0 (x i)) (fun i => h0 (y i))
  obtain ⟨h1,hh1,c1,hc1⟩ := pattern_ramsey (j := 1) (d := 3) (by decide) C1
  let C2 : PairColor k 3 := fun x y => C1 (fun i => h1 (x i)) (fun i => h1 (y i))
  obtain ⟨h2,hh2,c2,hc2⟩ := pattern_ramsey (j := 2) (d := 3) (by decide) C2
  let H := fun i => h0 (h1 (h2 i))
  let c : Fin 3 → Fin k := Fin.cases c0 (Fin.cases c1 (fun _ => c2))
  refine ⟨H,fun i j h => hh0 _ _ (hh1 _ _ (hh2 i j h)),c,fun j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · exact fun x y h => hc0 _ _ (pattern_map (pattern_map h hh2) hh1)
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact fun x y h => hc1 _ _ (pattern_map h hh2)
    · have hi : i = 0 := Fin.ext (by rw [Fin.val_zero]; have := i.isLt; omega)
      subst i; exact hc2


def rowBase : Nat → Nat
  | 0 => 3
  | i+1 => rowBase i + 3*(i+1)+6

theorem rowBase_increasing : Increasing rowBase :=
  increasing_of_steps (fun i => by rw [rowBase]; omega)

theorem rowBase_ge (i : Nat) : 3 ≤ rowBase i := by
  cases i with
  | zero => decide
  | succ i => have := rowBase_increasing 0 (i+1) (by omega); change 3 < rowBase (i+1) at this; omega

def rowTuple (j l i m : Nat) (q : Fin 3) : Nat :=
  if q.val < j then q.val else if q.val < l then rowBase i+q.val
    else rowBase i+3+3*m+q.val

theorem rowTuple_increasing (j l i m : Nat) :
    TupleIncreasing (rowTuple j l i m) := by
  intro q r hqr
  have h := Fin.lt_def.mp hqr
  have := rowBase_ge i
  by_cases hjq : q.val < j <;> by_cases hjr : r.val < j <;>
    by_cases hlq : q.val < l <;> by_cases hlr : r.val < l <;>
      simp [rowTuple,hjq,hjr,hlq,hlr] <;> omega

theorem rowTuple_bounds {j l i m : Nat} {q : Fin 3} (hm : m ≤ i) (hq : j ≤ q.val) :
    rowBase i ≤ rowTuple j l i m q ∧ rowTuple j l i m q < rowBase (i+1) := by
  have := q.isLt
  by_cases h : q.val < l <;>
    simp [rowTuple,show ¬q.val < j by omega,h,rowBase] <;> omega

theorem row_outer_pattern {j l i k m n : Nat} (hm : m ≤ i) (hn : n ≤ k)
    (hik : i < k) : BlockPattern j (rowTuple j l i m) (rowTuple j l k n) := by
  refine ⟨rowTuple_increasing j l i m,rowTuple_increasing j l k n,fun q h => by simp [rowTuple,h],?_⟩
  intro q r hq hr
  have h1 := (rowTuple_bounds (l := l) hm hq).2
  have h2 := (rowTuple_bounds (l := l) hn hr).1
  have h3 : rowBase (i+1) ≤ rowBase k := by
    by_cases he : i+1 = k
    · rw [he]; exact Nat.le_refl _
    · exact Nat.le_of_lt (rowBase_increasing _ _ (by omega))
  omega

theorem row_inner_pattern {j l i m n : Nat} (hjl : j < l)
    (hmn : m < n) : BlockPattern l (rowTuple j l i m) (rowTuple j l i n) := by
  refine ⟨rowTuple_increasing j l i m,rowTuple_increasing j l i n,fun q h => by simp [rowTuple,h],?_⟩
  intro q r hq hr
  have hq' := q.isLt
  have hr' := r.isLt
  simp [rowTuple,show ¬q.val < j by omega,show ¬r.val < j by omega,
    show ¬q.val < l by omega,show ¬r.val < l by omega]
  omega

theorem block_diff {d : Nat} {j : Fin d} {x y : Fin d → Nat}
    (h : BlockPattern j.val x y) :
    FinFirstDiff x y j :=
  ⟨Nat.ne_of_lt (h.2.2.2 j j (Nat.le_refl _) (Nat.le_refl _)),
    fun i hi => h.2.2.1 i hi⟩

def FiniteRowLattice (g : Nat → Nat → Branch) (r s : Nat) : Prop :=
  (∀ i k j l, i ≠ k → j ≤ i → l ≤ k → FirstDiff (g i j) (g k l) r) ∧
  (∀ i j l, j ≠ l → j ≤ i → l ≤ i → FirstDiff (g i j) (g i l) s)

theorem finite_lattice_positive {C : Type} {v : Nat → C}
    {g : Nat → Nat → Branch} {r s : Nat} (hg : FiniteRowLattice g r s)
    (hv : v r ≠ v s) :
    ¬ Small v (fun x => ∃ i j, j ≤ i ∧ g i j = x) := by
  classical
  rintro ⟨L,hm,hc⟩
  have h : ∀ S ∈ L, (∃ i, ∀ k j, j ≤ k → S (g k j) → k = i) ∨
      (∀ i j l, j ≤ i → l ≤ i → S (g i j) → S (g i l) → j = l) := by
    intro S hS
    obtain ⟨c,hcol⟩ := hm S hS
    by_cases he : c = v s
    · left
      by_cases hex : ∃ i j, j ≤ i ∧ S (g i j)
      · obtain ⟨i,j,hji,hi⟩ := hex
        refine ⟨i,fun k l hl hk => ?_⟩
        apply Classical.byContradiction
        intro hn
        exact hv ((hcol _ _ hk hi r (hg.1 k i l j hn hl hji)).trans he)
      · exact ⟨0,fun k j hj hk => False.elim (hex ⟨k,j,hj,hk⟩)⟩
    · right
      intro i j l hj hl hS hS'
      apply Classical.byContradiction
      intro hn
      exact he (hcol _ _ hS hS' s (hg.2 i j l hn hj hl)).symm
  have aux : ∀ L : List (Branch → Prop),
      (∀ S ∈ L, (∃ i, ∀ k j, j ≤ k → S (g k j) → k = i) ∨
        (∀ i j l, j ≤ i → l ≤ i → S (g i j) → S (g i l) → j = l)) →
      ∃ N, ∀ i ≥ N, ∀ S ∈ L, ∀ j l, j ≤ i → l ≤ i → S (g i j) → S (g i l) → j = l := by
    intro L
    induction L with
    | nil => simp
    | cons S L ih =>
      intro hh
      obtain ⟨N,hN⟩ := ih (fun T hT => hh T (by simp [hT]))
      rcases hh S (by simp) with ⟨k,hk⟩ | hs
      · refine ⟨max N (k+1),fun i hi T hT j l hj hl h1 h2 => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · have := hk i j hj h1
          omega
        · exact hN i (by omega) T hT j l hj hl h1 h2
      · refine ⟨N,fun i hi T hT j l hj hl h1 h2 => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · exact hs i j l hj hl h1 h2
        · exact hN i hi T hT j l hj hl h1 h2
  obtain ⟨N,hN⟩ := aux L h
  let i := max N L.length
  have hcover : ∀ j : Fin (i+1), ∃ k : Fin L.length, L.get k (g i j.val) := by
    intro j
    obtain ⟨S,hS,hs⟩ := hc (g i j.val) ⟨i,j.val,by have := j.isLt; omega,rfl⟩
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hS
    exact ⟨k,by rw [hk]; exact hs⟩
  let f := fun j => Classical.choose (hcover j)
  have hf := fun j => Classical.choose_spec (hcover j)
  have hinj : Injective f := by
    intro j l he
    have hl : L.get (f j) (g i l.val) := by rw [he]; exact hf l
    exact Fin.ext (hN i (by omega) (L.get (f j)) (List.get_mem L (f j)) j.val l.val
      (by have := j.isLt; omega) (by have := l.isLt; omega) (hf j) hl)
  have hsize := fin_inj_size f hinj
  omega

-- The finite-pattern obstruction for three distinct splitting colors
-- against any binary pair-coloring of a full three-level grid.
theorem three_level_obstruction {l : Nat} {v : Nat → Fin l}
    {r : Fin 3 → Nat} {g : (Fin 3 → Nat) → Branch} (hg : FinGrid r g)
    (hcolors : Injective (fun i => v (r i)))
    (C : PairColor 2 3) (hsym : ∀ x y, C x y = C y x) :
    ∃ Z : Branch → Prop, ¬ Small v Z ∧
      (∃ sample : Nat → Nat → Fin 3 → Nat, (∀ z, Z z ↔ ∃ i j, j ≤ i ∧ g (sample i j) = z) ∧
        ∃ c, ∀ i j k l, j ≤ i → l ≤ k → (i ≠ k ∨ j ≠ l) →
           C (sample i j) (sample k l) = c) := by
  obtain ⟨H,hH,col,hcol⟩ := three_patterns C
  have hdup : ∃ j k : Fin 3, j < k ∧ col j = col k := by
    apply Classical.byContradiction
    intro hn
    have hinj : Injective col := by
      intro i j h
      rcases Nat.lt_trichotomy i.val j.val with hh | hh | hh
      · exact False.elim (hn ⟨i,j,hh,h⟩)
      · exact Fin.ext hh
      · exact False.elim (hn ⟨j,i,hh,h.symm⟩)
    have := fin_inj_size col hinj
    omega
  obtain ⟨j,k,hjk,he⟩ := hdup
  let sample := fun i m q => H (rowTuple j.val k.val i m q)
  let rows := fun i m => g (sample i m)
  have outer : ∀ i a m n, i < a → m ≤ i → n ≤ a → BlockPattern j.val
      (rowTuple j.val k.val i m) (rowTuple j.val k.val a n) :=
    fun i a m n h hm hn => row_outer_pattern hm hn h
  have inner : ∀ i m n, m < n → BlockPattern k.val
      (rowTuple j.val k.val i m) (rowTuple j.val k.val i n) :=
    fun i m n h => row_inner_pattern hjk h
  have hlat : FiniteRowLattice rows (r j) (r k) := by
    constructor
    · intro i a m n h hm hn
      rcases Nat.lt_or_gt_of_ne h with h | h
      · exact hg _ _ j (block_diff (pattern_map (outer i a m n h hm hn) hH))
      · exact firstDiff_symm (hg _ _ j (block_diff (pattern_map (outer a i n m h hn hm) hH)))
    · intro i m n h hm hn
      rcases Nat.lt_or_gt_of_ne h with h | h
      · exact hg _ _ k (block_diff (pattern_map (inner i m n h) hH))
      · exact firstDiff_symm (hg _ _ k (block_diff (pattern_map (inner i n m h) hH)))
  refine ⟨fun z => ∃ i m, m ≤ i ∧ rows i m = z,finite_lattice_positive hlat
    (fun h => Fin.ne_of_lt hjk (hcolors h)),sample,fun _ => Iff.rfl,col j,?_⟩
  intro i m a n hm hn hne
  by_cases hia : i = a
  · subst a
    have hmn : m ≠ n := by
      rcases hne with h | h
      · exact False.elim (h rfl)
      · exact h
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact (hcol k _ _ (inner i m n h)).trans he.symm
    · rw [hsym]
      exact (hcol k _ _ (inner i n m h)).trans he.symm
  · rcases Nat.lt_or_gt_of_ne hia with h | h
    · exact hcol j _ _ (outer i a m n h hm hn)
    · rw [hsym]
      exact hcol j _ _ (outer a i n m h hn hm)


theorem random_not_to_three_colors {l : Nat} {v : Nat → Fin l} {A : Graph}
    (ha : GraphSymmetric A) {B : Branch → Prop} (hd : Dense B)
    {r : Fin 3 → Nat} (hr : ∀ i j, i < j → r i < r j)
    (hcolors : Injective (fun i => v (r i))) : ¬ GraphToChromatic A v B := by
  rintro ⟨F,hF⟩
  obtain ⟨g,hg,hB⟩ := finGrid_exists hd r hr
  let C : PairColor 2 3 := fun x y => if A (F (g x)) (F (g y)) then 1 else 0
  have hsym : ∀ x y, C x y = C y x := by
    intro x y
    simp only [C,ha (F (g x)) (F (g y))]
  obtain ⟨Z,hZ,sample,hsample,c,hmono⟩ := three_level_obstruction hg hcolors C hsym
  let S : Nat → Prop := fun n => ∃ x, Z x ∧ F x = n
  have hS : GraphSmall A S := by
    let color := c.val = 1
    refine ⟨[S],?_,fun n hn => ⟨S,by simp,hn⟩⟩
    intro Q hQ
    simp only [List.mem_singleton] at hQ
    subst Q
    refine ⟨decide color,fun x y hx hy hxy => ?_⟩
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    obtain ⟨i,j,hj,rfl⟩ := (hsample z).mp hz
    obtain ⟨k,l,hl,rfl⟩ := (hsample w).mp hw
    have hne : i ≠ k ∨ j ≠ l := by
      apply Classical.byContradiction
      intro hh
      have he : i = k := Classical.byContradiction (fun h => hh (Or.inl h))
      have he' : j = l := Classical.byContradiction (fun h => hh (Or.inr h))
      subst k; subst l
      exact hxy rfl
    have h := hmono i j k l hj hl hne
    change (if A (F (g (sample i j))) (F (g (sample k l))) then (1 : Fin 2) else 0) = c at h
    cases hh : A (F (g (sample i j))) (F (g (sample k l))) <;> simp [hh] at h
    · have hv := congrArg Fin.val h
      change 0 = c.val at hv
      change false = decide (c.val = 1)
      simp [← hv]
    · have hv := congrArg Fin.val h
      change 1 = c.val at hv
      change true = decide (c.val = 1)
      simp [← hv]
  exact hZ (small_mono (hF S hS) (fun z hz => by
    obtain ⟨i,j,hj,rfl⟩ := (hsample z).mp hz
    exact ⟨hB _,g (sample i j),hz,rfl⟩))

theorem periodic_random_comparison {A : Graph} (ha : GraphSymmetric A)
    (hA : GraphExtension A) {B : Branch → Prop} {e : Nat → Branch}
    (hd : Dense B) (he : Enumerates e B) {k : Nat} (hk : 2 ≤ k) :
    ¬ ChromaticToGraph (periodicWord k (by omega)) A B ∧
      (GraphToChromatic A (periodicWord k (by omega)) B ↔ k = 2) := by
  refine ⟨chromatic_not_to_random (by omega) ha hA,?_⟩
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hr : ∀ i j : Fin 3, i < j → i.val < j.val := fun i j h => h
    have hcolor : Injective (fun i : Fin 3 => periodicWord k (by omega) i.val) := by
      intro i j h
      have hv := congrArg Fin.val h
      change i.val%k = j.val%k at hv
      rw [Nat.mod_eq_of_lt (by have := i.isLt; omega),Nat.mod_eq_of_lt (by have := j.isLt; omega)] at hv
      exact Fin.ext hv
    exact random_not_to_three_colors ha hd hr hcolor h
  · intro h
    subst k
    exact random_to_two ha hA he

#print axioms finite_ramsey
#print axioms finite_lattice_positive
#print axioms three_level_obstruction
#print axioms random_not_to_three_colors
#print axioms periodic_random_comparison
end Chromatic
