import RaisonnierPrediction
set_option autoImplicit false
namespace Raisonnier
open Set Cardinal

def unitPartition : Partition := ⟨id,fun _ _ h => h,rfl⟩

def alphabetEnds (h : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 (fun i k => k + h i)

theorem alphabetEnds_step (h : ℕ → ℕ) (i : ℕ) :
    alphabetEnds h (i+1) = alphabetEnds h i + h i := rfl

theorem alphabetEnds_strict {h : ℕ → ℕ} (hh : ValidAlphabet h) :
    StrictMono (alphabetEnds h) := strictMono_nat_of_lt_succ fun i => by
  rw [alphabetEnds_step]
  have := hh i
  omega

def alphabetPartition (h : ℕ → ℕ) (hh : ValidAlphabet h) : Partition :=
  ⟨alphabetEnds h,alphabetEnds_strict hh,rfl⟩

/-- Fixed length one-hot binary code of each finite digit, concatenated. -/
noncomputable def oneHot {h : ℕ → ℕ} (x : DigitSeq h) : Cantor := by
  classical
  exact fun k => if ∃ i, k = alphabetEnds h i + (x i).val then true else false

theorem oneHot_true {h : ℕ → ℕ} (x : DigitSeq h) (i : ℕ) :
    oneHot x (alphabetEnds h i + (x i).val) = true := by
  classical
  simp only [oneHot, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  exact ⟨i,rfl⟩

theorem hotInBlock {h : ℕ → ℕ} (hh : ValidAlphabet h) (x : DigitSeq h) (i : ℕ) :
    alphabetEnds h i + (x i).val ∈ Block (alphabetPartition h hh) i := by
  constructor
  · exact Nat.le_add_right _ _
  · change alphabetEnds h i + (x i).val < alphabetEnds h (i+1)
    rw [alphabetEnds_step]
    exact Nat.add_lt_add_left (x i).isLt _

theorem oneHot_point_unique {h : ℕ → ℕ} (hh : ValidAlphabet h)
    (x y : DigitSeq h) (i : ℕ)
    (heq : oneHot y (alphabetEnds h i + (x i).val) = true) : x i = y i := by
  classical
  have H : ∃ j, alphabetEnds h i + (x i).val = alphabetEnds h j + (y j).val := by
    by_contra hn
    simp [oneHot,hn] at heq
  obtain ⟨j,hj⟩ := H
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (block_lt hlt (hotInBlock hh x i) (hotInBlock hh y j)).ne hj
    · exact (block_lt hlt (hotInBlock hh y j) (hotInBlock hh x i)).ne hj.symm
  subst j
  exact Fin.ext (Nat.add_left_cancel hj)

def digitEnds : ℕ → ℕ := Nat.rec 0 (fun m k => k + m + 2)

theorem digitEnds_step (m : ℕ) : digitEnds (m+1) = digitEnds m + m + 2 := rfl

theorem digitEnds_strict : StrictMono digitEnds :=
  strictMono_nat_of_lt_succ fun m => by rw [digitEnds_step]; omega

def groupedPartition (h : ℕ → ℕ) (hh : ValidAlphabet h) : Partition :=
  ⟨alphabetEnds h ∘ digitEnds,(alphabetEnds_strict hh).comp digitEnds_strict,rfl⟩

theorem group_code_same {h : ℕ → ℕ} (hh : ValidAlphabet h) (x y : DigitSeq h)
    (m i : ℕ) (hi : i ∈ Ico (digitEnds m) (digitEnds (m+1)))
    (heq : blockRestr (groupedPartition h hh) m (oneHot x) =
      blockRestr (groupedPartition h hh) m (oneHot y)) :
    x i = y i := by
  classical
  let k := alphabetEnds h i + (x i).val
  have hk : k ∈ Block (groupedPartition h hh) m := by
    exact block_contain (d := alphabetPartition h hh) hi.1 hi.2 (hotInBlock hh x i)
  have hpt := congrFun heq k
  have hx : oneHot x k = true := oneHot_true x i
  have hy : oneHot y k = true := by
    simpa [blockRestr,hk,hx] using hpt.symm
  exact oneHot_point_unique hh x y i hy

noncomputable def digitRestr {h : ℕ → ℕ} (m : ℕ) (x : DigitSeq h) : ℕ → ℕ := by
  classical
  exact fun i => if i ∈ Ico (digitEnds m) (digitEnds (m+1)) then (x i).val else 0

theorem digitRestr_lt {h : ℕ → ℕ} (hh : ValidAlphabet h) (m : ℕ) (x : DigitSeq h) (i : ℕ) :
    digitRestr m x i < h i := by
  classical
  unfold digitRestr
  split
  · exact (x i).isLt
  · have := hh i; omega

theorem group_code_same_digitRestr {h : ℕ → ℕ} (hh : ValidAlphabet h) (x y : DigitSeq h)
    (m : ℕ)
    (heq : blockRestr (groupedPartition h hh) m (oneHot x) =
      blockRestr (groupedPartition h hh) m (oneHot y)) :
    digitRestr m x = digitRestr m y := by
  classical
  funext i
  by_cases hi : i ∈ Ico (digitEnds m) (digitEnds (m+1))
  · simpa [digitRestr,hi] using congrArg Fin.val (group_code_same hh x y m i hi heq)
  · simp [digitRestr,hi]

/-- The width bound on a grouped binary slalom provides a finite
family of padded digit-block words of no larger size. -/
theorem decode_slalom {h : ℕ → ℕ} (hh : ValidAlphabet h) (F : Set (DigitSeq h))
    (S : ℕ → Finset Cantor) :
    ∃ W : ℕ → Finset (ℕ → ℕ),
      (∀ m, (W m).card ≤ (S m).card) ∧
      (∀ m, ∀ w ∈ W m, ∀ i, w i < h i ∧
        (i ∉ Ico (digitEnds m) (digitEnds (m+1)) → w i = 0)) ∧
      (∀ x ∈ F, ∀ m, blockRestr (groupedPartition h hh) m (oneHot x) ∈ S m →
        digitRestr m x ∈ W m) := by
  classical
  let decode (m : ℕ) (w : Cantor) : ℕ → ℕ :=
    if H : ∃ x ∈ F, blockRestr (groupedPartition h hh) m (oneHot x) = w
    then digitRestr m H.choose else fun _ => 0
  let W (m : ℕ) := (S m).image (decode m)
  refine ⟨W,fun _ => Finset.card_image_le,?_,?_⟩
  · intro m w hw i
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    unfold decode
    split
    · exact ⟨digitRestr_lt hh _ _ _,fun hi => by simp [digitRestr,hi]⟩
    · exact ⟨by change 0 < h i; have := hh i; omega,fun _ => rfl⟩
  · intro x hx m hm
    apply Finset.mem_image.mpr
    refine ⟨_,hm,?_⟩
    have H : ∃ y ∈ F, blockRestr (groupedPartition h hh) m (oneHot y) =
        blockRestr (groupedPartition h hh) m (oneHot x) := ⟨x,hx,rfl⟩
    simp only [decode,H,dite_true]
    exact group_code_same_digitRestr hh _ _ _ H.choose_spec.2

/-- A narrow grouped slalom on infinitely many blocks yields a single
predictor for the entire original family, using an unused first difference. -/
theorem digit_slalom_predictable {h : ℕ → ℕ} (hh : ValidAlphabet h) (F : Set (DigitSeq h))
    (J : Set ℕ) (hJ : J.Infinite) (W : ℕ → Finset (ℕ → ℕ))
    (hcard : ∀ m, (W m).card ≤ m+1)
    (hsupp : ∀ m, ∀ w ∈ W m, ∀ i, w i < h i ∧
        (i ∉ Ico (digitEnds m) (digitEnds (m+1)) → w i = 0))
    (hcap : ∀ x ∈ F, ∃ N, ∀ m ∈ J, N ≤ m → digitRestr m x ∈ W m) :
    Predictable F := by
  classical
  have hpos (m : ℕ) : ∃ i, digitEnds m ≤ i ∧ i < digitEnds (m+1) ∧
      ∀ x ∈ W m, ∀ y ∈ W m, ¬ FirstAt x y i := by
    have hlt : (W m).card < digitEnds (m+1) - digitEnds m := by
      rw [digitEnds_step]
      have := hcard m
      omega
    obtain ⟨i,hi,hii,hbad⟩ := exists_avoiding_block unitPartition _ _ (W m) hlt
    exact ⟨i,hi,hii,hbad i ⟨le_rfl,Nat.lt_succ_self i⟩⟩
  choose l hl using hpos
  have hlmono : StrictMono l := strictMono_nat_of_lt_succ fun m =>
    (hl m).2.1.trans_le (hl (m+1)).1
  let compatible (m i : ℕ) (p : History (fun i => Fin (h i)) i) (w : ℕ → ℕ) :=
    w ∈ W m ∧ ∀ j : Fin i, w j.val = if digitEnds m ≤ j.val then (p j).val else 0
  let chooseVal (m i : ℕ) (p : History (fun i => Fin (h i)) i) : Fin (h i) :=
    if H : ∃ w, compatible m i p w then ⟨H.choose i,(hsupp m H.choose H.choose_spec.1 i).1⟩
    else ⟨0,by have := hh i; omega⟩
  let predict (i : ℕ) (p : History (fun i => Fin (h i)) i) : Fin (h i) :=
    if H : ∃ m, l m = i then chooseVal H.choose i p else ⟨0,by have := hh i; omega⟩
  have hp (m : ℕ) (p : History (fun i => Fin (h i)) (l m)) :
      predict (l m) p = chooseVal m (l m) p := by
    have H : ∃ k, l k = l m := ⟨m,rfl⟩
    simp only [predict,H,dite_true]
    rw [hlmono.injective H.choose_spec]
  refine ⟨l '' J,hJ.image hlmono.injective.injOn,predict,?_⟩
  intro x hx
  obtain ⟨N,hN⟩ := hcap x hx
  refine ⟨l N,?_⟩
  rintro i ⟨m,hm,rfl⟩ hi
  have hhit := hN m hm (hlmono.le_iff_le.mp hi)
  have H : ∃ w, compatible m (l m) (hist (l m) x) w := by
    refine ⟨digitRestr m x,hhit,fun j => ?_⟩
    have hlt : j.val < digitEnds (m+1) := j.isLt.trans (hl m).2.1
    by_cases hj : digitEnds m ≤ j.val
    · simp [digitRestr,show j.val ∈ Ico (digitEnds m) (digitEnds (m+1)) from ⟨hj,hlt⟩,
        hj,hist]
    · have hj' : j.val ∉ Ico (digitEnds m) (digitEnds (m+1)) := fun H => hj H.1
      simp [digitRestr,hj,hj']
  rw [hp]
  simp only [chooseVal,H,dite_true]
  apply Fin.ext
  have heqw : H.choose (l m) = digitRestr m x (l m) := by
    by_contra hne
    apply (hl m).2.2 H.choose H.choose_spec.1 (digitRestr m x) hhit
    refine ⟨hne,fun j hj => ?_⟩
    have h1 := H.choose_spec.2 ⟨j,hj⟩
    have h2 : digitRestr m x j =
        if digitEnds m ≤ j then (x j).val else 0 := by
      have hlt := hj.trans (hl m).2.1
      by_cases hj' : digitEnds m ≤ j
      · simp [digitRestr,show j ∈ Ico (digitEnds m) (digitEnds (m+1)) from ⟨hj',hlt⟩,hj']
      · have hj'' : j ∉ Ico (digitEnds m) (digitEnds (m+1)) := fun H => hj' H.1
        simp [digitRestr,hj',hj'']
    exact h1.trans h2.symm
  change H.choose (l m) = (x (l m)).val
  rw [heqw]
  have hmem : l m ∈ Ico (digitEnds m) (digitEnds (m+1)) := ⟨(hl m).1,(hl m).2.1⟩
  simp [digitRestr,hmem]

theorem upper_evasion {h : ℕ → ℕ} (hh : ValidAlphabet h) (F : Set (DigitSeq h))
    (hF : ¬ Predictable F) :
    ∃ X : Set Cantor, ¬ RUnbounded X ∧ #X ≤ #F := by
  classical
  refine ⟨oneHot '' F,?_,mk_image_le⟩
  intro hX
  obtain ⟨J,hJ,S,hS,hcap⟩ := (question81a_linear _).mp hX (groupedPartition h hh)
  obtain ⟨W,hcard,hsupp,hhit⟩ := decode_slalom hh F S
  apply hF
  apply digit_slalom_predictable hh F J hJ W (fun m => (hcard m).trans (hS m).1) hsupp
  intro x hx
  obtain ⟨N,hN⟩ := hcap (oneHot x) ⟨x,hx,rfl⟩
  exact ⟨N,fun m hm hNm => hhit x hx m (hN m hm hNm)⟩

end Raisonnier

#print axioms Raisonnier.upper_evasion
