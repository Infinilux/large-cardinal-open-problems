module
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section
open Finset YoungDiagram
namespace PartitionStaircase

abbrev ps_Cell := ℕ × ℕ

/-- 从零编号的阶梯、横臂、纵臂。P,Q 采用纸稿共轭后的杨图。 -/
def ps_base (a : ℕ) : Finset ps_Cell :=
  ((range a).product (range a)).filter (fun x => x.1+x.2<a)

theorem ps_mem_base (a : ℕ) (x : ps_Cell) : x ∈ ps_base a ↔ x.1+x.2<a := by
  simp [ps_base]
  omega

def ps_armMap (a : ℕ) : ps_Cell ↪ ps_Cell where
  toFun := fun x => (x.1,a-x.1+x.2)
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change (i,a-i+j) = (k,a-k+l) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Nat.add_left_cancel h)

def ps_legMap (a : ℕ) : ps_Cell ↪ ps_Cell where
  toFun := fun x => (a-x.1+x.2,x.1)
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change (a-i+j,i) = (a-k+l,k) at h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Nat.add_left_cancel h)

def ps_arm (a : ℕ) (P : YoungDiagram) := P.cells.map (ps_armMap a)
def ps_leg (a : ℕ) (Q : YoungDiagram) := Q.cells.map (ps_legMap a)
def ps_shape (a : ℕ) (P Q : YoungDiagram) := ps_base a ∪ ps_arm a P ∪ ps_leg a Q

theorem ps_mem_arm (a : ℕ) (P : YoungDiagram) (i j : ℕ) :
    (i,j) ∈ ps_arm a P ↔ a-i ≤ j ∧ (i,j-(a-i)) ∈ P := by
  constructor
  · rintro h
    obtain ⟨⟨k,l⟩,hk,he⟩ := mem_map.mp h
    change (k,a-k+l) = (i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by omega,by simpa using hk⟩
  · rintro ⟨h,hP⟩
    exact mem_map.mpr ⟨(i,j-(a-i)),hP,by simp [ps_armMap,Nat.add_sub_of_le h]⟩

theorem ps_mem_leg (a : ℕ) (Q : YoungDiagram) (i j : ℕ) :
    (i,j) ∈ ps_leg a Q ↔ a-j ≤ i ∧ (j,i-(a-j)) ∈ Q := by
  constructor
  · rintro h
    obtain ⟨⟨k,l⟩,hk,he⟩ := mem_map.mp h
    change (a-k+l,k) = (i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by omega,by simpa using hk⟩
  · rintro ⟨h,hQ⟩
    exact mem_map.mpr ⟨(j,i-(a-j)),hQ,by simp [ps_legMap,Nat.add_sub_of_le h]⟩

/-- 坐标确实给出杨图，而非形式的标签集合。 -/
def ps_diagram (a : ℕ) (P Q : YoungDiagram) : YoungDiagram where
  cells := ps_shape a P Q
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h hmem
    have hi : k ≤ i := h.1
    have hj : l ≤ j := h.2
    change (k,l) ∈ ps_shape a P Q
    by_cases hb : k+l<a
    · exact mem_union_left _ (mem_union_left _ ((ps_mem_base a _).mpr hb))
    change (i,j) ∈ ps_shape a P Q at hmem
    simp only [ps_shape,mem_union,ps_mem_base,ps_mem_arm,ps_mem_leg] at hmem ⊢
    rcases hmem with (hbase|⟨ha,hP⟩)|⟨ha,hQ⟩
    · exact False.elim (hb (by omega))
    · exact Or.inl (Or.inr ⟨by omega,P.up_left_mem hi (by omega) hP⟩)
    · exact Or.inr ⟨by omega,Q.up_left_mem hj (by omega) hQ⟩

theorem ps_height_le (P : YoungDiagram) : P.colLen 0 ≤ P.card := by
  rw [colLen_eq_card]
  exact card_le_card (filter_subset _ _)

theorem ps_arm_row (a : ℕ) {P : YoungDiagram} {i j : ℕ} (h : (i,j) ∈ ps_arm a P) :
    i < P.colLen 0 ∧ a ≤ i+j := by
  obtain ⟨h₀,h₁⟩ := (ps_mem_arm a P i j).mp h
  exact ⟨mem_iff_lt_colLen.mp (P.up_left_mem le_rfl (Nat.zero_le _) h₁),by omega⟩

theorem ps_leg_col (a : ℕ) {Q : YoungDiagram} {i j : ℕ} (h : (i,j) ∈ ps_leg a Q) :
    j < Q.colLen 0 ∧ a ≤ i+j := by
  obtain ⟨h₀,h₁⟩ := (ps_mem_leg a Q i j).mp h
  exact ⟨mem_iff_lt_colLen.mp (Q.up_left_mem le_rfl (Nat.zero_le _) h₁),by omega⟩

theorem ps_base_arm (a : ℕ) (P : YoungDiagram) : Disjoint (ps_base a) (ps_arm a P) := by
  rw [disjoint_left]
  rintro ⟨i,j⟩ hb ha
  exact Nat.not_lt_of_ge (ps_arm_row a ha).2 ((ps_mem_base a _).mp hb)

theorem ps_base_leg (a : ℕ) (Q : YoungDiagram) : Disjoint (ps_base a) (ps_leg a Q) := by
  rw [disjoint_left]
  rintro ⟨i,j⟩ hb ha
  exact Nat.not_lt_of_ge (ps_leg_col a ha).2 ((ps_mem_base a _).mp hb)

theorem ps_arm_leg (a : ℕ) (P Q : YoungDiagram) (h : P.card+Q.card ≤ a) :
    Disjoint (ps_arm a P) (ps_leg a Q) := by
  rw [disjoint_left]
  rintro ⟨i,j⟩ hp hq
  have h₁ := ps_arm_row a hp
  have h₂ := ps_leg_col a hq
  have := ps_height_le P
  have := ps_height_le Q
  omega

theorem ps_shape_card (a : ℕ) (P Q : YoungDiagram) (h : P.card+Q.card ≤ a) :
    (ps_shape a P Q).card = (ps_base a).card+P.card+Q.card := by
  rw [ps_shape,card_union_of_disjoint (disjoint_union_left.mpr ⟨ps_base_leg _ _,ps_arm_leg _ _ _ h⟩),
    card_union_of_disjoint (ps_base_arm _ _)]
  simp [ps_arm,ps_leg]

/-- 阶梯每增加一级，恰增加一条外对角线。 -/
def ps_diag (a : ℕ) : ℕ ↪ ps_Cell :=
  ⟨fun i => (i,a-i), fun _ _ h => congrArg Prod.fst h⟩

theorem ps_mem_diag (a : ℕ) (x : ps_Cell) :
    x ∈ (range (a+1)).map (ps_diag a) ↔ x.1+x.2=a := by
  rcases x with ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := mem_map.mp h
    change (r,a-r) = (i,j) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp only [mem_range] at hr
    simp
    omega
  · intro h
    change i+j=a at h
    exact mem_map.mpr ⟨i,mem_range.mpr (by omega),by change (i,a-i)=(i,j); congr 1; omega⟩

theorem ps_base_card (a : ℕ) : 2*(ps_base a).card=a*(a+1) := by
  induction a with
  | zero => simp [ps_base]
  | succ a ih =>
    have he : ps_base (a+1) = ps_base a ∪ (range (a+1)).map (ps_diag a) := by
      ext x
      simp only [mem_union,ps_mem_base,ps_mem_diag]
      omega
    have hd : Disjoint (ps_base a) ((range (a+1)).map (ps_diag a)) := by
      rw [disjoint_left]
      intro x h₁ h₂
      simp only [ps_mem_base,ps_mem_diag] at h₁ h₂
      omega
    rw [he,card_union_of_disjoint hd,card_map,card_range]
    nlinarith

/-- 严格剩余区间中，旧外对角线至少漏掉连续两格。 -/
theorem ps_gap (a : ℕ) (P Q : YoungDiagram) (h : P.colLen 0+Q.colLen 0<a) :
    ∀ i ∈ ({P.colLen 0,P.colLen 0+1} : Finset ℕ),
      i ≤ a ∧ (i,a-i) ∉ ps_shape a P Q := by
  intro i hi
  have hr : P.colLen 0 ≤ i ∧ i ≤ P.colLen 0+1 := by
    simp at hi
    omega
  refine ⟨by omega,?_⟩
  simp only [ps_shape,mem_union,ps_mem_base]
  intro he
  rcases he with (he|he)|he
  · omega
  · have := ps_arm_row a he
    omega
  · have := ps_leg_col a he
    omega

/-- 一条横臂与另一条纵臂的重叠迫使至少两格新加入。 -/
theorem ps_cross_gain (a : ℕ) (P Q P' Q' : YoungDiagram)
    (h : P.colLen 0+Q.colLen 0<a) (hc : ¬ Disjoint (ps_arm a P) (ps_leg a Q')) :
    2 ≤ (ps_shape a P' Q' \ ps_shape a P Q).card := by
  rw [disjoint_left] at hc
  push Not at hc
  obtain ⟨⟨i,j⟩,hi,hj⟩ := hc
  have hi' := ps_arm_row a hi
  have hj' := ps_leg_col a hj
  let D := ({P.colLen 0,P.colLen 0+1} : Finset ℕ).map (ps_diag a)
  have hD : D.card=2 := by simp [D]
  suffices hh : D ⊆ ps_shape a P' Q' \ ps_shape a P Q by
    exact hD ▸ card_le_card hh
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
  obtain ⟨hra,hrn⟩ := ps_gap a P Q h r hr
  have hr₀ : P.colLen 0 ≤ r := by simp at hr; omega
  have hrq : a-r < Q'.colLen 0 := by omega
  have hh : (a-r,0) ∈ Q' := mem_iff_lt_colLen.mpr hrq
  refine mem_sdiff.mpr ⟨mem_union_right _ ((ps_mem_leg a Q' r (a-r)).mpr ⟨by omega,?_⟩),hrn⟩
  simpa [show r-(a-(a-r))=0 by omega] using hh


/-- 不同阶梯长度也会造成至少两格新加入。 -/
theorem ps_step_gain (a b : ℕ) (P Q P' Q' : YoungDiagram)
    (h : P.colLen 0+Q.colLen 0 < a) (hab : a < b) :
    2 ≤ (ps_shape b P' Q' \ ps_shape a P Q).card := by
  let D := ({P.colLen 0,P.colLen 0+1} : Finset ℕ).map (ps_diag a)
  have hD : D.card=2 := by simp [D]
  suffices hh : D ⊆ ps_shape b P' Q' \ ps_shape a P Q by
    exact hD ▸ card_le_card hh
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
  obtain ⟨hra,hrn⟩ := ps_gap a P Q h r hr
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _
    ((ps_mem_base b _).mpr (show r+(a-r)<b by omega))),hrn⟩

def ps_dist (A B : Finset ps_Cell) : ℕ := (A\B).card+(B\A).card

/-- 对同一阶梯，真实格差不超过原始标签格差。 -/
theorem ps_diff_le (a : ℕ) (P Q P' Q' : YoungDiagram) :
    (ps_shape a P Q \ ps_shape a P' Q').card ≤
      (P.cells\P'.cells).card+(Q.cells\Q'.cells).card := by
  calc
    _ ≤ ((ps_arm a P \ ps_arm a P') ∪ (ps_leg a Q \ ps_leg a Q')).card := by
      apply card_le_card
      intro x hx
      simp only [ps_shape,mem_sdiff,mem_union] at hx ⊢
      tauto
    _ ≤ (ps_arm a P \ ps_arm a P').card+(ps_leg a Q \ ps_leg a Q').card := card_union_le _ _
    _ = _ := by simp [ps_arm,ps_leg,← Finset.map_sdiff]

/-- 若无相反类型的交叠，则格差严格按标签分解。 -/
theorem ps_diff_eq (a : ℕ) (P Q P' Q' : YoungDiagram)
    (h : P.card+Q.card ≤ a)
    (hp : Disjoint (ps_arm a P) (ps_leg a Q'))
    (hq : Disjoint (ps_leg a Q) (ps_arm a P')) :
    (ps_shape a P Q \ ps_shape a P' Q').card =
      (P.cells\P'.cells).card+(Q.cells\Q'.cells).card := by
  have he : ps_shape a P Q \ ps_shape a P' Q' =
      (ps_arm a P \ ps_arm a P') ∪ (ps_leg a Q \ ps_leg a Q') := by
    ext x
    have h₁ := fun (h : x ∈ ps_base a) => disjoint_left.mp (ps_base_arm a P) h
    have h₂ := fun (h : x ∈ ps_base a) => disjoint_left.mp (ps_base_leg a Q) h
    have h₃ := fun (h : x ∈ ps_arm a P) => disjoint_left.mp hp h
    have h₄ := fun (h : x ∈ ps_leg a Q) => disjoint_left.mp hq h
    simp only [ps_shape,mem_sdiff,mem_union]
    tauto
  rw [he,card_union_of_disjoint ((ps_arm_leg a P Q h).mono sdiff_subset sdiff_subset)]
  simp [ps_arm,ps_leg,← Finset.map_sdiff]

theorem ps_gain_balance (A B C D : Finset ps_Cell)
    (hc : A.card+B.card=C.card+D.card)
    (hd : ps_dist A C+ps_dist B D ≤ 2) :
    (A\C).card+(B\D).card ≤ 1 ∧ (C\A).card+(D\B).card ≤ 1 := by
  have h₁ := card_sdiff_add_card_inter A C
  have h₂ := card_sdiff_add_card_inter C A
  have h₃ := card_sdiff_add_card_inter B D
  have h₄ := card_sdiff_add_card_inter D B
  rw [inter_comm C A] at h₂
  rw [inter_comm D B] at h₄
  unfold ps_dist at hd
  omega

/-- 单格增减的范围内，严格剩余排除横纵相消。 -/
theorem ps_small_diff (a : ℕ) (P Q P' Q' : YoungDiagram)
    (h : P.card+Q.card < a) (h' : P'.card+Q'.card < a)
    (h₁ : (ps_shape a P Q \ ps_shape a P' Q').card ≤ 1)
    (h₂ : (ps_shape a P' Q' \ ps_shape a P Q).card ≤ 1) :
    ps_dist (ps_shape a P Q) (ps_shape a P' Q') =
      ps_dist P.cells P'.cells+ps_dist Q.cells Q'.cells := by
  have hp : Disjoint (ps_arm a P) (ps_leg a Q') := by
    by_contra hn
    have := ps_cross_gain a P Q P' Q' (by have := ps_height_le P; have := ps_height_le Q; omega) hn
    omega
  have hq : Disjoint (ps_arm a P') (ps_leg a Q) := by
    by_contra hn
    have := ps_cross_gain a P' Q' P Q (by have := ps_height_le P'; have := ps_height_le Q'; omega) hn
    omega
  rw [ps_dist,ps_diff_eq a P Q P' Q' h.le hp hq.symm,
    ps_diff_eq a P' Q' P Q h'.le hq hp.symm]
  unfold ps_dist
  omega

/-- 两族共同的标签：j 为剖面偏移，其余四个量是真实杨图。 -/
@[ext] structure ps_Label where
  j : ℤ
  P : YoungDiagram
  Q : YoungDiagram
  R : YoungDiagram
  S : YoungDiagram

def ps_u (x : ps_Label) : ℕ := x.P.card+x.Q.card+x.R.card+x.S.card

/-- δ=1 是平方族，δ=0 是乘积族。 -/
abbrev ps_L (δ h : ℕ) := {x : ps_Label // (ps_u x : ℤ) = h-x.j*(x.j+δ)}

def ps_a (k : ℕ) (x : ps_Label) : ℕ := ((k : ℤ)+x.j).toNat
def ps_b (δ k : ℕ) (x : ps_Label) : ℕ := ((k : ℤ)-x.j-δ).toNat

theorem ps_profile (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ+1≤k) (x : ps_L δ h) :
    (ps_a k x : ℤ)=(k : ℤ)+x.val.j ∧
    (ps_b δ k x : ℤ)=(k : ℤ)-x.val.j-δ ∧
    ps_u x < ps_a k x ∧ ps_u x < ps_b δ k x := by
  have he := x.property
  change (ps_u x.val : ℤ) = h-x.val.j*(x.val.j+δ) at he
  have hj (j : ℤ) : 0 ≤ j*(j+1) := by
    by_cases hj : 0≤j
    · positivity
    · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
  have hk' : (h : ℤ)+δ+1 ≤ (k : ℤ) := by exact_mod_cast hk
  have ha : (ps_u x.val : ℤ) < k+x.val.j := by
    rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl
    · simp only [Nat.cast_zero,add_zero] at he hk' ⊢
      nlinarith only [he,hk',hj x.val.j]
    · simp only [Nat.cast_one] at he hk' ⊢
      nlinarith only [he,hk',sq_nonneg (x.val.j+1)]
  have hb : (ps_u x.val : ℤ) < k-x.val.j-δ := by
    rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl
    · simp only [Nat.cast_zero,add_zero,sub_zero] at he hk' ⊢
      nlinarith only [he,hk',hj (-x.val.j)]
    · simp only [Nat.cast_one] at he hk' ⊢
      nlinarith only [he,hk',sq_nonneg x.val.j]
  have hcastA : (ps_a k x : ℤ) = k+x.val.j := Int.toNat_of_nonneg (by omega)
  have hcastB : (ps_b δ k x : ℤ) = k-x.val.j-δ := Int.toNat_of_nonneg (by omega)
  exact ⟨hcastA,hcastB,by omega,by omega⟩
def ps_U (k : ℕ) (x : ps_Label) := ps_diagram (ps_a k x) x.P x.Q
def ps_V (δ k : ℕ) (x : ps_Label) := ps_diagram (ps_b δ k x) x.R x.S

/-- 第一边界仍满足非严格的剩余约束。 -/
theorem ps_profile_weak (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ≤k) (x : ps_L δ h) :
    (ps_a k x : ℤ)=(k : ℤ)+x.val.j ∧
    (ps_b δ k x : ℤ)=(k : ℤ)-x.val.j-δ ∧
    ps_u x ≤ ps_a k x ∧ ps_u x ≤ ps_b δ k x := by
  obtain ⟨ha,hb,hua,hub⟩ := ps_profile δ h (k+1) hδ (by omega) x
  have hca : (ps_a k x : ℤ)=k+x.val.j := Int.toNat_of_nonneg (by omega)
  have hcb : (ps_b δ k x : ℤ)=k-x.val.j-δ := Int.toNat_of_nonneg (by omega)
  exact ⟨hca,hcb,by omega,by omega⟩

theorem ps_total (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ≤k) (x : ps_L δ h) :
    2*((ps_U k x).card+(ps_V δ k x).card) = 2*(k*(k+1-δ)+h) := by
  obtain ⟨ha,hb,hu,hv⟩ := ps_profile_weak δ h k hδ hk x
  have he := x.property
  have hU : (ps_U k x).card = (ps_base (ps_a k x)).card+x.val.P.card+x.val.Q.card :=
    ps_shape_card _ _ _ (by unfold ps_u at hu; omega)
  have hV : (ps_V δ k x).card = (ps_base (ps_b δ k x)).card+x.val.R.card+x.val.S.card :=
    ps_shape_card _ _ _ (by unfold ps_u at hv; omega)
  have h₁ := ps_base_card (ps_a k x)
  have h₂ := ps_base_card (ps_b δ k x)
  rw [hU,hV]
  have hnat : δ≤k+1 := by omega
  zify [hnat] at h₁ h₂ ⊢
  rw [ha] at h₁
  rw [hb] at h₂
  unfold ps_u at he
  push_cast at he
  rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;> norm_num at h₁ h₂ he ⊢ <;> nlinarith only [h₁,h₂,he]


def ps_real (δ k : ℕ) (x y : ps_Label) :=
  ps_dist (ps_U k x).cells (ps_U k y).cells + ps_dist (ps_V δ k x).cells (ps_V δ k y).cells

def ps_raw (x y : ps_Label) :=
  ps_dist x.P.cells y.P.cells + ps_dist x.Q.cells y.Q.cells +
    ps_dist x.R.cells y.R.cells + ps_dist x.S.cells y.S.cells

/-- 真实总格差至多二时，剖面不变，且标签格差精确等于真实格差。 -/
theorem ps_small (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ+1≤k)
    (x y : ps_L δ h) (hd : ps_real δ k x y ≤ 2) :
    x.val.j=y.val.j ∧ ps_real δ k x y=ps_raw x y := by
  obtain ⟨ha,hb,hux,hvx⟩ := ps_profile δ h k hδ hk x
  obtain ⟨ha',hb',huy,hvy⟩ := ps_profile δ h k hδ hk y
  unfold ps_u at hux hvx huy hvy
  have hx₁ : x.val.P.card+x.val.Q.card < ps_a k x := by omega
  have hx₂ : x.val.R.card+x.val.S.card < ps_b δ k x := by omega
  have hy₁ : y.val.P.card+y.val.Q.card < ps_a k y := by omega
  have hy₂ : y.val.R.card+y.val.S.card < ps_b δ k y := by omega
  have hcard : (ps_U k x).card+(ps_V δ k x).card=(ps_U k y).card+(ps_V δ k y).card := by
    have := ps_total δ h k hδ (by omega) x
    have := ps_total δ h k hδ (by omega) y
    omega
  obtain ⟨hl,hr⟩ := ps_gain_balance _ _ _ _ hcard hd
  change (ps_shape (ps_a k x) x.val.P x.val.Q \ ps_shape (ps_a k y) y.val.P y.val.Q).card+
    (ps_shape (ps_b δ k x) x.val.R x.val.S \ ps_shape (ps_b δ k y) y.val.R y.val.S).card ≤ 1 at hl
  change (ps_shape (ps_a k y) y.val.P y.val.Q \ ps_shape (ps_a k x) x.val.P x.val.Q).card+
    (ps_shape (ps_b δ k y) y.val.R y.val.S \ ps_shape (ps_b δ k x) x.val.R x.val.S).card ≤ 1 at hr
  have hj : x.val.j=y.val.j := by
    rcases lt_trichotomy x.val.j y.val.j with h|h|h
    · have := ps_step_gain _ _ x.val.P x.val.Q y.val.P y.val.Q (by have := ps_height_le x.val.P; have := ps_height_le x.val.Q; omega) (show ps_a k x < ps_a k y by omega)
      omega
    · exact h
    · have := ps_step_gain _ _ y.val.P y.val.Q x.val.P x.val.Q (by have := ps_height_le y.val.P; have := ps_height_le y.val.Q; omega) (show ps_a k y < ps_a k x by omega)
      omega
  have haeq : ps_a k x=ps_a k y := by omega
  have hbeq : ps_b δ k x=ps_b δ k y := by omega
  refine ⟨hj,?_⟩
  change ps_dist (ps_shape (ps_a k x) x.val.P x.val.Q) (ps_shape (ps_a k y) y.val.P y.val.Q)+
    ps_dist (ps_shape (ps_b δ k x) x.val.R x.val.S) (ps_shape (ps_b δ k y) y.val.R y.val.S)=ps_raw x y
  rw [←haeq] at hy₁
  rw [←hbeq] at hy₂
  rw [←haeq,←hbeq] at hl hr ⊢
  rw [ps_small_diff _ _ _ _ _ hx₁ hy₁ (by omega) (by omega),
    ps_small_diff _ _ _ _ _ hx₂ hy₂ (by omega) (by omega)]
  unfold ps_raw
  omega

theorem ps_adj_iff (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ+1≤k)
    (x y : ps_L δ h) : ps_real δ k x y=2 ↔ x.val.j=y.val.j ∧ ps_raw x y=2 := by
  constructor
  · intro he
    obtain ⟨hj,hd⟩ := ps_small δ h k hδ hk x y he.le
    exact ⟨hj,hd.symm.trans he⟩
  · rintro ⟨hj,he⟩
    have ha : ps_a k x=ps_a k y := by simp [ps_a,hj]
    have hb : ps_b δ k x=ps_b δ k y := by simp [ps_b,hj]
    have hl : ps_real δ k x y ≤ ps_raw x y := by
      unfold ps_real ps_raw ps_U ps_V ps_dist
      simp only [ps_diagram]
      rw [←ha,←hb]
      have := ps_diff_le (ps_a k x) x.val.P x.val.Q y.val.P y.val.Q
      have := ps_diff_le (ps_a k x) y.val.P y.val.Q x.val.P x.val.Q
      have := ps_diff_le (ps_b δ k x) x.val.R x.val.S y.val.R y.val.S
      have := ps_diff_le (ps_b δ k x) y.val.R y.val.S x.val.R x.val.S
      omega
    exact (ps_small δ h k hδ hk x y (hl.trans he.le)).2.trans he

def ps_G (δ h k : ℕ) : SimpleGraph (ps_L δ h) where
  Adj x y := ps_real δ k x y=2
  symm := ⟨by intro x y h; simpa [ps_real,ps_dist,add_comm,add_left_comm,add_assoc] using h⟩
  loopless := ⟨by intro x; simp [ps_real,ps_dist]⟩

/-- 两个稳定区间上的标签保持同型（δ=1 平方族，δ=0 乘积族）。 -/
theorem ps_stability (δ h k k' : ℕ) (hδ : δ≤1) (hk : h+δ+1≤k) (hk' : h+δ+1≤k') :
    ps_G δ h k=ps_G δ h k' := by
  ext x y
  exact (ps_adj_iff δ h k hδ hk x y).trans (ps_adj_iff δ h k' hδ hk' x y).symm

/-- 稳定区间中的标签坐标互不混淆。 -/
theorem ps_coord_inj (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ+1≤k) :
    Function.Injective (fun x : ps_L δ h => (ps_U k x,ps_V δ k x)) := by
  intro x y e
  change (ps_U k x,ps_V δ k x)=(ps_U k y,ps_V δ k y) at e
  have hz : ps_real δ k x y=0 := by
    unfold ps_real; rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]; simp [ps_dist]
  obtain ⟨hj,hr⟩ := ps_small δ h k hδ hk x y (by omega)
  unfold ps_raw ps_dist at hr
  have same (A B : YoungDiagram) (h₁ : (A.cells\B.cells).card=0) (h₂ : (B.cells\A.cells).card=0) :
      A=B := YoungDiagram.ext_iff.mpr (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₁))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₂)))
  apply Subtype.ext
  apply ps_Label.ext hj <;> apply same <;> omega
end PartitionStaircase
