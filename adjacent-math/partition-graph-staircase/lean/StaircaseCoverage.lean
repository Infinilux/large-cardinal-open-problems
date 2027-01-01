module
public import StaircaseEdgeCount
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
open Finset YoungDiagram
namespace PartitionStaircase

/-- 右下角与不同的正行长一一对应。 -/
def pd_corners (D : YoungDiagram) : Finset ps_Cell :=
  D.cells.filter (fun z => (z.1+1,z.2)∉D ∧ (z.1,z.2+1)∉D)

def pd_d (D : YoungDiagram) : ℕ := ((range (D.colLen 0)).image D.rowLen).card

theorem pd_corner_mem (D : YoungDiagram) (i j : ℕ) :
    (i,j)∈pd_corners D ↔ D.rowLen i=j+1 ∧ D.colLen j=i+1 := by
  rw [pd_corners,mem_filter]
  change ((i,j)∈D ∧ (i+1,j)∉D ∧ (i,j+1)∉D) ↔ _
  simp only [mem_iff_lt_rowLen,not_lt]
  constructor
  · rintro ⟨h,hl,hr⟩
    have h₁ : i < D.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
    have h₂ : D.colLen j ≤ i+1 := Nat.not_lt.mp (fun h => Nat.not_lt_of_ge hl (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)))
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨by omega,?_,by omega⟩
    by_contra! h
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
    omega

theorem pd_drop (D : YoungDiagram) (i : ℕ) :
    D.rowLen (i+1) < D.rowLen i ↔ ∃ j, (i,j)∈pd_corners D := by
  constructor
  · intro h
    let j := D.rowLen i-1
    have hi : i < D.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by dsimp [j]; omega))
    have hnot : ¬i+1 < D.colLen j := by
      intro h'
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h')
      dsimp [j] at this; omega
    exact ⟨j,(pd_corner_mem _ _ _).mpr ⟨by dsimp [j]; omega,by omega⟩⟩
  · rintro ⟨j,hj⟩
    obtain ⟨h₁,h₂⟩ := (pd_corner_mem _ _ _).mp hj
    by_contra! h
    have : i+1 < D.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
    omega

theorem pd_d_eq (D : YoungDiagram) : pd_d D=(pd_corners D).card := by
  have he : (pd_corners D).image (fun z => z.2+1)=(range (D.colLen 0)).image D.rowLen := by
    ext l
    constructor
    · rintro h
      obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hr,hc⟩ := (pd_corner_mem _ _ _).mp hm
      have hi : i < D.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
      exact mem_image.mpr ⟨i,mem_range.mpr hi,hr⟩
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      let S := (range (D.colLen 0)).filter (fun k => D.rowLen k=D.rowLen i)
      have hS : i∈S := mem_filter.mpr ⟨hi,rfl⟩
      let m := S.max' ⟨i,hS⟩
      have hm := mem_filter.mp (S.max'_mem ⟨i,hS⟩)
      have hmi : D.rowLen m=D.rowLen i := hm.2
      have hpos : 0 < D.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (mem_range.mp hi))
      have hd : D.rowLen (m+1) < D.rowLen m := by
        by_contra! h
        have ha := D.rowLen_anti m (m+1) (by omega)
        have h' : m+1 < D.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
        have hh := S.le_max' (m+1) (mem_filter.mpr ⟨mem_range.mpr h',by omega⟩)
        change m+1 ≤ m at hh
        omega
      obtain ⟨j,hj⟩ := (pd_drop D m).mp hd
      exact mem_image.mpr ⟨(m,j),hj,by have hrow := ((pd_corner_mem _ _ _).mp hj).1; change j+1=D.rowLen i; omega⟩
  rw [pd_d,←he,card_image_of_injOn]
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk e
  obtain ⟨_,h₁⟩ := (pd_corner_mem _ _ _).mp hi
  obtain ⟨_,h₂⟩ := (pd_corner_mem _ _ _).mp hk
  simp only at e
  have : j=l := by omega
  subst l
  congr 1; omega

theorem pd_corner_transpose (D : YoungDiagram) (i j : ℕ) :
    (i,j)∈pd_corners D.transpose ↔ (j,i)∈pd_corners D := by
  simp [pd_corner_mem,and_comm]

/-- 缺格 (p,r) 把全部角单射到 p 个行位置和 r 个列位置。 -/
def pd_index (p : ℕ) (z : ps_Cell) : ℕ := if z.1 < p then z.1 else p+z.2

theorem pd_index_subset (D : YoungDiagram) (p r : ℕ) (hm : (p,r)∉D) :
    (pd_corners D).image (pd_index p) ⊆ range (p+r) := by
  rintro z hz
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hz
  have hcell : (i,j)∈D := (mem_filter.mp hi).1
  have h : i < p ∨ j < r := by
    by_contra! hn
    exact hm (D.up_left_mem hn.1 hn.2 hcell)
  simp only [pd_index,mem_range]
  split_ifs <;> omega

theorem pd_index_inj (D : YoungDiagram) (p : ℕ) : Set.InjOn (pd_index p) (pd_corners D) := by
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
  obtain ⟨h₁,h₂⟩ := (pd_corner_mem _ _ _).mp hi
  obtain ⟨h₃,h₄⟩ := (pd_corner_mem _ _ _).mp hk
  simp only [pd_index] at he
  split_ifs at he with h h' h' <;> try omega
  · subst k; congr 1; omega
  · have : j=l := by omega
    subst l; congr 1; omega

theorem pd_d_le (D : YoungDiagram) (p r : ℕ) (hm : (p,r)∉D) : pd_d D ≤ p+r := by
  simpa [pd_d_eq,card_image_of_injOn (pd_index_inj D p)] using card_le_card (pd_index_subset D p r hm)

theorem pd_base_subset (D : YoungDiagram) : ps_base (pd_d D)⊆D.cells := by
  rintro ⟨i,j⟩ hi
  by_contra hm
  have := pd_d_le D i j hm
  have := (ps_mem_base _ _).mp hi
  omega

theorem pd_rows (D : YoungDiagram) (p r : ℕ) (hm : (p,r)∉D) (hd : pd_d D=p+r) :
    (∀ i < p, D.rowLen (i+1) < D.rowLen i) ∧ (∀ j < r, D.colLen (j+1) < D.colLen j) := by
  have he : (pd_corners D).image (pd_index p)=range (p+r) :=
    eq_of_subset_of_card_le (pd_index_subset D p r hm) (by rw [card_range,card_image_of_injOn (pd_index_inj D p),←pd_d_eq,hd])
  constructor
  · intro i hi
    have h : i∈(pd_corners D).image (pd_index p) := he ▸ mem_range.mpr (by omega)
    obtain ⟨⟨s,t⟩,hs,ht⟩ := mem_image.mp h
    simp only [pd_index] at ht
    split_ifs at ht <;> try omega
    subst s
    exact (pd_drop _ _).mpr ⟨t,hs⟩
  · intro j hj
    have h : p+j∈(pd_corners D).image (pd_index p) := he ▸ mem_range.mpr (by omega)
    obtain ⟨⟨s,t⟩,hs,ht⟩ := mem_image.mp h
    simp only [pd_index] at ht
    split_ifs at ht <;> try omega
    have : t=j := by omega
    subst t
    simpa using (pd_drop D.transpose j).mpr ⟨s,(pd_corner_transpose _ _ _).mpr hs⟩

theorem pd_rows_bound (D : YoungDiagram) (p a : ℕ) (_hp : p ≤ a)
    (hd : ∀ i < p, D.rowLen (i+1) < D.rowLen i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p) :
    D.rowLen j+j ≤ D.rowLen i+i := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j hij ih =>
    have := hd j (by omega)
    have := ih (by omega)
    omega

/-- 从实际图形截取横臂；逐行严格下降使平移后的图形仍是杨图。 -/
def pd_arm (D : YoungDiagram) (a p : ℕ) (hp : p ≤ a)
    (hd : ∀ i < p, D.rowLen (i+1) < D.rowLen i) : YoungDiagram where
  cells := ((range p).product (range (D.rowLen 0))).filter (fun z => (z.1,a-z.1+z.2)∈D)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h hz
    have hki : k ≤ i := h.1
    have hlj : l ≤ j := h.2
    change (i,j)∈((range p).product (range (D.rowLen 0))).filter (fun z => (z.1,a-z.1+z.2)∈D) at hz
    change (k,l)∈((range p).product (range (D.rowLen 0))).filter (fun z => (z.1,a-z.1+z.2)∈D)
    obtain ⟨hbox,hD⟩ := mem_filter.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hbox
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hrow : a-i+j < D.rowLen i := mem_iff_lt_rowLen.mp hD
    have := pd_rows_bound D p a hp hd hki (by omega)
    have hrow' : a-k+l < D.rowLen k := by omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_iff_lt_rowLen.mpr hrow'⟩

theorem pd_arm_mem (D : YoungDiagram) (a p : ℕ) (hp : p ≤ a)
    (hd : ∀ i < p, D.rowLen (i+1) < D.rowLen i) (i j : ℕ) :
    (i,j)∈pd_arm D a p hp hd ↔ i < p ∧ (i,a-i+j)∈D := by
  change (i,j)∈((range p).product (range (D.rowLen 0))).filter (fun z => (z.1,a-z.1+z.2)∈D) ↔ _
  constructor
  · intro h; obtain ⟨hh,hm⟩ := mem_filter.mp h; exact ⟨mem_range.mp (mem_product.mp hh).1,hm⟩
  · rintro ⟨hi,hm⟩
    have := D.rowLen_anti 0 i (by omega)
    have hrow : a-i+j < D.rowLen i := mem_iff_lt_rowLen.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (by omega)⟩,hm⟩

/-- 单个小剩余杨图的真实阶梯分解，不调用原论文分类作为假设。 -/
theorem pd_decompose (D : YoungDiagram) (a : ℕ) (hd : pd_d D=a)
    (hc : D.card ≤ (ps_base a).card+a) :
    ∃ P Q : YoungDiagram, P.card+Q.card ≤ a ∧ D=ps_diagram a P Q := by
  have hb : ps_base a⊆D.cells := hd ▸ pd_base_subset D
  have hmissing : ∃ p ≤ a, (p,a-p)∉D := by
    by_contra! hn
    have hs : ps_base (a+1)⊆D.cells := by
      rintro ⟨i,j⟩ h
      have := (ps_mem_base _ _).mp h
      by_cases h' : i+j < a
      · exact hb ((ps_mem_base _ _).mpr h')
      · have := hn i (by omega)
        rwa [show a-i=j by omega] at this
    have := card_le_card hs
    change (ps_base (a+1)).card ≤ D.card at this
    rw [pb_base_succ_card] at this
    omega
  obtain ⟨p,hp,hm⟩ := hmissing
  let r := a-p
  obtain ⟨hl,hr⟩ := pd_rows D p r hm (by omega)
  let P := pd_arm D a p hp hl
  let Q := pd_arm D.transpose a r (by omega) (by simpa using hr)
  have hP : ∀ i j, (i,j)∈ps_arm a P ↔ i < p ∧ a ≤ i+j ∧ (i,j)∈D := by
    intro i j
    rw [ps_mem_arm,pd_arm_mem]
    constructor
    · rintro ⟨h,hi,he⟩
      rw [Nat.add_sub_of_le h] at he
      exact ⟨hi,by omega,he⟩
    · rintro ⟨hi,h,he⟩
      have hh : a-i ≤ j := by omega
      exact ⟨hh,hi,by rwa [Nat.add_sub_of_le hh]⟩
  have hQ : ∀ i j, (i,j)∈ps_leg a Q ↔ j < r ∧ a ≤ i+j ∧ (i,j)∈D := by
    intro i j
    rw [ps_mem_leg,pd_arm_mem]
    constructor
    · rintro ⟨h,hj,he⟩
      rw [Nat.add_sub_of_le h] at he
      exact ⟨hj,by omega,by simpa using he⟩
    · rintro ⟨hj,h,he⟩
      have hh : a-j ≤ i := by omega
      exact ⟨hh,hj,by rw [Nat.add_sub_of_le hh]; simpa using he⟩
  have he : ps_shape a P Q=D.cells := by
    ext ⟨i,j⟩
    simp only [ps_shape,mem_union,ps_mem_base,hP,hQ]
    constructor
    · rintro ((h|h)|h)
      · exact hb ((ps_mem_base _ _).mpr h)
      · exact h.2.2
      · exact h.2.2
    · intro h
      have hx : i < p ∨ j < r := by by_contra! hn; exact hm (D.up_left_mem hn.1 hn.2 h)
      by_cases hz : i+j < a
      · exact Or.inl (Or.inl hz)
      · rcases hx with hi|hj
        · exact Or.inl (Or.inr ⟨hi,by omega,h⟩)
        · exact Or.inr ⟨hj,by omega,h⟩
  have hdis : Disjoint (ps_arm a P) (ps_leg a Q) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨hi,h₁,_⟩ := (hP _ _).mp hi
    obtain ⟨hj,h₂,_⟩ := (hQ _ _).mp hj
    dsimp [r] at hj
    omega
  have hh : D.card=(ps_base a).card+P.card+Q.card := by
    rw [YoungDiagram.card,←he,ps_shape,card_union_of_disjoint (disjoint_union_left.mpr ⟨ps_base_leg _ _,hdis⟩),
      card_union_of_disjoint (ps_base_arm _ _)]
    simp [ps_arm,ps_leg]
  exact ⟨P,Q,by omega,YoungDiagram.ext_iff.mpr he.symm⟩

/-- 任一合法标签图在分割处上方的行长由横臂精确决定。 -/
theorem pd_shape_row (a : ℕ) (P Q : YoungDiagram) (p : ℕ)
    (hp : p ≤ a) (hq : Q.colLen 0 ≤ a-p) (i : ℕ) (hi : i ≤ p) :
    (ps_diagram a P Q).rowLen i=a-i+P.rowLen i := by
  apply Nat.le_antisymm
  · by_contra! h
    have hm : (i,a-i+P.rowLen i)∈ps_diagram a P Q := mem_iff_lt_rowLen.mpr h
    change (i,_)∈ps_shape a P Q at hm
    simp only [ps_shape,mem_union,ps_mem_base,ps_mem_arm,ps_mem_leg] at hm
    rcases hm with (h|⟨_,h⟩)|⟨_,h⟩
    · omega
    · rw [Nat.add_sub_cancel_left] at h
      exact (Nat.lt_irrefl _) (mem_iff_lt_rowLen.mp h)
    · have hh := mem_iff_lt_colLen.mp (Q.up_left_mem le_rfl (Nat.zero_le _) h)
      omega
  · by_contra! h
    have hm : (i,(ps_diagram a P Q).rowLen i)∉ps_diagram a P Q := fun h => (Nat.lt_irrefl _) (mem_iff_lt_rowLen.mp h)
    apply hm
    change (i,_)∈ps_shape a P Q
    by_cases h' : (ps_diagram a P Q).rowLen i < a-i
    · exact mem_union_left _ (mem_union_left _ ((ps_mem_base _ _).mpr (by omega)))
    · exact mem_union_left _ (mem_union_right _ ((ps_mem_arm _ _ _ _).mpr ⟨by omega,mem_iff_lt_rowLen.mpr (by omega)⟩))

theorem pd_shape_col (a : ℕ) (P Q : YoungDiagram) (r : ℕ)
    (hr : r ≤ a) (hp : P.colLen 0 ≤ a-r) (j : ℕ) (hj : j ≤ r) :
    (ps_diagram a P Q).colLen j=a-j+Q.rowLen j := by
  have ht : (ps_diagram a P Q).transpose=ps_diagram a Q P := by
    apply YoungDiagram.ext_iff.mpr
    ext ⟨i,j⟩
    change (i,j)∈(ps_diagram a P Q).transpose ↔ (i,j)∈ps_diagram a Q P
    rw [mem_transpose]
    change (j,i)∈ps_shape a P Q ↔ (i,j)∈ps_shape a Q P
    simp only [ps_shape,mem_union,ps_mem_base,ps_mem_arm,ps_mem_leg]
    rw [add_comm j i]
    tauto
  rw [←rowLen_transpose,ht]
  exact pd_shape_row a Q P r hr hp j hj

theorem pd_shape_d (a : ℕ) (P Q : YoungDiagram) (h : P.card+Q.card ≤ a) :
    pd_d (ps_diagram a P Q)=a := by
  let p := P.colLen 0
  let r := a-p
  have hp : p ≤ a := by have := ps_height_le P; omega
  have hq : Q.colLen 0 ≤ r := by have := ps_height_le P; have := ps_height_le Q; omega
  let D := ps_diagram a P Q
  change pd_d D=a
  have hm : (p,r)∉D := by
    change (p,r)∉ps_shape a P Q
    simp only [ps_shape,mem_union,ps_mem_base,not_or]
    refine ⟨⟨by omega,?_⟩,?_⟩
    · intro h; have := (ps_arm_row _ h).1; omega
    · intro h; have := (ps_leg_col _ h).1; omega
  refine le_antisymm (by have := pd_d_le D p r hm; omega) ?_
  have hs : range (p+r)⊆(pd_corners D).image (pd_index p) := by
    intro z hz
    have hz' := mem_range.mp hz
    by_cases hzp : z < p
    · have h₁ := pd_shape_row a P Q p hp hq z (by omega)
      have h₂ := pd_shape_row a P Q p hp hq (z+1) (by omega)
      have h₃ := P.rowLen_anti z (z+1) (by omega)
      change D.rowLen z=_ at h₁
      change D.rowLen (z+1)=_ at h₂
      obtain ⟨j,hj⟩ := (pd_drop D z).mp (by omega)
      exact mem_image.mpr ⟨(z,j),hj,by simp [pd_index,hzp]⟩
    · let j := z-p
      have h₁ := pd_shape_col a P Q r (by omega) (by omega) j (by omega)
      have h₂ := pd_shape_col a P Q r (by omega) (by omega) (j+1) (by omega)
      have h₃ := Q.rowLen_anti j (j+1) (by omega)
      change D.colLen j=_ at h₁
      change D.colLen (j+1)=_ at h₂
      obtain ⟨i,hi⟩ := (pd_drop D.transpose j).mp (by simp; omega)
      have hi' := (pd_corner_transpose _ _ _).mp hi
      have hcol := ((pd_corner_mem _ _ _).mp hi').2
      have hpi : p ≤ i := by omega
      exact mem_image.mpr ⟨(i,j),hi',by simp [pd_index,show ¬i < p by omega,j]; omega⟩
  have hh := card_le_card hs
  rw [card_range,card_image_of_injOn (pd_index_inj D p),←pd_d_eq] at hh
  change a ≤ pd_d D
  omega


def pd_rho (q : ℕ) : ℕ := Nat.sqrt (4*q+1)-1
def pd_q (δ h k : ℕ) : ℕ := k*(k+1-δ)+h

theorem pd_rho_eq (δ h k : ℕ) (hδ : δ ≤ 1) (hk : h+δ ≤ k) :
    pd_rho (pd_q δ h k)=2*k-δ := by
  rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl
  · have he : 2*k+1=Nat.sqrt (4*pd_q 0 h k+1) := Nat.eq_sqrt.mpr (by unfold pd_q; simp; constructor <;> nlinarith only [hk])
    unfold pd_rho; omega
  · have he : 2*k=Nat.sqrt (4*pd_q 1 h k+1) := Nat.eq_sqrt.mpr (by unfold pd_q; simp; constructor <;> nlinarith only [hk])
    unfold pd_rho; omega

/-- 原文 H(q) 的顶点不是预选标签，而是所有满足面积与不同正部件数的杨图对。 -/
abbrev pd_X (q : ℕ) := {z : YoungDiagram × YoungDiagram // z.1.card+z.2.card=q ∧ pd_d z.1+pd_d z.2=pd_rho q}

def pd_H (q : ℕ) : SimpleGraph (pd_X q) where
  Adj x y := ps_dist x.val.1.cells y.val.1.cells+ps_dist x.val.2.cells y.val.2.cells=2
  symm := ⟨by intro x y h; simpa [ps_dist,add_comm,add_left_comm,add_assoc] using h⟩
  loopless := ⟨by intro x; simp [ps_dist]⟩

def pd_coord (δ h k : ℕ) (hδ : δ ≤ 1) (hk : h+δ ≤ k) (x : ps_L δ h) : pd_X (pd_q δ h k) :=
  ⟨(ps_U k x,ps_V δ k x),by
    obtain ⟨ha,hb,hu,hv⟩ := ps_profile_weak δ h k hδ hk x
    have ht := ps_total δ h k hδ hk x
    unfold ps_u at hu hv
    change (ps_U k x).card+(ps_V δ k x).card=pd_q δ h k ∧ pd_d (ps_U k x)+pd_d (ps_V δ k x)=pd_rho (pd_q δ h k)
    unfold pd_q
    refine ⟨by omega,?_⟩
    rw [←pd_q,pd_rho_eq δ h k hδ hk,ps_U,ps_V,pd_shape_d _ _ _ (by omega),pd_shape_d _ _ _ (by omega)]
    omega⟩

/-- 反向重建唯一剖面和四个真实臂图，因而覆盖全部 H(q)。 -/
theorem pd_coord_bij (δ h k : ℕ) (hδ : δ ≤ 1) (hk : h+δ ≤ k) :
    Function.Bijective (pd_coord δ h k hδ hk) := by
  refine ⟨?_,?_⟩
  · intro x y e
    apply pc_coord_inj δ h k hδ hk
    exact congrArg (fun z : pd_X (pd_q δ h k) => (z.val.1.cells,z.val.2.cells)) e
  · rintro ⟨⟨U,V⟩,hs,hd⟩
    let a := pd_d U
    let b := pd_d V
    let j : ℤ := (a:ℤ)-k
    let u := (U.card-(ps_base a).card)+(V.card-(ps_base b).card)
    have hU : (ps_base a).card ≤ U.card := card_le_card (pd_base_subset U)
    have hV : (ps_base b).card ≤ V.card := card_le_card (pd_base_subset V)
    rw [pd_rho_eq δ h k hδ hk] at hd
    change a+b=2*k-δ at hd
    have ha : (a:ℤ)=k+j := by omega
    have hb : (b:ℤ)=k-j-δ := by omega
    have h₁ := ps_base_card a
    have h₂ := ps_base_card b
    have hres : (u:ℤ)=h-j*(j+δ) := by
      change U.card+V.card=k*(k+1-δ)+h at hs
      zify [show δ ≤ k+1 by omega] at h₁ h₂ hs
      dsimp [u]
      push_cast [hU,hV]
      rw [ha] at h₁
      rw [hb] at h₂
      rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;> norm_num at h₁ h₂ hs ⊢ <;> nlinarith only [h₁,h₂,hs]
    have hj (m : ℤ) : 0 ≤ m*(m+1) := by
      by_cases h : 0 ≤ m
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hbound : u ≤ a ∧ u ≤ b := by
      have hk' : (h:ℤ)+δ ≤ k := by exact_mod_cast hk
      zify
      rw [ha,hb,hres]
      rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;> norm_num at hk' ⊢
      · constructor <;> nlinarith only [hk',hj j,hj (-j)]
      · constructor <;> nlinarith only [hk',sq_nonneg (j+1),sq_nonneg j]
    obtain ⟨P,Q,hPQ,eU⟩ := pd_decompose U a rfl (by omega)
    obtain ⟨R,S,hRS,eV⟩ := pd_decompose V b rfl (by omega)
    let X : ps_Label := ⟨j,P,Q,R,S⟩
    have hu : ps_u X=u := by
      have h₁ : U.card=(ps_base a).card+P.card+Q.card := by rw [eU]; exact ps_shape_card a P Q hPQ
      have h₂ : V.card=(ps_base b).card+R.card+S.card := by rw [eV]; exact ps_shape_card b R S hRS
      simp only [X,ps_u,u]; omega
    let x : ps_L δ h := ⟨X,by rw [hu]; exact hres⟩
    have hax : ps_a k x=a := by change ((k:ℤ)+j).toNat=a; omega
    have hbx : ps_b δ k x=b := by change ((k:ℤ)-j-δ).toNat=b; omega
    refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change ps_diagram (ps_a k x) P Q=U; rw [hax,←eU]
    · change ps_diagram (ps_b δ k x) R S=V; rw [hbx,←eV]

theorem pd_iso (δ h k : ℕ) (hδ : δ ≤ 1) (hk : h+δ ≤ k) :
    ∃ e : ps_G δ h k ≃g pd_H (pd_q δ h k), ∀ x, e x=pd_coord δ h k hδ hk x :=
  ⟨⟨Equiv.ofBijective _ (pd_coord_bij δ h k hδ hk),by intro x y; rfl⟩,fun _ => rfl⟩

theorem pd_edge_card (δ h k : ℕ) (hδ : δ ≤ 1) (hk : h+δ ≤ k) :
    (pd_H (pd_q δ h k)).edgeSet.ncard=(ps_G δ h k).edgeSet.ncard := by
  have hf := pd_coord_bij δ h k hδ hk
  have he : Sym2.map (pd_coord δ h k hδ hk) '' (ps_G δ h k).edgeSet=(pd_H (pd_q δ h k)).edgeSet := by
    ext e
    constructor
    · rintro ⟨z,hz,rfl⟩
      induction z using Sym2.ind with | _ x y => exact hz
    · induction e using Sym2.ind with | _ x y =>
        obtain ⟨u,rfl⟩ := hf.2 x
        obtain ⟨v,rfl⟩ := hf.2 y
        exact fun h => ⟨s(u,v),h,rfl⟩
  rw [←he,Set.ncard_image_of_injective _ (Sym2.map.injective hf.1)]

/-- Conjecture 6.1：两个稳定区间中的全图同型。 -/
theorem pd_stability (δ h k k' : ℕ) (hδ : δ ≤ 1) (hk : h+δ+1 ≤ k) (hk' : h+δ+1 ≤ k') :
    ∃ g : pd_H (pd_q δ h k) ≃g pd_H (pd_q δ h k'),
      ∀ x, g (pd_coord δ h k hδ (by omega) x)=pd_coord δ h k' hδ (by omega) x := by
  obtain ⟨e,he⟩ := pd_iso δ h k hδ (by omega)
  obtain ⟨f,hf⟩ := pd_iso δ h k' hδ (by omega)
  let f' : ps_G δ h k ≃g pd_H (pd_q δ h k') := ⟨f.toEquiv,by
    rw [ps_stability δ h k k' hδ hk hk']; exact f.map_rel_iff⟩
  refine ⟨e.symm.trans f',fun x => ?_⟩
  change f (e.symm (pd_coord δ h k hδ (by omega) x))=_
  rw [←he,RelIso.symm_apply_apply,hf]

/-- Conjecture 6.1：首边界的两个真实 H(q) 边数差。 -/
theorem pd_square_difference (h : ℕ) :
    (pd_H (pd_q 1 h (h+1))).edgeSet.ncard-(pd_H (pd_q 1 h (h+2))).edgeSet.ncard=2*h^2+h+1 := by
  rw [pd_edge_card 1 h _ le_rfl (by omega),pd_edge_card 1 h _ le_rfl (by omega)]
  exact pc_square_difference h

theorem pd_product_difference (h : ℕ) (hh : 1 ≤ h) :
    (pd_H (pd_q 0 h h)).edgeSet.ncard-(pd_H (pd_q 0 h (h+1))).edgeSet.ncard=4*h^2-2*h+2 := by
  rw [pd_edge_card 0 h _ (by omega) (by omega),pd_edge_card 0 h _ (by omega) (by omega)]
  exact pc_product_difference h hh

end PartitionStaircase
