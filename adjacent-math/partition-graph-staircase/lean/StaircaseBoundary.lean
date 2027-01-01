module
public import StaircaseStability
public import Mathlib.Data.Set.Card
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section
open Finset YoungDiagram
namespace PartitionStaircase

/-! 第一边界的额外边分类、局部公式 (7)、(8) 与全体跨剖面边计数；全图标签覆盖和全部同剖面边的全局求和未计入。 -/

/-- 边界饱和时的横/纵分量均为一列。 -/
def pb_col (n : ℕ) : YoungDiagram where
  cells := (range n).product {0}
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h hmem
    change (i,j) ∈ (range n).product {0} at hmem
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hmem
    have hi' : i<n := Finset.mem_range.mp hi
    have hj' : j=0 := Finset.mem_singleton.mp hj
    have h₁ : k ≤ i := h.1
    have h₂ : l ≤ j := h.2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_singleton.mpr (by omega)⟩

@[simp] theorem pb_mem_col (n i j : ℕ) : (i,j) ∈ pb_col n ↔ i<n ∧ j=0 := by
  change (i,j) ∈ (range n).product {0} ↔ _
  simp [eq_comm]

@[simp] theorem pb_col_card (n : ℕ) : (pb_col n).card=n := by
  change ((range n).product ({0} : Finset ℕ)).card=n
  simp

theorem pb_col_height (n : ℕ) : (pb_col n).colLen 0=n := by
  rw [colLen_eq_card,col,filter_eq_self.mpr (fun x hx => by rcases x with ⟨i,j⟩; exact (pb_mem_col n i j).mp hx |>.2)]
  exact pb_col_card n

theorem pb_col_of_height {P : YoungDiagram} (h : P.card=P.colLen 0) :
    P=pb_col (P.colLen 0) := by
  have he : P.col 0 = P.cells := eq_of_subset_of_card_le (filter_subset _ _) (by
    rw [←colLen_eq_card]; exact h.le)
  exact YoungDiagram.ext_iff.mpr (by rw [← he,col_eq_prod]; rfl)

def pb_diag (a : ℕ) := (range (a+1)).map (ps_diag a)
def pb_gap (a p : ℕ) := ps_base a ∪ (pb_diag a).erase (p,a-p)

@[simp] theorem pb_mem_diag (a : ℕ) (x : ps_Cell) : x ∈ pb_diag a ↔ x.1+x.2=a :=
  ps_mem_diag _ _

theorem pb_gap_shape (a p : ℕ) (hp : p≤a) :
    ps_shape a (pb_col p) (pb_col (a-p))=pb_gap a p := by
  ext ⟨i,j⟩
  simp only [ps_shape,pb_gap,mem_union,mem_erase,pb_mem_diag,ps_mem_base,
    ps_mem_arm,ps_mem_leg,pb_mem_col,ne_eq,Prod.mk.injEq]
  omega

/-- 饱和分量纵横高度之和恰为阶梯长，唯一的外对角线缺口确定全部标签。 -/
theorem pb_saturate (a : ℕ) (P Q : YoungDiagram) (hc : P.card+Q.card≤a)
    (hh : a≤P.colLen 0+Q.colLen 0) :
    ∃ p≤a, P=pb_col p ∧ Q=pb_col (a-p) := by
  have hp := ps_height_le P
  have hq := ps_height_le Q
  refine ⟨P.colLen 0,by omega,pb_col_of_height (by omega),?_⟩
  rw [pb_col_of_height (show Q.card=Q.colLen 0 by omega)]
  congr 1
  omega

theorem pb_gap_missing (a p : ℕ) (_hp : p≤a) : (p,a-p) ∉ pb_gap a p := by
  simp [pb_gap,ps_mem_base]
  omega

/-- 若超出阶梯的格子仅位于第一外对角线，则两分量只能是一列。 -/
theorem pb_columns (a : ℕ) (P Q : YoungDiagram) (h : P.card+Q.card≤a)
    (hsub : ps_shape a P Q ⊆ ps_base a ∪ pb_diag a) :
    P=pb_col P.card ∧ Q=pb_col Q.card := by
  have hp := ps_height_le P
  have hq := ps_height_le Q
  constructor
  · have he : P.cells ⊆ P.col 0 := by
      rintro ⟨i,j⟩ hm
      have hi : i < P.colLen 0 := mem_iff_lt_colLen.mp (P.up_left_mem le_rfl (Nat.zero_le _) hm)
      have hk := hsub (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨(i,j),hm,rfl⟩)))
      change (i,a-i+j) ∈ ps_base a ∪ pb_diag a at hk
      simp only [mem_union,ps_mem_base,pb_mem_diag] at hk
      have hj : j=0 := by omega
      exact mem_filter.mpr ⟨hm,hj⟩
    have hc : P.card=P.colLen 0 := le_antisymm (by rw [colLen_eq_card]; exact card_le_card he) hp
    exact (pb_col_of_height hc).trans (congrArg pb_col hc.symm)
  · have he : Q.cells ⊆ Q.col 0 := by
      rintro ⟨i,j⟩ hm
      have hi : i < Q.colLen 0 := mem_iff_lt_colLen.mp (Q.up_left_mem le_rfl (Nat.zero_le _) hm)
      have hk := hsub (mem_union_right _ (mem_map.mpr ⟨(i,j),hm,rfl⟩))
      change (a-i+j,i) ∈ ps_base a ∪ pb_diag a at hk
      simp only [mem_union,ps_mem_base,pb_mem_diag] at hk
      have hj : j=0 := by omega
      exact mem_filter.mpr ⟨hm,hj⟩
    have hc : Q.card=Q.colLen 0 := le_antisymm (by rw [colLen_eq_card]; exact card_le_card he) hq
    exact (pb_col_of_height hc).trans (congrArg pb_col hc.symm)

theorem pb_zero (P : YoungDiagram) (h : P.card=0) : P=⊥ :=
  YoungDiagram.ext_iff.mpr (Finset.card_eq_zero.mp h)


theorem pb_two_gain {A B : Finset ps_Cell} {x y : ps_Cell}
    (hx : x∈B\A) (hy : y∈B\A) (hne : x≠y) : 2≤(B\A).card := by
  have h : ({x,y} : Finset ps_Cell) ⊆ B\A := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hx
    · obtain rfl := mem_singleton.mp hz
      exact hy
  simpa [card_pair hne] using card_le_card h

/-- 填补唯一缺口之后，单格增益排除所有更远的格子。 -/
theorem pb_target_subset (a p : ℕ) (hp : p≤a) (B : Finset ps_Cell)
    (hm : (p,a-p)∈B) (hg : (B\pb_gap a p).card≤1) :
    B ⊆ ps_base a ∪ pb_diag a := by
  intro x hx
  by_contra hn
  have hx' : x∉pb_gap a p := fun ht => hn (by
    rcases mem_union.mp ht with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_erase.mp h).2)
  have hne : x≠(p,a-p) := fun e => hn (e.symm ▸ mem_union_right _ ((pb_mem_diag a _).mpr (by simp; omega)))
  have := pb_two_gain (mem_sdiff.mpr ⟨hx,hx'⟩) (mem_sdiff.mpr ⟨hm,pb_gap_missing a p hp⟩) hne
  omega

/-- 同剖面的相反臂抵消，只可能是两枚移动缺口的饱和阶梯。 -/
theorem pb_same_cross (a : ℕ) (P Q P' Q' : YoungDiagram)
    (h : P.card+Q.card≤a) (h' : P'.card+Q'.card≤a)
    (hl : (ps_shape a P Q\ps_shape a P' Q').card≤1)
    (hg : (ps_shape a P' Q'\ps_shape a P Q).card≤1)
    (hc : ¬Disjoint (ps_arm a P) (ps_leg a Q')) :
    ∃ p q, p≤a ∧ q≤a ∧ P=pb_col p ∧ Q=pb_col (a-p) ∧
        P'=pb_col q ∧ Q'=pb_col (a-q) := by
  have hh : a≤P.colLen 0+Q.colLen 0 := by
    by_contra! hn
    have := ps_cross_gain a P Q P' Q' hn hc
    omega
  obtain ⟨p,hp,he,hf⟩ := pb_saturate a P Q h hh
  subst P
  subst Q
  rw [pb_gap_shape a p hp] at hl hg
  rw [disjoint_left] at hc
  push Not at hc
  obtain ⟨⟨i,j⟩,hi,hj⟩ := hc
  have h₁ := ps_arm_row a hi
  rw [pb_col_height] at h₁
  have h₂ := ps_leg_col a hj
  have hm : (a-p,0) ∈ Q' := mem_iff_lt_colLen.mpr (by omega)
  have hgap : (p,a-p)∈ps_shape a P' Q' :=
    mem_union_right _ ((ps_mem_leg a Q' p (a-p)).mpr ⟨by omega,by simpa [show p-(a-(a-p))=0 by omega] using hm⟩)
  obtain ⟨hP,hQ⟩ := pb_columns a P' Q' h' (pb_target_subset a p hp _ hgap hg)
  have ha : (ps_shape a (pb_col p) (pb_col (a-p))).card=(ps_base a).card+a := by
    rw [ps_shape_card _ _ _ (by simp; omega)]
    simp
    omega
  rw [pb_gap_shape a p hp] at ha
  have hb := ps_shape_card a P' Q' h'
  have hgain : 0 < (ps_shape a P' Q'\pb_gap a p).card :=
    card_pos.mpr ⟨(p,a-p),mem_sdiff.mpr ⟨hgap,pb_gap_missing a p hp⟩⟩
  have h₃ := card_sdiff_add_card_inter (pb_gap a p) (ps_shape a P' Q')
  have h₄ := card_sdiff_add_card_inter (ps_shape a P' Q') (pb_gap a p)
  rw [inter_comm (ps_shape a P' Q')] at h₄
  refine ⟨p,P'.card,hp,by omega,rfl,rfl,hP,?_⟩
  exact hQ.trans (congrArg pb_col (by omega))

theorem pb_same_extra (a : ℕ) (P Q P' Q' : YoungDiagram)
    (h : P.card+Q.card≤a) (h' : P'.card+Q'.card≤a)
    (hl : (ps_shape a P Q\ps_shape a P' Q').card≤1)
    (hg : (ps_shape a P' Q'\ps_shape a P Q).card≤1)
    (hne : ps_dist (ps_shape a P Q) (ps_shape a P' Q') ≠
      ps_dist P.cells P'.cells+ps_dist Q.cells Q'.cells) :
    ∃ p q, p≤a ∧ q≤a ∧ P=pb_col p ∧ Q=pb_col (a-p) ∧
        P'=pb_col q ∧ Q'=pb_col (a-q) := by
  by_cases hp : Disjoint (ps_arm a P) (ps_leg a Q')
  · by_cases hq : Disjoint (ps_arm a P') (ps_leg a Q)
    · exfalso
      apply hne
      rw [ps_dist,ps_diff_eq _ _ _ _ _ h hp hq.symm,ps_diff_eq _ _ _ _ _ h' hq hp.symm]
      unfold ps_dist
      omega
    · obtain ⟨q,p,hq',hp',h₁,h₂,h₃,h₄⟩ := pb_same_cross a P' Q' P Q h' h hg hl hq
      exact ⟨p,q,hp',hq',h₃,h₄,h₁,h₂⟩
  · exact pb_same_cross a P Q P' Q' h h' hl hg hp

/-- 同剖面的全部缺口位置形成完全图；标签边仅为相邻缺口。 -/
theorem pb_gap_dist (a p q : ℕ) (hp : p≤a) (hq : q≤a) :
    ps_dist (pb_gap a p) (pb_gap a q)=(if p=q then 0 else 2) := by
  by_cases h : p=q
  · subst q
    simp [ps_dist]
  have he (p q : ℕ) (hp : p≤a) (hq : q≤a) (h : p≠q) :
      pb_gap a p\pb_gap a q = {(q,a-q)} := by
    ext ⟨i,j⟩
    simp only [pb_gap,mem_sdiff,mem_union,mem_erase,pb_mem_diag,ps_mem_base,mem_singleton,
      ne_eq,Prod.mk.injEq]
    omega
  simp [ps_dist,he p q hp hq h,he q p hq hp (Ne.symm h),h]

theorem pb_col_dist (p q : ℕ) :
    ps_dist (pb_col p).cells (pb_col q).cells=(p-q)+(q-p) := by
  have hm (p q : ℕ) (h : p≤q) : (pb_col p).cells⊆(pb_col q).cells := by
    rintro ⟨i,j⟩ hi
    have hi' := (pb_mem_col p i j).mp hi
    exact (pb_mem_col q i j).mpr ⟨by omega,hi'.2⟩
  rcases le_total p q with h|h
  · rw [ps_dist,sdiff_eq_empty_iff_subset.mpr (hm p q h),card_empty,card_sdiff_of_subset (hm p q h)]
    simp only [show (pb_col p).cells.card=p from pb_col_card p,show (pb_col q).cells.card=q from pb_col_card q]
    omega
  · rw [ps_dist,sdiff_eq_empty_iff_subset.mpr (hm q p h),card_empty,card_sdiff_of_subset (hm q p h)]
    simp only [show (pb_col p).cells.card=p from pb_col_card p,show (pb_col q).cells.card=q from pb_col_card q]
    omega

theorem pb_raw_gap_dist (a p q : ℕ) (hp : p≤a) (hq : q≤a) :
    ps_dist (pb_col p).cells (pb_col q).cells+
      ps_dist (pb_col (a-p)).cells (pb_col (a-q)).cells=2*((p-q)+(q-p)) := by
  rw [pb_col_dist,pb_col_dist]
  omega


def pb_extra (a : ℕ) : SimpleGraph (Fin (a+1)) where
  Adj p q := ps_dist (pb_gap a p) (pb_gap a q)=2 ∧
    ps_dist (pb_col p).cells (pb_col q).cells+
      ps_dist (pb_col (a-p)).cells (pb_col (a-q)).cells≠2
  symm := ⟨by intro p q h; simpa [ps_dist,add_comm,add_left_comm,add_assoc] using h⟩
  loopless := ⟨by intro p; simp [ps_dist]⟩

theorem pb_extra_adj (a : ℕ) (p q : Fin (a+1)) :
    (pb_extra a).Adj p q ↔ p.val+1<q.val ∨ q.val+1<p.val := by
  change ps_dist (pb_gap a p) (pb_gap a q)=2 ∧
    ps_dist (pb_col p).cells (pb_col q).cells+
      ps_dist (pb_col (a-p)).cells (pb_col (a-q)).cells≠2 ↔ _
  rw [pb_gap_dist _ _ _ (by omega) (by omega),pb_raw_gap_dist _ _ _ (by omega) (by omega)]
  by_cases h : p.val=q.val
  · simp [h]
  · simp [h]
    omega

def pb_path (a : ℕ) : Set (Sym2 (Fin (a+1))) :=
  Set.range (fun i : Fin a => s(i.castSucc,i.succ))

theorem pb_path_mem (a : ℕ) (p q : Fin (a+1)) :
    s(p,q)∈pb_path a ↔ p.val+1=q.val ∨ q.val+1=p.val := by
  constructor
  · rintro ⟨i,hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left; rw [←h₁,←h₂]; rfl
    · right; rw [←h₁,←h₂]; rfl
  · rintro (h|h)
    · refine ⟨⟨p.val,by omega⟩,Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl,Fin.ext h⟩)⟩
    · refine ⟨⟨q.val,by omega⟩,Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl,Fin.ext h⟩)⟩

/-- 公式 (7)：真实移动缺口完全图减去标签路径所得的额外无向边数。 -/
theorem pb_same_count (a : ℕ) : (pb_extra a).edgeSet.ncard=a*(a-1)/2 := by
  classical
  let T : SimpleGraph (Fin (a+1)) := ⊤
  have hsub : pb_path a ⊆ T.edgeSet := by
    rintro e ⟨i,rfl⟩
    rw [SimpleGraph.mem_edgeSet,SimpleGraph.top_adj]
    exact (Fin.castSucc_lt_succ_iff.mpr le_rfl).ne
  have he : (pb_extra a).edgeSet=T.edgeSet\pb_path a := by
    ext e
    refine Sym2.ind ?_ e
    intro p q
    simp only [Set.mem_sdiff,SimpleGraph.mem_edgeSet,pb_extra_adj,T,SimpleGraph.top_adj,pb_path_mem,ne_eq,Fin.ext_iff]
    omega
  have hpath : (pb_path a).ncard=a := by
    unfold pb_path
    rw [Set.ncard_range_of_injective]
    · simp
    · intro i j h
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Fin.ext (congrArg (fun x : Fin (a+1) => x.val) h₁)
      · have e₁ := congrArg Fin.val h₁
        have e₂ := congrArg Fin.val h₂
        simp at e₁ e₂
        omega
  have hT : T.edgeSet.ncard=(a+1).choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset]
    change #(⊤ : SimpleGraph (Fin (a+1))).edgeFinset=(a+1).choose 2
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  rw [he,Set.ncard_sdiff hsub,hpath,hT,Nat.choose_succ_succ' a 1,Nat.choose_one_right]
  simp [Nat.choose_two_right]

/-- 第一对角线恰扩张为新一阶阶梯。 -/
theorem pb_base_succ (a : ℕ) : ps_base (a+1)=ps_base a ∪ pb_diag a := by
  ext x
  simp only [mem_union,ps_mem_base,pb_mem_diag]
  omega

theorem pb_gap_to_base (a p : ℕ) (hp : p≤a) :
    ps_base (a+1)\pb_gap a p={(p,a-p)} := by
  ext ⟨i,j⟩
  simp only [pb_base_succ,pb_gap,mem_union,mem_sdiff,mem_erase,pb_mem_diag,ps_mem_base,
    mem_singleton,ne_eq,Prod.mk.injEq]
  omega

theorem pb_gap_subset (a p : ℕ) : pb_gap a p⊆ps_base (a+1) := by
  rw [pb_base_succ,pb_gap]
  exact union_subset_union Subset.rfl (erase_subset _ _)

/-- 公式 (8) 中每一对合法缺口确实给出一条跨剖面边。 -/
theorem pb_cross_dist (a b p q : ℕ) (hb : 1≤b) (hp : p≤a) (hq : q<b) :
    ps_dist (pb_gap a p) (ps_base (a+1)) +
      ps_dist (ps_base b) (pb_gap (b-1) q)=2 := by
  have h := pb_gap_to_base (b-1) q (by omega)
  have hn : b-1+1=b := by omega
  rw [hn] at h
  have hsub := pb_gap_subset (b-1) q
  rw [hn] at hsub
  simp [ps_dist,sdiff_eq_empty_iff_subset.mpr (pb_gap_subset a p),pb_gap_to_base a p hp,
    h,sdiff_eq_empty_iff_subset.mpr hsub]

/-- 实际跨剖面边的旧、新标签注入，故不是单纯整数乘积。 -/
def pb_cross_pair (a b : ℕ) (pq : Fin (a+1) × Fin b) :
    (Finset ps_Cell × Finset ps_Cell) × (Finset ps_Cell × Finset ps_Cell) :=
  ((pb_gap a pq.1,ps_base b),(ps_base (a+1),pb_gap (b-1) pq.2))

theorem pb_cross_pair_inj (a b : ℕ) : Function.Injective (pb_cross_pair a b) := by
  rintro ⟨p,q⟩ ⟨p',q'⟩ h
  have h₁ : pb_gap a p=pb_gap a p' := congrArg (fun z => z.1.1) h
  have h₂ : pb_gap (b-1) q=pb_gap (b-1) q' := congrArg (fun z => z.2.2) h
  have hh₁ := pb_gap_dist a p p' (by omega) (by omega)
  have hh₂ := pb_gap_dist (b-1) q q' (by omega) (by omega)
  rw [h₁] at hh₁
  rw [h₂] at hh₂
  simp only [ps_dist,sdiff_self] at hh₁ hh₂
  split_ifs at hh₁ hh₂ with h₁' h₂' <;> try contradiction
  exact Prod.ext (Fin.ext h₁') (Fin.ext h₂')

theorem pb_cross_count (a b : ℕ) :
    (Set.range (pb_cross_pair a b)).ncard=(a+1)*b := by
  rw [Set.ncard_range_of_injective (pb_cross_pair_inj a b),Nat.card_prod]
  simp


theorem pb_base_succ_card (a : ℕ) : (ps_base (a+1)).card=(ps_base a).card+(a+1) := by
  have hd : Disjoint (ps_base a) (pb_diag a) := by
    rw [disjoint_left]
    intro x h₁ h₂
    rw [ps_mem_base] at h₁
    rw [pb_mem_diag] at h₂
    omega
  rw [pb_base_succ,card_union_of_disjoint hd]
  simp [pb_diag]

/-- 所有不同剖面的单格交换都属于 (8) 的实际跨边族。 -/
theorem pb_cross_classify (a b c d : ℕ) (x y : ps_Label)
    (hstep : a<c) (hprof : a+b=c+d) (h₀ : ps_u x≤a)
    (h₂ : y.R.card+y.S.card≤d)
    (hcard : (ps_shape a x.P x.Q).card+(ps_shape b x.R x.S).card=
      (ps_shape c y.P y.Q).card+(ps_shape d y.R y.S).card)
    (hg : (ps_shape c y.P y.Q\ps_shape a x.P x.Q).card+
      (ps_shape d y.R y.S\ps_shape b x.R x.S).card≤1) :
    c=a+1 ∧ d=b-1 ∧ ps_u x=a ∧ ∃ pq : Fin (a+1) × Fin b,
      ((ps_shape a x.P x.Q,ps_shape b x.R x.S),(ps_shape c y.P y.Q,ps_shape d y.R y.S)) =
      pb_cross_pair a b pq := by
  unfold ps_u at h₀
  have hxa : x.P.card+x.Q.card≤a := by omega
  have hh : a≤x.P.colLen 0+x.Q.colLen 0 := by
    by_contra! hn
    have := ps_step_gain a c x.P x.Q y.P y.Q hn hstep
    omega
  obtain ⟨p,hp,hP,hQ⟩ := pb_saturate a x.P x.Q hxa hh
  have hxcard : x.P.card+x.Q.card=a := by rw [hP,hQ,pb_col_card,pb_col_card]; omega
  let A := ps_shape a x.P x.Q
  let B := ps_shape b x.R x.S
  let C := ps_shape c y.P y.Q
  let D := ps_shape d y.R y.S
  change A.card+B.card=C.card+D.card at hcard
  change (C\A).card+(D\B).card≤1 at hg
  have hA : A=pb_gap a p := by unfold A; rw [hP,hQ,pb_gap_shape _ _ hp]
  have hB : B=ps_base b := by
    unfold B
    rw [pb_zero x.R (by omega),pb_zero x.S (by omega)]
    simp [ps_shape,ps_arm,ps_leg]
  have hgap : (p,a-p)∈C := mem_union_left _ (mem_union_left _ ((ps_mem_base c _).mpr (by simp; omega)))
  have hgain : 0<(C\A).card := card_pos.mpr ⟨_,mem_sdiff.mpr ⟨hgap,hA ▸ pb_gap_missing a p hp⟩⟩
  have hCsub := pb_target_subset a p hp C hgap (by rw [←hA]; omega)
  rw [←pb_base_succ] at hCsub
  have hC : C=ps_base (a+1) := Subset.antisymm hCsub (by
    intro z hz
    exact mem_union_left _ (mem_union_left _ ((ps_mem_base c _).mpr (by have := (ps_mem_base _ _).mp hz; omega))))
  have hc : c=a+1 := by
    by_contra hn
    have hm : (0,a+1)∈C := mem_union_left _ (mem_union_left _ ((ps_mem_base c _).mpr (by simp; omega)))
    rw [hC,ps_mem_base] at hm
    simp at hm
  have hd : d+1=b := by omega
  have hDsub : D⊆ps_base b := by
    intro z hz
    by_contra hn
    have hp' : 0<(D\B).card := card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,hB ▸ hn⟩⟩
    omega
  rw [←hd,pb_base_succ] at hDsub
  obtain ⟨hR,hS⟩ := pb_columns d y.R y.S h₂ hDsub
  have hAc := ps_shape_card a x.P x.Q hxa
  change A.card=_ at hAc
  have hDc := ps_shape_card d y.R y.S h₂
  change D.card=_ at hDc
  have h₁ := pb_base_succ_card a
  have h₂' := pb_base_succ_card d
  rw [hd] at h₂'
  rw [hB,hC,hAc,hDc] at hcard
  have hycard : y.R.card+y.S.card=d := by omega
  have hD : D=pb_gap (b-1) y.R.card := by
    unfold D
    rw [hR,hS,show y.S.card=d-y.R.card by omega,pb_gap_shape _ _ (by omega),show d=b-1 by omega]
    simp
  refine ⟨hc,by omega,by unfold ps_u; omega,⟨⟨p,by omega⟩,⟨y.R.card,by omega⟩⟩,?_⟩
  change ((A,B),(C,D))=_
  rw [hA,hB,hC,hD]
  rfl

theorem pb_label_cross (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ≤k) (x y : ps_L δ h)
    (hj : x.val.j<y.val.j) (he : ps_real δ k x y=2) :
    ps_u x=ps_a k x ∧ y.val.j=x.val.j+1 ∧ ∃ pq : Fin (ps_a k x+1) × Fin (ps_b δ k x),
      (((ps_U k x).cells,(ps_V δ k x).cells),((ps_U k y).cells,(ps_V δ k y).cells))=pb_cross_pair (ps_a k x) (ps_b δ k x) pq := by
  obtain ⟨ha,hb,h₀,_⟩ := ps_profile_weak δ h k hδ hk x
  obtain ⟨hc,hd,_,h₂⟩ := ps_profile_weak δ h k hδ hk y
  have hcard : (ps_U k x).card+(ps_V δ k x).card=(ps_U k y).card+(ps_V δ k y).card := by have := ps_total δ h k hδ hk x; have := ps_total δ h k hδ hk y; omega
  unfold ps_u at h₂
  obtain ⟨hs,_,hu,pq,he'⟩ := pb_cross_classify _ _ _ _ x y (by omega) (by omega) h₀ (by omega) hcard (ps_gain_balance _ _ _ _ hcard he.le).2
  exact ⟨hu,by omega,pq,he'⟩
/-- 在第一边界，左右饱和剖面分别是两个整根条件。 -/
theorem pb_saturation (δ h : ℕ) (hδ : δ≤1) (x : ps_L δ h) :
    (ps_u x=ps_a (h+δ) x ↔ x.val.j= -1 ∨ x.val.j= -(δ : ℤ)) ∧
    (ps_u x=ps_b δ (h+δ) x ↔ x.val.j=0 ∨ x.val.j=1-δ) := by
  obtain ⟨ha,hb,_,_⟩ := ps_profile_weak δ h (h+δ) hδ le_rfl x
  have he := x.property
  push_cast at ha hb
  have h₁ : (ps_a (h+δ) x : ℤ)-ps_u x=(x.val.j+1)*(x.val.j+δ) := by nlinarith only [ha,he]
  have h₂ : (ps_b δ (h+δ) x : ℤ)-ps_u x=x.val.j*(x.val.j+δ-1) := by nlinarith only [hb,he]
  constructor
  · rw [←Int.natCast_inj,eq_comm,←sub_eq_zero,h₁,mul_eq_zero]
    omega
  · rw [←Int.natCast_inj,eq_comm,←sub_eq_zero,h₂,mul_eq_zero]
    omega

abbrev pb_E := (Finset ps_Cell × Finset ps_Cell) × (Finset ps_Cell × Finset ps_Cell)

/-- 用剖面递增方向表示每一条实际跨剖面无向边。 -/
def pb_crossEdges (δ h : ℕ) : Set pb_E := {e | ∃ x y : ps_L δ h,
  x.val.j<y.val.j ∧ ps_real δ (h+δ) x y=2 ∧
    e=(((ps_U (h+δ) x).cells,(ps_V δ (h+δ) x).cells),((ps_U (h+δ) y).cells,(ps_V δ (h+δ) y).cells))}

theorem pb_cross_realize (δ h a b : ℕ) (j : ℤ) (hb₀ : 0<b)
    (ha : (a:ℤ)=h+δ+j) (hb : (b:ℤ)=h-j) (hs : (a:ℤ)=h-j*(j+δ)) :
    Set.range (pb_cross_pair a b) ⊆ pb_crossEdges δ h := by
  rintro e ⟨⟨p,q⟩,rfl⟩
  let X : ps_Label := ⟨j,pb_col p,pb_col (a-p),⊥,⊥⟩
  let Y : ps_Label := ⟨j+1,⊥,⊥,pb_col q,pb_col (b-1-q)⟩
  have hbot : (⊥:YoungDiagram).card=0 := rfl
  have hx : ps_u X=a := by simp [ps_u,X,hbot]; omega
  have hy : ps_u Y=b-1 := by simp [ps_u,Y,hbot]; omega
  let x : ps_L δ h := ⟨X,by rw [hx]; exact hs⟩
  let y : ps_L δ h := ⟨Y,by
    change (ps_u Y:ℤ)=h-(j+1)*(j+1+δ)
    rw [hy,Nat.cast_sub (show 1≤b by omega)]
    push_cast
    nlinarith only [ha,hb,hs]⟩
  have ha' : ps_a (h+δ) x=a := by change (((h+δ:ℕ):ℤ)+j).toNat=a; omega
  have hb' : ps_b δ (h+δ) x=b := by change (((h+δ:ℕ):ℤ)-j-δ).toNat=b; omega
  have hc' : ps_a (h+δ) y=a+1 := by change (((h+δ:ℕ):ℤ)+(j+1)).toNat=a+1; omega
  have hd' : ps_b δ (h+δ) y=b-1 := by change (((h+δ:ℕ):ℤ)-(j+1)-δ).toNat=b-1; omega
  have he : (((ps_U (h+δ) x).cells,(ps_V δ (h+δ) x).cells),((ps_U (h+δ) y).cells,(ps_V δ (h+δ) y).cells))=pb_cross_pair a b (p,q) := by
    change ((ps_shape (ps_a (h+δ) x) x.val.P x.val.Q,ps_shape (ps_b δ (h+δ) x) x.val.R x.val.S),
      (ps_shape (ps_a (h+δ) y) y.val.P y.val.Q,ps_shape (ps_b δ (h+δ) y) y.val.R y.val.S))=_
    rw [ha',hb',hc',hd']
    change ((ps_shape a (pb_col p) (pb_col (a-p)),ps_shape b ⊥ ⊥),
      (ps_shape (a+1) ⊥ ⊥,ps_shape (b-1) (pb_col q) (pb_col (b-1-q))))=_
    rw [pb_gap_shape _ _ (by omega),pb_gap_shape _ _ (by omega)]
    simp [pb_cross_pair,ps_shape,ps_arm,ps_leg]
  have hr := congrArg (fun z : pb_E => ps_dist z.1.1 z.2.1+ps_dist z.1.2 z.2.2) he
  exact ⟨x,y,show j<j+1 by omega,hr.trans (pb_cross_dist a b p q (by omega) (by omega) (by omega)),he.symm⟩

theorem pb_square_cross_count (h : ℕ) : (pb_crossEdges 1 h).ncard=(h+1)^2 := by
  have he : pb_crossEdges 1 h=Set.range (pb_cross_pair h (h+1)) := by
    ext E
    constructor
    · rintro ⟨x,y,hj,he,rfl⟩
      obtain ⟨hs,_,pq,he'⟩ := pb_label_cross 1 h (h+1) le_rfl le_rfl x y hj he
      have hj' := (pb_saturation 1 h le_rfl x).1.mp hs
      obtain ⟨ha,hb,_,_⟩ := ps_profile_weak 1 h (h+1) le_rfl le_rfl x
      have ha' : ps_a (h+1) x=h := by omega
      have hb' : ps_b 1 (h+1) x=h+1 := by omega
      rw [he']
      exact ⟨⟨⟨pq.1.val,by omega⟩,⟨pq.2.val,by omega⟩⟩,by simp [pb_cross_pair,ha',hb']⟩
    · exact fun hE => pb_cross_realize 1 h h (h+1) (-1) (by omega) (by omega) (by omega) (by omega) hE
  rw [he,pb_cross_count,pow_two]

theorem pb_product_cross_count (h : ℕ) (hh : 1≤h) : (pb_crossEdges 0 h).ncard=2*h*(h+1) := by
  let A := Set.range (pb_cross_pair (h-1) (h+1))
  let B := Set.range (pb_cross_pair h h)
  have he : pb_crossEdges 0 h=A∪B := by
    ext E
    constructor
    · rintro ⟨x,y,hj,he,rfl⟩
      obtain ⟨hs,_,pq,he'⟩ := pb_label_cross 0 h h (by omega) (by omega) x y hj he
      have hj' := (pb_saturation 0 h (by omega) x).1.mp hs
      obtain ⟨ha,hb,_,_⟩ := ps_profile_weak 0 h h (by omega) (by omega) x
      simp only [Nat.add_zero]
      rw [he']
      rcases hj' with hj'|hj'
      · have ha' : ps_a h x=h-1 := by omega
        have hb' : ps_b 0 h x=h+1 := by omega
        exact Or.inl ⟨⟨⟨pq.1.val,by omega⟩,⟨pq.2.val,by omega⟩⟩,by simp [pb_cross_pair,ha',hb']⟩
      · have ha' : ps_a h x=h := by omega
        have hb' : ps_b 0 h x=h := by omega
        exact Or.inr ⟨⟨⟨pq.1.val,by omega⟩,⟨pq.2.val,by omega⟩⟩,by simp [pb_cross_pair,ha',hb']⟩
    · rintro (hA|hB)
      · exact pb_cross_realize 0 h (h-1) (h+1) (-1) (by omega) (by omega) (by omega) (by omega) hA
      · exact pb_cross_realize 0 h h h 0 (by omega) (by omega) (by omega) (by omega) hB
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro e ⟨p,rfl⟩ ⟨q,hq⟩
    have he := congrArg (fun z : pb_E => z.2.1.card) hq
    change (ps_base (h+1)).card=(ps_base (h-1+1)).card at he
    rw [show h-1+1=h by omega,pb_base_succ_card] at he
    omega
  rw [he,Set.ncard_union_eq hd]
  change (Set.range (pb_cross_pair (h-1) (h+1))).ncard+(Set.range (pb_cross_pair h h)).ncard=_
  rw [pb_cross_count,pb_cross_count,show h-1+1=h by omega]
  ring

end PartitionStaircase
