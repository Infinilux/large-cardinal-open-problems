module
public import StaircaseBoundary

@[expose] public section
open Finset YoungDiagram
namespace PartitionStaircase

/-! 同剖面例外的完整分类与两个标签图的精确边数差；这里尚不证明 H(q) 的全体顶点由标签覆盖。 -/

/-- 饱和剖面上的完整缺口族；false 表示左分量，true 表示右分量。 -/
def pc_label (j : ℤ) (s : Bool) (c p : ℕ) : ps_Label :=
  if s then ⟨j,⊥,⊥,pb_col p,pb_col (c-p)⟩ else ⟨j,pb_col p,pb_col (c-p),⊥,⊥⟩

@[simp] theorem pc_label_j (j : ℤ) (s : Bool) (c p : ℕ) : (pc_label j s c p).j=j := by cases s <;> rfl

theorem pc_label_u (j : ℤ) (s : Bool) (c p : ℕ) (hp : p≤c) :
    ps_u (pc_label j s c p)=c := by
  cases s <;> simp [pc_label,ps_u,show (⊥:YoungDiagram).card=0 from rfl] <;> omega

/-- 单格交换中的横纵抵消必耗尽某一分量的剩余；另一分量是裸阶梯。 -/
theorem pc_same_class (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ≤k)
    (x y : ps_L δ h) (hj : x.val.j=y.val.j) (he : ps_real δ k x y≤2)
    (hn : ps_real δ k x y≠ps_raw x y) :
    ∃ s c p q, p≤c ∧ q≤c ∧ ps_u x=c ∧
      c=(if s then ps_b δ k x else ps_a k x) ∧
      x.val=pc_label x.val.j s c p ∧ y.val=pc_label x.val.j s c q := by
  obtain ⟨_,_,hx₁,hx₂⟩ := ps_profile_weak δ h k hδ hk x
  obtain ⟨_,_,hy₁,hy₂⟩ := ps_profile_weak δ h k hδ hk y
  have hu : ps_u x=ps_u y := by have := x.property; have := y.property; simp only [hj] at *; omega
  let a := ps_a k x
  let b := ps_b δ k x
  have ha : ps_a k y=a := by simp [a,ps_a,hj]
  have hb : ps_b δ k y=b := by simp [b,ps_b,hj]
  have hcard : (ps_U k x).card+(ps_V δ k x).card=(ps_U k y).card+(ps_V δ k y).card := by
    have := ps_total δ h k hδ hk x
    have := ps_total δ h k hδ hk y
    omega
  obtain ⟨hl,hg⟩ := ps_gain_balance _ _ _ _ hcard he
  change (ps_shape a x.val.P x.val.Q\ps_shape (ps_a k y) y.val.P y.val.Q).card+
    (ps_shape b x.val.R x.val.S\ps_shape (ps_b δ k y) y.val.R y.val.S).card≤1 at hl
  change (ps_shape (ps_a k y) y.val.P y.val.Q\ps_shape a x.val.P x.val.Q).card+
    (ps_shape (ps_b δ k y) y.val.R y.val.S\ps_shape b x.val.R x.val.S).card≤1 at hg
  rw [ha,hb] at hl hg
  change ps_dist (ps_shape a x.val.P x.val.Q) (ps_shape (ps_a k y) y.val.P y.val.Q)+
    ps_dist (ps_shape b x.val.R x.val.S) (ps_shape (ps_b δ k y) y.val.R y.val.S)≠ps_raw x y at hn
  rw [ha,hb] at hn
  unfold ps_raw at hn
  change ps_u x≤a at hx₁
  change ps_u x≤b at hx₂
  rw [ha] at hy₁
  rw [hb] at hy₂
  unfold ps_u at hx₁ hx₂ hy₁ hy₂ hu
  by_cases h₁ : ps_dist (ps_shape a x.val.P x.val.Q) (ps_shape a y.val.P y.val.Q)=
      ps_dist x.val.P.cells y.val.P.cells+ps_dist x.val.Q.cells y.val.Q.cells
  · have h₂ : ps_dist (ps_shape b x.val.R x.val.S) (ps_shape b y.val.R y.val.S)≠
        ps_dist x.val.R.cells y.val.R.cells+ps_dist x.val.S.cells y.val.S.cells := by omega
    obtain ⟨p,q,hp,hq,hR,hS,hR',hS'⟩ := pb_same_extra b _ _ _ _ (by omega) (by omega) (by omega) (by omega) h₂
    simp only [hR,hS,hR',hS',pb_col_card] at hx₁ hx₂ hy₁ hy₂ hu
    refine ⟨true,b,p,q,hp,hq,?_,rfl,?_,?_⟩
    · unfold ps_u; rw [hR,hS,pb_col_card,pb_col_card]; omega
    · exact ps_Label.ext rfl (pb_zero _ (by omega)) (pb_zero _ (by omega)) hR hS
    · exact ps_Label.ext hj.symm (pb_zero _ (by omega)) (pb_zero _ (by omega)) hR' hS'
  · obtain ⟨p,q,hp,hq,hP,hQ,hP',hQ'⟩ := pb_same_extra a _ _ _ _ (by omega) (by omega) (by omega) (by omega) h₁
    simp only [hP,hQ,hP',hQ',pb_col_card] at hx₁ hx₂ hy₁ hy₂ hu
    refine ⟨false,a,p,q,hp,hq,?_,rfl,?_,?_⟩
    · unfold ps_u; rw [hP,hQ,pb_col_card,pb_col_card]; omega
    · exact ps_Label.ext rfl hP hQ (pb_zero _ (by omega)) (pb_zero _ (by omega))
    · exact ps_Label.ext hj.symm hP' hQ' (pb_zero _ (by omega)) (pb_zero _ (by omega))

theorem pc_label_dist (δ k : ℕ) (j : ℤ) (s : Bool) (c p q : ℕ) (hp : p≤c) (hq : q≤c)
    (hc : c=(if s then ps_b δ k (pc_label j s c p) else ps_a k (pc_label j s c p))) :
    ps_real δ k (pc_label j s c p) (pc_label j s c q)=(if p=q then 0 else 2) ∧
    ps_raw (pc_label j s c p) (pc_label j s c q)=2*((p-q)+(q-p)) := by
  cases s <;> simp only [pc_label,Bool.false_eq_true,ite_false,ite_true,ps_a,ps_b] at hc
  all_goals
    constructor
    · unfold ps_real ps_U ps_V
      simp only [pc_label,Bool.false_eq_true,ite_false,ite_true,ps_a,ps_b,ps_diagram]
      rw [←hc,pb_gap_shape _ _ hp,pb_gap_shape _ _ hq]
      simp [ps_dist]
      exact pb_gap_dist c p q hp hq
    · simp only [pc_label,Bool.false_eq_true,ite_false,ite_true,ps_raw]
      have h := pb_raw_gap_dist c p q hp hq
      simp [ps_dist,show (⊥:YoungDiagram).cells=∅ from rfl] at h ⊢
      omega

theorem pc_raw_zero {x y : ps_Label} (hj : x.j=y.j) (h : ps_raw x y=0) : x=y := by
  unfold ps_raw ps_dist at h
  have same (A B : YoungDiagram) (h₁ : (A.cells\B.cells).card=0) (h₂ : (B.cells\A.cells).card=0) :
      A=B := YoungDiagram.ext_iff.mpr (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₁))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h₂)))
  apply ps_Label.ext hj <;> apply same <;> omega

/-- 非严格剩余约束也保证坐标唯一。 -/
theorem pc_coord_inj (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ≤k) :
    Function.Injective (fun x : ps_L δ h => ((ps_U k x).cells,(ps_V δ k x).cells)) := by
  intro x y e
  have hz : ps_real δ k x y=0 := by unfold ps_real; rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]; simp [ps_dist]
  have hj : x.val.j=y.val.j := by
    obtain ⟨ha,_,hx,_⟩ := ps_profile_weak δ h k hδ hk x
    obtain ⟨hb,_,hy,_⟩ := ps_profile_weak δ h k hδ hk y
    have missing (a c : ℕ) (P Q P' Q' : YoungDiagram) (h : P.card+Q.card≤a)
        (hac : a<c) : ps_shape a P Q≠ps_shape c P' Q' := by
      let p := P.colLen 0
      have hp' : p=P.colLen 0 := rfl
      have hp₀ := ps_height_le P
      have hp : p≤a := by have := ps_height_le P; omega
      have hl : (p,a-p)∈ps_shape c P' Q' := mem_union_left _ (mem_union_left _ ((ps_mem_base c _).mpr (by simp; omega)))
      intro hh
      rw [←hh] at hl
      rcases mem_union.mp hl with h₁|h₂
      · rcases mem_union.mp h₁ with h₁|h₁
        · have := (ps_mem_base a _).mp h₁
          simp at this; omega
        · have := (ps_arm_row a h₁).1
          omega
      · have := (ps_leg_col a h₂).1
        have := ps_height_le Q
        omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact missing _ _ _ _ _ _ (by unfold ps_u at hx; omega) (by omega) (Prod.mk.inj e).1
    · exact missing _ _ _ _ _ _ (by unfold ps_u at hy; omega) (by omega) (Prod.mk.inj e).1.symm
  apply Subtype.ext
  by_contra hne
  have hr : ps_raw x y≠0 := fun h => hne (pc_raw_zero hj h)
  obtain ⟨s,c,p,q,hp,hq,_,hc,ex,ey⟩ := pc_same_class δ h k hδ hk x y hj (by omega) (by omega)
  have hd := pc_label_dist δ k x.val.j s c p q hp hq (by rw [←ex]; exact hc)
  rw [←ex,←ey] at hd
  rw [hz] at hd
  by_cases hpq : p=q
  · rw [hpq,Nat.sub_self,add_zero,mul_zero] at hd
    exact hr hd.2
  · simp [hpq] at hd

/-- 原始边在边界处不消失。 -/
theorem pc_raw_subset (δ h k : ℕ) (hδ : δ≤1) (hk : h+δ≤k) (x y : ps_L δ h)
    (hj : x.val.j=y.val.j) (he : ps_raw x y=2) : ps_real δ k x y=2 := by
  have ha : ps_a k x=ps_a k y := by simp [ps_a,hj]
  have hb : ps_b δ k x=ps_b δ k y := by simp [ps_b,hj]
  have hl : ps_real δ k x y≤2 := by
    unfold ps_real ps_U ps_V ps_dist at *
    unfold ps_raw ps_dist at he
    simp only [ps_diagram] at *
    rw [←ha,←hb]
    have := ps_diff_le (ps_a k x) x.val.P x.val.Q y.val.P y.val.Q
    have := ps_diff_le (ps_a k x) y.val.P y.val.Q x.val.P x.val.Q
    have := ps_diff_le (ps_b δ k x) x.val.R x.val.S y.val.R y.val.S
    have := ps_diff_le (ps_b δ k x) y.val.R y.val.S x.val.R x.val.S
    omega
  have hcard : (ps_U k x).card+(ps_V δ k x).card=(ps_U k y).card+(ps_V δ k y).card := by
    have := ps_total δ h k hδ hk x
    have := ps_total δ h k hδ hk y
    omega
  have h₁ := card_sdiff_add_card_inter (ps_U k x).cells (ps_U k y).cells
  have h₂ := card_sdiff_add_card_inter (ps_U k y).cells (ps_U k x).cells
  have h₃ := card_sdiff_add_card_inter (ps_V δ k x).cells (ps_V δ k y).cells
  have h₄ := card_sdiff_add_card_inter (ps_V δ k y).cells (ps_V δ k x).cells
  rw [inter_comm (ps_U k y).cells] at h₂
  rw [inter_comm (ps_V δ k y).cells] at h₄
  unfold ps_real ps_dist at hl ⊢
  change (ps_U k x).cells.card+(ps_V δ k x).cells.card=(ps_U k y).cells.card+(ps_V δ k y).cells.card at hcard
  have hne : x≠y := by rintro rfl; simp [ps_raw,ps_dist] at he
  by_contra hn
  have hh := pc_coord_inj δ h k hδ hk
  apply hne
  apply hh
  change ((ps_U k x).cells,(ps_V δ k x).cells)=((ps_U k y).cells,(ps_V δ k y).cells)
  apply Prod.ext
  · simp only
    apply Subset.antisymm <;> apply sdiff_eq_empty_iff_subset.mp <;> apply card_eq_zero.mp <;> omega
  · simp only
    apply Subset.antisymm <;> apply sdiff_eq_empty_iff_subset.mp <;> apply card_eq_zero.mp <;> omega

def pc_family (j : ℤ) (s : Bool) (c : ℕ) : Set (Sym2 ps_Label) :=
  Sym2.map (fun p : Fin (c+1) => pc_label j s c p) '' (pb_extra c).edgeSet

theorem pc_family_count (j : ℤ) (s : Bool) (c : ℕ) : (pc_family j s c).ncard=c*(c-1)/2 := by
  rw [pc_family,Set.ncard_image_of_injective _ (Sym2.map.injective ?_),pb_same_count]
  intro p q e
  apply Fin.ext
  cases s
  · simpa [pc_label] using congrArg (fun x => x.P.card) e
  · simpa [pc_label] using congrArg (fun x => x.R.card) e

theorem pc_family_mem (j : ℤ) (s : Bool) (c : ℕ) (e : Sym2 ps_Label) :
    e∈pc_family j s c ↔ ∃ p q : Fin (c+1), (p.val+1<q.val ∨ q.val+1<p.val) ∧
      e=s(pc_label j s c p,pc_label j s c q) := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    induction z using Sym2.ind with
    | _ p q => exact ⟨p,q,(pb_extra_adj _ _ _).mp hz,rfl⟩
  · rintro ⟨p,q,h,rfl⟩
    exact ⟨s(p,q),(pb_extra_adj _ _ _).mpr h,rfl⟩

/-- 剖面不同或饱和方向不同的例外族互不重叠。 -/
theorem pc_family_disjoint (j l : ℤ) (s t : Bool) (c d : ℕ) (hne : j≠l ∨ s≠t) :
    Disjoint (pc_family j s c) (pc_family l t d) := by
  rw [Set.disjoint_left]
  intro e he hf
  obtain ⟨p,q,hp,he⟩ := (pc_family_mem _ _ _ _).mp he
  obtain ⟨r,w,hr,hf⟩ := (pc_family_mem _ _ _ _).mp hf
  rw [hf,Sym2.eq_iff] at he
  have hh : ∃ v : Fin (c+1), pc_label l t d r=pc_label j s c v := by
    rcases he with h|h <;> exact ⟨_,h.1⟩
  obtain ⟨v,hv⟩ := hh
  have hj : l=j := by simpa only [pc_label_j] using congrArg ps_Label.j hv
  have hc : c>0 := by omega
  have hd : d>0 := by omega
  rcases hne with hne|hne
  · exact hne hj.symm
  · have hu := congrArg (fun x : ps_Label => x.P.card+x.Q.card) hv
    cases s <;> cases t
    · exact hne rfl
    · simp only [pc_label,ite_true,ite_false,Bool.false_eq_true,pb_col_card,show (⊥:YoungDiagram).card=0 from rfl] at hu
      omega
    · simp only [pc_label,ite_true,ite_false,Bool.false_eq_true,pb_col_card,show (⊥:YoungDiagram).card=0 from rfl] at hu
      omega
    · exact hne rfl

/-- 用无序标签对精确定义全部同剖面额外边。 -/
def pc_sameEdges (δ h : ℕ) : Set (Sym2 ps_Label) := {e | ∃ x y : ps_L δ h,
  x.val.j=y.val.j ∧ ps_real δ (h+δ) x y=2 ∧ ps_raw x y≠2 ∧ e=s(x.val,y.val)}

theorem pc_same_complete (δ h : ℕ) (hδ : δ≤1) (e : Sym2 ps_Label) (he : e∈pc_sameEdges δ h) :
    ∃ j s c, e∈pc_family j s c ∧
      (if s then j=0 ∨ j=1-δ else j= -1 ∨ j= -(δ:ℤ)) ∧
      (c:ℤ)=(if s then h-j else h+δ+j) := by
  obtain ⟨x,y,hj,he,hr,rfl⟩ := he
  obtain ⟨s,c,p,q,hp,hq,hu,hc,ex,ey⟩ := pc_same_class δ h (h+δ) hδ le_rfl x y hj he.le (by omega)
  have hd := pc_label_dist δ (h+δ) x.val.j s c p q hp hq (by rw [←ex]; exact hc)
  rw [←ex,←ey] at hd
  have hpq : p+1<q ∨ q+1<p := by
    have hraw : 2*((p-q)+(q-p))≠2 := fun h => hr (hd.2.trans h)
    have hpq : p≠q := by intro h; rw [he,ite_eq_left h] at hd; omega
    omega
  refine ⟨x.val.j,s,c,(pc_family_mem _ _ _ _).mpr ⟨⟨p,Nat.lt_succ_of_le hp⟩,⟨q,Nat.lt_succ_of_le hq⟩,hpq,by rw [←ex,←ey]⟩,?_,?_⟩
  · cases s
    · exact (pb_saturation δ h hδ x).1.mp (hu.trans hc)
    · exact (pb_saturation δ h hδ x).2.mp (hu.trans hc)
  · obtain ⟨ha,hb,_,_⟩ := ps_profile_weak δ h (h+δ) hδ le_rfl x
    cases s <;> simp at hc ⊢ <;> omega

theorem pc_same_realize (δ h : ℕ) (j : ℤ) (s : Bool) (c : ℕ)
    (hc : (c:ℤ)=h-j*(j+δ)) (hs : (c:ℤ)=(if s then h-j else h+δ+j)) :
    pc_family j s c ⊆ pc_sameEdges δ h := by
  intro e he
  obtain ⟨p,q,hpq,rfl⟩ := (pc_family_mem _ _ _ _).mp he
  let x : ps_L δ h := ⟨pc_label j s c p,by rw [pc_label_u _ _ _ _ (by omega)]; simpa only [pc_label_j] using hc⟩
  let y : ps_L δ h := ⟨pc_label j s c q,by rw [pc_label_u _ _ _ _ (by omega)]; simpa only [pc_label_j] using hc⟩
  have hh : c=(if s then ps_b δ (h+δ) x else ps_a (h+δ) x) := by
    cases s <;> simp [x,pc_label,ps_a,ps_b] at hs ⊢ <;> omega
  have hd := pc_label_dist δ (h+δ) j s c p q (by omega) (by omega) hh
  refine ⟨x,y,by simp only [x,y,pc_label_j],?_,?_,rfl⟩
  · exact hd.1.trans (ite_eq_right (by omega))
  · rw [show ps_raw x y=2*((p.val-q.val)+(q.val-p.val)) from hd.2]
    omega

theorem pc_family_finite (j : ℤ) (s : Bool) (c : ℕ) : (pc_family j s c).Finite :=
  (Set.toFinite _).image _

theorem pc_square_same_count (h : ℕ) : (pc_sameEdges 1 h).ncard=h*(h-1) := by
  let A := pc_family (-1) false h
  let B := pc_family 0 true h
  have he : pc_sameEdges 1 h=A∪B := by
    ext e
    constructor
    · intro he
      obtain ⟨j,s,c,he,hj,hc⟩ := pc_same_complete 1 h le_rfl e he
      cases s <;> simp at hj hc
      · have hj' : j= -1 := by omega
        have hc' : c=h := by omega
        exact Or.inl (by simpa [A,hj',hc'] using he)
      · have hj' : j=0 := by omega
        have hc' : c=h := by omega
        exact Or.inr (by simpa [B,hj',hc'] using he)
    · rintro (he|he)
      · exact pc_same_realize 1 h (-1) false h (by norm_num) (by norm_num) he
      · exact pc_same_realize 1 h 0 true h (by norm_num) (by norm_num) he
  have hd : Disjoint A B := pc_family_disjoint _ _ _ _ _ _ (by omega)
  rw [he,Set.ncard_union_eq hd (pc_family_finite _ _ _) (pc_family_finite _ _ _)]
  change (pc_family (-1) false h).ncard+(pc_family 0 true h).ncard=_
  rw [pc_family_count,pc_family_count]
  have heven := h.even_mul_pred_self.two_dvd
  omega

theorem pc_product_same_count (h : ℕ) (hh : 1≤h) :
    (pc_sameEdges 0 h).ncard=2*(h-1)^2 := by
  let A := pc_family (-1) false (h-1)
  let B := pc_family 0 false h
  let C := pc_family 0 true h
  let D := pc_family 1 true (h-1)
  have he : pc_sameEdges 0 h=(A∪B)∪(C∪D) := by
    ext e
    constructor
    · intro he
      obtain ⟨j,s,c,he,hj,hc⟩ := pc_same_complete 0 h (by omega) e he
      cases s <;> simp at hj hc
      · rcases hj with rfl|rfl
        · have : c=h-1 := by omega
          exact Or.inl (Or.inl (by simpa [A,this] using he))
        · have : c=h := by omega
          exact Or.inl (Or.inr (by simpa [B,this] using he))
      · rcases hj with rfl|rfl
        · have : c=h := by omega
          exact Or.inr (Or.inl (by simpa [C,this] using he))
        · have : c=h-1 := by omega
          exact Or.inr (Or.inr (by simpa [D,this] using he))
    · rintro ((he|he)|(he|he))
      · exact pc_same_realize 0 h (-1) false (h-1) (by push_cast [Nat.cast_sub hh]; ring) (by push_cast [Nat.cast_sub hh]; norm_num; omega) he
      · exact pc_same_realize 0 h 0 false h (by omega) (by omega) he
      · exact pc_same_realize 0 h 0 true h (by omega) (by omega) he
      · exact pc_same_realize 0 h 1 true (h-1) (by push_cast [Nat.cast_sub hh]; ring) (by push_cast [Nat.cast_sub hh]; norm_num) he
  have hab : Disjoint A B := pc_family_disjoint _ _ _ _ _ _ (by omega)
  have hcd : Disjoint C D := pc_family_disjoint _ _ _ _ _ _ (by omega)
  have hac : Disjoint (A∪B) (C∪D) := by
    rw [disjoint_sup_left,disjoint_sup_right,disjoint_sup_right]
    exact ⟨⟨pc_family_disjoint _ _ _ _ _ _ (by decide),pc_family_disjoint _ _ _ _ _ _ (by decide)⟩,
      ⟨pc_family_disjoint _ _ _ _ _ _ (by decide),pc_family_disjoint _ _ _ _ _ _ (by decide)⟩⟩
  have fA : A.Finite := pc_family_finite _ _ _
  have fB : B.Finite := pc_family_finite _ _ _
  have fC : C.Finite := pc_family_finite _ _ _
  have fD : D.Finite := pc_family_finite _ _ _
  rw [he,Set.ncard_union_eq hac (fA.union fB) (fC.union fD),Set.ncard_union_eq hab fA fB,Set.ncard_union_eq hcd fC fD]
  change (pc_family (-1) false (h-1)).ncard+(pc_family 0 false h).ncard+
    ((pc_family 0 true h).ncard+(pc_family 1 true (h-1)).ncard)=_
  simp only [pc_family_count]
  have h₁ := h.even_mul_pred_self.two_dvd
  have h₂ := (h-1).even_mul_pred_self.two_dvd
  by_cases h0 : h=1
  · simp [h0]
  · have h₃ : h*(h-1)+(h-1)*(h-1-1)=2*(h-1)^2 := by
      zify [show 1≤h-1 by omega,hh]
      ring
    omega

/-- 共同标签集有限：剖面有界，四个杨图均包含于一个有限方框。 -/
theorem pc_finite (δ h : ℕ) (hδ : δ≤1) : Finite (ps_L δ h) := by
  let n := 2*h+δ
  let J := Set.Icc (-(h+δ:ℤ)) (h:ℤ)
  let B := ((range n).product (range n)).powerset
  have : Finite J := (Set.finite_Icc _ _).to_subtype
  have hj (x : ps_L δ h) : x.val.j∈J := by
    obtain ⟨ha,hb,_,_⟩ := ps_profile_weak δ h (h+δ) hδ le_rfl x
    exact ⟨by omega,by omega⟩
  have hu (x : ps_L δ h) : ps_u x≤n := by
    obtain ⟨ha,hb,hu,_⟩ := ps_profile_weak δ h (h+δ) hδ le_rfl x
    unfold n; omega
  have hB (P : YoungDiagram) (hp : P.card≤n) : P.cells∈B := by
    apply mem_powerset.mpr
    rintro ⟨i,j⟩ hi
    have h₁ := mem_iff_lt_colLen.mp (P.up_left_mem le_rfl (Nat.zero_le _) hi)
    have h₂ := mem_iff_lt_colLen.mp (P.transpose.up_left_mem le_rfl (Nat.zero_le _) (by simpa using hi))
    have := ps_height_le P
    have h₃ := ps_height_le P.transpose
    rw [card_transpose] at h₃
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  let f (x : ps_L δ h) : J × B × B × B × B := ⟨⟨x.val.j,hj x⟩,
    ⟨x.val.P.cells,hB _ (by have := hu x; unfold ps_u at this; omega)⟩,
    ⟨x.val.Q.cells,hB _ (by have := hu x; unfold ps_u at this; omega)⟩,
    ⟨x.val.R.cells,hB _ (by have := hu x; unfold ps_u at this; omega)⟩,
    ⟨x.val.S.cells,hB _ (by have := hu x; unfold ps_u at this; omega)⟩⟩
  refine Finite.of_injective f (fun x y e => ?_)
  apply Subtype.ext
  exact ps_Label.ext (congrArg (fun z => z.1.val) e)
    (YoungDiagram.ext_iff.mpr (congrArg (fun z => z.2.1.val) e))
    (YoungDiagram.ext_iff.mpr (congrArg (fun z => z.2.2.1.val) e))
    (YoungDiagram.ext_iff.mpr (congrArg (fun z => z.2.2.2.1.val) e))
    (YoungDiagram.ext_iff.mpr (congrArg (fun z => z.2.2.2.2.val) e))

def pc_ord (δ h : ℕ) : Set (ps_L δ h × ps_L δ h) := {z | z.1.val.j<z.2.val.j ∧ ps_real δ (h+δ) z.1 z.2=2}
def pc_crossLabels (δ h : ℕ) : Set (Sym2 ps_Label) := (fun z : ps_L δ h × ps_L δ h => s(z.1.val,z.2.val)) '' pc_ord δ h

/-- 递增剖面唯一确定无向跨边的方向；利用坐标注入把旧计数迁回标签图。 -/
theorem pc_cross_count (δ h : ℕ) (hδ : δ≤1) :
    (pc_crossLabels δ h).ncard=(pb_crossEdges δ h).ncard := by
  let f (z : ps_L δ h × ps_L δ h) : pb_E :=
    (((ps_U (h+δ) z.1).cells,(ps_V δ (h+δ) z.1).cells),((ps_U (h+δ) z.2).cells,(ps_V δ (h+δ) z.2).cells))
  have hf : Set.BijOn f (pc_ord δ h) (pb_crossEdges δ h) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨x,y⟩ ⟨hj,he⟩; exact ⟨x,y,hj,he,rfl⟩
    · intro x _ y _ e
      exact Prod.ext (pc_coord_inj δ h (h+δ) hδ le_rfl (Prod.mk.inj e).1)
        (pc_coord_inj δ h (h+δ) hδ le_rfl (Prod.mk.inj e).2)
    · rintro e ⟨x,y,hj,he,rfl⟩; exact ⟨(x,y),⟨hj,he⟩,rfl⟩
  have hg : Set.BijOn (fun z : ps_L δ h × ps_L δ h => s(z.1.val,z.2.val)) (pc_ord δ h) (pc_crossLabels δ h) := by
    refine ⟨fun z hz => ⟨z,hz,rfl⟩,?_,fun _ he => he⟩
    rintro ⟨x,y⟩ ⟨hj,_⟩ ⟨u,v⟩ ⟨hl,_⟩ e
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
    · exact Prod.ext (Subtype.ext a) (Subtype.ext b)
    · have ha : x.val.j=v.val.j := congrArg ps_Label.j a
      have hb : y.val.j=u.val.j := congrArg ps_Label.j b
      change x.val.j<y.val.j at hj
      change u.val.j<v.val.j at hl
      omega
  exact hg.ncard_eq.symm.trans hf.ncard_eq

/-- 每条新增无向边恰属于同剖面或跨剖面两个互斥的实际边集。 -/
theorem pc_edge_difference (δ h : ℕ) (hδ : δ≤1) :
    (ps_G δ h (h+δ)).edgeSet.ncard-(ps_G δ h (h+δ+1)).edgeSet.ncard=
      (pc_sameEdges δ h).ncard+(pb_crossEdges δ h).ncard := by
  let : Finite (ps_L δ h) := pc_finite δ h hδ
  let T := (ps_G δ h (h+δ)).edgeSet \ (ps_G δ h (h+δ+1)).edgeSet
  have subset : (ps_G δ h (h+δ+1)).edgeSet ⊆ (ps_G δ h (h+δ)).edgeSet :=
    SimpleGraph.edgeSet_mono (fun x y e => by
      obtain ⟨hj,he⟩ := (ps_adj_iff δ h _ hδ le_rfl x y).mp e
      exact pc_raw_subset δ h _ hδ le_rfl x y hj he)
  have he : Sym2.map (Subtype.val : ps_L δ h → ps_Label) '' T=pc_sameEdges δ h∪pc_crossLabels δ h := by
    ext e
    constructor
    · rintro ⟨z,hz,rfl⟩
      induction z using Sym2.ind with
      | _ x y =>
        have hreal : ps_real δ (h+δ) x y=2 := hz.1
        have hraw : ¬(x.val.j=y.val.j ∧ ps_raw x y=2) := fun ht => hz.2 ((ps_adj_iff δ h _ hδ le_rfl x y).mpr ht)
        rcases lt_trichotomy x.val.j y.val.j with hj|hj|hj
        · exact Or.inr ⟨(x,y),⟨hj,hreal⟩,rfl⟩
        · exact Or.inl ⟨x,y,hj,hreal,fun h => hraw ⟨hj,h⟩,rfl⟩
        · exact Or.inr ⟨(y,x),⟨hj,by simpa [ps_real,ps_dist,add_comm,add_left_comm,add_assoc] using hreal⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
    · rintro (⟨x,y,hj,hr,hn,rfl⟩|⟨⟨x,y⟩,⟨hj,hr⟩,rfl⟩)
      · exact ⟨s(x,y),⟨hr,fun e => hn ((ps_adj_iff δ h _ hδ le_rfl x y).mp e).2⟩,rfl⟩
      · exact ⟨s(x,y),⟨hr,fun e => hj.ne ((ps_adj_iff δ h _ hδ le_rfl x y).mp e).1⟩,rfl⟩
  have hd : Disjoint (pc_sameEdges δ h) (pc_crossLabels δ h) := by
    rw [Set.disjoint_left]
    rintro e ⟨x,y,hj,_,_,rfl⟩ ⟨⟨u,v⟩,⟨hl,_⟩,he⟩
    change u.val.j<v.val.j at hl
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · have ha : u.val.j=x.val.j := congrArg ps_Label.j a
      have hb : v.val.j=y.val.j := congrArg ps_Label.j b
      omega
    · have ha : u.val.j=y.val.j := congrArg ps_Label.j a
      have hb : v.val.j=x.val.j := congrArg ps_Label.j b
      omega
  have hs : (pc_sameEdges δ h).Finite := by
    apply (Set.Finite.image _ (Set.toFinite T)).subset
    rw [he]; exact Set.subset_union_left
  have ht : (pc_crossLabels δ h).Finite := (Set.toFinite _).image _
  rw [←Set.ncard_sdiff subset,←show T.ncard=_ from rfl,
      ←Set.ncard_image_of_injective T (Sym2.map.injective Subtype.val_injective),he,
      Set.ncard_union_eq hd hs ht,pc_cross_count δ h hδ]

/-- 两个首边界的完整标签图边数差。 -/
theorem pc_square_difference (h : ℕ) :
    (ps_G 1 h (h+1)).edgeSet.ncard-(ps_G 1 h (h+2)).edgeSet.ncard=2*h^2+h+1 := by
  rw [pc_edge_difference 1 h le_rfl,pc_square_same_count,pb_square_cross_count]
  cases h <;> simp; ring

theorem pc_product_difference (h : ℕ) (hh : 1≤h) :
    (ps_G 0 h h).edgeSet.ncard-(ps_G 0 h (h+1)).edgeSet.ncard=4*h^2-2*h+2 := by
  have e := pc_edge_difference 0 h (by omega)
  simp only [Nat.add_zero] at e
  rw [e,pc_product_same_count h hh,pb_product_cross_count h hh]
  zify [show 2*h≤4*h^2 by nlinarith only [hh],hh] 
  ring

end PartitionStaircase
