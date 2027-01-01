module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section
open Finset
namespace Hyperpath

/-- w i 为第 i 条超边的顶点数减一；边为闭区间，毗邻两边共用一个端点。 -/
def hp_h (w : ℕ → ℕ) (i : ℕ) : ℕ := ∑ t ∈ range i, w t
def hp_edge (w : ℕ → ℕ) (i : ℕ) := Icc (hp_h w i) (hp_h w (i+1))

theorem hp_step (w : ℕ → ℕ) (i : ℕ) : hp_h w (i+1)=hp_h w i+w i := sum_range_succ _ _
theorem hp_mono (w : ℕ → ℕ) : Monotone (hp_h w) :=
  monotone_nat_of_le_succ (fun i => by rw [hp_step]; omega)

/-- 强独立性确为实际超图的每条边最多选一个顶点。 -/
def hp_ind (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i∈range n, (S∩hp_edge w i).card ≤ 1

instance (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : Decidable (hp_ind w n S) := by
  unfold hp_ind
  infer_instance

theorem hp_ind_iff (w : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) :
    hp_ind w n S ↔ ∀ i<n, ∀ x∈S, ∀ y∈S, x∈hp_edge w i → y∈hp_edge w i → x=y := by
  constructor
  · intro h i hi x hx y hy he hf
    exact card_le_one.mp (h i (mem_range.mpr hi)) x (mem_inter.mpr ⟨hx,he⟩) y (mem_inter.mpr ⟨hy,hf⟩)
  · intro h i hi
    apply card_le_one.mpr
    intro x hx y hy
    exact h i (mem_range.mp hi) x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 (mem_inter.mp hx).2 (mem_inter.mp hy).2

def hp_sets (w : ℕ → ℕ) (n k : ℕ) : Finset (Finset ℕ) :=
  ((range (hp_h w n+1)).powersetCard k).filter (hp_ind w n)

theorem hp_sets_mem (w : ℕ → ℕ) (n k : ℕ) (S : Finset ℕ) :
    S∈hp_sets w n k ↔ S⊆range (hp_h w n+1) ∧ S.card=k ∧ hp_ind w n S := by
  simp only [hp_sets,mem_filter,mem_powersetCard, and_assoc]

/-- 开闭方向不同是必要的：第一顶点取最后关联边，末顶点取第一关联边。 -/
def hp_left (w : ℕ → ℕ) (i : ℕ) := Ico (hp_h w i) (hp_h w (i+1))
def hp_right (w : ℕ → ℕ) (j : ℕ) := Ioc (hp_h w j) (hp_h w (j+1))

theorem hp_left_exists (w : ℕ → ℕ) (n x : ℕ) (h : x<hp_h w n) :
    ∃ i<n, x∈hp_left w i := by
  induction n with
  | zero => simp [hp_h] at h
  | succ n ih =>
    by_cases hn : x<hp_h w n
    · obtain ⟨i,hi,hm⟩ := ih hn
      exact ⟨i,by omega,hm⟩
    · exact ⟨n,by omega,mem_Ico.mpr ⟨by omega,h⟩⟩

theorem hp_right_exists (w : ℕ → ℕ) (n x : ℕ) (hp : 0<x) (h : x ≤ hp_h w n) :
    ∃ j<n, x∈hp_right w j := by
  induction n with
  | zero => simp [hp_h] at h; omega
  | succ n ih =>
    by_cases hn : x ≤ hp_h w n
    · obtain ⟨j,hj,hm⟩ := ih hn
      exact ⟨j,by omega,hm⟩
    · exact ⟨n,by omega,mem_Ioc.mpr ⟨by omega,h⟩⟩

theorem hp_left_unique (w : ℕ → ℕ) {i j x : ℕ} (hi : x∈hp_left w i) (hj : x∈hp_left w j) : i=j := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  obtain ⟨hc,hd⟩ := mem_Ico.mp hj
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have := hp_mono w (show i+1 ≤ j by omega); omega
  · have := hp_mono w (show j+1 ≤ i by omega); omega

theorem hp_right_unique (w : ℕ → ℕ) {i j x : ℕ} (hi : x∈hp_right w i) (hj : x∈hp_right w j) : i=j := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
  obtain ⟨hc,hd⟩ := mem_Ioc.mp hj
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have := hp_mono w (show i+1 ≤ j by omega); omega
  · have := hp_mono w (show j+1 ≤ i by omega); omega

theorem hp_left_separate (w : ℕ → ℕ) {i e x t : ℕ} (hx : x∈hp_left w i)
    (ht : hp_h w (i+1)<t) (he : x∈hp_edge w e) (hf : t∈hp_edge w e) : False := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  obtain ⟨hc,hd⟩ := mem_Icc.mp he
  obtain ⟨he',hf'⟩ := mem_Icc.mp hf
  have h : e ≤ i := by
    by_contra! hn
    have := hp_mono w (show i+1 ≤ e by omega)
    omega
  have := hp_mono w (show e+1 ≤ i+1 by omega)
  omega

theorem hp_right_separate (w : ℕ → ℕ) {j e y t : ℕ} (hy : y∈hp_right w j)
    (ht : t<hp_h w j) (he : y∈hp_edge w e) (hf : t∈hp_edge w e) : False := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hy
  obtain ⟨hc,hd⟩ := mem_Icc.mp he
  obtain ⟨he',hf'⟩ := mem_Icc.mp hf
  have h : j ≤ e := by
    by_contra! hn
    have := hp_mono w (show e+1 ≤ j by omega)
    omega
  have := hp_mono w h
  omega

abbrev hp_Record := ℕ × ℕ × Finset ℕ

/-- 记录仅保存两端关联边和中间顶点，不保存两个端点。 -/
def hp_valid (w : ℕ → ℕ) (n k : ℕ) (r : hp_Record) : Prop :=
  r.1<r.2.1 ∧ r.2.1<n ∧ r.2.2⊆Ioo (hp_h w (r.1+1)) (hp_h w r.2.1) ∧ r.2.2.card=k-2 ∧ hp_ind w n r.2.2

instance (w : ℕ → ℕ) (n k : ℕ) (r : hp_Record) : Decidable (hp_valid w n k r) := by
  unfold hp_valid
  infer_instance

def hp_records (w : ℕ → ℕ) (n k : ℕ) : Finset hp_Record :=
  ((range n).product ((range n).product ((range (hp_h w n+1)).powersetCard (k-2)))).filter (hp_valid w n k)

theorem hp_records_mem (w : ℕ → ℕ) (n k : ℕ) (r : hp_Record) :
    r∈hp_records w n k ↔ hp_valid w n k r := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    have h' := h
    obtain ⟨hi,hj,hT,hk,_⟩ := h'
    have hsub : r.2.2⊆range (hp_h w n+1) := by
      intro t ht
      have := (mem_Ioo.mp (hT ht)).2
      have := hp_mono w (show r.2.1 ≤ n by omega)
      exact mem_range.mpr (by omega)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_product.mpr
      ⟨mem_range.mpr hj,mem_powersetCard.mpr ⟨hsub,hk⟩⟩⟩,h⟩

def hp_choices (w : ℕ → ℕ) (r : hp_Record) := (hp_left w r.1).product (hp_right w r.2.1)
def hp_build (r : hp_Record) (p : ℕ × ℕ) := insert p.1 (insert p.2 r.2.2)
def hp_fibre (w : ℕ → ℕ) (r : hp_Record) := (hp_choices w r).image (hp_build r)

theorem hp_bounds (w : ℕ → ℕ) (n k : ℕ) (r : hp_Record) (hr : hp_valid w n k r)
    (p : ℕ × ℕ) (hp : p∈hp_choices w r) :
    p.1<p.2 ∧ (∀ t∈r.2.2, p.1<t ∧ t<p.2) ∧ ∀ t∈hp_build r p, p.1 ≤ t ∧ t ≤ p.2 := by
  obtain ⟨hi,_,hT,_,_⟩ := hr
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  obtain ⟨hc,hd⟩ := mem_Ioc.mp hy
  have hm := hp_mono w (show r.1+1 ≤ r.2.1 by omega)
  have hmid (t : ℕ) (ht : t∈r.2.2) : p.1<t ∧ t<p.2 := by
    have := mem_Ioo.mp (hT ht)
    omega
  refine ⟨by omega,hmid,?_⟩
  intro t ht
  simp only [hp_build,mem_insert] at ht
  rcases ht with rfl|rfl|ht
  · omega
  · omega
  · have := hmid t ht; omega

theorem hp_erase (w : ℕ → ℕ) (n k : ℕ) (r : hp_Record) (hr : hp_valid w n k r)
    (p : ℕ × ℕ) (hp : p∈hp_choices w r) :
    ((hp_build r p).erase p.1).erase p.2=r.2.2 := by
  obtain ⟨hne,hmid,_⟩ := hp_bounds w n k r hr p hp
  ext t
  simp only [hp_build,mem_erase,mem_insert]
  constructor
  · tauto
  · intro h
    have := hmid t h
    exact ⟨by omega,by omega,Or.inr (Or.inr h)⟩

/-- 相同独立集唯一确定左右端点及其记录。 -/
theorem hp_unique (w : ℕ → ℕ) (n k : ℕ) (r s : hp_Record)
    (hr : hp_valid w n k r) (hs : hp_valid w n k s)
    (p q : ℕ × ℕ) (hp : p∈hp_choices w r) (hq : q∈hp_choices w s)
    (he : hp_build r p=hp_build s q) : r=s ∧ p=q := by
  obtain ⟨_,_,hb⟩ := hp_bounds w n k r hr p hp
  obtain ⟨_,_,hc⟩ := hp_bounds w n k s hs q hq
  have h₁ := hb q.1 (by rw [he]; simp [hp_build])
  have h₂ := hb q.2 (by rw [he]; simp [hp_build])
  have h₃ := hc p.1 (by rw [←he]; simp [hp_build])
  have h₄ := hc p.2 (by rw [←he]; simp [hp_build])
  have hpq : p=q := Prod.ext (by omega) (by omega)
  subst q
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hq
  have hT := hp_erase w n k r hr p hp
  rw [he,hp_erase w n k s hs p hq] at hT
  exact ⟨Prod.ext (hp_left_unique w ha hc) (Prod.ext (hp_right_unique w hb hd) hT.symm),rfl⟩

theorem hp_fibre_card (w : ℕ → ℕ) (n k : ℕ) (r : hp_Record) (hr : hp_valid w n k r) :
    (hp_fibre w r).card=w r.1*w r.2.1 := by
  rw [hp_fibre,card_image_of_injOn (fun p hp q hq he => (hp_unique w n k r r hr hr p q hp hq he).2)]
  change #((hp_left w r.1) ×ˢ (hp_right w r.2.1))=_
  rw [card_product,hp_left,hp_right,Nat.card_Ico,Nat.card_Ioc,hp_step,hp_step]
  simp

/-- 纤维的两个端点可完全独立地移动；所有生成集合确为原超图的强独立集。 -/
theorem hp_fibre_subset (w : ℕ → ℕ) (n k : ℕ) (hk : 2 ≤ k) (r : hp_Record) (hr : hp_valid w n k r) :
    hp_fibre w r⊆hp_sets w n k := by
  rintro S h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have hr' := hr
  obtain ⟨hi,hj,hT,hcard,hind⟩ := hr'
  obtain ⟨hne,hmid,hb⟩ := hp_bounds w n k r hr p hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h₁ := (mem_Ico.mp hx).2
  have h₂ := (mem_Ioc.mp hy).1
  have hn : p.2 ≤ hp_h w n := (mem_Ioc.mp hy).2.trans (hp_mono w (by omega))
  have hL : p.1∉insert p.2 r.2.2 := by
    intro h
    rcases mem_insert.mp h with h|h
    · omega
    · have := hmid _ h; omega
  have hR : p.2∉r.2.2 := fun h => (Nat.lt_irrefl _) (hmid _ h).2
  apply (hp_sets_mem _ _ _ _).mpr
  refine ⟨fun t ht => mem_range.mpr (by have := (hb t ht).2; omega),by rw [hp_build,card_insert_of_notMem hL,card_insert_of_notMem hR,hcard]; omega,?_⟩
  apply (hp_ind_iff _ _ _).mpr
  intro e he u hu v hv hu' hv'
  have hsep (t : ℕ) (ht : t∈r.2.2) : hp_h w (r.1+1)<t ∧ t<hp_h w r.2.1 := mem_Ioo.mp (hT ht)
  have hcross : hp_h w (r.1+1)<p.2 := by have := hp_mono w (show r.1+1 ≤ r.2.1 by omega); omega
  simp only [hp_build,mem_insert] at hu hv
  rcases hu with rfl|rfl|hu <;> rcases hv with rfl|rfl|hv
  · rfl
  · exact False.elim (hp_left_separate w hx hcross hu' hv')
  · exact False.elim (hp_left_separate w hx (hsep _ hv).1 hu' hv')
  · exact False.elim (hp_left_separate w hx hcross hv' hu')
  · rfl
  · exact False.elim (hp_right_separate w hy (hsep _ hv).2 hu' hv')
  · exact False.elim (hp_left_separate w hx (hsep _ hu).1 hv' hu')
  · exact False.elim (hp_right_separate w hy (hsep _ hu).2 hv' hu')
  · exact (hp_ind_iff _ _ _).mp hind e he _ hu _ hv hu' hv'

/-- 从任意强独立 k 集取最小、最大顶点即可恢复唯一记录。 -/
theorem hp_cover (w : ℕ → ℕ) (n k : ℕ) (hk : 2 ≤ k) :
    hp_sets w n k=(hp_records w n k).biUnion (hp_fibre w) := by
  ext S
  constructor
  · intro hS
    obtain ⟨hsub,hcard,hind⟩ := (hp_sets_mem _ _ _ _).mp hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    let x := S.min' hne
    let y := S.max' hne
    have hx : x∈S := S.min'_mem hne
    have hy : y∈S := S.max'_mem hne
    have hxy : x<y := by
      by_contra! hn
      have hs : S.card ≤ 1 := card_le_one.mpr (fun u hu v hv => by
        have h₁ := S.min'_le u hu
        have h₂ := S.le_max' u hu
        have h₃ := S.min'_le v hv
        have h₄ := S.le_max' v hv
        omega)
      omega
    have hy' := mem_range.mp (hsub hy)
    obtain ⟨i,hi,hl⟩ := hp_left_exists w n x (by omega)
    obtain ⟨j,hj,hr⟩ := hp_right_exists w n y (by omega) (by omega)
    obtain ⟨ha,hb⟩ := mem_Ico.mp hl
    obtain ⟨hc,hd⟩ := mem_Ioc.mp hr
    have hi' : i<j := by
      by_contra! hn
      rcases eq_or_lt_of_le hn with h|h
      · subst j
        have := (hp_ind_iff _ _ _).mp hind i hi x hx y hy (mem_Icc.mpr ⟨ha,hb.le⟩) (mem_Icc.mpr ⟨hc.le,hd⟩)
        omega
      · have := hp_mono w (show j+1 ≤ i by omega); omega
    let T := (S.erase x).erase y
    have hT : T⊆Ioo (hp_h w (i+1)) (hp_h w j) := by
      intro t ht
      obtain ⟨hty,htx,ht⟩ := (show t≠y ∧ t≠x ∧ t∈S by simpa [T] using ht)
      have ht₁ := S.min'_le t ht
      have ht₂ := S.le_max' t ht
      apply mem_Ioo.mpr
      constructor
      · by_contra! h
        exact htx ((hp_ind_iff _ _ _).mp hind i hi t ht x hx (mem_Icc.mpr ⟨by omega,h⟩) (mem_Icc.mpr ⟨ha,hb.le⟩))
      · by_contra! h
        exact hty ((hp_ind_iff _ _ _).mp hind j hj t ht y hy (mem_Icc.mpr ⟨h,by omega⟩) (mem_Icc.mpr ⟨hc.le,hd⟩))
    have hTc : T.card=k-2 := by
      dsimp [T]
      rw [card_erase_of_mem (mem_erase.mpr ⟨by omega,hy⟩),card_erase_of_mem hx,hcard]
      omega
    have hTi : hp_ind w n T := by
      apply (hp_ind_iff _ _ _).mpr
      intro e he u hu v hv hu' hv'
      exact (hp_ind_iff _ _ _).mp hind e he _ (mem_erase.mp (mem_erase.mp hu).2).2 _ (mem_erase.mp (mem_erase.mp hv).2).2 hu' hv'
    let r : hp_Record := (i,j,T)
    refine mem_biUnion.mpr ⟨r,(hp_records_mem _ _ _ _).mpr ⟨hi',hj,hT,hTc,hTi⟩,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hl,hr⟩,?_⟩⟩
    ext t
    simp only [hp_build,r,T,mem_insert,mem_erase]
    constructor
    · rintro (rfl|rfl|h)
      · exact hx
      · exact hy
      · exact h.2.2
    · intro ht
      by_cases h₁ : t=x
      · exact Or.inl h₁
      · by_cases h₂ : t=y
        · exact Or.inr (Or.inl h₂)
        · exact Or.inr (Or.inr ⟨h₂,h₁,ht⟩)
  · intro h
    obtain ⟨r,hr,hs⟩ := mem_biUnion.mp h
    exact hp_fibre_subset w n k hk r ((hp_records_mem _ _ _ _).mp hr) hs

theorem hp_pairwise (w : ℕ → ℕ) (n k : ℕ) :
    (↑(hp_records w n k) : Set hp_Record).PairwiseDisjoint (hp_fibre w) := by
  intro r hr s hs hne
  change Disjoint (hp_fibre w r) (hp_fibre w s)
  rw [disjoint_left]
  intro S hS hS'
  obtain ⟨p,hp,he⟩ := mem_image.mp hS
  obtain ⟨q,hq,hf⟩ := mem_image.mp hS'
  exact hne (hp_unique w n k r s ((hp_records_mem _ _ _ _).mp hr) ((hp_records_mem _ _ _ _).mp hs) p q hp hq (he.trans hf.symm)).1

/-- 精确计数：每个记录的贡献正是两个关联边宽度的乘积。 -/
theorem hp_count (w : ℕ → ℕ) (n k : ℕ) (hk : 2 ≤ k) :
    (hp_sets w n k).card=∑ r∈hp_records w n k, w r.1*w r.2.1 := by
  rw [hp_cover w n k hk,card_biUnion (hp_pairwise w n k)]
  exact sum_congr rfl (fun r hr => hp_fibre_card w n k r ((hp_records_mem _ _ _ _).mp hr))

def hp_gcd (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  (((range n).product (range n)).filter (fun p => p.1<p.2)).gcd (fun p => w p.1*w p.2)

/-- 非均匀情形的公因子整除，以及原问题的均匀平方整除。 -/
theorem hp_dvd (w : ℕ → ℕ) (n k d : ℕ) (hk : 2 ≤ k)
    (hd : ∀ i j, i<j → j<n → d∣w i*w j) : d∣(hp_sets w n k).card := by
  rw [hp_count w n k hk]
  apply dvd_sum
  intro r hr
  obtain ⟨hi,hj,_⟩ := (hp_records_mem _ _ _ _).mp hr
  exact hd _ _ hi hj

theorem hp_nonuniform (w : ℕ → ℕ) (n k : ℕ) (hk : 2 ≤ k) :
    hp_gcd w n∣(hp_sets w n k).card := by
  apply hp_dvd w n k _ hk
  intro i j hi hj
  exact gcd_dvd (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hj⟩,hi⟩ :
    (i,j)∈((range n).product (range n)).filter (fun p => p.1<p.2))

theorem hp_uniform (m n k : ℕ) (hk : 2 ≤ k) :
    m^2∣(hp_sets (fun _ => m) n k).card := by
  apply hp_dvd _ n k _ hk
  intro i j hi hj
  simp [pow_two]

/-- 原文均匀超路径的闭区间表示。 -/
theorem hp_uniform_edge (m i : ℕ) :
    hp_edge (fun _ => m) i=Icc (i*m) ((i+1)*m) := by
  simp [hp_edge,hp_h]

/-- 两条非均匀超边时，恰有唯一记录，计数等于所需的乘积。 -/
theorem hp_two_edges (w : ℕ → ℕ) : (hp_sets w 2 2).card=w 0*w 1 := by
  have he : hp_records w 2 2={((0:ℕ),1,(∅:Finset ℕ))} := by
    ext r
    rw [hp_records_mem,mem_singleton]
    constructor
    · rintro ⟨hi,hj,_,hT,_⟩
      have hi' : r.1=0 := by omega
      have hj' : r.2.1=1 := by omega
      have hT' : r.2.2=∅ := card_eq_zero.mp (by omega)
      exact Prod.ext hi' (Prod.ext hj' hT')
    · rintro rfl
      simp [hp_valid,hp_ind]
  rw [hp_count w 2 2 le_rfl,he,sum_singleton]

end Hyperpath
