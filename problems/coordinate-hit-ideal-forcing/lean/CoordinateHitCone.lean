module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose

@[expose] public section
open Set Function Filter
open scoped Topology
namespace Cieslak

local instance (n : ℕ) : TopologicalSpace (Fin n) := ⊥
local instance (n : ℕ) : DiscreteTopology (Fin n) := ⟨rfl⟩
variable {F : ℕ → ℕ}
abbrev hi_X (F : ℕ → ℕ) := (n : ℕ) → Fin (F n)
abbrev hi_K (S : (n : ℕ) → Finset (Fin (F n))) := (n : ℕ) → {x : Fin (F n) // x ∈ S n}

/-- 子空间 K 的真实乘积表示。 -/
def hi_homeo (S : (n : ℕ) → Finset (Fin (F n))) :
    hi_K S ≃ₜ {x : hi_X F // ∀ n, x n ∈ S n} where
  toFun x := ⟨fun n => (x n).val,fun n => (x n).property⟩
  invFun x n := ⟨x.val n,x.property n⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := (continuous_pi fun n => continuous_subtype_val.comp (continuous_apply n)).subtype_mk _
  continuous_invFun := continuous_pi fun n => ((continuous_apply n).comp continuous_subtype_val).subtype_mk _

/-- 真正的连续非空区间分割从 0 开始，边界严格递增。 -/
structure hi_Part where
  a : ℕ → ℕ
  zero : a 0 = 0
  mono : StrictMono a

theorem hi_Part.le_a (I : hi_Part) (n : ℕ) : n ≤ I.a n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (I.mono (Nat.lt_succ_self n)))

def hi_Gen (S : (n : ℕ) → Finset (Fin (F n))) (I : hi_Part) (y : hi_X F) : Set (hi_K S) :=
  {x | ∃ N, ∀ n ≥ N, ∃ k ∈ Ico (I.a n) (I.a (n+1)), (x k).val = y k}

def hi_Small (S : (n : ℕ) → Finset (Fin (F n))) (P : Set (hi_K S)) : Prop :=
  ∃ q : ℕ → hi_Part × hi_X F, P ⊆ ⋃ i, hi_Gen S (q i).1 (q i).2

section Cylinder
variable {A : ℕ → Type*} [∀ n, TopologicalSpace (A n)] [∀ n, DiscreteTopology (A n)]

/-- 由有限初始段和区间字决定的圆柱。 -/
def hi_Cyl (m : ℕ) (x : ∀ n, A n) : Set ((n : ℕ) → A n) :=
  {y | ∀ k < m, y k = x k}
def hi_Block (p q : ℕ) (x : ∀ n, A n) : Set ((n : ℕ) → A n) :=
  {y | ∀ k ∈ Ico p q, y k = x k}

theorem hi_cyl_open (m : ℕ) (x : ∀ n, A n) : IsOpen (hi_Cyl m x) := by
  change IsOpen ((Iio m).pi fun n => {x n})
  exact isOpen_set_pi (finite_Iio _) (fun _ _ => isOpen_discrete _)

omit [∀ n, DiscreteTopology (A n)] in
theorem hi_cyl_refine {U : Set ((n : ℕ) → A n)} (hU : IsOpen U) {x} (hx : x ∈ U) (m : ℕ) :
    ∃ l ≥ m, hi_Cyl l x ⊆ U := by
  obtain ⟨I,v,hv,hI⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨max m (I.sup id + 1),le_max_left ..,fun y hy => hI ?_⟩
  intro k hk
  have hkm : k < max m (I.sup id + 1) :=
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (le_max_right ..)
  rw [hy k hkm]
  exact (hv k hk).2

/-- 对任一稠密开集，有限多个旧前缀可共用一个新的区间字。 -/
theorem hi_common_word [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (p : ℕ) {U : Set ((n : ℕ) → A n)} (hU : IsOpen U) (hd : Dense U) :
    ∃ q > p, ∃ w : (n : ℕ) → A n, hi_Block p q w ⊆ U := by
  classical
  let Word := (i : Fin p) → A i.val
  have h (L : Finset Word) : ∃ q > p, ∃ w : (n : ℕ) → A n,
      ∀ s ∈ L, ∀ x ∈ hi_Block p q w, (∀ i : Fin p, x i.val = s i) → x ∈ U := by
    induction L using Finset.induction_on with
    | empty =>
        exact ⟨p+1,Nat.lt_succ_self _,fun n => Classical.choice (inferInstance : Nonempty (A n)),by simp⟩
    | @insert s L hs ih =>
        obtain ⟨q,hq,w,hw⟩ := ih
        let t (k : ℕ) : A k := if hk : k < p then s ⟨k,hk⟩ else w k
        obtain ⟨v,hvt,hvU⟩ := hd.inter_open_nonempty _ (hi_cyl_open q t) ⟨t,fun _ _ => rfl⟩
        obtain ⟨l,hql,hl⟩ := hi_cyl_refine hU hvU q
        refine ⟨l,hq.trans_le hql,v,fun s' hs' x hx hx' => ?_⟩
        rcases Finset.mem_insert.mp hs' with rfl | hs'
        · apply hl
          intro k hk
          by_cases hp : k < p
          · have he : v k = s' ⟨k,hp⟩ := by
              simpa only [t,dite_eq_left hp] using hvt k (hp.trans hq)
            exact (hx' ⟨k,hp⟩).trans he.symm
          · exact hx k ⟨le_of_not_gt hp,hk⟩
        · apply hw s' hs' x ?_ hx'
          intro k hk
          exact (hx k ⟨hk.1,hk.2.trans_le hql⟩).trans
            (by simpa only [t,dite_eq_right (not_lt_of_ge hk.1)] using hvt k hk.2)
  obtain ⟨q,hq,w,hw⟩ := h Finset.univ
  exact ⟨q,hq,w,fun x hx => hw (fun i => x i.val) (Finset.mem_univ _) x hx (fun _ => rfl)⟩

end Cylinder

variable {S : (n : ℕ) → Finset (Fin (F n))}
variable (hS : ∀ n, (S n).Nonempty)

/-- 每个二选坐标都能避开任何指定的环境值。 -/
theorem hi_avoid {n : ℕ} (h : (S n).card = 2) (y : Fin (F n)) :
    ∃ x : {z // z ∈ S n}, x.val ≠ y := by
  by_contra! h'
  have hs : S n ⊆ {y} := fun z hz => by simpa only [Finset.mem_singleton] using h' ⟨z,hz⟩
  have := Finset.card_le_card hs
  rw [h,Finset.card_singleton] at this
  omega

/-- 一条生成集在任意最终二选乘积中是第一纲集。 -/
theorem hi_gen_meagre (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2)
    (I : hi_Part) (y : hi_X F) : IsMeagre (hi_Gen S I y) := by
  classical
  let _ (n : ℕ) : Nonempty {x // x ∈ S n} := ⟨⟨(hS n).choose,(hS n).choose_spec⟩⟩
  let C (N : ℕ) : Set (hi_K S) :=
    {x | ∀ n ≥ N, ∃ k ∈ Ico (I.a n) (I.a (n+1)), (x k).val = y k}
  have hC (N : ℕ) : IsClosed (C N) := by
    have he : C N = ⋂ (n : ℕ) (_ : N ≤ n), ⋃ k ∈ Ico (I.a n) (I.a (n+1)),
        {x : hi_K S | (x k).val = y k} := by ext x; simp [C]
    rw [he]
    refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    exact (finite_Ico _ _).isClosed_biUnion fun k _ =>
      isClosed_singleton.preimage (continuous_subtype_val.comp (continuous_apply k))
  have hd (N : ℕ) : Dense (C N)ᶜ := by
    refine dense_iff_inter_open.mpr fun U hU ⟨x,hx⟩ => ?_
    obtain ⟨m,_,hm⟩ := hi_cyl_refine hU hx 0
    let n := max N (max m b)
    have hn : N ≤ n := le_max_left ..
    have hma : m ≤ I.a n := (le_max_left m b).trans ((le_max_right N _).trans (I.le_a n))
    have hba : b ≤ I.a n := (le_max_right m b).trans ((le_max_right N _).trans (I.le_a n))
    let z (k : ℕ) : {x // x ∈ S k} :=
      if hk : k ∈ Ico (I.a n) (I.a (n+1)) then
        Classical.choose (hi_avoid (h2 k (hba.trans hk.1)) (y k)) else x k
    refine ⟨z, hm ?_, ?_⟩
    · intro k hk
      have hnot : k ∉ Ico (I.a n) (I.a (n+1)) := fun h => (not_le_of_gt (hk.trans_le hma)) h.1
      exact dite_eq_right hnot
    · intro hz
      obtain ⟨k,hk,he⟩ := hz n hn
      exact Classical.choose_spec (hi_avoid (h2 k (hba.trans hk.1)) (y k)) (by
        simpa only [z,dite_eq_left hk] using he)
  have he : hi_Gen S I y = ⋃ N, C N := by ext x; simp [hi_Gen,C]
  rw [he]
  exact isMeagre_iUnion fun n => ((isClosed_isNowhereDense_iff_compl.mpr ⟨(hC n).isOpen_compl,hd n⟩).2).isMeagre
/-- 分割的任一坐标恰属于一个区间。 -/
theorem hi_Part.exists_block (I : hi_Part) (k : ℕ) : ∃ n, k ∈ Ico (I.a n) (I.a (n+1)) := by
  have h : ∃ n, k < I.a (n+1) := ⟨k, (Nat.lt_succ_self k).trans_le (I.le_a _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  generalize he : Nat.find h = n
  cases n with
  | zero => rw [I.zero]; exact Nat.zero_le _
  | succ n =>
    exact le_of_not_gt (Nat.find_min h (by rw [he]; exact Nat.lt_succ_self n))

theorem hi_Part.block_unique (I : hi_Part) {k n m : ℕ}
    (hn : k ∈ Ico (I.a n) (I.a (n+1))) (hm : k ∈ Ico (I.a m) (I.a (m+1))) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((not_lt_of_ge hm.1) (hn.2.trans_le (I.mono.monotone h)))
  · exact h
  · exact False.elim ((not_lt_of_ge hn.1) (hm.2.trans_le (I.mono.monotone h)))

/-- 两字母情形中，和一个字母不同恰等价于命中另一个指定字母。 -/
theorem hi_other {n : ℕ} (h : (S n).card = 2) (x : {z // z ∈ S n}) :
    ∃ y : Fin (F n), ∀ z : {z // z ∈ S n}, z ≠ x ↔ z.val = y := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h
  have hx := (congrArg (fun t : Finset (Fin (F n)) => x.val ∈ t) he).mp x.property
  rw [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with hx | hx
  · refine ⟨b,fun z => ?_⟩
    have hz := (congrArg (fun t : Finset (Fin (F n)) => z.val ∈ t) he).mp z.property
    rw [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · exact ⟨fun hn => False.elim (hn (Subtype.ext (hz.trans hx.symm))),
        fun hv => False.elim (hab (hz.symm.trans hv))⟩
    · exact ⟨fun _ => hz,fun _ hzx => hab (hx.symm.trans ((congrArg Subtype.val hzx).symm.trans hz))⟩
  · refine ⟨a,fun z => ?_⟩
    have hz := (congrArg (fun t : Finset (Fin (F n)) => z.val ∈ t) he).mp z.property
    rw [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · exact ⟨fun _ => hz,fun _ hzx => hab (hz.symm.trans ((congrArg Subtype.val hzx).trans hx))⟩
    · exact ⟨fun hn => False.elim (hn (Subtype.ext (hz.trans hx.symm))),
        fun hv => False.elim (hab (hv.symm.trans hz))⟩

/-- 任一第一纲集实际上包含于单个坐标命中生成集。 -/
theorem hi_meagre_gen (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2)
    {P : Set (hi_K S)} (hP : IsMeagre P) :
    ∃ I : hi_Part, ∃ y : hi_X F, P ⊆ hi_Gen S I y := by
  classical
  let _ (n : ℕ) : Nonempty {x // x ∈ S n} := ⟨⟨(hS n).choose,(hS n).choose_spec⟩⟩
  obtain ⟨L,hL,hLc,hPL⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hP
  obtain ⟨d,hd⟩ := (hLc.insert (∅ : Set (hi_K S))).exists_eq_range ⟨∅,mem_insert _ _⟩
  have hdn (n : ℕ) : IsNowhereDense (d n) := by
    have h : d n ∈ insert ∅ L := hd ▸ mem_range_self n
    rcases h with he | he
    · rw [he]; exact isNowhereDense_empty
    · exact hL _ he
  let D : ℕ → Set (hi_K S) := Nat.rec ∅ fun n A => A ∪ closure (d n)
  have hmono : Monotone D := monotone_nat_of_le_succ fun n => subset_union_left
  have hD (n : ℕ) : IsClosed (D n) ∧ IsNowhereDense (D n) := by
    induction n with
    | zero => exact ⟨isClosed_empty,isNowhereDense_empty⟩
    | succ n ih => exact ⟨ih.1.union isClosed_closure,ih.2.union (hdn n).closure⟩
  have hcover (x : hi_K S) (hx : x ∈ P) : ∃ N, ∀ n ≥ N, x ∈ D n := by
    obtain ⟨A,hA,hx⟩ := hPL hx
    have hAr : A ∈ range d := hd ▸ mem_insert_of_mem ∅ hA
    obtain ⟨n,rfl⟩ := hAr
    exact ⟨n+1,fun m hm => hmono hm (Or.inr (subset_closure hx))⟩
  -- 逐段选同一个字，使任意旧前缀接上该字都避开累计闭稀疏集。
  have step (n p : ℕ) : ∃ q > p, ∃ w : hi_K S, hi_Block p q w ⊆ (D n)ᶜ :=
    hi_common_word p (hD n).1.isOpen_compl (isClosed_isNowhereDense_iff_compl.mp (hD n)).2
  choose q hq w hw using step
  let a : ℕ → ℕ := Nat.rec 0 fun n p => q n p
  let I : hi_Part := ⟨a,rfl,strictMono_nat_of_lt_succ fun n => hq n (a n)⟩
  let j (k : ℕ) := Classical.choose (I.exists_block k)
  have hj (k : ℕ) : k ∈ Ico (a (j k)) (a (j k+1)) := Classical.choose_spec (I.exists_block k)
  let y (k : ℕ) : Fin (F k) :=
    if hk : b ≤ k then Classical.choose (hi_other (h2 k hk) (w (j k) (a (j k)) k))
    else (hS k).choose
  refine ⟨I,y,fun x hx => ?_⟩
  obtain ⟨N,hN⟩ := hcover x hx
  refine ⟨max N b,fun n hn => ?_⟩
  have hxn : x ∈ D n := hN n ((le_max_left N b).trans hn)
  have hfail : ∃ k ∈ Ico (a n) (a (n+1)), x k ≠ w n (a n) k := by
    by_contra! he
    exact hw n (a n) he hxn
  obtain ⟨k,hk,hne⟩ := hfail
  have hbk : b ≤ k := (le_max_right N b).trans (hn.trans ((I.le_a n).trans hk.1))
  have hjk : j k = n := I.block_unique (hj k) hk
  refine ⟨k,hk, ?_⟩
  simp only [y,dite_eq_left hbk]
  exact (Classical.choose_spec (hi_other (h2 k hbk) (w (j k) (a (j k)) k)) (x k)).mp (by rw [hjk]; exact hne)

/-- 原纸稿定理 2 的理想等式，且对任意子集（不只 Borel）成立。 -/
theorem hi_ideal_eq (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2)
    (P : Set (hi_K S)) : hi_Small S P ↔ IsMeagre P := by
  constructor
  · rintro ⟨q,hq⟩
    exact (isMeagre_iUnion fun i => hi_gen_meagre hS h2 (q i).1 (q i).2).mono hq
  · intro hP
    obtain ⟨I,y,h⟩ := hi_meagre_gen hS h2 hP
    exact ⟨fun _ => (I,y),fun x hx => mem_iUnion.mpr ⟨0,h hx⟩⟩

/-- 环境空间上的原生成集与 σ 理想，再限制到 K。 -/
def hi_H (I : hi_Part) (y : hi_X F) : Set (hi_X F) :=
  {x | ∃ N, ∀ n ≥ N, ∃ k ∈ Ico (I.a n) (I.a (n+1)), x k = y k}
def hi_Ideal (P : Set (hi_X F)) : Prop :=
  ∃ q : ℕ → hi_Part × hi_X F, P ⊆ ⋃ i, hi_H (q i).1 (q i).2

theorem hi_restrict (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2)
    (P : Set (hi_K S)) :
    hi_Ideal ((fun (x : hi_K S) n => (x n).val) '' P) ↔ IsMeagre P := by
  rw [← hi_ideal_eq hS h2]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hq ⟨x,hx,rfl⟩)
    exact mem_iUnion.mpr ⟨i,hi⟩
  · rintro ⟨q,hq⟩
    refine ⟨q, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hq hx)
    exact mem_iUnion.mpr ⟨i,hi⟩

theorem hi_nonempty (hS : ∀ n, (S n).Nonempty) : Nonempty (hi_K S) :=
  ⟨fun n => ⟨(hS n).choose,(hS n).choose_spec⟩⟩

theorem hi_positive (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2) :
    ¬ hi_Small S univ := by
  let _ := hi_nonempty hS
  rw [hi_ideal_eq hS h2]
  exact not_isMeagre_of_isOpen isOpen_univ ⟨Classical.choice (hi_nonempty hS),mem_univ _⟩

/-- 环境乘积中 K 自身是闭的正条件。 -/
theorem hi_ambient_positive (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2) :
    IsClosed {x : hi_X F | ∀ n, x n ∈ S n} ∧ ¬ hi_Ideal {x : hi_X F | ∀ n, x n ∈ S n} := by
  refine ⟨?_, ?_⟩
  · have he : {x : hi_X F | ∀ n, x n ∈ S n} = univ.pi (fun n => (S n : Set (Fin (F n)))) := by ext x; simp [Set.mem_pi]
    rw [he]; exact isClosed_set_pi (fun _ _ => isClosed_discrete _)
  · have hK : {x : hi_X F | ∀ n, x n ∈ S n} = (fun (x : hi_K S) n => (x n).val) '' univ := by
      ext x; exact ⟨fun hx => ⟨fun n => ⟨x n,hx n⟩,mem_univ _,rfl⟩,by rintro ⟨y,_,rfl⟩; exact fun n => (y n).property⟩
    rw [hK,hi_restrict hS h2,← hi_ideal_eq hS h2]
    exact hi_positive hS h2

/-- 实际的正 Borel 条件及其分离序。 -/
def hi_Borel (P : Set (hi_K S)) : Prop := @MeasurableSet _ (borel (hi_K S)) P
abbrev hi_Cond (S : (n : ℕ) → Finset (Fin (F n))) :=
  {P : Set (hi_K S) // hi_Borel P ∧ ¬ hi_Small S P}
def hi_Sep (P Q : hi_Cond S) : Prop :=
  ∀ R : hi_Cond S, R.val ⊆ P.val → ∃ T : hi_Cond S, T.val ⊆ R.val ∧ T.val ⊆ Q.val

theorem hi_sep_iff (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2)
    (P Q : hi_Cond S) : hi_Sep P Q ↔ IsMeagre (P.val \ Q.val) := by
  classical
  let _ : MeasurableSpace (hi_K S) := borel (hi_K S)
  let _ : BorelSpace (hi_K S) := ⟨rfl⟩
  let h := hi_ideal_eq hS h2
  constructor
  · intro hs
    by_contra hn
    let R : hi_Cond S := ⟨P.val \ Q.val, MeasurableSet.diff P.property.1 Q.property.1,
      fun hR => hn ((h _).mp hR)⟩
    obtain ⟨T,hTR,hTQ⟩ := hs R sdiff_subset
    exact T.property.2 ((h _).mpr (IsMeagre.empty.mono fun x hx => (hTR hx).2 (hTQ hx)))
  · intro hs R hRP
    have hpos : ¬ IsMeagre (R.val ∩ Q.val) := by
      intro hR
      apply R.property.2
      apply (h _).mpr
      have hm : IsMeagre (R.val \ Q.val) := hs.mono (sdiff_subset_sdiff_left hRP)
      exact (hm.union hR).mono (fun x hx => by by_cases hq : x ∈ Q.val; exact Or.inr ⟨hx,hq⟩; exact Or.inl ⟨hx,hq⟩)
    exact ⟨⟨R.val ∩ Q.val,MeasurableSet.inter R.property.1 Q.property.1,fun hT => hpos ((h _).mp hT)⟩,
      inter_subset_left,inter_subset_right⟩

/-- Borel 集的 Baire 性质给出真正稠密的基本圆柱条件。 -/
theorem hi_cyl_dense (hS : ∀ n, (S n).Nonempty) {b : ℕ} (h2 : ∀ n ≥ b, (S n).card = 2)
    (P : hi_Cond S) : ∃ m ≥ b, ∃ x : hi_K S, IsMeagre (hi_Cyl m x \ P.val) := by
  let _ : MeasurableSpace (hi_K S) := borel (hi_K S)
  let _ : BorelSpace (hi_K S) := ⟨rfl⟩
  obtain ⟨U,hU,he⟩ := MeasurableSet.residualEq_isOpen P.property.1
  have h₁ : IsMeagre (P.val \ U) := Filter.mem_of_superset he (fun x hx hx' => hx'.2 (hx.mp hx'.1))
  have h₂ : IsMeagre (U \ P.val) := Filter.mem_of_superset he (fun x hx hx' => hx'.2 (hx.mpr hx'.1))
  have hn : U.Nonempty := by
    by_contra h
    apply P.property.2
    have hPU : P.val ⊆ P.val \ U := fun x hx => ⟨hx,fun hU => h ⟨x,hU⟩⟩
    exact (hi_ideal_eq hS h2 _).mpr (h₁.mono hPU)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨m,hm,hc⟩ := hi_cyl_refine hU hx b
  exact ⟨m,hm,x,h₂.mono (sdiff_subset_sdiff_left hc)⟩

/-- Cohen 有限二元字，强条件延长弱条件。 -/
abbrev hi_Word := Σ n : ℕ, Fin n → Bool
def hi_Extends (w v : hi_Word) : Prop :=
  ∃ h : v.1 ≤ w.1, ∀ i : Fin v.1, w.2 (Fin.castLE h i) = v.2 i

section Binary
variable (b : ℕ) (e : ∀ k, b ≤ k → {z // z ∈ S k} ≃ Bool)
def hi_BinCyl (w : hi_Word) : Set (hi_K S) :=
  {x | ∀ i : Fin w.1, e (b+i.val) (Nat.le_add_right ..) (x (b+i.val)) = w.2 i}

theorem hi_bin_open (w : hi_Word) : IsOpen (hi_BinCyl b e w) := by
  have he : hi_BinCyl b e w = ⋂ i : Fin w.1, {x : hi_K S | e (b+i.val) (Nat.le_add_right ..) (x (b+i.val)) = w.2 i} := by ext x; simp [hi_BinCyl]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  change IsOpen ((fun x : hi_K S => x (b+i.val)) ⁻¹' {z | e (b+i.val) (Nat.le_add_right ..) z = w.2 i})
  exact (isOpen_discrete _).preimage (continuous_apply (b+i.val))

theorem hi_bin_closed (w : hi_Word) : IsClosed (hi_BinCyl b e w) := by
  have he : hi_BinCyl b e w = ⋂ i : Fin w.1, {x : hi_K S | e (b+i.val) (Nat.le_add_right ..) (x (b+i.val)) = w.2 i} := by ext x; simp [hi_BinCyl]
  rw [he]
  apply isClosed_iInter
  intro i
  change IsClosed ((fun x : hi_K S => x (b+i.val)) ⁻¹' {z | e (b+i.val) (Nat.le_add_right ..) z = w.2 i})
  exact (isClosed_discrete _).preimage (continuous_apply (b+i.val))

theorem hi_bin_nonempty (hS : ∀ n, (S n).Nonempty) (w : hi_Word) :
    (hi_BinCyl b e w).Nonempty := by
  classical
  let x (k : ℕ) : {z // z ∈ S k} := if hk : b ≤ k ∧ k < b+w.1 then
    (e k hk.1).symm (w.2 ⟨k-b,by omega⟩) else ⟨(hS k).choose,(hS k).choose_spec⟩
  refine ⟨x,fun i => ?_⟩
  have hk : b ≤ b+i.val ∧ b+i.val < b+w.1 := ⟨Nat.le_add_right ..,by omega⟩
  simp [x,dite_eq_left hk]

/-- 字延长与圆柱包含完全等价。 -/
theorem hi_bin_subset_iff (hS : ∀ n, (S n).Nonempty) (w v : hi_Word) :
    hi_BinCyl b e w ⊆ hi_BinCyl b e v ↔ hi_Extends w v := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hi_bin_nonempty b e hS w
    have hl : v.1 ≤ w.1 := by
      by_contra! hn
      let i : Fin v.1 := ⟨w.1,hn⟩
      let j := b+w.1
      let y := Function.update x j ((e j (Nat.le_add_right ..)).symm (!v.2 i))
      have hy : y ∈ hi_BinCyl b e w := by
        intro k
        have hk : b+k.val ≠ j := by dsimp [j]; omega
        simp only [y,Function.update_of_ne hk]
        exact hx k
      have he := h hy i
      simp [y,j,i] at he
    refine ⟨hl,fun i => ?_⟩
    exact (hx (Fin.castLE hl i)).symm.trans (h hx i)
  · rintro ⟨h,hw⟩ x hx i
    exact (hx (Fin.castLE h i)).trans (hw i)

end Binary

/-- 给出实际 Borel 正集分离序上的 Cohen 稠密序嵌入。 -/
theorem hi_cohen_cone (hS : ∀ n, (S n).Nonempty) {b : ℕ}
    (h1 : ∀ n < b, (S n).card = 1) (h2 : ∀ n ≥ b, (S n).card = 2) :
    ∃ C : hi_Word → hi_Cond S,
      (∀ w v, hi_Sep (C w) (C v) ↔ hi_Extends w v) ∧
      ∀ P : hi_Cond S, ∃ w, hi_Sep (C w) P := by
  classical
  let _ : MeasurableSpace (hi_K S) := borel (hi_K S)
  let _ : BorelSpace (hi_K S) := ⟨rfl⟩
  let e (k : ℕ) (hk : b ≤ k) : {z // z ∈ S k} ≃ Bool :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,h2 k hk]; decide)
  let C (w : hi_Word) : hi_Cond S := ⟨hi_BinCyl b e w,(hi_bin_open b e w).measurableSet,
    fun h => not_isMeagre_of_isOpen (hi_bin_open b e w) (hi_bin_nonempty b e hS w) ((hi_ideal_eq hS h2 _).mp h)⟩
  refine ⟨C, ?_, ?_⟩
  · intro w v
    rw [hi_sep_iff hS h2]
    change IsMeagre (hi_BinCyl b e w \ hi_BinCyl b e v) ↔ hi_Extends w v
    rw [← hi_bin_subset_iff b e hS]
    constructor
    · intro h x hx
      by_contra hn
      exact not_isMeagre_of_isOpen ((hi_bin_open b e w).sdiff (hi_bin_closed b e v)) ⟨x,hx,hn⟩ h
    · intro h
      rw [sdiff_eq_empty.mpr h]
      exact IsMeagre.empty
  · intro P
    obtain ⟨m,hm,x,hx⟩ := hi_cyl_dense hS h2 P
    let w : hi_Word := ⟨m-b,fun i => e (b+i.val) (Nat.le_add_right ..) (x (b+i.val))⟩
    refine ⟨w,(hi_sep_iff hS h2 _ _).mpr (hx.mono (sdiff_subset_sdiff_left ?_))⟩
    intro y hy k hk
    by_cases hkb : k < b
    · have hcard : Fintype.card {z // z ∈ S k} = 1 := by rw [Fintype.card_coe,h1 k hkb]
      exact (Fintype.card_le_one_iff.mp hcard.le) _ _
    · have hb : b ≤ k := le_of_not_gt hkb
      let i : Fin (m-b) := ⟨k-b,by omega⟩
      have he := hy i
      change e (b+i.val) (Nat.le_add_right ..) (y (b+i.val)) = e (b+i.val) (Nat.le_add_right ..) (x (b+i.val)) at he
      have h := (e (b+i.val) (Nat.le_add_right ..)).injective he
      have hh : b+i.val = k := Nat.add_sub_of_le hb
      exact hh ▸ h

end Cieslak
