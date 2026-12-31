import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
整题覆盖（原文 WeakNotStrong.md §1–§2，仓库已有形式化，本次核对迁移）：
Ellentuck 空间与两份带标签副本的有限逼近、A1–A3（含严格 A2(3')）；
Q5.23：交换 0、1 的弱投影不是强投影（question_5_23）；
Q5.24：弱可投影但无强投影（question_5_24）。
§3 加强例子见 RpStronger.lean。
-/
/-!
Unger–Yung, arXiv:2611.12505v1, Questions 5.23 and 5.24.
A single construction handles Ellentuck space (one tag) and its two
disjoint tagged copies. All finite approximations and A1–A3, including
strict A2(3'), are exhibited below.
-/

open Set
open scoped Classical

namespace UngerYung

abbrev InfNat := {s : Set ℕ // s.Infinite}
abbrev Obj (ι : Type) := ι × InfNat

structure Ap (ι : Type) where
  tag : Option ι
  vals : Finset ℕ
  tagEmpty : tag = none ↔ vals = ∅

lemma Ap.ext' {ι : Type} {a b : Ap ι} (ht : a.tag = b.tag) (hv : a.vals = b.vals) :
    a = b := by cases a; cases b; simp_all

def nil (ι : Type) : Ap ι := ⟨none,∅,by simp⟩

noncomputable def tagged {ι : Type} (t : ι) (a : Finset ℕ) : Ap ι :=
  ⟨if a = ∅ then none else some t,a,by by_cases h : a = ∅ <;> simp [h]⟩

@[simp] lemma tagged_vals {ι : Type} (t : ι) (a : Finset ℕ) : (tagged t a).vals = a := rfl

lemma Ap.empty_iff {ι : Type} (a : Ap ι) : a.vals = ∅ ↔ a = nil ι := by
  constructor
  · intro h
    exact a.ext' (a.tagEmpty.mpr h) h
  · rintro rfl; rfl

lemma tagged_nonempty {ι : Type} (t : ι) {a : Finset ℕ} (h : a ≠ ∅) :
    (tagged t a).tag = some t := by simp [tagged,h]

lemma tagged_nil {ι : Type} (t : ι) : tagged t ∅ = nil ι := by
  apply Ap.ext' <;> simp [tagged,nil]

def tle {ι : Type} (B A : Obj ι) : Prop := B.1 = A.1 ∧ B.2.1 ⊆ A.2.1

def fle {ι : Type} (a b : Ap ι) : Prop :=
  (a.tag = none ∨ a.tag = b.tag) ∧ a.vals ⊆ b.vals

def aPrefix {ι : Type} (a b : Ap ι) : Prop :=
  fle a b ∧ ∀ x ∈ a.vals, ∀ y ∈ b.vals, y ∉ a.vals → x < y

def oPrefix {ι : Type} (a : Ap ι) (A : Obj ι) : Prop :=
  (a.tag = none ∨ a.tag = some A.1) ∧ (↑a.vals : Set ℕ) ⊆ A.2.1 ∧
    ∀ x ∈ a.vals, ∀ y ∈ A.2.1, y ∉ a.vals → x < y

def neighborhood {ι : Type} (a : Ap ι) (A : Obj ι) : Set (Obj ι) :=
  {B | oPrefix a B ∧ tle B A}

def depth {ι : Type} (r : Obj ι → ℕ → Ap ι) (a : Ap ι) (A : Obj ι) (d : ℕ) : Prop :=
  fle a (r A d) ∧ ∀ n < d, ¬fle a (r A n)

lemma tle_refl {ι : Type} (A : Obj ι) : tle A A := ⟨rfl,subset_rfl⟩
lemma tle_trans {ι : Type} {A B C : Obj ι} (h : tle A B) (h' : tle B C) : tle A C :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩
lemma fle_refl {ι : Type} (a : Ap ι) : fle a a := ⟨Or.inr rfl,Finset.Subset.refl _⟩
lemma fle_trans {ι : Type} {a b c : Ap ι} (h : fle a b) (h' : fle b c) : fle a c := by
  refine ⟨?_,h.2.trans h'.2⟩
  rcases h.1 with hn|he
  · exact Or.inl hn
  · rcases h'.1 with hn|he'
    · exact Or.inl (he.trans hn)
    · exact Or.inr (he.trans he')

lemma nil_prefix {ι : Type} (A : Obj ι) : oPrefix (nil ι) A := by
  simp [oPrefix,nil]

lemma prefix_subset {ι : Type} {a b : Ap ι} {A : Obj ι}
    (h : aPrefix a b) (h' : oPrefix b A) : oPrefix a A := by
  refine ⟨?_,?_,?_⟩
  · rcases h.1.1 with hn|he
    · exact Or.inl hn
    · rcases h'.1 with hn|he'
      · exact Or.inl (he.trans hn)
      · exact Or.inr (he.trans he')
  · exact fun x hx => h'.2.1 (h.1.2 hx)
  · intro x hx y hy hy'
    by_cases hby : y ∈ b.vals
    · exact h.2 x hx y hby hy'
    · exact h'.2.2 x (h.1.2 hx) y hy hby

lemma prefix_comparable {ι : Type} {a b : Ap ι} {A : Obj ι}
    (ha : oPrefix a A) (hb : oPrefix b A) : a.vals ⊆ b.vals ∨ b.vals ⊆ a.vals := by
  by_contra h
  push Not at h
  obtain ⟨x,hxa,hxb⟩ := Finset.not_subset.mp h.1
  obtain ⟨y,hyb,hya⟩ := Finset.not_subset.mp h.2
  exact (Nat.lt_asymm (ha.2.2 x hxa y (hb.2.1 hyb) hya)
    (hb.2.2 y hyb x (ha.2.1 hxa) hxb))

lemma prefix_equal_len {ι : Type} {a b : Ap ι} {A : Obj ι}
    (ha : oPrefix a A) (hb : oPrefix b A) (hl : a.vals.card = b.vals.card) : a = b := by
  have he : a.vals = b.vals := by
    rcases prefix_comparable ha hb with h|h
    · exact Finset.eq_of_subset_of_card_le h hl.ge
    · exact (Finset.eq_of_subset_of_card_le h hl.le).symm
  apply Ap.ext' _ he
  by_cases h : a.vals = ∅
  · exact (a.tagEmpty.mpr h).trans (b.tagEmpty.mpr (he.symm.trans h)).symm
  · have ha' := ha.1.resolve_left (fun hn => h (a.tagEmpty.mp hn))
    have hb' := hb.1.resolve_left (fun hn => h (he.trans (b.tagEmpty.mp hn)))
    exact ha'.trans hb'.symm

lemma prefix_card_le {ι : Type} {a b : Ap ι} {A : Obj ι}
    (ha : oPrefix a A) (hb : oPrefix b A) (hl : a.vals.card ≤ b.vals.card) :
    aPrefix a b := by
  have hs : a.vals ⊆ b.vals := by
    rcases prefix_comparable ha hb with h|h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h hl]
  refine ⟨⟨?_,hs⟩,?_⟩
  · rcases ha.1 with hn|he
    · exact Or.inl hn
    · right
      have hne : b.tag ≠ none := by
        intro hn
        have hb0 := b.tagEmpty.mp hn
        have ha0 : a.vals = ∅ := by simpa [hb0] using hs
        have ht := a.tagEmpty.mpr ha0
        rw [he] at ht
        cases ht
      exact he.trans (hb.1.resolve_left hne).symm
  · intro x hx y hy hy'
    exact ha.2.2 x hx y (hb.2.1 hy) hy'

noncomputable def rawR {ι : Type} (A : Obj ι) (n : ℕ) : Finset ℕ :=
  (Finset.range n).image (Nat.nth A.2.1.Mem)

noncomputable def r {ι : Type} (A : Obj ι) (n : ℕ) : Ap ι := tagged A.1 (rawR A n)

lemma rawR_mem {ι : Type} (A : Obj ι) (n x : ℕ) :
    x ∈ rawR A n ↔ ∃ k < n, Nat.nth A.2.1.Mem k = x := by
  simp [rawR]

@[simp] lemma r_card {ι : Type} (A : Obj ι) (n : ℕ) : (r A n).vals.card = n := by
  change ((Finset.range n).image (Nat.nth A.2.1.Mem)).card = n
  rw [Finset.card_image_of_injective _ (Nat.nth_injective A.2.2),Finset.card_range]

@[simp] lemma r_zero {ι : Type} (A : Obj ι) : r A 0 = nil ι := by
  simp [r,rawR,tagged_nil]

lemma r_prefix {ι : Type} (A : Obj ι) (n : ℕ) : oPrefix (r A n) A := by
  refine ⟨?_,?_,?_⟩
  · by_cases h : rawR A n = ∅
    · exact Or.inl (by simp [r,tagged,h])
    · exact Or.inr (by simp [r,tagged,h])
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := (rawR_mem A n x).mp hx
    exact Nat.nth_mem_of_infinite A.2.2 k
  · intro x hx y hy hy'
    obtain ⟨k,hk,rfl⟩ := (rawR_mem A n x).mp hx
    change y ∈ Set.ofPred A.2.1.Mem at hy
    rw [← Nat.range_nth_of_infinite A.2.2] at hy
    obtain ⟨j,hj⟩ := hy
    have hnj : n ≤ j := by
      by_contra hn
      exact hy' ((rawR_mem A n y).mpr ⟨j,by omega,hj⟩)
    rw [← hj]
    exact Nat.nth_strictMono A.2.2 (by omega)

lemma prefix_iff_r {ι : Type} (a : Ap ι) (A : Obj ι) :
    oPrefix a A ↔ r A a.vals.card = a := by
  constructor
  · intro h
    exact prefix_equal_len (r_prefix A _) h (r_card A _)
  · intro h
    rw [← h]
    exact r_prefix A _

lemma r_mono_prefix {ι : Type} (A : Obj ι) {k n : ℕ} (h : k ≤ n) :
    aPrefix (r A k) (r A n) :=
  prefix_card_le (r_prefix A _) (r_prefix A _) (by simpa using h)

lemma r_mem_union {ι : Type} (A : Obj ι) (x : ℕ) :
    x ∈ A.2.1 ↔ ∃ n, x ∈ (r A n).vals := by
  constructor
  · intro hx
    change x ∈ Set.ofPred A.2.1.Mem at hx
    rw [← Nat.range_nth_of_infinite A.2.2] at hx
    obtain ⟨j,hj⟩ := hx
    exact ⟨j+1,(rawR_mem A (j+1) x).mpr ⟨j,by omega,hj⟩⟩
  · rintro ⟨n,hn⟩
    exact (r_prefix A n).2.1 hn

lemma all_finite_inside_r {ι : Type} (A : Obj ι) (a : Finset ℕ)
    (h : (↑a : Set ℕ) ⊆ A.2.1) : ∃ n, a ⊆ (r A n).vals := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨0,Finset.empty_subset _⟩
  | @insert x a hxa ih =>
    obtain ⟨m,hm⟩ := (r_mem_union A x).mp (h (by simp))
    obtain ⟨n,hn⟩ := ih (fun y hy => h (Finset.mem_insert_of_mem hy))
    refine ⟨max m n,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (r_mono_prefix A (le_max_left m n)).1.2 hm
    · exact (r_mono_prefix A (le_max_right m n)).1.2 (hn hy)

lemma tle_iff_r {ι : Type} (B A : Obj ι) :
    tle B A ↔ ∀ n, ∃ m, fle (r B n) (r A m) := by
  constructor
  · intro h n
    obtain ⟨m,hm⟩ := all_finite_inside_r A (r B n).vals
      ((r_prefix B n).2.1.trans h.2)
    refine ⟨m,?_,hm⟩
    rcases (r_prefix B n).1 with hn|ht
    · exact Or.inl hn
    · right
      have hm' : (r A m).tag ≠ none := by
        intro hc
        have hh : (r B n).vals = ∅ := by simpa [(r A m).tagEmpty.mp hc] using hm
        exact Option.some_ne_none _ (ht.symm.trans ((r B n).tagEmpty.mpr hh))
      exact ht.trans ((congrArg some h.1).trans
        ((r_prefix A m).1.resolve_left hm').symm)
  · intro h
    obtain ⟨m,hm⟩ := h 1
    have hn : (r B 1).tag ≠ none := by
      intro ht; have he := (r B 1).tagEmpty.mp ht
      have hc := r_card B 1
      rw [he] at hc
      simp at hc
    have htag := hm.1.resolve_left hn
    have htagB := (r_prefix B 1).1.resolve_left hn
    have htagA := (r_prefix A m).1.resolve_left (fun ht => hn (htag.trans ht))
    refine ⟨Option.some.inj (htagB.symm.trans (htag.trans htagA)),?_⟩
    intro x hx
    obtain ⟨n,hnx⟩ := (r_mem_union B x).mp hx
    obtain ⟨m,hm⟩ := h n
    exact (r_prefix A m).2.1 (hm.2 hnx)

lemma r_eq_len {ι : Type} {A B : Obj ι} {n m : ℕ} (h : r A n = r B m) :
    n = m := by simpa using congrArg (fun a : Ap ι => a.vals.card) h

lemma r_eq_earlier {ι : Type} {A B : Obj ι} {n : ℕ} (h : r A n = r B n) {k : ℕ}
    (hk : k ≤ n) : r A k = r B k := by
  apply prefix_equal_len (A := A) (r_prefix A _) _ (by simp)
  apply prefix_subset (b := r A n)
  · rw [h]; exact r_mono_prefix B hk
  · exact r_prefix A n

lemma r_injective {ι : Type} {A B : Obj ι} (h : ∀ n, r A n = r B n) : A = B := by
  have ht : A.1 = B.1 := (tle_iff_r A B).mpr (fun n => ⟨n,h n ▸ fle_refl (r A n)⟩) |>.1
  have hs : A.2.1 = B.2.1 := by
    ext x
    simp only [r_mem_union,h]
  exact Prod.ext ht (Subtype.ext hs)


/-- When the tags are compatible, finite inclusion in an initial segment
gives the finite quasi-order. -/
lemma fle_r_of_subset {ι : Type} (a : Ap ι) (A : Obj ι) (n : ℕ)
    (ht : a.tag = none ∨ a.tag = some A.1) (hs : a.vals ⊆ (r A n).vals) :
    fle a (r A n) := by
  refine ⟨?_,hs⟩
  rcases ht with hn|he
  · exact Or.inl hn
  · right
    have hr : (r A n).tag ≠ none := by
      intro hz
      have ha : a.vals = ∅ := by simpa [(r A n).tagEmpty.mp hz] using hs
      exact Option.some_ne_none _ (he.symm.trans (a.tagEmpty.mpr ha))
    exact he.trans ((r_prefix A n).1.resolve_left hr).symm

lemma finite_compatible {ι : Type} (a : Ap ι) (A : Obj ι) :
    (∃ n, fle a (r A n)) ↔
      (a.tag = none ∨ a.tag = some A.1) ∧ (↑a.vals : Set ℕ) ⊆ A.2.1 := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨?_,fun x hx => (r_prefix A n).2.1 (h.2 hx)⟩
    rcases h.1 with hn|he
    · exact Or.inl hn
    · rcases (r_prefix A n).1 with hn|he'
      · exact Or.inl (he.trans hn)
      · exact Or.inr (he.trans he')
  · rintro ⟨ht,hs⟩
    obtain ⟨n,hn⟩ := all_finite_inside_r A a.vals hs
    exact ⟨n,fle_r_of_subset a A n ht hn⟩

lemma tail_infinite (B : InfNat) (a : Finset ℕ) :
    {y : ℕ | y ∈ B.1 ∧ ∀ x ∈ a, x < y}.Infinite := by
  apply (B.2.sdiff (Set.finite_Iic (a.sup id))).mono
  intro y hy
  refine ⟨hy.1,fun x hx => ?_⟩
  exact lt_of_le_of_lt (Finset.le_sup (f := id) hx) (lt_of_not_ge hy.2)

/-- Add the finite prefix to an infinite tail, retaining the indicated tag. -/
noncomputable def attach {ι : Type} (t : ι) (a : Finset ℕ) (B : InfNat) : Obj ι :=
  (t,⟨(↑a : Set ℕ) ∪ {y : ℕ | y ∈ B.1 ∧ ∀ x ∈ a, x < y},
    (tail_infinite B a).mono subset_union_right⟩)

lemma attach_prefix {ι : Type} (a : Ap ι) (t : ι) (B : InfNat)
    (ht : a.tag = none ∨ a.tag = some t) : oPrefix a (attach t a.vals B) := by
  refine ⟨ht,subset_union_left,?_⟩
  intro x hx y hy hya
  exact (hy.resolve_left hya).2 x hx

lemma attach_le {ι : Type} (A : Obj ι) (a : Finset ℕ) (B : InfNat)
    (ha : (↑a : Set ℕ) ⊆ A.2.1) (hB : B.1 ⊆ A.2.1) : tle (attach A.1 a B) A := by
  refine ⟨rfl,?_⟩
  rintro x (hx|hx)
  · exact ha hx
  · exact hB hx.1

lemma compatible_has_neighborhood {ι : Type} (a : Ap ι) (A : Obj ι)
    (h : ∃ n, fle a (r A n)) : (neighborhood a A).Nonempty := by
  obtain ⟨ht,hs⟩ := (finite_compatible a A).mp h
  exact ⟨attach A.1 a.vals A.2,attach_prefix a A.1 A.2 ht,attach_le A a.vals A.2 hs subset_rfl⟩

def full : InfNat := ⟨Set.univ,Set.infinite_univ⟩

lemma r_surj {ι : Type} [Inhabited ι] (a : Ap ι) : ∃ A : Obj ι, ∃ n, r A n = a := by
  let t := a.tag.getD default
  have ht : a.tag = none ∨ a.tag = some t := by
    cases h : a.tag with
    | none => exact Or.inl rfl
    | some u => exact Or.inr (by simp [t,h])
  exact ⟨attach t a.vals full,a.vals.card,(prefix_iff_r a _).mp (attach_prefix a t full ht)⟩

lemma aPrefix_refl {ι : Type} (a : Ap ι) : aPrefix a a :=
  ⟨fle_refl a,fun _ _ _ hy hny => (hny hy).elim⟩

/-- This is exactly the initial-segment relation determined by the maps r. -/
lemma aPrefix_iff_r {ι : Type} [Inhabited ι] (a b : Ap ι) :
    aPrefix a b ↔ ∃ A : Obj ι, ∃ n m : ℕ, n ≤ m ∧ r A n = a ∧ r A m = b := by
  constructor
  · intro h
    obtain ⟨A,m,hm⟩ := r_surj b
    have hb : oPrefix b A := by rw [← hm]; exact r_prefix A _
    have ha := prefix_subset h hb
    refine ⟨A,a.vals.card,m,?_,(prefix_iff_r a A).mp ha,hm⟩
    rw [← hm] at h
    simpa using Finset.card_le_card h.1.2
  · rintro ⟨A,n,m,hn,rfl,rfl⟩
    exact r_mono_prefix A hn

lemma finite_lower {ι : Type} (b : Ap ι) : {a : Ap ι | fle a b}.Finite := by
  apply (b.vals.powerset.finite_toSet).of_injOn (f := fun a : Ap ι => a.vals)
  · intro a ha
    exact Finset.mem_powerset.mpr ha.2
  · intro a ha c hc he
    apply Ap.ext' _ he
    by_cases h : a.vals = ∅
    · exact (a.tagEmpty.mpr h).trans (c.tagEmpty.mpr (he.symm.trans h)).symm
    · have h1 := ha.1.resolve_left (fun hn => h (a.tagEmpty.mp hn))
      have h2 := hc.1.resolve_left (fun hn => h (he.trans (c.tagEmpty.mp hn)))
      exact h1.trans h2.symm

lemma A2_strict {ι : Type} {a b c : Ap ι}
    (hab : aPrefix a b) (hne : a ≠ b) (hbc : fle b c) :
    ∃ d : Ap ι, aPrefix d c ∧ d ≠ c ∧ fle a d := by
  have hac := fle_trans hab.1 hbc
  have hneq : a.vals ≠ b.vals := by
    intro he
    apply hne
    apply Ap.ext' _ he
    by_cases h : a.vals = ∅
    · exact (a.tagEmpty.mpr h).trans (b.tagEmpty.mpr (he.symm.trans h)).symm
    · exact hab.1.1.resolve_left (fun hn => h (a.tagEmpty.mp hn))
  obtain ⟨y,hyb,hya⟩ := Finset.not_subset.mp (fun hh => hneq (Finset.Subset.antisymm hab.1.2 hh))
  have hyc := hbc.2 hyb
  by_cases ha0 : a.vals = ∅
  · refine ⟨nil ι,?_,?_,?_⟩
    · simp [aPrefix,fle,nil]
    · intro he
      have e := congrArg Ap.vals he
      rw [← e] at hyc
      simp [nil] at hyc
    · rw [a.empty_iff.mp ha0]
      exact fle_refl _
  · have he : a.vals.Nonempty := Finset.nonempty_iff_ne_empty.mpr ha0
    let q := a.vals.max' he
    let D := c.vals.filter (·≤q)
    have hsub : a.vals ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hac.2 hx,Finset.le_max' _ _ hx⟩
    have hD : D ≠ ∅ := fun hz => ha0 (by simpa [hz] using hsub)
    have hnot : c.tag ≠ none := fun hn => hD (by simp [D,c.tagEmpty.mp hn])
    let d : Ap ι := ⟨c.tag,D,by simp [hD,hnot]⟩
    have hdy : y ∉ D := by
      intro h
      exact (not_lt_of_ge (Finset.mem_filter.mp h).2)
        (hab.2 q (Finset.max'_mem _ _) y hyb hya)
    refine ⟨d,?_,?_,⟨hac.1,hsub⟩⟩
    · refine ⟨⟨Or.inr rfl,Finset.filter_subset _ _⟩,?_⟩
      intro x hx z hz hzd
      exact lt_of_le_of_lt (Finset.mem_filter.mp hx).2
        (lt_of_not_ge (fun h => hzd (Finset.mem_filter.mpr ⟨hz,h⟩)))
    · intro h
      have hv : d.vals = c.vals := congrArg Ap.vals h
      exact hdy (show y ∈ d.vals from hv.symm ▸ hyc)

/-- Minimal depth prevents any member of its approximation from lying
strictly above every element of the required finite approximation. -/
lemma depth_no_above {ι : Type} {a : Ap ι} {A : Obj ι} {d x : ℕ}
    (hd : depth r a A d) (hx : x ∈ (r A d).vals) :
    ¬ (∀ y ∈ a.vals, y < x) := by
  intro hall
  obtain ⟨k,hkd,hkx⟩ := (rawR_mem A d x).mp hx
  have htag := ((finite_compatible a A).mp ⟨d,hd.1⟩).1
  apply hd.2 k hkd
  apply fle_r_of_subset a A k htag
  intro y hy
  have hyn := hd.1.2 hy
  obtain ⟨j,hjd,hjy⟩ := (rawR_mem A d y).mp hyn
  apply (rawR_mem A k y).mpr
  refine ⟨j,?_,hjy⟩
  apply (Nat.nth_lt_nth A.2.2).mp
  rw [hjy,hkx]
  exact hall y hy

lemma A3_first {ι : Type} {a : Ap ι} {A B : Obj ι} {d : ℕ}
    (hd : depth r a A d) (hB : B ∈ neighborhood (r A d) A) :
    (neighborhood a B).Nonempty := by
  obtain ⟨ht,hs⟩ := (finite_compatible a A).mp ⟨d,hd.1⟩
  apply compatible_has_neighborhood
  apply (finite_compatible a B).mpr
  refine ⟨?_,fun x hx => hB.1.2.1 (hd.1.2 hx)⟩
  rw [hB.2.1]
  exact ht

lemma A3_second {ι : Type} {a : Ap ι} {A B : Obj ι} {d : ℕ}
    (hd : depth r a A d) (hBA : tle B A) (ha : ∃ n, fle a (r B n)) :
    ∃ B' : Obj ι, B' ∈ neighborhood (r A d) A ∧
      (neighborhood a B').Nonempty ∧ neighborhood a B' ⊆ neighborhood a B := by
  let B' := attach A.1 (r A d).vals B.2
  have hB' : B' ∈ neighborhood (r A d) A :=
    ⟨attach_prefix (r A d) A.1 B.2 (r_prefix A d).1,
      attach_le A (r A d).vals B.2 (r_prefix A d).2.1 hBA.2⟩
  refine ⟨B',hB',A3_first hd hB',?_⟩
  intro C hC
  refine ⟨hC.1,?_,?_⟩
  · exact hC.2.1.trans hBA.1.symm
  · intro x hx
    have hbx := hC.2.2 hx
    rcases hbx with hb|hb
    · by_cases hxa : x ∈ a.vals
      · exact ((finite_compatible a B).mp ha).2 hxa
      · exact (depth_no_above hd hb (fun y hy => hC.1.2.2 y hy x hx hxa)).elim
    · exact hb.1

/-- Closedness in the discrete approximation product: every sequence whose
every finite initial segment is attained by some object is itself attained. -/
lemma closed_approximations {ι : Type} (s : ℕ → Ap ι)
    (hs : ∀ n : ℕ, ∃ A : Obj ι, ∀ k ≤ n, r A k = s k) :
    ∃ A : Obj ι, ∀ n, r A n = s n := by
  have hlen (n : ℕ) : (s n).vals.card = n := by
    obtain ⟨A,hA⟩ := hs n
    rw [← hA n le_rfl,r_card]
  have hcoh (n m : ℕ) (h : n ≤ m) : aPrefix (s n) (s m) := by
    obtain ⟨A,hA⟩ := hs m
    rw [← hA n h,← hA m le_rfl]
    exact r_mono_prefix A h
  obtain ⟨B,hB⟩ := hs 1
  let U : Set ℕ := ⋃ n, (↑(s n).vals : Set ℕ)
  have hinf : U.Infinite := by
    intro hf
    let n := hf.toFinset.card+1
    have hsub : (s n).vals ⊆ hf.toFinset := by
      intro x hx
      simpa using (show x ∈ U from Set.mem_iUnion.mpr ⟨n,hx⟩)
    have hh := Finset.card_le_card hsub
    rw [hlen] at hh
    omega
  let A : Obj ι := (B.1,⟨U,hinf⟩)
  have ht1 : (s 1).tag = some B.1 := by
    rw [← hB 1 le_rfl]
    rcases (r_prefix B 1).1 with h|h
    · have h0 := (r B 1).tagEmpty.mp h
      have hc := r_card B 1
      rw [h0] at hc
      simp at hc
    · exact h
  have htag (n : ℕ) : (s n).tag = none ∨ (s n).tag = some B.1 := by
    by_cases hn : n=0
    · left; apply (s n).tagEmpty.mpr
      exact Finset.card_eq_zero.mp (hn ▸ hlen n)
    · right
      have h := (hcoh 1 n (by omega)).1.1.resolve_left (fun hz => Option.some_ne_none _ (ht1.symm.trans hz))
      exact h.symm.trans ht1
  refine ⟨A,fun n => ?_⟩
  have hpre : oPrefix (s n) A := by
    refine ⟨htag n,fun x hx => Set.mem_iUnion.mpr ⟨n,hx⟩,?_⟩
    intro x hx y hy hyn
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
    have hh := (hcoh n (max n m) (le_max_left n m)).2
    exact hh x hx y ((hcoh m (max n m) (le_max_right n m)).1.2 hm) hyn
  simpa [hlen] using (prefix_iff_r (s n) A).mp hpre

/-- The original A2-space axioms for these explicit spaces, including
closedness, sequencing, finite lower sets, strict-prefix compatibility
and both parts of amalgamation. -/
structure A2Verified (ι : Type) : Prop where
  objNonempty : Nonempty (Obj ι)
  surjective : ∀ a : Ap ι, ∃ A : Obj ι, ∃ n, r A n = a
  orderRefl : ∀ A : Obj ι, tle A A
  orderTrans : ∀ {A B C : Obj ι}, tle A B → tle B C → tle A C
  finRefl : ∀ a : Ap ι, fle a a
  finTrans : ∀ {a b c : Ap ι}, fle a b → fle b c → fle a c
  closed : ∀ s : ℕ → Ap ι, (∀ n, ∃ A : Obj ι, ∀ k ≤ n, r A k = s k) →
    ∃ A : Obj ι, ∀ n, r A n = s n
  A1zero : ∀ A : Obj ι, r A 0 = nil ι
  A1sep : ∀ A B : Obj ι, (∀ n, r A n = r B n) → A = B
  A1coh : ∀ {A B : Obj ι} {n m}, r A n = r B m → n = m ∧ ∀ k < n, r A k = r B k
  prefixFin : ∀ a b : Ap ι, aPrefix a b ↔ ∃ A : Obj ι, ∃ n m, n ≤ m ∧ r A n = a ∧ r A m = b
  prefixObj : ∀ a : Ap ι, ∀ A : Obj ι, oPrefix a A ↔ r A a.vals.card = a
  A2finite : ∀ b : Ap ι, {a : Ap ι | fle a b}.Finite
  A2order : ∀ A B : Obj ι, tle A B ↔ ∀ n, ∃ m, fle (r A n) (r B m)
  A2prefix : ∀ {a b c : Ap ι}, aPrefix a b → fle b c →
    ∃ d, aPrefix d c ∧ fle a d
  A2strict : ∀ {a b c : Ap ι}, aPrefix a b → a ≠ b → fle b c →
    ∃ d, aPrefix d c ∧ d ≠ c ∧ fle a d
  A3one : ∀ {a : Ap ι} {A B : Obj ι} {d}, depth r a A d →
    B ∈ neighborhood (r A d) A → (neighborhood a B).Nonempty
  A3two : ∀ {a : Ap ι} {A B : Obj ι} {d}, depth r a A d →
    tle B A → (∃ n, fle a (r B n)) →
    ∃ B', B' ∈ neighborhood (r A d) A ∧
      (neighborhood a B').Nonempty ∧ neighborhood a B' ⊆ neighborhood a B

theorem actual_A2 (ι : Type) [Inhabited ι] : A2Verified ι := by
  refine ⟨⟨(default,full)⟩,r_surj,tle_refl,?_,fle_refl,?_,closed_approximations,r_zero,
    fun _ _ h => r_injective h,?_,aPrefix_iff_r,prefix_iff_r,finite_lower,tle_iff_r,?_,
    ?_,?_,?_⟩
  · intro _ _ _; exact tle_trans
  · intro _ _ _; exact fle_trans
  · intro A B n m h
    have he := r_eq_len h
    subst m
    exact ⟨rfl,fun k hk => r_eq_earlier h hk.le⟩
  · intro a b c h1 h2
    exact ⟨c,aPrefix_refl c,fle_trans h1.1 h2⟩
  · intro _ _ _; exact A2_strict
  · intro _ _ _ _; exact A3_first
  · intro _ _ _ _; exact A3_second


lemma depth_exists {ι : Type} (a : Ap ι) (A : Obj ι) (h : ∃ n, fle a (r A n)) :
    ∃ d, depth r a A d := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun n hn => Nat.find_min h hn⟩

/-- Dense open means dense and downward closed in the quasi-order. -/
def DenseOpen {ι : Type} (D : Set (Obj ι)) : Prop :=
  (∀ A, ∃ B ∈ D, tle B A) ∧ (∀ A ∈ D, ∀ B, tle B A → B ∈ D)

def MonotoneMap {ι κ : Type} (f : Obj ι → Obj κ) : Prop :=
  ∀ A B, tle A B → tle (f A) (f B)

/-- Source Definition 3.19, including Alaoglu–Birkhoff convergence. -/
def WeakProjection {ι κ : Type} (f : Obj ι → Obj κ) : Prop :=
  MonotoneMap f ∧ ∀ D : Set (Obj κ), DenseOpen D →
    ∃ E : Set (Obj ι), DenseOpen E ∧ E ⊆ f ⁻¹' D

/-- Source Definition 3.23, written for a restricted domain and target.
For a monotone map cofinality of the image is equivalent to preservation
of cofinality of every cofinal subset of the domain. -/
def ProjectionOn {ι κ : Type} (f : Obj ι → Obj κ)
    (P : Set (Obj ι)) (Q : Set (Obj κ)) : Prop :=
  MapsTo f P Q ∧
  (∀ A ∈ P, ∀ B ∈ P, tle A B → tle (f A) (f B)) ∧
  (∀ y ∈ Q, ∃ x ∈ P, tle (f x) y) ∧
  (∀ x ∈ P, ∀ y ∈ Q, tle y (f x) →
    ∃ x' ∈ P, tle x' x ∧ tle (f x') y)

def RestrictPrefix {ι : Type} (a : Ap ι) : Set (Obj ι) := {A | oPrefix a A}

def Homomorphism {ι κ : Type} (α : Ap ι → Ap κ) : Prop :=
  α (nil ι) = nil κ ∧
  (∀ a b, aPrefix a b → aPrefix (α a) (α b)) ∧
  (∀ a b, fle a b → fle (α a) (α b))

/-- In the approximation topology convergence to an infinite object means
eventual extension of each of its finite approximations (Def. 3.50). -/
def Induces {ι κ : Type} (α : Ap ι → Ap κ) (f : Obj ι → Obj κ) : Prop :=
  ∀ A k, ∃ N, ∀ n ≥ N, aPrefix (r (f A) k) (α (r A n))

/-- Source Definition 5.3, all three conditions. -/
def StrongProjection {ι κ : Type} (f : Obj ι → Obj κ) : Prop :=
  ∃ α : Ap ι → Ap κ, Homomorphism α ∧ Induces α f ∧
    (∀ a, ProjectionOn f (RestrictPrefix a) (RestrictPrefix (α a))) ∧
    (∀ A a, (∃ n, fle a (r A n)) →
      ProjectionOn f (neighborhood a A) (neighborhood (α a) (f A)))

lemma source_cofinal_equiv {ι κ : Type} (f : Obj ι → Obj κ)
    (P : Set (Obj ι)) (Q : Set (Obj κ))
    (hm : ∀ A ∈ P, ∀ B ∈ P, tle A B → tle (f A) (f B)) :
    (∀ y ∈ Q, ∃ x ∈ P, tle (f x) y) ↔
      (∀ D : Set (Obj ι), D ⊆ P → (∀ p ∈ P, ∃ d ∈ D, tle d p) →
        ∀ y ∈ Q, ∃ d ∈ D, tle (f d) y) := by
  constructor
  · intro h D hDP hD y hy
    obtain ⟨x,hx,hxy⟩ := h y hy
    obtain ⟨d,hd,hdx⟩ := hD x hx
    exact ⟨d,hd,tle_trans (hm d (hDP hd) x hx hdx) hxy⟩
  · intro h
    exact h P subset_rfl (fun x hx => ⟨x,hx,tle_refl x⟩)

lemma induced_prefix {ι κ : Type} [Inhabited κ] {α : Ap ι → Ap κ} {f : Obj ι → Obj κ}
    (hh : Homomorphism α) (hi : Induces α f) (A : Obj ι) (a : Ap ι)
    (ha : oPrefix a A) : oPrefix (α a) (f A) := by
  let n := a.vals.card
  let k := (α a).vals.card
  have hra : r A n = a := (prefix_iff_r a A).mp ha
  obtain ⟨N,hN⟩ := hi A k
  let m := max n N
  have hα : aPrefix (α a) (α (r A m)) := by
    rw [← hra]
    exact hh.2.1 _ _ (r_mono_prefix A (le_max_left n N))
  have hr := hN m (le_max_right n N)
  obtain ⟨B,j,hBj⟩ := r_surj (α (r A m))
  have hb : oPrefix (α (r A m)) B := by rw [← hBj]; exact r_prefix B j
  have he : α a = r (f A) k :=
    prefix_equal_len (prefix_subset hα hb) (prefix_subset hr hb) (by simp [k])
  rw [he]
  exact r_prefix (f A) k

lemma prefixProjection_global {ι κ : Type} {f : Obj ι → Obj κ}
    (h : StrongProjection f) : MonotoneMap f ∧ ∀ y, ∃ x, tle (f x) y := by
  obtain ⟨α,hh,_,hp,_⟩ := h
  have h0 := hp (nil ι)
  rw [hh.1] at h0
  exact ⟨fun A B hAB => h0.2.1 A (nil_prefix A) B (nil_prefix B) hAB,
    fun y => by
      obtain ⟨x,_,hx⟩ := h0.2.2.1 y (nil_prefix y)
      exact ⟨x,hx⟩⟩

/-- Finite permutation interchanging 0 and 1. -/
def sw : Equiv ℕ ℕ := Equiv.swap 0 1

@[simp] lemma sw_zero : sw 0 = 1 := by simp [sw]
@[simp] lemma sw_one : sw 1 = 0 := by simp [sw]
lemma sw_sw (x : ℕ) : sw (sw x) = x := Equiv.swap_apply_self _ _ x

noncomputable def swapObj {ι : Type} (A : Obj ι) : Obj ι :=
  (A.1,⟨sw ⁻¹' A.2.1,A.2.2.preimage (by rw [sw.surjective.range_eq]; exact subset_univ _)⟩)

lemma swap_involutive {ι : Type} (A : Obj ι) : swapObj (swapObj A) = A := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  ext x
  change sw (sw x) ∈ A.2.1 ↔ x ∈ A.2.1
  rw [sw_sw]

lemma swap_monotone {ι : Type} : MonotoneMap (swapObj : Obj ι → Obj ι) :=
  fun _ _ h => ⟨h.1,preimage_mono h.2⟩

lemma swap_projection {ι : Type} :
    ProjectionOn (swapObj : Obj ι → Obj ι) Set.univ Set.univ := by
  refine ⟨fun _ _ => trivial,fun A _ B _ h => swap_monotone A B h,?_,?_⟩
  · intro y _
    exact ⟨swapObj y,trivial,by rw [swap_involutive]; exact tle_refl y⟩
  · intro x _ y _ h
    refine ⟨swapObj y,trivial,?_,?_⟩
    · have h' := swap_monotone y (swapObj x) h
      rwa [swap_involutive] at h'
    · rw [swap_involutive]
      exact tle_refl y

lemma swap_weak {ι : Type} : WeakProjection (swapObj : Obj ι → Obj ι) := by
  refine ⟨swap_monotone,fun D hD => ⟨swapObj ⁻¹' D,⟨?_,?_⟩,subset_rfl⟩⟩
  · intro A
    obtain ⟨Y,hY,hYA⟩ := hD.1 (swapObj A)
    have h := swap_monotone Y (swapObj A) hYA
    rw [swap_involutive] at h
    exact ⟨swapObj Y,by simpa [swap_involutive] using hY,h⟩
  · intro A hA B hBA
    exact hD.2 (swapObj A) hA (swapObj B) (swap_monotone B A hBA)

def withoutOne : InfNat := ⟨Set.univ \ {1},Set.infinite_univ.sdiff (Set.finite_singleton 1)⟩

lemma single0_full : oPrefix (tagged () {0}) (((),full) : Obj Unit) := by
  refine ⟨?_,?_,?_⟩
  · right; exact tagged_nonempty () (by simp)
  · exact subset_univ _
  · intro x hx y _ hy
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    have hy0 : y ≠ 0 := fun h => hy (Finset.mem_singleton.mpr h)
    omega

lemma single0_omit_one : oPrefix (tagged () {0}) (((),withoutOne) : Obj Unit) := by
  refine ⟨single0_full.1,?_,?_⟩
  · intro x hx
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    simp [withoutOne,hx0]
  · exact fun x hx y _ hy => single0_full.2.2 x hx y trivial hy

theorem swap_not_strong : ¬ StrongProjection (swapObj : Obj Unit → Obj Unit) := by
  intro h
  obtain ⟨α,hh,hi,hp,_⟩ := h
  let a := tagged () {0}
  let A : Obj Unit := ((),full)
  let B : Obj Unit := ((),withoutOne)
  have h1 : oPrefix (α a) (swapObj A) := induced_prefix hh hi A a single0_full
  have h2 : oPrefix (α a) (swapObj B) := induced_prefix hh hi B a single0_omit_one
  have h0 : 0 ∉ (α a).vals := by
    intro hz
    have hx := h2.2.1 hz
    change sw 0 ∈ withoutOne.1 at hx
    simp [withoutOne] at hx
  have hα : α a = nil Unit := by
    apply (Ap.empty_iff (α a)).mp
    by_contra hn
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have he := h1.2.2 x hx 0 (by trivial) h0
    omega
  have hproj := hp a
  rw [hα] at hproj
  obtain ⟨C,hC,hCB⟩ := hproj.2.2.1 B (nil_prefix B)
  have hx : 0 ∈ C.2.1 := hC.2.1 (by simp [a])
  have hz : 1 ∈ (swapObj C).2.1 := by
    change sw 1 ∈ C.2.1
    simpa using hx
  have hb := hCB.2 hz
  change 1 ∈ withoutOne.1 at hb
  simp [withoutOne] at hb

/-- The first complete formal answer: a weak projection which is not
strong on the ordinary Ellentuck space. -/
theorem question_5_23 :
    A2Verified Unit ∧ ∃ f : Obj Unit → Obj Unit, WeakProjection f ∧ ¬ StrongProjection f :=
  ⟨actual_A2 Unit,swapObj,swap_weak,swap_not_strong⟩

def intoTag : Obj Unit → Obj Bool := fun A => (false,A.2)

lemma intoTag_weak : WeakProjection intoTag := by
  refine ⟨fun A B h => ⟨rfl,h.2⟩,?_⟩
  intro D hD
  refine ⟨intoTag ⁻¹' D,⟨?_,?_⟩,subset_rfl⟩
  · intro A
    obtain ⟨C,hC,hCA⟩ := hD.1 (intoTag A)
    let B : Obj Unit := ((),C.2)
    have htag : C.1 = false := hCA.1
    have he : intoTag B = C := Prod.ext htag.symm rfl
    exact ⟨B,show intoTag B ∈ D from he.symm ▸ hC,⟨Subsingleton.elim _ _,hCA.2⟩⟩
  · intro A hA B hBA
    exact hD.2 (intoTag A) hA (intoTag B) ⟨rfl,hBA.2⟩

lemma no_strong_into_two_tags (f : Obj Unit → Obj Bool) : ¬ StrongProjection f := by
  intro h
  obtain ⟨hm,hc⟩ := prefixProjection_global h
  let A : Obj Unit := ((),full)
  let y : Obj Bool := (!(f A).1,full)
  obtain ⟨x,hx⟩ := hc y
  have hxA : tle x A := ⟨Subsingleton.elim _ _,subset_univ _⟩
  have ht : (f A).1 = !(f A).1 := (hm x A hxA).1.symm.trans hx.1
  cases hbool : (f A).1 <;> simp [hbool] at ht

/-- The second complete answer. Both source and target are genuine A2
spaces, not abstract posets with omitted approximation hypotheses. -/
theorem question_5_24 :
    A2Verified Unit ∧ A2Verified Bool ∧
    (∃ f : Obj Unit → Obj Bool, WeakProjection f) ∧
    ¬ ∃ g : Obj Unit → Obj Bool, StrongProjection g :=
  ⟨actual_A2 Unit,actual_A2 Bool,⟨intoTag,intoTag_weak⟩,
    fun ⟨g,hg⟩ => no_strong_into_two_tags g hg⟩


end UngerYung

