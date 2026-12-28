import Mathlib.Data.List.Infix
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Card
import Mathlib.Order.WithBot
import Mathlib.Tactic

/-!
# A countable ranked clopen algebra

The countable compact scattered space used in the Iovino--Tall example
can be presented as the finite strictly rank-decreasing words with a
countably infinite supply of children of every smaller finite rank.
A cylinder consists of all extensions of a word. The columns are finite
Boolean combinations of cylinders. This file establishes the rank and
finite-cell facts directly from the words, without an ordinal topology
library.
-/
namespace LocalStability

open Set Function
noncomputable section

abbrev Letter := ℕ × ℕ
abbrev Desc := fun (a b : Letter) => b.1 < a.1
abbrev K := {l : List Letter // l.Pairwise Desc}

def topPoint : K := ⟨[],by simp⟩

def rk (x : K) : WithTop ℕ :=
  match x.val.getLast? with
  | none => ⊤
  | some a => a.1

@[simp] lemma rk_top : rk topPoint = ⊤ := rfl

lemma rk_eq_top_iff (x : K) : rk x = ⊤ ↔ x = topPoint := by
  constructor
  · intro h
    cases hx : x.val.getLast? with
    | none =>
      exact Subtype.ext (List.getLast?_eq_none_iff.mp hx)
    | some a => simp [rk,hx] at h
  · rintro rfl; rfl

def cone (x : K) : Set K := {y | x.val <+: y.val}

lemma self_mem_cone (x : K) : x ∈ cone x := List.prefix_refl _

lemma cone_subset_of_mem {x y : K} (h : y ∈ cone x) : cone y ⊆ cone x :=
  fun _ hz => List.IsPrefix.trans h hz

lemma cone_top : cone topPoint = univ := by ext; simp [cone,topPoint]

lemma rk_lt_of_mem_cone {x y : K} (h : y ∈ cone x) (hne : y ≠ x) : rk y < rk x := by
  obtain ⟨l,hl⟩ := h
  have hln : l ≠ [] := by
    intro he
    apply hne
    apply Subtype.ext
    simpa [he] using hl.symm
  have hlast : ∃ a, l.getLast? = some a := by
    cases h : l.getLast? with
    | none => exact False.elim (hln (List.getLast?_eq_none_iff.mp h))
    | some a => exact ⟨a,rfl⟩
  obtain ⟨a,ha⟩ := hlast
  have hay : y.val.getLast? = some a := by simp [hl.symm,List.getLast?_append,ha]
  cases hx : x.val.getLast? with
  | none => simp [rk,hx,hay]
  | some b =>
    have hb : b ∈ x.val := List.mem_of_getLast? hx
    have hal : a ∈ l := List.mem_of_getLast? ha
    have hp := y.property
    rw [← hl,List.pairwise_append] at hp
    have hab := hp.2.2 b hb a hal
    simpa [rk,hx,hay,Desc] using hab

lemma rk_le_of_mem_cone {x y : K} (h : y ∈ cone x) : rk y ≤ rk x := by
  by_cases he : y=x
  · simp [he]
  · exact (rk_lt_of_mem_cone h he).le

lemma cone_same_rank {x y : K} (h : y ∈ cone x) (hr : rk y = rk x) : y=x := by
  by_contra hn
  exact (rk_lt_of_mem_cone h hn).ne hr

lemma rank_lt_all {x : K} {k : ℕ} (h : (k : WithTop ℕ) < rk x) :
    ∀ a ∈ x.val, k < a.1 := by
  intro a ha
  cases hx : x.val.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp hx] at ha
  | some b =>
    have hkb : k < b.1 := by simpa [rk,hx] using h
    have hle : b.1 ≤ a.1 := by
      have hp := x.property
      have hx' : x.val ≠ [] := List.ne_nil_of_mem ha
      have hb' : x.val.getLast hx' = b := by
        simpa [List.getLast?_eq_some_getLast hx'] using hx
      -- Use the non-strict ranking relation.
      have hp' : x.val.Pairwise (fun u v : Letter => v.1 ≤ u.1) :=
        hp.imp fun h => Nat.le_of_lt h
      have hh := hp'.rel_getLast_of_rel_getLast_getLast ha (by exact le_rfl)
      simpa [hb'] using hh
    omega

def child (x : K) (k j : ℕ) (h : (k : WithTop ℕ) < rk x) : K :=
  ⟨x.val ++ [(k,j)],List.pairwise_append.2
    ⟨x.property,by simp,fun a ha b hb => by
      have he : b=(k,j) := by simpa using hb
      subst b
      exact rank_lt_all h a ha⟩⟩

@[simp] lemma rk_child (x : K) (k j : ℕ) (h : (k : WithTop ℕ) < rk x) :
    rk (child x k j h) = k := by simp [rk,child]

lemma child_injective (x : K) (k : ℕ) (h : (k : WithTop ℕ) < rk x) :
    Injective (fun j => child x k j h) := by
  intro i j he
  have hv := congrArg Subtype.val he
  exact (Prod.mk.inj (List.singleton_inj.mp (List.append_cancel_left hv))).2

lemma child_cone_iff {x u : K} {k j : ℕ} {h : (k : WithTop ℕ) < rk x} :
    child x k j h ∈ cone u ↔ x ∈ cone u ∨ u = child x k j h := by
  constructor
  · intro hc
    by_cases hl : u.val.length ≤ x.val.length
    · exact Or.inl ((List.isPrefix_append_of_length hl).1 hc)
    · right
      have hle := List.IsPrefix.length_le hc
      change u.val.length ≤ (x.val ++ [(k,j)]).length at hle
      simp at hle
      apply Subtype.ext
      apply List.IsPrefix.eq_of_length hc
      simp [child]
      omega
  · rintro (ha|rfl)
    · exact List.IsPrefix.trans ha (List.prefix_append _ _)
    · exact self_mem_cone _

lemma prefix_comparable {x y z : K} (hx : z ∈ cone x) (hy : z ∈ cone y) :
    x ∈ cone y ∨ y ∈ cone x := by
  rcases le_total x.val.length y.val.length with h | h
  · exact Or.inr (List.prefix_of_prefix_length_le hx hy h)
  · exact Or.inl (List.prefix_of_prefix_length_le hy hx h)

/-- A finite Boolean combination of cones, represented extensionally. -/
def IsColumn (C : Set K) : Prop :=
  ∃ F : Finset K, ∀ x y : K,
    (∀ u ∈ F, x ∈ cone u ↔ y ∈ cone u) → (x ∈ C ↔ y ∈ C)

abbrev Column := {C : Set K // IsColumn C}

lemma col_cone (u : K) : IsColumn (cone u) := by
  classical
  exact ⟨{u},fun x y h => h u (Finset.mem_singleton_self _)⟩

lemma col_univ : IsColumn univ := ⟨∅,by simp⟩
lemma col_empty : IsColumn ∅ := ⟨∅,by simp⟩

lemma col_compl {A : Set K} (hA : IsColumn A) : IsColumn Aᶜ := by
  obtain ⟨F,hF⟩ := hA
  exact ⟨F,fun x y h => not_congr (hF x y h)⟩

lemma col_inter {A B : Set K} (hA : IsColumn A) (hB : IsColumn B) : IsColumn (A ∩ B) := by
  classical
  obtain ⟨F,hF⟩ := hA
  obtain ⟨G,hG⟩ := hB
  refine ⟨F ∪ G,fun x y h => ?_⟩
  exact and_congr (hF x y fun u hu => h u (Finset.mem_union_left _ hu))
    (hG x y fun u hu => h u (Finset.mem_union_right _ hu))

lemma col_union {A B : Set K} (hA : IsColumn A) (hB : IsColumn B) : IsColumn (A ∪ B) := by
  classical
  obtain ⟨F,hF⟩ := hA
  obtain ⟨G,hG⟩ := hB
  refine ⟨F ∪ G,fun x y h => ?_⟩
  exact or_congr (hF x y fun u hu => h u (Finset.mem_union_left _ hu))
    (hG x y fun u hu => h u (Finset.mem_union_right _ hu))

lemma col_diff {A B : Set K} (hA : IsColumn A) (hB : IsColumn B) : IsColumn (A \ B) :=
  col_inter hA (col_compl hB)

lemma col_iUnion_finset {ι : Type*} (F : Finset ι) (C : ι → Set K)
    (hC : ∀ i ∈ F, IsColumn (C i)) : IsColumn (⋃ i ∈ F, C i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using col_empty
  | @insert i F hi ih =>
    rw [Finset.set_biUnion_insert]
    exact col_union (hC i (Finset.mem_insert_self _ _))
      (ih fun j hj => hC j (Finset.mem_insert_of_mem hj))

lemma col_iInter_finset {ι : Type*} (F : Finset ι) (C : ι → Set K)
    (hC : ∀ i ∈ F, IsColumn (C i)) : IsColumn (⋂ i ∈ F, C i) := by
  have h := col_compl (col_iUnion_finset F (fun i => (C i)ᶜ) fun i hi => col_compl (hC i hi))
  simpa only [compl_iUnion,compl_compl] using h

instance : Countable Column := by
  classical
  let code (F : Finset K) := F → Bool
  let R := Σ F : Finset K, Finset (code F)
  have : Countable R := inferInstance
  let dec : R → Column := fun d => ⟨{x | (fun u : d.1 =>
    decide (x ∈ cone u.val)) ∈ d.2},⟨d.1,by
      intro x y h
      have hh : (fun u : d.1 => decide (x ∈ cone u.val)) =
        fun u : d.1 => decide (y ∈ cone u.val) := by
        funext u
        exact decide_eq_decide.mpr (h u.val u.property)
      rw [mem_ofPred_eq,mem_ofPred_eq,hh]⟩⟩
  apply (show Surjective dec from ?_).countable
  intro C
  obtain ⟨F,hF⟩ := C.property
  let g : K → code F := fun x u => decide (x ∈ cone u.val)
  let B : Set (code F) := g '' C.val
  refine ⟨⟨F,B.toFinite.toFinset⟩,Subtype.ext ?_⟩
  ext x
  change g x ∈ B.toFinite.toFinset ↔ x ∈ C.val
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (hF y x (by
      intro u hu
      have he := congrFun hxy ⟨u,hu⟩
      simpa [g] using he)).1 hy
  · intro hx
    exact mem_image_of_mem g hx

lemma col_separate_pair {x y : K} (h : x ≠ y) :
    ∃ C : Set K, IsColumn C ∧ x ∈ C ∧ y ∉ C := by
  by_cases hy : y ∈ cone x
  · have hx : x ∉ cone y := by
      intro hp
      exact (rk_lt_of_mem_cone hy h.symm).asymm (rk_lt_of_mem_cone hp h)
    exact ⟨(cone y)ᶜ,col_compl (col_cone _),hx,by simp [self_mem_cone]⟩
  · exact ⟨cone x,col_cone _,self_mem_cone _,hy⟩

lemma col_separate_finite {x : K} {E : Finset K} (hx : x ∉ E) :
    ∃ C : Set K, IsColumn C ∧ x ∈ C ∧ ∀ y ∈ E, y ∉ C := by
  classical
  have h : ∀ y : E, ∃ C : Set K, IsColumn C ∧ x∈C ∧ y.val∉C :=
    fun y => col_separate_pair (fun he => hx (he ▸ y.property))
  choose C hC using h
  refine ⟨⋂ y : E, C y,?_ ,?_ ,?_⟩
  · simpa only [Finset.mem_univ, iInter_true] using
      col_iInter_finset (Finset.univ : Finset E) C (fun i _ => (hC i).1)
  · exact mem_iInter.2 fun i => (hC i).2.1
  · intro y hy hym
    exact (hC ⟨y,hy⟩).2.2 (mem_iInter.1 hym ⟨y,hy⟩)

lemma col_separate_finsets {E F : Finset K} (h : Disjoint E F) :
    ∃ C : Set K, IsColumn C ∧ (∀ x ∈ E, x ∈ C) ∧ ∀ y ∈ F, y ∉ C := by
  classical
  have hh : ∀ x : E, ∃ C : Set K, IsColumn C ∧ x.val ∈ C ∧ ∀ y ∈ F, y ∉ C :=
    fun x => col_separate_finite (fun hx => Finset.disjoint_left.1 h x.property hx)
  choose C hC using hh
  refine ⟨⋃ x : E, C x,?_,?_,?_⟩
  · simpa only [Finset.mem_univ,iUnion_true] using
      col_iUnion_finset (Finset.univ : Finset E) C (fun i _ => (hC i).1)
  · exact fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,(hC ⟨x,hx⟩).2.1⟩
  · intro y hy hyC
    obtain ⟨x,hx⟩ := mem_iUnion.1 hyC
    exact (hC x).2.2 y hy hx

lemma col_fresh_rank {A : Set K} (hA : IsColumn A) {x : K}
    (hx : x ∈ A) {k : ℕ} (hk : (k : WithTop ℕ) < rk x)
    (E : Finset K) :
    ∃ y ∈ A, rk y = k ∧ y ∉ E := by
  classical
  obtain ⟨F,hF⟩ := hA
  let f := fun j => child x k j hk
  have hfin : (f ⁻¹' ↑(E∪F)).Finite :=
    (Finset.finite_toSet _).preimage (child_injective x k hk).injOn
  obtain ⟨j,hj⟩ := hfin.exists_notMem
  have hjE : f j ∉ E := fun h => hj (Finset.mem_union_left _ h)
  have hjF : f j ∉ F := fun h => hj (Finset.mem_union_right _ h)
  refine ⟨f j,?_,rk_child _ _ _ _,hjE⟩
  apply (hF x (f j) ?_).1 hx
  intro u hu
  rw [child_cone_iff]
  exact ⟨Or.inl,fun h => h.resolve_right (fun he => hjF (show child x k j hk ∈ F from he ▸ hu))⟩

lemma exists_parent {x : K} (hx : x ≠ topPoint) :
    ∃ (u : K) (k j : ℕ) (h : (k : WithTop ℕ) < rk u), x = child u k j h := by
  obtain ⟨l,hl⟩ := x
  induction l using List.reverseRecOn with
  | nil => exact False.elim (hx rfl)
  | append_singleton l a _ =>
    let u : K := ⟨l,(List.pairwise_append.1 hl).1⟩
    let x' : K := ⟨l ++ [a],hl⟩
    have hr : rk x' = a.1 := by simp [rk,x']
    have hp : x' ∈ cone u := List.prefix_append _ _
    have hne : x' ≠ u := by
      intro he
      have hh := congrArg (fun z : K => z.val.length) he
      simp [x',u] at hh
    have hlt : (a.1 : WithTop ℕ) < rk u := hr ▸ rk_lt_of_mem_cone hp hne
    exact ⟨u,a.1,a.2,hlt,rfl⟩

def MaxRank (A : Set K) (h : ℕ) : Prop :=
  (∀ x ∈ A, rk x ≤ h) ∧ ∃ x ∈ A, rk x = h

def rankSet (A : Set K) (h : ℕ) : Set K := {x ∈ A | rk x = h}

lemma finite_maxRank {A : Set K} {h : ℕ} (hA : IsColumn A) (hm : MaxRank A h) :
    (rankSet A h).Finite := by
  classical
  obtain ⟨F,hF⟩ := hA
  apply (Finset.finite_toSet F).subset
  intro x hx
  by_contra hn
  have hne : x ≠ topPoint := by
    intro he
    have hr := hx.2
    simp [he] at hr
  obtain ⟨u,k,j,hku,he⟩ := exists_parent hne
  have hu : u ∈ A := (hF x u (by
    intro v hv
    rw [he,child_cone_iff]
    exact ⟨fun hd => hd.resolve_right (fun he' => hn ((he'.trans he.symm) ▸ hv)),Or.inl⟩)).1 hx.1
  have hru := hm.1 u hu
  have hrx := hx.2
  rw [he,rk_child] at hrx
  exact (not_lt_of_ge hru) (hrx ▸ hku)

lemma exists_maxRank_of_bounded {A : Set K} (hne : A.Nonempty) (r : ℕ)
    (h : ∀ x ∈ A, rk x < r) :
    ∃ k < r, MaxRank A k := by
  classical
  let S := (Finset.range r).filter (fun k : ℕ => ∃ x ∈ A, rk x = k)
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    cases hx' : rk x with
    | top => have hh := h x hx; simp [hx'] at hh
    | coe k =>
      exact ⟨k,Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simpa [hx'] using h x hx),x,hx,hx'⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨hkr,hkx⟩ := Finset.mem_filter.1 hk
  refine ⟨k,Finset.mem_range.1 hkr,?_,hkx⟩
  intro x hx
  cases hx' : rk x with
  | top => have hh := h x hx; simp [hx'] at hh
  | coe j =>
    have hj : j ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by simpa [hx'] using h x hx),x,hx,hx'⟩
    simpa [hx'] using hmax j hj

lemma col_neighborhood {A : Set K} (hA : IsColumn A) {x : K} (hx : x∈A)
    (E : Finset K) (he : x ∉ E) :
    ∃ B : Set K, IsColumn B ∧ x ∈ B ∧ B ⊆ A ∩ cone x ∧
      ∀ y ∈ E, y ∉ B := by
  obtain ⟨C,hC,hxC,hE⟩ := col_separate_finite he
  exact ⟨(A ∩ cone x) ∩ C,col_inter (col_inter hA (col_cone _)) hC,
    ⟨⟨hx,self_mem_cone _⟩,hxC⟩,inter_subset_left,fun y hy hm => hE y hy hm.2⟩

/-- Collecting a finite set of selected points in disjointly prescribed
small-rank neighborhoods produces a column whose ranks are bounded by
the maximum rank of those centers; its top-rank points are precisely
the centers of that rank. -/
lemma col_cover_centers {A : Set K} (hA : IsColumn A) (h : ℕ)
    (E F : Finset K) (heA : ∀ x ∈ E, x ∈ A ∧ rk x ≤ h)
    (hd : Disjoint E F) :
    ∃ B : Set K, IsColumn B ∧ B ⊆ A ∧ (∀ x ∈ E, x ∈ B) ∧ (∀ y ∈ F, y∉B) ∧
      (∀ x ∈ B, rk x ≤ h) ∧ rankSet B h = {x ∈ (↑E : Set K) | rk x = h} := by
  classical
  have h0 : ∀ x : E, ∃ B : Set K, IsColumn B ∧ x.val ∈ B ∧ B ⊆ A ∩ cone x.val ∧
      ∀ y ∈ F, y ∉ B :=
    fun x => col_neighborhood hA (heA x.val x.property).1 F
      (fun hx => Finset.disjoint_left.1 hd x.property hx)
  choose C hC using h0
  let B := ⋃ x : E, C x
  have hBc : IsColumn B := by
    simpa only [B,Finset.mem_univ,iUnion_true] using
      col_iUnion_finset (Finset.univ : Finset E) C (fun i _ => (hC i).1)
  have hE : ∀ x ∈ E, x ∈ B := fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,(hC ⟨x,hx⟩).2.1⟩
  refine ⟨B,hBc,?_,hE,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact ((hC i).2.2.1 hi).1
  · intro y hy hym
    obtain ⟨i,hi⟩ := mem_iUnion.1 hym
    exact (hC i).2.2.2 y hy hi
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact (rk_le_of_mem_cone ((hC i).2.2.1 hi).2).trans (heA i.val i.property).2
  · ext x
    constructor
    · rintro ⟨hx,hr⟩
      obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      have hp := ((hC i).2.2.1 hi).2
      have hle := rk_le_of_mem_cone hp
      rw [hr] at hle
      have heq := le_antisymm (heA i.val i.property).2 hle
      have hi' : x = i.val := cone_same_rank hp (hr.trans heq.symm)
      exact ⟨hi'.symm ▸ i.property,hr⟩
    · rintro ⟨hx,hr⟩
      exact ⟨hE x hx,hr⟩

def High (r : ℕ) (A : Set K) : Prop := ∃ x ∈ A, (r : WithTop ℕ) ≤ rk x

def CellMatch (r : ℕ) (A B : Set K) : Prop :=
  (A = ∅ ∧ B = ∅) ∨
    (∃ h < r, MaxRank A h ∧ MaxRank B h ∧ (rankSet A h).ncard = (rankSet B h).ncard) ∨
    (High r A ∧ High r B)

def RankMatch (r : ℕ) (x y : K) : Prop :=
  rk x = rk y ∨ ((r : WithTop ℕ) ≤ rk x ∧ (r : WithTop ℕ) ≤ rk y)

lemma rankMatch_symm {r x y} (h : RankMatch r x y) : RankMatch r y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma cellMatch_symm {r A B} (h : CellMatch r A B) : CellMatch r B A := by
  rcases h with h | ⟨k,hk,ha,hb,hn⟩ | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨k,hk,hb,ha,hn.symm⟩)
  · exact Or.inr (Or.inr h.symm)

lemma rankMatch_mono {r s : ℕ} (hs : s ≤ r) {x y} (h : RankMatch r x y) : RankMatch s x y := by
  rcases h with h|⟨hx,hy⟩
  · exact Or.inl h
  · exact Or.inr ⟨(WithTop.coe_le_coe.2 hs).trans hx,(WithTop.coe_le_coe.2 hs).trans hy⟩

lemma cellMatch_mono {r s : ℕ} (hs : s ≤ r) {A B} (h : CellMatch r A B) : CellMatch s A B := by
  rcases h with h | ⟨k,hk,ha,hb,hn⟩ | ⟨⟨x,hx,hrx⟩,⟨y,hy,hry⟩⟩
  · exact Or.inl h
  · by_cases hks : k<s
    · exact Or.inr (Or.inl ⟨k,hks,ha,hb,hn⟩)
    · obtain ⟨x,hx,hrx⟩ := ha.2
      obtain ⟨y,hy,hry⟩ := hb.2
      exact Or.inr (Or.inr ⟨⟨x,hx,hrx ▸ WithTop.coe_le_coe.2 (le_of_not_gt hks)⟩,
        ⟨y,hy,hry ▸ WithTop.coe_le_coe.2 (le_of_not_gt hks)⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨x,hx,(WithTop.coe_le_coe.2 hs).trans hrx⟩,
      ⟨y,hy,(WithTop.coe_le_coe.2 hs).trans hry⟩⟩)

lemma cellMatch_refl (r : ℕ) (A : Set K) : CellMatch r A A := by
  classical
  by_cases he : A = ∅
  · exact Or.inl ⟨he,he⟩
  by_cases hh : High r A
  · exact Or.inr (Or.inr ⟨hh,hh⟩)
  have hb : ∀ x∈A, rk x < r := fun x hx => lt_of_not_ge (fun hr => hh ⟨x,hx,hr⟩)
  obtain ⟨k,hk,hm⟩ := exists_maxRank_of_bounded (nonempty_iff_ne_empty.2 he) r hb
  exact Or.inr (Or.inl ⟨k,hk,hm,hm,rfl⟩)

lemma cellMatch_empty {r A B} (h : CellMatch r A B) : A = ∅ ↔ B = ∅ := by
  rcases h with ⟨ha,hb⟩ | ⟨k,hk,ha,hb,hn⟩ | ⟨⟨x,hx,_⟩,⟨y,hy,_⟩⟩
  · simp [ha,hb]
  · exact iff_of_false (nonempty_iff_ne_empty.1 ⟨_,ha.2.choose_spec.1⟩)
      (nonempty_iff_ne_empty.1 ⟨_,hb.2.choose_spec.1⟩)
  · exact iff_of_false (nonempty_iff_ne_empty.1 ⟨x,hx⟩) (nonempty_iff_ne_empty.1 ⟨y,hy⟩)

lemma extra_rank_centers {A : Set K} (hA : IsColumn A) {z : K} (hz : z∈A)
    (h : ℕ) (hh : (h : WithTop ℕ) < rk z) (E : Finset K) (n : ℕ) :
    ∃ G : Finset K, G.card = n ∧ (∀ x ∈ G, x∈A ∧ rk x=h) ∧ Disjoint E G := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨G,hGn,hGA,hEG⟩ := ih
    obtain ⟨x,hx,hxr,hxEG⟩ := col_fresh_rank hA hz hh (E∪G)
    have hxE : x∉E := fun he => hxEG (Finset.mem_union_left _ he)
    have hxG : x∉G := fun he => hxEG (Finset.mem_union_right _ he)
    refine ⟨insert x G,by simp [hxG,hGn],?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl|hy
      · exact ⟨hx,hxr⟩
      · exact hGA _ hy
    · rw [Finset.disjoint_left] at hEG ⊢
      intro y hy hxy
      rcases Finset.mem_insert.1 hxy with rfl|hxy
      · exact hxE hy
      · exact hEG hy hxy

/-- A target cell with a point of strictly higher rank can realize any
finite number of top-rank centers while including the required selected
points and excluding the others. -/
lemma allocate_low {A : Set K} (hA : IsColumn A) {z : K} (hz : z∈A)
    (h c : ℕ) (hh : (h : WithTop ℕ) < rk z) (hc : 0<c)
    (E F : Finset K) (hEA : ∀ x∈E, x∈A ∧ rk x≤h)
    (hd : Disjoint E F) (hcnt : (E.filter fun x => rk x = h).card ≤ c) :
    ∃ B : Set K, IsColumn B ∧ B ⊆ A ∧ (∀ x∈E, x∈B) ∧ (∀ y∈F, y∉B) ∧
      MaxRank B h ∧ (rankSet B h).ncard = c ∧ z∉B := by
  classical
  let n := c-(E.filter fun x => rk x = h).card
  obtain ⟨G,hGn,hGA,hEFG⟩ := extra_rank_centers hA hz h hh (E∪F) n
  have hEG : Disjoint E G := hEFG.mono_left (Finset.subset_union_left)
  have hFG : Disjoint F G := hEFG.mono_left (Finset.subset_union_right)
  have hdis : Disjoint (E∪G) F := Finset.disjoint_union_left.2 ⟨hd,hFG.symm⟩
  have hcent : ∀ x ∈ E∪G, x∈A ∧ rk x≤h := by
    intro x hx
    rcases Finset.mem_union.1 hx with he|hg
    · exact hEA x he
    · exact ⟨(hGA x hg).1,(hGA x hg).2.le⟩
  obtain ⟨B,hBc,hBA,hBcent,hBF,hBr,hBtop⟩ := col_cover_centers hA h (E∪G) F hcent hdis
  have hcard : (rankSet B h).ncard = c := by
    rw [hBtop]
    have hf : (E∪G).filter (fun x => rk x = h) =
        (E.filter fun x => rk x = h) ∪ G := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨he|hg,hr⟩
        · exact Or.inl ⟨he,hr⟩
        · exact Or.inr hg
      · rintro (⟨he,hr⟩|hg)
        · exact ⟨Or.inl he,hr⟩
        · exact ⟨Or.inr hg,(hGA x hg).2⟩
    have hf' : {x ∈ (↑(E∪G) : Set K) | rk x = h} =
        ↑((E∪G).filter fun x => rk x = h) := by ext; simp
    rw [hf',Set.ncard_coe_finset,hf,Finset.card_union_of_disjoint (hEG.mono_left (Finset.filter_subset _ _)),hGn]
    omega
  have hn : (rankSet B h).Nonempty := by
    by_contra hn
    have he : rankSet B h = ∅ := not_nonempty_iff_eq_empty.1 hn
    rw [he,ncard_empty] at hcard
    omega
  exact ⟨B,hBc,hBA,fun x hx => hBcent x (Finset.mem_union_left _ hx),hBF,
    ⟨hBr,hn⟩,hcard,fun hBz => (not_lt_of_ge (hBr z hBz)) hh⟩

lemma rankSet_finite_count_pos {A : Set K} {h : ℕ} (hA : IsColumn A) (hm : MaxRank A h) :
    0 < (rankSet A h).ncard :=
  Set.ncard_pos (finite_maxRank hA hm) |>.2 hm.2

lemma cellMatch_of_max {r h : ℕ} {A B : Set K} (hr : h≤r)
    (ha : MaxRank A h) (hb : MaxRank B h) (hc : (rankSet A h).ncard = (rankSet B h).ncard) :
    CellMatch r A B := by
  by_cases hh : h<r
  · exact Or.inr (Or.inl ⟨h,hh,ha,hb,hc⟩)
  · have he : h=r := le_antisymm hr (le_of_not_gt hh)
    subst h
    obtain ⟨x,hx,hrx⟩ := ha.2
    obtain ⟨y,hy,hry⟩ := hb.2
    exact Or.inr (Or.inr ⟨⟨x,hx,hrx.symm ▸ le_rfl⟩,⟨y,hy,hry.symm ▸ le_rfl⟩⟩)

private lemma split_finite {T E F : Finset K} {c d : ℕ}
    (he : E⊆T) (hf : F⊆T) (hd : Disjoint E F)
    (hc : E.card≤c) (hfd : F.card≤d) (ht : T.card=c+d) :
    ∃ L : Finset K, L⊆T ∧ E⊆L ∧ Disjoint L F ∧ L.card=c ∧ (T\L).card=d := by
  classical
  let R := T\(E∪F)
  have hR : R.card = T.card - (E.card+F.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset he hf),Finset.card_union_of_disjoint hd]
  have hn : c-E.card≤R.card := by omega
  obtain ⟨V,hVR,hV⟩ := Finset.exists_subset_card_eq hn
  have hVT : V⊆T := hVR.trans Finset.sdiff_subset
  have hEV : Disjoint E V := by
    rw [Finset.disjoint_left]
    intro x hx hv
    exact (Finset.mem_sdiff.1 (hVR hv)).2 (Finset.mem_union_left _ hx)
  have hVF : Disjoint V F := by
    rw [Finset.disjoint_left]
    intro x hx hf
    exact (Finset.mem_sdiff.1 (hVR hx)).2 (Finset.mem_union_right _ hf)
  have hLsub : E∪V⊆T := Finset.union_subset he hVT
  have hLcard : (E∪V).card=c := by rw [Finset.card_union_of_disjoint hEV,hV]; omega
  exact ⟨E∪V,hLsub,Finset.subset_union_left,Finset.disjoint_union_left.2 ⟨hd,hVF⟩,hLcard,
    by rw [Finset.card_sdiff_of_subset hLsub,hLcard]; omega⟩

/-- Constraints on the finitely many selected target points assigned
to a source-side cell. These constraints will be derived from an actual
finite partial matching, not imposed on the game. -/
def Assigned (r : ℕ) (L : Set K) (E : Finset K) : Prop :=
  (L = ∅ → E = ∅) ∧
  (∀ h < r, (∀ x∈L, rk x≤h) → ∀ y∈E, rk y≤h) ∧
  ∀ h < r, MaxRank L h → (E.filter fun x => rk x = h).card ≤ (rankSet L h).ncard

private lemma split_both_max {A B L R : Set K} {h : ℕ}
    (hB : IsColumn B) (hl : IsColumn L) (hr : IsColumn R)
    (hBB : MaxRank B h)
    (hLR : L∪R=A) (hdis : Disjoint L R)
    (hL : MaxRank L h) (hR : MaxRank R h)
    (hcard : (rankSet A h).ncard = (rankSet B h).ncard)
    (E F : Finset K) (hE : ∀ x∈E, x∈B) (hF : ∀ x∈F, x∈B) (hd : Disjoint E F)
    (he : (E.filter fun x => rk x=h).card ≤ (rankSet L h).ncard)
    (hf : (F.filter fun x => rk x=h).card ≤ (rankSet R h).ncard) :
    ∃ C : Set K, IsColumn C ∧ C⊆B ∧ (∀ x∈E,x∈C) ∧ (∀ x∈F,x∉C) ∧
      MaxRank C h ∧ MaxRank (B\C) h ∧
      (rankSet C h).ncard=(rankSet L h).ncard ∧
      (rankSet (B\C) h).ncard=(rankSet R h).ncard := by
  classical
  let T := (finite_maxRank hB hBB).toFinset
  let E' := E.filter fun x => rk x=h
  let F' := F.filter fun x => rk x=h
  let c := (rankSet L h).ncard
  let d := (rankSet R h).ncard
  have hT : (↑T : Set K) = rankSet B h := (finite_maxRank hB hBB).coe_toFinset
  have hTmem : ∀ x, x∈T ↔ x∈B ∧ rk x=h := by
    intro x
    change x ∈ (↑T : Set K) ↔ _
    rw [hT]
    rfl
  have hTe : E'⊆T := by
    intro x hx; exact (hTmem x).2 ⟨hE x (Finset.mem_filter.1 hx).1,(Finset.mem_filter.1 hx).2⟩
  have hTf : F'⊆T := by
    intro x hx; exact (hTmem x).2 ⟨hF x (Finset.mem_filter.1 hx).1,(Finset.mem_filter.1 hx).2⟩
  have hTd : T.card=c+d := by
    rw [← Set.ncard_coe_finset,hT,← hcard]
    have hu : rankSet A h = rankSet L h ∪ rankSet R h := by
      ext x
      change (x∈A ∧ rk x=h) ↔ (x∈L ∧ rk x=h) ∨ (x∈R ∧ rk x=h)
      rw [← hLR,mem_union]
      tauto
    have hd' : Disjoint (rankSet L h) (rankSet R h) :=
      hdis.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    rw [hu,Set.ncard_union_eq hd' (finite_maxRank hl hL) (finite_maxRank hr hR)]
  obtain ⟨T₁,hsub,hinc,havoid,hT₁,hT₂⟩ := split_finite hTe hTf
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)) he hf hTd
  let T₂ := T\T₁
  have hED : Disjoint (E∪T₁) (F∪T₂) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_union.1 hx with he|ht1 <;> rcases Finset.mem_union.1 hy with hf|ht2
    · exact Finset.disjoint_left.1 hd he hf
    · have hrx := (hTmem x).1 (Finset.mem_sdiff.1 ht2).1
      exact (Finset.mem_sdiff.1 ht2).2 (hinc (Finset.mem_filter.2 ⟨he,hrx.2⟩))
    · exact Finset.disjoint_left.1 havoid ht1
        (Finset.mem_filter.2 ⟨hf,((hTmem x).1 (hsub ht1)).2⟩)
    · exact (Finset.mem_sdiff.1 ht2).2 ht1
  obtain ⟨D,hDc,hDE,hDF⟩ := col_separate_finsets hED
  let C := B∩D
  have hCT : rankSet C h = ↑T₁ := by
    ext x
    constructor
    · rintro ⟨⟨hxB,hxD⟩,hrx⟩
      have hxT := (hTmem x).2 ⟨hxB,hrx⟩
      by_contra ht1
      exact hDF x (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hxT,ht1⟩)) hxD
    · intro hx
      have hrx := (hTmem x).1 (hsub hx)
      exact ⟨⟨hrx.1,hDE x (Finset.mem_union_right _ hx)⟩,hrx.2⟩
  have hRT : rankSet (B\C) h = ↑T₂ := by
    ext x
    constructor
    · rintro ⟨⟨hxB,hxC⟩,hrx⟩
      refine Finset.mem_sdiff.2 ⟨(hTmem x).2 ⟨hxB,hrx⟩,?_⟩
      exact fun ht1 => hxC ⟨hxB,hDE x (Finset.mem_union_right _ ht1)⟩
    · intro hx
      have hrx := (hTmem x).1 (Finset.mem_sdiff.1 hx).1
      exact ⟨⟨hrx.1,fun hm => hDF x (Finset.mem_union_right _ hx) hm.2⟩,hrx.2⟩
  have hLc : (rankSet C h).ncard=c := by rw [hCT,ncard_coe_finset,hT₁]
  have hRc : (rankSet (B\C) h).ncard=d := by rw [hRT,ncard_coe_finset,hT₂]
  have hLC : (rankSet C h).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hLc]
    exact (rankSet_finite_count_pos hl hL).ne'
  have hRC : (rankSet (B\C) h).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hRc]
    exact (rankSet_finite_count_pos hr hR).ne'
  exact ⟨C,col_inter hB hDc,inter_subset_left,
    fun x hx => ⟨hE x hx,hDE x (Finset.mem_union_left _ hx)⟩,
    fun x hx hm => hDF x (Finset.mem_union_left _ hx) hm.2,
    ⟨fun x hx => hBB.1 x hx.1,hLC⟩,
    ⟨fun x hx => hBB.1 x hx.1,hRC⟩,hLc,hRc⟩

/-- Allocate a source side which is small at threshold k, using one
strictly higher-ranked target reserve. -/
private lemma allocate_small_side {L B : Set K} (hL : IsColumn L) (hB : IsColumn B)
    {r k : ℕ} (hk : k≤r) (hsmall : ∀ x∈L, rk x<k)
    (E F : Finset K) (hd : Disjoint E F) (hE : Assigned (r+1) L E)
    {z : K} (hz : z∈B) (hrz : (k : WithTop ℕ) ≤ rk z)
    (hEB : ∀ x∈E, x∈B) :
    ∃ C : Set K, IsColumn C ∧ C⊆B ∧ (∀ x∈E,x∈C) ∧ (∀ x∈F,x∉C) ∧
      CellMatch r L C ∧ (∀ x∈C, rk x<k) ∧ z∉C := by
  classical
  by_cases he : L=∅
  · have hE0 := hE.1 he
    exact ⟨∅,col_empty,empty_subset _,by simp [hE0],by simp,
      Or.inl ⟨he,rfl⟩,by simp,by simp⟩
  obtain ⟨h,hh,hm⟩ := exists_maxRank_of_bounded (nonempty_iff_ne_empty.2 he) k hsmall
  have hhr : h<r+1 := by omega
  have hlt : (h : WithTop ℕ) < rk z := (WithTop.coe_lt_coe.2 hh).trans_le hrz
  obtain ⟨C,hC,hCB,hCE,hCF,hCm,hcnt,hCz⟩ :=
    allocate_low hB hz h (rankSet L h).ncard hlt (rankSet_finite_count_pos hL hm)
      E F (fun x hx => ⟨hEB x hx,hE.2.1 h hhr hm.1 x hx⟩) hd (hE.2.2 h hhr hm)
  exact ⟨C,hC,hCB,hCE,hCF,cellMatch_of_max (by omega) hm hCm hcnt.symm,
    fun x hx => (hCm.1 x hx).trans_lt (WithTop.coe_lt_coe.2 hh),hCz⟩

def SplitResult (r : ℕ) (L R B : Set K) (E F : Finset K) : Prop :=
  ∃ C : Set K, IsColumn C ∧ C⊆B ∧ (∀ x∈E,x∈C) ∧ (∀ x∈F,x∉C) ∧
    CellMatch r L C ∧ CellMatch r R (B\C)


private lemma SplitResult.swap {r L R B E F} (hB : IsColumn B) (hE : ∀ x∈E,x∈B)
    (h : SplitResult r R L B F E) : SplitResult r L R B E F := by
  obtain ⟨C,hC,hCB,hFpos,hEneg,hR,hL⟩ := h
  refine ⟨B\C,col_diff hB hC,sdiff_subset,fun x hx => ⟨hE x hx,hEneg x hx⟩,
    fun x hx hm => hm.2 (hFpos x hx),hL,?_⟩
  rwa [sdiff_sdiff_cancel_left hCB]

private lemma split_high_both {r : ℕ} {L R B : Set K}
    (hB : IsColumn B) (hb : High (r+1) B) (hl : High r L) (hr : High r R)
    (E F : Finset K) (hE : ∀ x∈E,x∈B) (hd : Disjoint E F) :
    SplitResult r L R B E F := by
  classical
  obtain ⟨z,hz,hrz⟩ := hb
  have hlt : (r : WithTop ℕ) < rk z := (WithTop.coe_lt_coe.2 (Nat.lt_succ_self r)).trans_le hrz
  obtain ⟨x,hx,hxr,hxEF⟩ := col_fresh_rank hB hz hlt (E∪F)
  obtain ⟨y,hy,hyr,hyEF⟩ := col_fresh_rank hB hz hlt (insert x (E∪F))
  have hd' : Disjoint (insert x E) (insert y F) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rcases Finset.mem_insert.1 hu with he|he <;> rcases Finset.mem_insert.1 hv with hf|hf
    · exact hyEF (Finset.mem_insert.2 (Or.inl (hf.symm.trans he)))
    · exact hxEF (Finset.mem_union_right _ (he ▸ hf))
    · exact hyEF (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hf ▸ he)))
    · exact Finset.disjoint_left.1 hd he hf
  obtain ⟨D,hD,hDE,hDF⟩ := col_separate_finsets hd'
  refine ⟨B∩D,col_inter hB hD,inter_subset_left,
    fun u hu => ⟨hE u hu,hDE u (Finset.mem_insert_of_mem hu)⟩,
    fun u hu hm => hDF u (Finset.mem_insert_of_mem hu) hm.2,?_ ,?_⟩
  · exact Or.inr (Or.inr ⟨hl,⟨x,⟨hx,hDE x (Finset.mem_insert_self _ _)⟩,hxr.symm ▸ le_rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨hr,⟨y,⟨hy,fun hm => hDF y (Finset.mem_insert_self _ _) hm.2⟩,
      hyr.symm ▸ le_rfl⟩⟩)

private lemma split_high_small {r : ℕ} {L R B : Set K} (hl : IsColumn L) (hB : IsColumn B)
    (hls : ¬ High r L) (hrh : High r R) (hbh : High (r+1) B)
    (E F : Finset K) (hd : Disjoint E F) (hEB : ∀ x∈E,x∈B)
    (hE : Assigned (r+1) L E) : SplitResult r L R B E F := by
  obtain ⟨z,hz,hrz⟩ := hbh
  have hsmall : ∀ x∈L, rk x<r := fun x hx => lt_of_not_ge (fun h => hls ⟨x,hx,h⟩)
  have hrz' : (r : WithTop ℕ) ≤ rk z :=
    (WithTop.coe_le_coe.2 (Nat.le_succ r)).trans hrz
  obtain ⟨C,hC,hCB,hCE,hCF,hLC,_,hCz⟩ :=
    allocate_small_side hl hB (r := r) (k := r) le_rfl hsmall E F hd hE hz hrz' hEB
  exact ⟨C,hC,hCB,hCE,hCF,hLC,Or.inr (Or.inr ⟨hrh,⟨z,⟨hz,hCz⟩,hrz'⟩⟩)⟩

private lemma split_small_small {r h : ℕ} {A B L R : Set K} (hh : h≤r)
    (hL : IsColumn L) (hB : IsColumn B) (hLR : L∪R=A)
    (ha : MaxRank A h) (hb : MaxRank B h)
    (hcard : (rankSet A h).ncard=(rankSet B h).ncard)
    (hsmall : ¬ High h L) (E F : Finset K) (hd : Disjoint E F)
    (hEB : ∀ x∈E,x∈B) (hE : Assigned (r+1) L E) :
    SplitResult r L R B E F := by
  obtain ⟨z,hz,hrz⟩ := hb.2
  have hlr : ∀ x∈L, rk x<h := fun x hx => lt_of_not_ge (fun he => hsmall ⟨x,hx,he⟩)
  obtain ⟨C,hC,hCB,hCE,hCF,hLC,hCr,hCz⟩ :=
    allocate_small_side hL hB hh hlr E F hd hE hz hrz.ge hEB
  have hSrc : rankSet R h = rankSet A h := by
    ext x
    constructor
    · rintro ⟨hx,hrx⟩
      exact ⟨hLR ▸ Or.inr hx,hrx⟩
    · rintro ⟨hx,hrx⟩
      have hx' : x∈L∪R := hLR.symm ▸ hx
      rcases hx' with hl | hr
      · exact False.elim ((hlr x hl).ne hrx)
      · exact ⟨hr,hrx⟩
  have hTar : rankSet (B\C) h = rankSet B h := by
    ext x
    constructor
    · rintro ⟨⟨hx,_⟩,hrx⟩
      exact ⟨hx,hrx⟩
    · rintro ⟨hx,hrx⟩
      exact ⟨⟨hx,fun hm => (hCr x hm).ne hrx⟩,hrx⟩
  have hR : MaxRank R h := ⟨fun x hx => ha.1 x (hLR ▸ Or.inr hx),show (rankSet R h).Nonempty from hSrc.symm ▸ (show (rankSet A h).Nonempty from ha.2)⟩
  have hBC : MaxRank (B\C) h := ⟨fun x hx => hb.1 x hx.1,show (rankSet (B\C) h).Nonempty from hTar.symm ▸ (show (rankSet B h).Nonempty from hb.2)⟩
  refine ⟨C,hC,hCB,hCE,hCF,hLC,
    cellMatch_of_max hh hR hBC (by rw [hSrc,hTar,hcard])⟩

/-- Any clopen split of a source cell can be answered on its matched
target cell, at the next smaller threshold, respecting all finite
assignments. -/
theorem split_cell {r : ℕ} {A B L R : Set K}
    (hB : IsColumn B) (hL : IsColumn L) (hR : IsColumn R)
    (hmatch : CellMatch (r+1) A B) (hLR : L∪R=A)
    (hdis : Disjoint L R) (E F : Finset K) (hd : Disjoint E F)
    (hEB : ∀ x∈E,x∈B) (hFB : ∀ x∈F,x∈B)
    (hE : Assigned (r+1) L E) (hF : Assigned (r+1) R F) :
    SplitResult r L R B E F := by
  classical
  rcases hmatch with ⟨ha,hb⟩ | ⟨h,hh,ha,hb,hcard⟩ | ⟨ha,hb⟩
  · have heq : L=∅ ∧ R=∅ := by
      constructor
      · exact subset_empty_iff.mp (show L⊆∅ from ha ▸ hLR ▸ subset_union_left)
      · exact subset_empty_iff.mp (show R⊆∅ from ha ▸ hLR ▸ subset_union_right)
    exact ⟨∅,col_empty,empty_subset _,by simp [hE.1 heq.1],by simp,
      Or.inl ⟨heq.1,rfl⟩,Or.inl ⟨heq.2,by simp [hb]⟩⟩
  · have hh' : h≤r := by omega
    by_cases hLh : High h L
    · by_cases hRh : High h R
      · have hmL : MaxRank L h := by
          obtain ⟨x,hx,hrx⟩ := hLh
          have hhx : rk x≤h := ha.1 x (hLR ▸ Or.inl hx)
          exact ⟨fun y hy => ha.1 y (hLR ▸ Or.inl hy),x,hx,le_antisymm hhx hrx⟩
        have hmR : MaxRank R h := by
          obtain ⟨x,hx,hrx⟩ := hRh
          have hhx : rk x≤h := ha.1 x (hLR ▸ Or.inr hx)
          exact ⟨fun y hy => ha.1 y (hLR ▸ Or.inr hy),x,hx,le_antisymm hhx hrx⟩
        obtain ⟨C,hC,hCB,hCE,hCF,hCm,hRCm,hCc,hRCc⟩ := split_both_max
          hB hL hR hb hLR hdis hmL hmR hcard E F hEB hFB hd
          (hE.2.2 h hh hmL) (hF.2.2 h hh hmR)
        exact ⟨C,hC,hCB,hCE,hCF,cellMatch_of_max hh' hmL hCm hCc.symm,
          cellMatch_of_max hh' hmR hRCm hRCc.symm⟩
      · exact (split_small_small hh' hR hB (union_comm _ _ |>.trans hLR)
          ha hb hcard hRh F E hd.symm hFB hF).swap hB hEB
    · exact split_small_small hh' hL hB hLR ha hb hcard hLh E F hd hEB hE
  · have hEither : High r L ∨ High r R := by
      obtain ⟨z,hz,hrz⟩ := ha
      have hz' : z∈L∪R := hLR.symm ▸ hz
      have hrz' := (WithTop.coe_le_coe.2 (Nat.le_succ r)).trans hrz
      exact hz'.imp (fun hx => ⟨z,hx,hrz'⟩) (fun hx => ⟨z,hx,hrz'⟩)
    by_cases hLh : High r L
    · by_cases hRh : High r R
      · exact split_high_both hB hb hLh hRh E F hEB hd
      · exact (split_high_small hR hB hRh hLh hb F E hd.symm hFB hF).swap hB hEB
    · exact split_high_small hL hB hLh (hEither.resolve_left hLh) hb E F hd hEB hE

end
end LocalStability
