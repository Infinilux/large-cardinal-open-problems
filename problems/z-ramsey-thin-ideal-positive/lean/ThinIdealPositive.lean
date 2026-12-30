import Mathlib.Combinatorics.Hindman
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Corona-García--Fernández-Bretón--Ramos-García, Question 6.6.

We prove the finite-family central-set consequence from the actual
compact ultrafilter semigroup and Mathlib's Hales--Jewett theorem.
Integers, rather than positive integers, simplify the signed cubes:
all nonzero differences have the same symmetric color. -/

namespace ThinIdealPositive
open Filter Set Function
open scoped BigOperators Pointwise
noncomputable section

attribute [local instance] Ultrafilter.addSemigroup

abbrev U := Ultrafilter ℤ

def shift (A : Set ℤ) (a : ℤ) : Set ℤ := {x | a+x∈A}

lemma shift_zero (A : Set ℤ) : shift A 0 = A := by ext x; simp [shift]
lemma shift_shift (A : Set ℤ) (a b : ℤ) : shift (shift A a) b = shift A (a+b) := by
  ext x
  simp [shift,add_assoc]

def Free (p : U) : Prop := ∀ z : ℤ, ({z} : Set ℤ)ᶜ ∈ p

lemma free_closed : IsClosed {p : U | Free p} := by
  have he : {p : U | Free p} = ⋂ z : ℤ, {p : U | ({z} : Set ℤ)ᶜ ∈ p} := by
    ext p; simp [Free]
  rw [he]
  exact isClosed_iInter fun z => ultrafilter_isClosed_basic _

lemma free_nonempty : ({p : U | Free p} : Set U).Nonempty :=
  ⟨hyperfilter ℤ,fun z => hyperfilter_le_cofinite (Set.finite_singleton z).compl_mem_cofinite⟩

lemma free_add (r p : U) (hp : Free p) : Free (r+p) := by
  intro z
  change ∀ᶠ m in (r+p : U), m≠z
  rw [Ultrafilter.eventually_add]
  filter_upwards with a
  have h : ∀ᶠ b in p, b≠z-a := hp (z-a)
  filter_upwards [h] with b hb hab
  exact hb (by omega)

/-- Find a minimal nonempty compact left ideal of free ultrafilters. -/
def LeftIdeal (L : Set U) : Prop :=
  IsClosed L ∧ L.Nonempty ∧ (∀ p∈L, Free p) ∧ ∀ q p, p∈L → q+p∈L

lemma free_leftIdeal : LeftIdeal {p : U | Free p} :=
  ⟨free_closed,free_nonempty,fun _ hp => hp,fun q p hp => free_add q p hp⟩

lemma minimal_leftIdeal : ∃ L : Set U, Minimal LeftIdeal L := by
  classical
  let S : Set (Set U) := {L | LeftIdeal L}
  refine zorn_superset S (fun c hcs hc => ?_)
  obtain rfl | hcn := c.eq_empty_or_nonempty
  · exact ⟨_,free_leftIdeal,by simp⟩
  have hne : (⋂₀ c).Nonempty := by
    convert
      @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ _ _ hcn.coe_sort
        ((↑) : c → Set U) ?_ ?_ ?_ ?_
    · exact Set.sInter_eq_iInter
    · exact DirectedOn.directed_val (IsChain.directedOn hc.symm)
    · exact fun i => (hcs i.prop).2.1
    · exact fun i => (hcs i.prop).1.isCompact
    · exact fun i => (hcs i.prop).1
  refine ⟨⋂₀ c,⟨isClosed_sInter (fun L hL => (hcs hL).1),hne,?_,?_⟩,
    fun L hL => sInter_subset_of_mem hL⟩
  · intro p hp
    obtain ⟨L,hL⟩ := hcn
    exact (hcs hL).2.2.1 p (mem_sInter.mp hp L hL)
  · intro q p hp
    exact mem_sInter.mpr fun L hL => (hcs hL).2.2.2 q p (mem_sInter.mp hp L hL)

lemma minimal_range {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L) :
    range (fun q : U => q+p) = L := by
  apply hL.eq_of_subset
  · refine ⟨(isCompact_range (Ultrafilter.continuous_add_left p)).isClosed,
      range_nonempty _,?_,?_⟩
    · rintro q ⟨r,rfl⟩
      exact free_add r p (hL.prop.2.2.1 p hp)
    · rintro r _ ⟨q,rfl⟩
      exact ⟨r+q,add_assoc _ _ _⟩
  · rintro _ ⟨q,rfl⟩
    exact hL.prop.2.2.2 q p hp

/-- Minimality and compact-semigroup idempotence are both proved,
not stipulated as properties of a hypothetical ultrafilter. -/
theorem central_ultrafilter_exists :
    ∃ (L : Set U) (p : U), Minimal LeftIdeal L ∧ p∈L ∧ p+p=p := by
  obtain ⟨L,hL⟩ := minimal_leftIdeal
  obtain ⟨p,hp,he⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left L hL.prop.2.1 hL.prop.1.isCompact
    (fun r _ q hq => hL.prop.2.2.2 r q hq)
  exact ⟨L,p,hL,hp,he⟩

/-- Compactness gives a finite set of translations witnessing recurrence
for every member of a fixed minimal left ideal. -/
lemma finite_shifts {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L)
    {B : Set ℤ} (hB : B∈p) :
    ∃ E : Finset ℤ, ∀ q∈L, ∃ e∈E, shift B e∈q := by
  let V : ℤ → Set U := fun e => {q | shift B e∈q}
  have hcov : L⊆⋃ e, V e := by
    intro q hq
    obtain ⟨r,hr⟩ := (show p ∈ range (fun r : U => r+q) from minimal_range hL hq ▸ hp)
    change r+q=p at hr
    have hmem : B∈(r+q : U) := by rw [hr]; exact hB
    have h : ∀ᶠ a in r, ∀ᶠ b in q, a+b∈B :=
      (Ultrafilter.eventually_add r q (·∈B)).mp hmem
    obtain ⟨e,he⟩ := h.exists
    exact mem_iUnion.mpr ⟨e,he⟩
  obtain ⟨E,hE⟩ := hL.prop.1.isCompact.elim_finite_subcover V
    (fun e => ultrafilter_isOpen_basic _) hcov
  refine ⟨E,fun q hq => ?_⟩
  obtain ⟨e,he⟩ := mem_iUnion.mp (hE hq)
  obtain ⟨heE,hqV⟩ := mem_iUnion.mp he
  exact ⟨e,heE,hqV⟩

lemma shift_large_pure {p : U} {B : Set ℤ} {a e : ℤ}
    (h : shift B e∈(pure a + p : U)) : shift B (a+e)∈p := by
  change ∀ᶠ b in (pure a+p : U), e+b∈B at h
  rw [Ultrafilter.eventually_add,Ultrafilter.coe_pure,Filter.eventually_pure] at h
  change ∀ᶠ b in p, (a+e)+b∈B
  filter_upwards [h] with b hb
  rw [show a+e+b = e+(a+b) by ac_rfl]
  exact hb

/-- Hales--Jewett plus finitely many recurrent shifts gives a common
nonempty finite block for an arbitrary finite family of sequences. -/
lemma central_block {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L)
    {B : Set ℤ} (hB : B∈p) {α : Type} [Fintype α] [Nonempty α]
    (a : α → ℕ → ℤ) (N : ℕ) :
    ∃ x : ℤ, ∃ H : Finset ℕ, H.Nonempty ∧ (∀ i ∈ H, N ≤ i) ∧
      ∀ j, (x + ∑ i ∈ H, a j i) ∈ B := by
  classical
  obtain ⟨E,hE⟩ := finite_shifts hL hp hB
  obtain ⟨ι,inst,hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension α E
  let _ : Fintype ι := inst
  let ix : ι → ℕ := fun i => N + (Fintype.equivFin ι i).val
  have hix : Injective ix := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    dsimp [ix] at hij
    omega
  let z : (ι → α) → ℤ := fun v => ∑ i, a (v i) (ix i)
  have hex (v : ι → α) : ∃ e : E, shift B (z v + e)∈p := by
    obtain ⟨e,he,hlarge⟩ := hE _ (hL.prop.2.2.2 (pure (z v)) p hp)
    exact ⟨⟨e,he⟩,shift_large_pure hlarge⟩
  choose f hf using hex
  have ht : ∀ᶠ t in p, ∀ v : ι → α, z v + (f v).val + t ∈ B :=
    (Filter.eventually_all.mpr fun v => hf v)
  obtain ⟨t,ht⟩ := ht.exists
  obtain ⟨l,c,hl⟩ := hHJ f
  let H₀ : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  have hH₀ : H₀.Nonempty := by
    obtain ⟨i,hi⟩ := l.proper
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let H := H₀.image ix
  let b := ∑ i∈H₀ᶜ, ((l.idxFun i).map (fun j => a j (ix i))).getD 0
  refine ⟨b+c.val+t,H,hH₀.image _,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact Nat.le_add_right _ _
  · intro j
    have hsum : z (l j) = (∑ i∈H, a j i) + b := by
      unfold z
      rw [← Finset.sum_add_sum_compl H₀]
      congr 1
      · rw [show (∑ i∈H,a j i) = ∑ i∈H₀, a j (ix i) from
          Finset.sum_image (fun _ _ _ _ h => hix h)]
        apply Finset.sum_congr rfl
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        simp [Combinatorics.Line.coe_apply,h]
      · apply Finset.sum_congr rfl
        intro i hi
        have hn : l.idxFun i ≠ none := by
          intro he
          exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
        obtain ⟨v,hv⟩ := Option.ne_none_iff_exists.mp hn
        simp [← hv,Combinatorics.Line.coe_apply]
    have hh := ht (l j)
    rw [hsum,hl j] at hh
    convert hh using 1
    ac_rfl

#print axioms central_ultrafilter_exists
#print axioms central_block

def Star (p : U) (B : Set ℤ) : Set ℤ := {x | x∈B ∧ shift B x∈p}

lemma star_mem {p : U} (hid : p+p=p) {B : Set ℤ} (hB : B∈p) : Star p B∈p := by
  have h : B∈(p+p : U) := hid.symm ▸ hB
  exact inter_mem hB ((Ultrafilter.eventually_add p p (·∈B)).mp h)

lemma star_shift_mem {p : U} (hid : p+p=p) {B : Set ℤ} {d : ℤ}
    (hd : d∈Star p B) : shift (Star p B) d∈p := by
  have h : shift B d∈(p+p : U) := hid.symm ▸ hd.2
  have hh := (Ultrafilter.eventually_add p p (·∈shift B d)).mp h
  filter_upwards [hd.2,hh] with x hx hxx
  exact ⟨hx,by
    change ∀ᶠ y in p, (d+x)+y∈B
    simpa [shift,add_assoc] using hxx⟩

/-- We keep even mixed sums of earlier blocks inside B*. -/
def request (p : U) (B : Set ℤ) (C : Finset ℤ) : Set ℤ :=
  Star p B ∩ {x | ∀ c∈C, c+x∈Star p B}

lemma request_mem {p : U} (hid : p+p=p) {B : Set ℤ} (hB : B∈p)
    {C : Finset ℤ} (hC : ∀ x∈C, x∈Star p B) : request p B C∈p := by
  exact inter_mem (star_mem hid hB) ((Filter.eventually_all_finset C).mpr
    fun c hc => star_shift_mem hid (hC c hc))

section Blocks

variable {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L)
variable (hid : p+p=p) {B : Set ℤ} (hB : B∈p)
variable {α : Type} [Fintype α] [Nonempty α] (a : α→ℕ→ℤ)

structure Block (a : α→ℕ→ℤ) (N : ℕ) (Q : Set ℤ) where
  x : ℤ
  H : Finset ℕ
  nonempty : H.Nonempty
  lower : ∀ i ∈ H, N ≤ i
  good : ∀ j, (x+∑ i∈H, a j i)∈Q

structure State (p : U) (B : Set ℤ) where
  bound : ℕ
  sums : Finset ℤ
  good : ∀ y∈sums, y∈Star p B

def getBlock (s : State p B) : Block a s.bound (request p B s.sums) := by
  let h := central_block hL hp (request_mem hid hB s.good) a s.bound
  exact ⟨Classical.choose h,Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2.1,
    (Classical.choose_spec (Classical.choose_spec h)).2.2⟩

def Block.value {a : α→ℕ→ℤ} {N : ℕ} {Q : Set ℤ} (b : Block a N Q) (j : α) : ℤ :=
  b.x + ∑ i∈b.H, a j i

def Block.values {a : α→ℕ→ℤ} {N : ℕ} {Q : Set ℤ} (b : Block a N Q) : Finset ℤ :=
  Finset.univ.image b.value

omit [Nonempty α] in
lemma Block.value_mem {a : α→ℕ→ℤ} {N : ℕ} {Q : Set ℤ} (b : Block a N Q) (j : α) :
    b.value j∈b.values := by
  classical
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

def nextState (s : State p B) : State p B := by
  classical
  let b := getBlock hL hp hid hB a s
  refine ⟨b.H.sup id+1,s.sums ∪ b.values ∪ (s.sums+b.values),?_⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases Finset.mem_union.mp hz with hz | hz
    · exact s.good z hz
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact (b.good j).1
  · obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact (b.good j).2 u hu

def states : ℕ → State p B
  | 0 => ⟨0,∅,by simp⟩
  | n+1 => nextState hL hp hid hB a (states n)

def blocks (n : ℕ) :=
  getBlock hL hp hid hB a (states hL hp hid hB a n)

lemma states_bound_step (n : ℕ) :
    (states hL hp hid hB a n).bound ≤ (states hL hp hid hB a (n+1)).bound := by
  let b := blocks hL hp hid hB a n
  obtain ⟨i,hi⟩ := b.nonempty
  have hlow := b.lower i hi
  have hsup := Finset.le_sup (f := id) hi
  change _ ≤ b.H.sup id+1
  exact hlow.trans (hsup.trans (Nat.le_succ _))

lemma block_disjoint {n m : ℕ} (hnm : n≠m) :
    Disjoint (blocks hL hp hid hB a n).H (blocks hL hp hid hB a m).H := by
  have hf {i j : ℕ} (hij : i<j) :
      Disjoint (blocks hL hp hid hB a i).H (blocks hL hp hid hB a j).H := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hsup := Finset.le_sup (f := id) hx
    have hlt : x<(states hL hp hid hB a (i+1)).bound := Nat.lt_succ_of_le hsup
    have hle := monotone_nat_of_le_succ (states_bound_step hL hp hid hB a) (Nat.succ_le_of_lt hij)
    have hl := (blocks hL hp hid hB a j).lower x hx'
    exact (not_lt_of_ge (hle.trans hl)) hlt
  rcases lt_or_gt_of_ne hnm with h | h
  · exact hf h
  · exact (hf h).symm

lemma states_member_sum (j : α) (n : ℕ) (I : Finset ℕ) (hI : I.Nonempty)
    (hle : ∀ i∈I, i<n) :
    (∑ i∈I, (blocks hL hp hid hB a i).value j)∈(states hL hp hid hB a n).sums := by
  classical
  induction n generalizing I with
  | zero =>
    obtain ⟨i,hi⟩ := hI
    exact (Nat.not_lt_zero _ (hle i hi)).elim
  | succ n ih =>
    let b := blocks hL hp hid hB a n
    change _∈(states hL hp hid hB a n).sums ∪ b.values ∪
      ((states hL hp hid hB a n).sums+b.values)
    by_cases hn : n∈I
    · by_cases he : (I.erase n).Nonempty
      · have hprev := ih (I.erase n) he (fun i hi => by
          have h := Finset.mem_erase.mp hi
          have hlt := hle i h.2
          omega)
        rw [← I.sum_erase_add (fun i => (blocks hL hp hid hB a i).value j) hn]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_add.mpr ⟨_,hprev,_,b.value_mem j,rfl⟩))
      · have heq : I.erase n=∅ := Finset.not_nonempty_iff_eq_empty.mp he
        rw [← I.sum_erase_add (fun i => (blocks hL hp hid hB a i).value j) hn,heq,
          Finset.sum_empty,zero_add]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (b.value_mem j))))
    · have hprev := ih I hI (fun i hi => by
        have hlt := hle i hi
        have hne : i≠n := fun he => hn (he ▸ hi)
        omega)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hprev)))

include hL hp hid hB in
/-- The finite-family central-set theorem in exactly the signed integer
form needed for the cube construction. We proved its block selection
and iterative finite-sum invariant above. -/
theorem central_FS :
    ∃ (x : ℕ→ℤ) (H : ℕ→Finset ℕ), (∀ i, (H i).Nonempty) ∧
      (∀ i j, i≠j → Disjoint (H i) (H j)) ∧
      ∀ j (I : Finset ℕ), I.Nonempty → (∑ i∈I, (x i+∑ l∈H i,a j l))∈B := by
  classical
  let b := blocks hL hp hid hB a
  refine ⟨fun n => (b n).x,fun n => (b n).H,fun n => (b n).nonempty,
    fun i j hij => block_disjoint hL hp hid hB a hij,?_⟩
  intro j I hI
  let n := I.sup id+1
  have hm := states_member_sum hL hp hid hB a j n I hI
    (fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  exact ((states hL hp hid hB a n).good _ hm).1

#print axioms central_FS
end Blocks

def FS (B : Set ℤ) (u : ℕ→ℤ) : Prop :=
  ∀ I : Finset ℕ, I.Nonempty → (∑ i∈I, u i)∈B

lemma FS.singleton {B : Set ℤ} {u : ℕ→ℤ} (h : FS B u) (n : ℕ) : u n∈B := by
  simpa using h {n} ⟨n,Finset.mem_singleton_self n⟩

lemma FS.block {B : Set ℤ} {u : ℕ→ℤ} (h : FS B u) (H : ℕ→Finset ℕ)
    (hn : ∀ i, (H i).Nonempty) (hd : ∀ i j, i≠j → Disjoint (H i) (H j)) :
    FS B (fun n => ∑ i∈H n,u i) := by
  classical
  intro I hI
  have hne : (I.biUnion H).Nonempty := by
    obtain ⟨i,hi⟩ := hI
    obtain ⟨j,hj⟩ := hn i
    exact ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,hj⟩⟩
  have heq : (∑ i∈I.biUnion H,u i) = ∑ i∈I,∑ j∈H i,u j :=
    Finset.sum_biUnion (fun i _ j _ hij => hd i j hij)
  rw [← heq]
  exact h _ hne

/-- The most significant differing binary coordinate is 1 on the left
and 0 on the right. The numerical order of the integer vertices is
irrelevant: differences are taken in this combinatorial order. -/
def Greater {d : ℕ} (η θ : Fin d→Bool) : Prop :=
  ∃ i, η i=true ∧ θ i=false ∧ ∀ j < i, η j=θ j

lemma greater_first {d : ℕ} {η θ : Fin (d+1)→Bool}
    (hη : η 0=true) (hθ : θ 0=false) : Greater η θ :=
  ⟨0,hη,hθ,fun _ hj => (Fin.not_lt_zero _ hj).elim⟩

lemma greater_lift {d : ℕ} {η θ : Fin (d+1)→Bool} (h0 : η 0=θ 0)
    (h : Greater (fun i : Fin d => η i.succ) (fun i => θ i.succ)) :
    Greater η θ := by
  obtain ⟨i,hi,hj,hpre⟩ := h
  refine ⟨i.succ,hi,hj,?_⟩
  intro j hj'
  refine Fin.cases ?_ (fun l => ?_) j hj'
  · exact fun _ => h0
  · intro hl
    exact hpre l (Fin.succ_lt_succ_iff.mp hl)

lemma greater_or {d : ℕ} (η θ : Fin d→Bool) (hne : η≠θ) :
    Greater η θ ∨ Greater θ η := by
  induction d with
  | zero =>
    exact (hne (funext fun i => Fin.elim0 i)).elim
  | succ d ih =>
    by_cases h0 : η 0=θ 0
    · have htail : (fun i : Fin d => η i.succ) ≠ (fun i : Fin d => θ i.succ) := by
        intro h
        exact hne (funext (Fin.cases h0 (congr_fun h)))
      rcases ih _ _ htail with h | h
      · exact Or.inl (greater_lift h0 h)
      · exact Or.inr (greater_lift h0.symm h)
    · cases hη : η 0 <;> cases hθ : θ 0
      · exact (h0 (hη.trans hθ.symm)).elim
      · exact Or.inr (greater_first hθ hη)
      · exact Or.inl (greater_first hη hθ)
      · exact (h0 (hη.trans hθ.symm)).elim

lemma greater_zero {d : ℕ} (η : Fin d→Bool) (hn : η≠fun _ => false) :
    Greater η (fun _ => false) := by
  rcases greater_or η _ hn with h | ⟨i,hi,_,_⟩
  · exact h
  · contradiction

lemma greater_one {d : ℕ} (η : Fin d→Bool) (hn : η≠fun _ => true) :
    Greater (fun _ => true) η := by
  rcases greater_or η _ hn with ⟨i,_,hi,_⟩ | h
  · contradiction
  · exact h

def cubeSeq {d : ℕ} (u : Fin d→ℕ→ℤ) (η : Fin d→Bool) (n : ℕ) : ℤ :=
  ∑ i, if η i then u i n else 0

lemma cubeSeq_zero {d : ℕ} (u : Fin d→ℕ→ℤ) (n : ℕ) :
    cubeSeq u (fun _ => false) n = 0 := by simp [cubeSeq]

lemma cubeSeq_cons {d : ℕ} (x : ℕ→ℤ) (v : Fin d→ℕ→ℤ)
    (η : Fin (d+1)→Bool) (n : ℕ) :
    cubeSeq (Fin.cons x v) η n =
      (if η 0 then x n else 0) + cubeSeq v (fun i => η i.succ) n := by
  unfold cubeSeq
  rw [Fin.sum_univ_succ]
  simp

lemma cubeSeq_block {d : ℕ} (u : Fin d→ℕ→ℤ) (η : Fin d→Bool)
    (H : ℕ→Finset ℕ) (n : ℕ) :
    cubeSeq (fun i j => ∑ l∈H j,u i l) η n =
      ∑ l∈H n,cubeSeq u η l := by
  unfold cubeSeq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases η i <;> simp

def GoodCube {d : ℕ} (B : Set ℤ) (u : Fin d→ℕ→ℤ) : Prop :=
  ∀ η θ : Fin d→Bool, Greater η θ →
    FS B (fun n => cubeSeq u η n - cubeSeq u θ n)

/-- The signed-cube induction: the alphabet of pairs of old binary
vertices encodes coefficients -1, 0, 1 in one common block. -/
theorem central_cubes {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L)
    (hid : p+p=p) {B : Set ℤ} (hB : B∈p) (d : ℕ) :
    ∃ u : Fin d→ℕ→ℤ, GoodCube B u := by
  classical
  induction d with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,?_⟩
    rintro _ _ ⟨i,_,_,_⟩
    exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨u,hu⟩ := ih
    let A := (Fin d→Bool) × (Fin d→Bool)
    let a : A → ℕ→ℤ := fun j n => cubeSeq u j.1 n-cubeSeq u j.2 n
    obtain ⟨x,H,hH,hd,hFS⟩ := central_FS hL hp hid hB a
    let v : Fin d→ℕ→ℤ := fun i n => ∑ l∈H n, u i l
    have hv (η θ : Fin d→Bool) (hg : Greater η θ) :
        FS B (fun n => cubeSeq v η n-cubeSeq v θ n) := by
      have hh := (hu η θ hg).block H hH hd
      convert hh using 1
      funext n
      rw [show cubeSeq v η n = ∑ l∈H n,cubeSeq u η l from cubeSeq_block u η H n,
          show cubeSeq v θ n = ∑ l∈H n,cubeSeq u θ l from cubeSeq_block u θ H n,
          Finset.sum_sub_distrib]
    refine ⟨Fin.cons x v,?_⟩
    rintro η θ ⟨i,hi,hj,hpre⟩
    let η' : Fin d→Bool := fun j => η j.succ
    let θ' : Fin d→Bool := fun j => θ j.succ
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨j,rfl⟩
    · subst i
      have heq (n : ℕ) :
          cubeSeq (Fin.cons x v) η n - cubeSeq (Fin.cons x v) θ n =
          x n+∑ l∈H n,a (η',θ') l := by
        rw [cubeSeq_cons,cubeSeq_cons,hi,hj]
        simp
        change x n + cubeSeq v η' n - cubeSeq v θ' n = _
        rw [show cubeSeq v η' n = ∑ l∈H n,cubeSeq u η' l from cubeSeq_block u η' H n,
            show cubeSeq v θ' n = ∑ l∈H n,cubeSeq u θ' l from cubeSeq_block u θ' H n]
        simp only [a,Finset.sum_sub_distrib]
        abel
      intro I hI
      simp_rw [heq]
      exact hFS (η',θ') I hI
    · have h0 : η 0=θ 0 := hpre 0 (Fin.succ_pos j)
      have hg : Greater η' θ' :=
        ⟨j,hi,hj,fun l hl => hpre l.succ (Fin.succ_lt_succ_iff.mpr hl)⟩
      have heq (n : ℕ) :
          cubeSeq (Fin.cons x v) η n - cubeSeq (Fin.cons x v) θ n =
          cubeSeq v η' n - cubeSeq v θ' n := by
        rw [cubeSeq_cons,cubeSeq_cons,h0]
        abel
      intro I hI
      simp_rw [heq]
      exact hv η' θ' hg I hI

#print axioms central_cubes

def vertex {m : ℕ} (t : ℤ) (d : Fin m→ℤ) (η : Fin m→Bool) : ℤ :=
  t + ∑ i, if η i then d i else 0

structure Cube (B : Set ℤ) (m : ℕ) where
  shift : ℤ
  ds : Fin m→ℤ
  inj : Injective (vertex shift ds)
  inside : ∀ η, vertex shift ds η∈B
  oriented : ∀ η θ, Greater η θ → vertex shift ds η-vertex shift ds θ∈B

lemma central_shifted_cube {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L)
    (hid : p+p=p) {B : Set ℤ} (hB : B∈p) (h0 : 0∉B) (m : ℕ) :
    Nonempty (Cube B m) := by
  obtain ⟨u,hu⟩ := central_cubes hL hp hid hB (m+1)
  let t := u 0 0
  let d : Fin m→ℤ := fun i => u i.succ 0
  have heq (η : Fin m→Bool) : cubeSeq u (Fin.cons true η) 0 = vertex t d η := by
    unfold cubeSeq vertex t d
    rw [Fin.sum_univ_succ]
    simp
  have hinside (η : Fin m→Bool) : vertex t d η∈B := by
    have hg : Greater (Fin.cons true η) (fun _ : Fin (m+1) => false) :=
      greater_first (by simp) rfl
    have h := (hu _ _ hg).singleton 0
    rw [cubeSeq_zero,sub_zero,heq] at h
    exact h
  have hor (η θ : Fin m→Bool) (hg : Greater η θ) :
      vertex t d η-vertex t d θ∈B := by
    have hg' : Greater (Fin.cons true η) (Fin.cons true θ) := by
      apply greater_lift (by simp)
      simpa using hg
    have h := (hu _ _ hg').singleton 0
    rw [heq,heq] at h
    exact h
  refine ⟨⟨t,d,?_,hinside,hor⟩⟩
  intro η θ he
  by_contra hn
  rcases greater_or η θ hn with h | h
  · exact h0 (by simpa [he] using hor η θ h)
  · exact h0 (by simpa [he] using hor θ η h)

/-- A finite homogeneous configuration with an anchor whose differences
to earlier vertices lie in A*. This anchor is combinatorially last,
not necessarily numerically greatest. -/
structure Packed (p : U) (A : Set ℤ) where
  X : Finset ℤ
  anchor : ℤ
  anchor_mem : anchor∈X
  anchor_good : ∀ y∈X, y≠anchor → anchor-y∈Star p A
  pair_good : ∀ x∈X, ∀ y∈X, x≠y → x-y∈A

def HasCubes (X : Set ℤ) : Prop :=
  ∀ m : ℕ, ∃ (t : ℤ) (d : Fin m→ℤ), Injective (vertex t d) ∧ ∀ η, vertex t d η∈X

section Packing
variable {L : Set U} (hL : Minimal LeftIdeal L) {p : U} (hp : p∈L)
variable (hid : p+p=p) {A : Set ℤ} (hA : A∈p)
variable (hA0 : 0∉A) (hsym : ∀ z∈A, -z∈A)

def packedRequest (s : Packed p A) : Set ℤ :=
  Star p A ∩ {z | ∀ x∈s.X, s.anchor+z-x∈Star p A}

include hid hA in
lemma packedRequest_mem (s : Packed p A) : packedRequest s∈p := by
  refine inter_mem (star_mem hid hA) ((Filter.eventually_all_finset s.X).mpr fun x hx => ?_)
  by_cases he : x=s.anchor
  · subst x
    filter_upwards [star_mem hid hA] with z hz
    simpa using hz
  · have hh := star_shift_mem hid (s.anchor_good x hx he)
    filter_upwards [hh] with z hz
    change (s.anchor-x)+z∈Star p A at hz
    rwa [show s.anchor-x+z=s.anchor+z-x by abel] at hz

include hA0 in
lemma packedRequest_zero (s : Packed p A) : 0∉packedRequest s := fun h => hA0 h.1.1

def newCube (s : Packed p A) (m : ℕ) : Cube (packedRequest s) m :=
  Classical.choice (central_shifted_cube hL hp hid (packedRequest_mem hid hA s)
    (packedRequest_zero hA0 s) m)

lemma cube_shift_eq {m : ℕ} (M t : ℤ) (d : Fin m→ℤ) (η : Fin m→Bool) :
    vertex (M+t) d η = M+vertex t d η := by simp only [vertex,add_assoc]

/-- Glue a central cube to the current finite set using the common
star-large intersection. The all-one vertex is the next anchor. -/
def packNext (s : Packed p A) (m : ℕ) : Packed p A := by
  classical
  let C := newCube hL hp hid hA hA0 s m
  let v := vertex (s.anchor+C.shift) C.ds
  let Y := Finset.univ.image v
  have hY (y : ℤ) (hy : y∈Y) : ∃ η, v η=y := by
    obtain ⟨η,_,heq⟩ := Finset.mem_image.mp hy
    exact ⟨η,heq⟩
  have hcross (η : Fin m→Bool) (x : ℤ) (hx : x∈s.X) :
      v η-x∈Star p A := by
    rw [show v η=s.anchor+vertex C.shift C.ds η from cube_shift_eq _ _ _ _]
    exact (C.inside η).2 x hx
  have hinter (η θ : Fin m→Bool) (hg : Greater η θ) :
      v η-v θ∈Star p A := by
    have h := (C.oriented η θ hg).1
    convert h using 1
    simp only [v,cube_shift_eq]
    abel
  have hpair (x y : ℤ) (hx : x∈Y) (hy : y∈Y) (hne : x≠y) :
      x-y∈A := by
    obtain ⟨η,rfl⟩ := hY x hx
    obtain ⟨θ,rfl⟩ := hY y hy
    have hn : η≠θ := fun he => hne (congrArg v he)
    rcases greater_or η θ hn with hg | hg
    · exact (hinter η θ hg).1
    · have h := hsym _ (hinter θ η hg).1
      simpa only [neg_sub] using h
  refine ⟨s.X ∪ Y,v (fun _ => true),Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)),?_,?_⟩
  · intro y hy hne
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hcross _ y hy
    · obtain ⟨η,rfl⟩ := hY y hy
      have hn : η≠(fun _ => true) := fun he => hne (congrArg v he)
      exact hinter _ _ (greater_one η hn)
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact s.pair_good x hx y hy hne
    · obtain ⟨η,rfl⟩ := hY y hy
      simpa only [neg_sub] using hsym _ (hcross η x hx).1
    · obtain ⟨η,rfl⟩ := hY x hx
      exact (hcross η y hy).1
    · exact hpair x y hx hy hne

lemma packNext_subset (s : Packed p A) (m : ℕ) :
    s.X ⊆ (packNext hL hp hid hA hA0 hsym s m).X := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

lemma packNext_cube (s : Packed p A) (m : ℕ) :
    ∃ (t : ℤ) (d : Fin m→ℤ), Injective (vertex t d) ∧
      ∀ η, vertex t d η∈(packNext hL hp hid hA hA0 hsym s m).X := by
  let C := newCube hL hp hid hA hA0 s m
  refine ⟨s.anchor+C.shift,C.ds,?_,?_⟩
  · intro η θ he
    rw [cube_shift_eq,cube_shift_eq] at he
    exact C.inj (add_left_cancel he)
  · intro η
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨η,Finset.mem_univ _,rfl⟩))

def packs : ℕ→Packed p A
  | 0 => ⟨{0},0,by simp,by simp,by simp⟩
  | n+1 => packNext hL hp hid hA hA0 hsym (packs n) n

include hL hp hid hA hA0 hsym in
theorem homogeneous_cubes :
    ∃ X : Set ℤ, HasCubes X ∧ ∀ x∈X, ∀ y∈X, x≠y → x-y∈A := by
  let s := packs hL hp hid hA hA0 hsym
  let X : Set ℤ := {x | ∃ n, x∈(s n).X}
  have hm : Monotone (fun n => (s n).X) := monotone_nat_of_le_succ
    (fun n => packNext_subset hL hp hid hA hA0 hsym (s n) n)
  refine ⟨X,?_ ,?_⟩
  · intro m
    obtain ⟨t,d,hi,hinside⟩ := packNext_cube hL hp hid hA hA0 hsym (s m) m
    exact ⟨t,d,hi,fun η => ⟨m+1,hinside η⟩⟩
  · rintro x ⟨n,hn⟩ y ⟨m,hm'⟩ hne
    exact (s (max n m)).pair_good x (hm (le_max_left _ _) hn) y (hm (le_max_right _ _) hm') hne

#print axioms homogeneous_cubes
end Packing

/-- The source definition, with extended cardinality so an infinite
intersection cannot inadvertently satisfy a finite bound. -/
def KThin (k : ℕ) (T : Set ℤ) : Prop :=
  ∀ g : ℤ, g≠0 → (T ∩ (({g} : Set ℤ)+T)).encard ≤ k

def InThinIdeal (k : ℕ) (X : Set ℤ) : Prop :=
  ∃ (r : ℕ) (T : Fin r→Set ℤ), (∀ i, KThin k (T i)) ∧ X⊆⋃ i, T i

lemma subspace_injective {η ι : Type} (l : Combinatorics.Subspace η Bool ι) :
    Injective (fun x : η→Bool => l x) := by
  intro x y he
  funext e
  obtain ⟨i,hi⟩ := l.proper e
  simpa [Combinatorics.Subspace.coe_apply,hi] using congr_fun he i

def lowerAssignment {k : ℕ} (w : Fin (k+1)) : Fin (k+2)→Bool :=
  fun i => decide (i=w.succ)
def upperAssignment {k : ℕ} (w : Fin (k+1)) : Fin (k+2)→Bool :=
  fun i => decide (i=0 ∨ i=w.succ)

lemma assignment_neq {k : ℕ} (w : Fin (k+1)) : upperAssignment w≠lowerAssignment w := by
  intro h
  have he := congr_fun h 0
  simp [upperAssignment,lowerAssignment] at he
  exact Fin.succ_ne_zero w he.symm

lemma upperAssignment_injective (k : ℕ) :
    Injective (@upperAssignment k) := by
  intro w w' h
  have he := congr_fun h w.succ
  simp [upperAssignment] at he
  exact he

/-- Each direction of a combinatorial subspace of an additive cube
has a constant displacement independent of the other coordinates. -/
lemma common_displacement {m k : ℕ} (t : ℤ) (d : Fin m→ℤ)
    (l : Combinatorics.Subspace (Fin (k+2)) Bool (Fin m)) (w : Fin (k+1)) :
    vertex t d (l (upperAssignment w)) - vertex t d (l (lowerAssignment w)) =
      ∑ i, if l.idxFun i = Sum.inr 0 then d i else 0 := by
  classical
  unfold vertex
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : l.idxFun i with
  | inl b => simp [Combinatorics.Subspace.coe_apply,hi]
  | inr e =>
    by_cases he : e=0
    · subst e
      have hzero : (0 : Fin (k+2))≠w.succ := (Fin.succ_ne_zero w).symm
      simp [Combinatorics.Subspace.coe_apply,hi,upperAssignment,lowerAssignment,hzero]
    · simp [Combinatorics.Subspace.coe_apply,hi,upperAssignment,lowerAssignment,he]

/-- A finite cover of arbitrarily large additive cubes cannot consist of
k-thin sets. We use the formal multidimensional Hales--Jewett theorem:
a monochromatic subspace of dimension k+2 provides k+1 equal nonzero
displacements with different upper endpoints. -/
theorem cubes_not_thinIdeal {X : Set ℤ} (hX : HasCubes X) (k : ℕ) :
    ¬ InThinIdeal k X := by
  classical
  rintro ⟨r,T,hT,hcover⟩
  obtain ⟨m,hHJ⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin
    Bool (Fin r) (Fin (k+2))
  obtain ⟨t,d,hinj,hinside⟩ := hX m
  have hex (η : Fin m→Bool) : ∃ i, vertex t d η∈T i :=
    mem_iUnion.mp (hcover (hinside η))
  choose C hC using hex
  obtain ⟨l,c,hl⟩ := hHJ C
  let v : (Fin (k+2)→Bool) → ℤ := fun η => vertex t d (l η)
  have hvinj : Injective v := hinj.comp (subspace_injective l)
  have hv (η : Fin (k+2)→Bool) : v η∈T c := by
    have h := hC (l η)
    rwa [hl η] at h
  let g : ℤ := ∑ i, if l.idxFun i = Sum.inr 0 then d i else 0
  have hdiff (w : Fin (k+1)) : v (upperAssignment w)-v (lowerAssignment w)=g :=
    common_displacement t d l w
  have hg : g≠0 := by
    intro hzero
    have he := hdiff (0 : Fin (k+1))
    rw [hzero,sub_eq_zero] at he
    exact assignment_neq _ (hvinj he)
  let F : Finset ℤ := Finset.univ.image (fun w : Fin (k+1) => v (upperAssignment w))
  have hcard : F.card=k+1 := by
    have hin : Injective (fun w : Fin (k+1) => v (upperAssignment w)) := hvinj.comp (upperAssignment_injective k)
    change (Finset.univ.image (fun w : Fin (k+1) => v (upperAssignment w))).card=k+1
    rw [Finset.card_image_of_injective _ hin]
    simp
  have hsub : (F : Set ℤ)⊆ T c ∩ (({g} : Set ℤ)+T c) := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨hv _,⟨g,mem_singleton _,v (lowerAssignment w),hv _,?_⟩⟩
    have he := hdiff w
    change g+v (lowerAssignment w) = v (upperAssignment w)
    omega
  have hle := (Set.encard_le_encard hsub).trans (hT c g hg)
  rw [Set.encard_coe_eq_coe_finsetCard,hcard] at hle
  have hn : k+1≤k := by exact_mod_cast hle
  omega

/-- The result for any symmetric finite difference coloring. -/
theorem symmetric_coloring_cubes {κ : Type} [Finite κ] (f : ℤ→κ)
    (hsym : ∀ z : ℤ, z≠0 → f (-z)=f z) :
    ∃ X : Set ℤ, ∃ c : κ,
      (∀ x∈X, ∀ y∈X, x≠y → f (x-y)=c) ∧ ∀ k, ¬ InThinIdeal k X := by
  obtain ⟨L,p,hL,hp,hid⟩ := central_ultrafilter_exists
  have he : ∀ᶠ z in p, ∃ c : κ, f z=c := Filter.Eventually.of_forall (fun z => ⟨f z,rfl⟩)
  obtain ⟨c,hc⟩ := Ultrafilter.eventually_exists_iff.mp he
  let A : Set ℤ := {z | z≠0 ∧ f z=c}
  have hA : A∈p := inter_mem (hL.prop.2.2.1 p hp 0) hc
  have hA0 : 0∉A := fun h => h.1 rfl
  have hsy : ∀ z∈A, -z∈A := fun z hz => ⟨neg_ne_zero.mpr hz.1,(hsym z hz.1).trans hz.2⟩
  obtain ⟨X,hX,hpair⟩ := homogeneous_cubes hL hp hid hA hA0 hsy
  exact ⟨X,c,fun x hx y hy hn => (hpair x hx y hy hn).2,cubes_not_thinIdeal hX⟩

/-- Unordered pairs of distinct integers, the domain used in the source. -/
abbrev IntPair := {s : Finset ℤ // s.card=2}

def pair (x y : ℤ) (h : x≠y) : IntPair := ⟨{x,y},by simp [h]⟩

lemma pair_swap (x y : ℤ) (h : x≠y) : pair x y h=pair y x h.symm := by
  apply Subtype.ext
  ext z
  simp [pair,or_comm]

/-- Full affirmative answer to Question 6.6, stronger in allowing any
finite color set and giving one witness for every k simultaneously. -/
theorem question66 {κ : Type} [Finite κ] [Nonempty κ] (c : IntPair→κ)
    (hinv : ∀ x y g : ℤ, ∀ h : x≠y,
      c (pair (g+x) (g+y) (fun he => h (add_left_cancel he)))=c (pair x y h)) :
    ∃ X : Set ℤ, ∃ b : κ,
      (∀ x∈X, ∀ y∈X, ∀ h : x≠y, c (pair x y h)=b) ∧
      ∀ k, ¬ InThinIdeal k X := by
  classical
  let f : ℤ→κ := fun z => if h : z≠0 then c (pair z 0 h) else Classical.choice ‹Nonempty κ›
  have hf (z : ℤ) (hz : z≠0) : f z=c (pair z 0 hz) := by simp [f,hz]
  have hsy (z : ℤ) (hz : z≠0) : f (-z)=f z := by
    rw [hf _ (neg_ne_zero.mpr hz),hf _ hz]
    have h := hinv z 0 (-z) hz
    simp only [neg_add_cancel,add_zero] at h
    rwa [pair_swap 0 (-z)] at h
  obtain ⟨X,b,hX,hthin⟩ := symmetric_coloring_cubes f hsy
  refine ⟨X,b,?_ ,hthin⟩
  intro x hx y hy h
  have hd : x-y≠0 := sub_ne_zero.mpr h
  have he := hinv x y (-y) h
  have heq : -y+x=x-y := by abel
  simp only [heq,neg_add_cancel] at he
  rw [← he,← hf _ hd]
  exact hX x hx y hy h

#print axioms cubes_not_thinIdeal
#print axioms question66

end
end ThinIdealPositive
