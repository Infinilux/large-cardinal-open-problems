import Mathlib.Combinatorics.Hindman
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# An almost translation invariant probability measure which is neither
translation invariant nor an ultrafilter measure

Ashtab–Fernández-Bretón, arXiv:2607.26522v1, Question 5.2(1).
The construction uses the actual canonical additive semigroup of
ultrafilters on the integers, and only the standard compact-Hausdorff
idempotent lemma from Mathlib. Two disjoint compact left ideals are made
from the two directions of the integer line. Their idempotents yield the
required right-zero pair, whose arithmetic mean is the desired measure.
-/

namespace AlmostTranslationInvariant
open Filter Set
open scoped Classical BigOperators
noncomputable section

local instance : AddSemigroup (Ultrafilter ℤ) := Ultrafilter.addSemigroup

abbrev BetaZ := Ultrafilter ℤ

/-- A left ideal in the canonical semigroup. -/
def LeftIdeal (L : Set BetaZ) : Prop := ∀ x y, y ∈ L → x + y ∈ L

def Up : Set BetaZ := {u | ∀ n : ℤ, ∀ᶠ z in u, n ≤ z}
def Down : Set BetaZ := {u | ∀ n : ℤ, ∀ᶠ z in u, z ≤ n}

theorem up_nonempty : Up.Nonempty := by
  refine ⟨Ultrafilter.of atTop,?_⟩
  intro n
  exact Eventually.filter_mono (Ultrafilter.of_le atTop)
    (eventually_atTop.mpr ⟨n,fun _ h => h⟩)

theorem down_nonempty : Down.Nonempty := by
  refine ⟨Ultrafilter.of atBot,?_⟩
  intro n
  exact Eventually.filter_mono (Ultrafilter.of_le atBot)
    (eventually_atBot.mpr ⟨n,fun _ h => h⟩)

theorem up_closed : IsClosed Up := by
  have he : Up = ⋂ n : ℤ, {u : BetaZ | {z : ℤ | n ≤ z} ∈ u} := by
    ext u
    change (∀ n : ℤ, {z : ℤ | n ≤ z} ∈ u) ↔ _
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter (fun n => ultrafilter_isClosed_basic {z | n ≤ z})

theorem down_closed : IsClosed Down := by
  have he : Down = ⋂ n : ℤ, {u : BetaZ | {z : ℤ | z ≤ n} ∈ u} := by
    ext u
    change (∀ n : ℤ, {z : ℤ | z ≤ n} ∈ u) ↔ _
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter (fun n => ultrafilter_isClosed_basic {z | z ≤ n})

theorem up_leftIdeal : LeftIdeal Up := by
  intro x y hy n
  apply (Ultrafilter.eventually_add x y _).mpr
  apply Eventually.of_forall
  intro a
  exact (hy (n-a)).mono (fun b hb => by omega)

theorem down_leftIdeal : LeftIdeal Down := by
  intro x y hy n
  apply (Ultrafilter.eventually_add x y _).mpr
  apply Eventually.of_forall
  intro a
  exact (hy (n-a)).mono (fun b hb => by omega)

theorem up_down_disjoint : Disjoint Up Down := by
  apply Set.disjoint_left.mpr
  intro u hu hd
  have h := (hu 1).and (hd 0)
  obtain ⟨z,hz⟩ := h.exists
  omega

/-- Obtain a minimal nonempty closed left ideal inside the given one by
compactness and Zorn. In the proof, intersections are *actual* closed
left ideals of the ultrafilter semigroup. -/
theorem minimal_leftIdeal (C : Set BetaZ) (hC : IsClosed C)
    (hn : C.Nonempty) (hL : LeftIdeal C) :
    ∃ L, L ⊆ C ∧ Minimal (fun L => IsClosed L ∧ L.Nonempty ∧ LeftIdeal L) L := by
  let S : Set (Set BetaZ) := {L | IsClosed L ∧ L.Nonempty ∧ LeftIdeal L}
  apply zorn_superset_nonempty S ?_ C ⟨hC,hn,hL⟩
  intro cs hcs hc hcn
  refine ⟨⋂₀ cs,⟨isClosed_sInter (fun t ht => (hcs ht).1),?_,?_⟩,
    fun s hs => Set.sInter_subset_of_mem hs⟩
  · convert @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ _ _ hcn.coe_sort ((↑) : cs → Set BetaZ) ?_ ?_ ?_ ?_
    · exact Set.sInter_eq_iInter
    · exact DirectedOn.directed_val (IsChain.directedOn hc.symm)
    · exact fun i => (hcs i.prop).2.1
    · exact fun i => (hcs i.prop).1.isCompact
    · exact fun i => (hcs i.prop).1
  · intro x y hy
    exact Set.mem_sInter.mpr (fun t ht => (hcs ht).2.2 x y (Set.mem_sInter.mp hy t ht))

/-- A principal left ideal through an element of a minimal compact left
ideal equals that minimal ideal. Continuity is in the first argument. -/
theorem left_orbit_eq {L : Set BetaZ}
    (hL : Minimal (fun L => IsClosed L ∧ L.Nonempty ∧ LeftIdeal L) L)
    {r : BetaZ} (hr : r ∈ L) : Set.range (fun x : BetaZ => x + r) = L := by
  apply hL.eq_of_subset
  · refine ⟨?_,⟨r+r,⟨r,rfl⟩⟩,?_⟩
    · rw [← Set.image_univ]
      exact (isCompact_univ.image (Ultrafilter.continuous_add_left r)).isClosed
    · rintro x _ ⟨z,rfl⟩
      exact ⟨x+z,add_assoc _ _ _⟩
  · rintro _ ⟨z,rfl⟩
    exact hL.prop.2.2 z r hr

/-- The two idempotents lie in different left ideals, but their addition
on either side is the right-zero operation. The explicit formula for q
avoids any unformalized facts about maximal subgroups in minimal ideals. -/
theorem exists_rightZero_pair : ∃ p q : BetaZ,
    p ∈ Up ∧ q ∈ Down ∧ p ≠ q ∧
    p+p=p ∧ p+q=q ∧ q+p=p ∧ q+q=q := by
  obtain ⟨L,hLU,hL⟩ := minimal_leftIdeal Up up_closed up_nonempty up_leftIdeal
  obtain ⟨p,hp,hpp⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left L hL.prop.2.1 hL.prop.1.isCompact
    (fun x _ y hy => hL.prop.2.2 x y hy)
  obtain ⟨r,hr⟩ := down_nonempty
  have hrp : r+p ∈ L := hL.prop.2.2 r p hp
  have ho := left_orbit_eq hL hrp
  have hp' : p ∈ Set.range (fun x : BetaZ => x + (r+p)) := ho ▸ hp
  obtain ⟨s,hs⟩ := hp'
  change s+(r+p)=p at hs
  let q := p+(s+r)
  have hq : q ∈ Down := down_leftIdeal p (s+r) (down_leftIdeal s r hr)
  have hqp : q+p=p := by
    dsimp [q]
    rw [add_assoc,add_assoc,hs,hpp]
  have hpq : p+q=q := by
    dsimp [q]
    rw [← add_assoc,hpp]
  have hqq : q+q=q := by
    change q+(p+(s+r))=q
    rw [← add_assoc,hqp]
  exact ⟨p,q,hLU hp,hq,fun he => (Set.disjoint_left.mp up_down_disjoint (hLU hp)) (he ▸ hq),
    hpp,hpq,hqp,hqq⟩

/-- A real-valued ultrafilter charge on all subsets of ℤ. -/
def ufValue (u : BetaZ) (A : Set ℤ) : ℝ := if A ∈ u then 1 else 0

theorem ufValue_nonneg (u : BetaZ) (A : Set ℤ) : 0 ≤ ufValue u A := by
  unfold ufValue
  split <;> norm_num

theorem ufValue_le_one (u : BetaZ) (A : Set ℤ) : ufValue u A ≤ 1 := by
  unfold ufValue
  split <;> norm_num

theorem ufValue_empty (u : BetaZ) : ufValue u ∅ = 0 := by
  simp [ufValue,Ultrafilter.empty_notMem]

theorem ufValue_univ (u : BetaZ) : ufValue u univ = 1 := by
  have h : univ ∈ u := Filter.univ_mem
  simp [ufValue,h]

theorem ufValue_additive (u : BetaZ) (A B : Set ℤ) (hd : Disjoint A B) :
    ufValue u (A ∪ B) = ufValue u A + ufValue u B := by
  have hnot : ¬ (A ∈ u ∧ B ∈ u) := by
    rintro ⟨ha,hb⟩
    obtain ⟨x,hx,hy⟩ := Ultrafilter.nonempty_of_mem (inter_mem ha hb)
    exact (Set.disjoint_left.mp hd hx) hy
  unfold ufValue
  rw [Ultrafilter.union_mem_iff]
  by_cases ha : A ∈ u <;> by_cases hb : B ∈ u
  · exact False.elim (hnot ⟨ha,hb⟩)
  · simp [ha,hb]
  · simp [ha,hb]
  · simp [ha,hb]

/-- Arithmetic mean, not the semigroup sum. -/
def meanCharge (p q : BetaZ) (A : Set ℤ) : ℝ :=
    (ufValue p A + ufValue q A)/2

/-- A genuine normalized positive bounded finitely additive measure on
all subsets. Positivity and normalization in particular give bounded
variation; the explicit uniform bound is included here. -/
def FinitelyAdditiveProbability (μ : Set ℤ → ℝ) : Prop :=
    μ ∅ = 0 ∧ μ univ = 1 ∧ (∀ A, 0 ≤ μ A) ∧
    (∀ A B, Disjoint A B → μ (A∪B) = μ A + μ B) ∧ ∀ A, |μ A| ≤ 1

theorem meanCharge_probability (p q : BetaZ) : FinitelyAdditiveProbability (meanCharge p q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [meanCharge,ufValue_empty]
  · norm_num [meanCharge,ufValue_univ]
  · intro A
    unfold meanCharge
    linarith [ufValue_nonneg p A,ufValue_nonneg q A]
  · intro A B hd
    unfold meanCharge
    rw [ufValue_additive p A B hd,ufValue_additive q A B hd]
    ring
  · intro A
    rw [abs_le]
    unfold meanCharge
    constructor
    · linarith [ufValue_nonneg p A,ufValue_nonneg q A]
    · linarith [ufValue_le_one p A,ufValue_le_one q A]

/-- A − x, in the original source notation. -/
def shift (A : Set ℤ) (x : ℤ) : Set ℤ := {y | x+y ∈ A}

def ATI (μ : Set ℤ → ℝ) : Prop :=
  ∀ A, μ {x | μ (shift A x) = μ A} = 1

def TranslationInvariant (μ : Set ℤ → ℝ) : Prop :=
  ∀ (A : Set ℤ) (x : ℤ), μ (shift A x) = μ A

def IsUltrafilterMeasure (μ : Set ℤ → ℝ) : Prop :=
  ∃ u : BetaZ, ∀ A, μ A = ufValue u A

theorem mem_add_shift (r s : BetaZ) (A : Set ℤ) :
    A ∈ r+s ↔ {x : ℤ | shift A x ∈ s} ∈ r := Ultrafilter.eventually_add r s (· ∈ A)

/-- A fixed right summand in the ultrafilter semigroup yields the
corresponding almost-everywhere equality of zero–one charges. -/
theorem ufValue_shift_eventually (r s : BetaZ) (h : r+s=s) (A : Set ℤ) :
    ∀ᶠ x in r, ufValue s (shift A x) = ufValue s A := by
  have ha : A ∈ r+s ↔ A ∈ s := by rw [h]
  by_cases hA : A ∈ s
  · have he := (mem_add_shift r s A).mp (ha.mpr hA)
    exact Eventually.mono he (fun x hx => by
      change shift A x ∈ s at hx
      simp [ufValue,hA,hx])
  · have hne : {x : ℤ | shift A x ∈ s} ∉ r := fun he => hA (ha.mp ((mem_add_shift r s A).mpr he))
    have he := Ultrafilter.compl_mem_iff_notMem.mpr hne
    exact Eventually.mono he (fun x hx => by
      change shift A x ∉ s at hx
      simp [ufValue,hA,hx])

theorem meanCharge_ati (p q : BetaZ) (hpp : p+p=p) (hpq : p+q=q)
    (hqp : q+p=p) (hqq : q+q=q) : ATI (meanCharge p q) := by
  intro A
  have hp := (ufValue_shift_eventually p p hpp A).and (ufValue_shift_eventually p q hpq A)
  have hq := (ufValue_shift_eventually q p hqp A).and (ufValue_shift_eventually q q hqq A)
  let B := {x | meanCharge p q (shift A x) = meanCharge p q A}
  have hpB : B ∈ p := hp.mono (fun x hx => by
    unfold meanCharge
    rw [hx.1,hx.2])
  have hqB : B ∈ q := hq.mono (fun x hx => by
    unfold meanCharge
    rw [hx.1,hx.2])
  change meanCharge p q B = 1
  norm_num [meanCharge,ufValue,hpB,hqB]

/-- Any idempotent ultrafilter on the integers assigns full charge to
the even integers. This is the two-element-group quotient argument,
proved directly using the canonical addition of ultrafilters. -/
theorem idempotent_even (u : BetaZ) (h : u+u=u) : {z : ℤ | Even z} ∈ u := by
  let E := {z : ℤ | Even z}
  by_contra he
  have hn : Eᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr he
  have hplus : E ∈ u+u := by
    apply (Ultrafilter.eventually_add u u (· ∈ E)).mpr
    refine Eventually.mono hn (fun a ha => ?_)
    refine Eventually.mono hn (fun b hb => ?_)
    change ¬ Even a at ha
    change ¬ Even b at hb
    exact Int.even_add.mpr ⟨fun ha' => False.elim (ha ha'),fun hb' => False.elim (hb hb')⟩
  rw [h] at hplus
  exact he hplus

theorem meanCharge_not_translation (p q : BetaZ) (hpp : p+p=p) (hqq : q+q=q) :
    ¬ TranslationInvariant (meanCharge p q) := by
  let E := {z : ℤ | Even z}
  have hp : E ∈ p := idempotent_even p hpp
  have hq : E ∈ q := idempotent_even q hqq
  have hs : shift E 1 = Eᶜ := by
    ext z
    change Even (1+z) ↔ ¬ Even z
    simp [Int.even_add,Int.not_even_one]
  have hp' : shift E 1 ∉ p := by
    rw [hs]
    exact fun he => (Ultrafilter.compl_mem_iff_notMem.mp he) hp
  have hq' : shift E 1 ∉ q := by
    rw [hs]
    exact fun he => (Ultrafilter.compl_mem_iff_notMem.mp he) hq
  intro ht
  have he := ht E 1
  norm_num [meanCharge,ufValue,hp,hq,hp',hq'] at he

theorem meanCharge_half (p q : BetaZ) (hp : p ∈ Up) (hq : q ∈ Down) :
    meanCharge p q {z : ℤ | 0 ≤ z} = 1/2 := by
  have h₀ : {z : ℤ | 0 ≤ z} ∈ p := hp 0
  have h₁ : {z : ℤ | 0 ≤ z} ∉ q := by
    intro h
    obtain ⟨z,hz⟩ := (Eventually.and h (hq (-1))).exists
    change 0 ≤ z ∧ z ≤ -1 at hz
    omega
  norm_num [meanCharge,ufValue,h₀,h₁]

theorem meanCharge_not_ultrafilter (p q : BetaZ) (hp : p ∈ Up) (hq : q ∈ Down) :
    ¬ IsUltrafilterMeasure (meanCharge p q) := by
  rintro ⟨r,hr⟩
  have he := hr {z : ℤ | 0 ≤ z}
  rw [meanCharge_half p q hp hq] at he
  unfold ufValue at he
  split at he <;> norm_num at he

/-- The exact affirmative answer to Ashtab–Fernández-Bretón Q5.2(1),
strengthened to a positive probability measure. It is defined on all
subsets of ℤ and is a real-valued bounded finitely additive charge. -/
theorem question5_2_1 : ∃ μ : Set ℤ → ℝ,
    FinitelyAdditiveProbability μ ∧ ATI μ ∧
      ¬ TranslationInvariant μ ∧ ¬ IsUltrafilterMeasure μ := by
  obtain ⟨p,q,hp,hq,_,hpp,hpq,hqp,hqq⟩ := exists_rightZero_pair
  exact ⟨meanCharge p q,meanCharge_probability p q,meanCharge_ati p q hpp hpq hqp hqq,
    meanCharge_not_translation p q hpp hqq,meanCharge_not_ultrafilter p q hp hq⟩

/-- The bound on variation is explicit: every finite disjoint family,
not only a partition of the whole group, has sum of absolute values at
most one. Thus the constructed charge belongs to the unit ball of ba(ℤ). -/
theorem probability_variation_bound (μ : Set ℤ → ℝ)
    (hμ : FinitelyAdditiveProbability μ) (s : Finset (Set ℤ))
    (hd : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B) :
    (∑ A ∈ s, |μ A|) ≤ 1 := by
  have hsum (s : Finset (Set ℤ))
      (hd : ∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B) :
      (∑ A ∈ s, μ A) = μ (⋃ A ∈ s, A) := by
    induction s using Finset.induction_on with
    | empty => simp [hμ.1]
    | @insert A s hA ih =>
      have hs : ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C :=
        fun B hB C hC hne => hd B (Finset.mem_insert_of_mem hB) C
          (Finset.mem_insert_of_mem hC) hne
      have hdis : Disjoint A (⋃ B ∈ s, B) := by
        apply Set.disjoint_left.mpr
        intro x hx hx'
        obtain ⟨B,hB,hxB⟩ := Set.mem_iUnion₂.mp hx'
        have hne : A ≠ B := fun he => hA (he.symm ▸ hB)
        exact Set.disjoint_left.mp (hd A (Finset.mem_insert_self _ _)
          B (Finset.mem_insert_of_mem hB) hne) hx hxB
      have heq : (⋃ B ∈ insert A s, B) = A ∪ (⋃ B ∈ s, B) := by
        ext x
        simp only [Set.mem_iUnion,Finset.mem_insert,Set.mem_union]
        constructor
        · rintro ⟨B,(hBA|hBs),hx⟩
          · exact Or.inl (hBA ▸ hx)
          · exact Or.inr ⟨B,hBs,hx⟩
        · rintro (hx|⟨B,hB,hx⟩)
          · exact ⟨A,Or.inl rfl,hx⟩
          · exact ⟨B,Or.inr hB,hx⟩
      rw [Finset.sum_insert hA,ih hs,heq,hμ.2.2.2.1 A _ hdis]
  calc
    (∑ A ∈ s, |μ A|) = ∑ A ∈ s, μ A :=
      Finset.sum_congr rfl (fun A _ => abs_of_nonneg (hμ.2.2.1 A))
    _ = μ (⋃ A ∈ s, A) := hsum s hd
    _ ≤ 1 := le_trans (le_abs_self _) (hμ.2.2.2.2 _)

/-- The original definition of an ultrafilter measure is zero–one valued.
The witness with measure one half rules this out directly. -/
theorem question5_2_1_exact : ∃ μ : Set ℤ → ℝ,
    FinitelyAdditiveProbability μ ∧ ATI μ ∧ ¬ TranslationInvariant μ ∧
      (∃ A, μ A = 1/2) ∧ (¬ ∀ A, μ A = 0 ∨ μ A = 1) ∧
      ∀ s : Finset (Set ℤ), (∀ A ∈ s, ∀ B ∈ s, A ≠ B → Disjoint A B) →
        (∑ A ∈ s, |μ A|) ≤ 1 := by
  obtain ⟨p,q,hp,hq,_,hpp,hpq,hqp,hqq⟩ := exists_rightZero_pair
  refine ⟨meanCharge p q,meanCharge_probability p q,meanCharge_ati p q hpp hpq hqp hqq,
    meanCharge_not_translation p q hpp hqq,
    ⟨{z : ℤ | 0 ≤ z},meanCharge_half p q hp hq⟩,?_,
    probability_variation_bound _ (meanCharge_probability p q)⟩
  intro he
  have hw := he {z : ℤ | 0 ≤ z}
  rw [meanCharge_half p q hp hq] at hw
  norm_num at hw

#print axioms question5_2_1_exact
#print axioms probability_variation_bound
#print axioms question5_2_1
#print axioms meanCharge_ati
#print axioms meanCharge_probability
#print axioms meanCharge_not_translation
#print axioms meanCharge_not_ultrafilter
#print axioms exists_rightZero_pair
end
end AlmostTranslationInvariant
