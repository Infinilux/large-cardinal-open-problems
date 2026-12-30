import CubeGameRecursion
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! Stationary splitting at every uncountable successor cardinal, with
actual club and stationary predicates from Mathlib. -/
namespace BaireGames
open Set Function Cardinal Order
open scoped Cardinal
noncomputable section

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [Nonempty A]

omit [Nonempty A] in
lemma cof_uncountable (hA : ℵ₀ < #A) : ℵ₀ < cof A := by
  rwa [cof_eq_cardinalMk]

omit [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
lemma small_set_bounded {S : Set A} (hA : #S < cof A) : BddAbove (S : Set A) :=
  BddAbove.of_not_isCofinal fun h => (cof_le h).not_gt hA

omit [Nonempty A] in
lemma countable_range_bounded (hA : ℵ₀ < #A) (f : ℕ→A) :
    BddAbove (range f) := by
  apply small_set_bounded
  exact mk_range_le.trans_lt (by rw [mk_nat]; exact cof_uncountable hA)

lemma noMax_of_uncountable (hA : ℵ₀ < #A) : NoMaxOrder A :=
  (noTopOrder_iff_noMaxOrder A).1 (one_lt_cof_iff.1 (one_lt_aleph0.trans (cof_uncountable hA)))

def SeqSup (f : ℕ→A) (a : A) : Prop :=
  StrictMono f ∧ IsLUB (range f) a

def OmegaCofinals (A : Type) [LinearOrder A] : Set A :=
  {a | ∃ f : ℕ→A, SeqSup f a}

omit [WellFoundedLT A] [IsRegularCardinalOrder A] [Nonempty A] in
lemma seqSup_lt {f : ℕ→A} {a : A} (h : SeqSup f a) (n : ℕ) : f n<a :=
  (h.1 (Nat.lt_succ_self n)).trans_le (h.2.1 ⟨n+1,rfl⟩)

lemma omegaCofinals_stationary (hA : ℵ₀ < #A) : IsStationary (OmegaCofinals A) := by
  have := noMax_of_uncountable hA
  let := WellFoundedLT.toOrderBot A
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot A
  intro C hC
  have he : ∀ a : A, ∃ b∈C, a<b := by
    intro a
    obtain ⟨b,hb⟩ := exists_gt a
    obtain ⟨c,hc,hbc⟩ := hC.isCofinal b
    exact ⟨c,hc,hb.trans_le hbc⟩
  choose g hg using he
  let f : ℕ→A := fun n=>g^[n+1] (Classical.choice ‹Nonempty A›)
  have hf : ∀ n,f n∈C := by
    intro n
    simp only [f,Function.iterate_succ_apply']
    exact (hg _).1
  have hfm : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    change f n < g^[n+2] (Classical.choice ‹Nonempty A›)
    change f n < g^[n+1+1] (Classical.choice ‹Nonempty A›)
    exact (Function.iterate_succ_apply' g (n+1) _).symm ▸ (hg (f n)).2
  have hL := isLUB_ciSup (countable_range_bounded hA f)
  exact ⟨⨆ n,f n,⟨f,hfm,hL⟩,hC.isLUB_mem (range_subset_iff.2 hf) (range_nonempty f) hL⟩

lemma stationary_tail (hA : ℵ₀ < #A) {S : Set A} (hS : IsStationary S) (a : A) :
    IsStationary (S ∩ Ioi a) := by
  have := noMax_of_uncountable hA
  intro C hC
  obtain ⟨x,hx,hxc⟩ := hS (hC.inter_Ioi a)
  exact ⟨x,⟨hx,hxc.2⟩,hxc.1⟩

omit [Nonempty A] in
lemma stationary_fiber {B : Type} {S : Set A} (hA : ℵ₀ < #A)
    (hB : #B < #A) (hS : IsStationary S) (f : A→B) :
    ∃ b, IsStationary (S∩f ⁻¹' {b}) := by
  apply (isStationary_iUnion_iff (f:=fun b : B=>S∩f ⁻¹' {b})
    (ne_of_gt (cof_uncountable hA)) (by simpa using (hB : #B < #A))).1
  apply hS.mono
  intro a ha
  exact mem_iUnion.2 ⟨f a,ha,rfl⟩

/-- Ulam's successor-cardinal splitting: column indexing maps each earlier
ordinal into a common smaller cardinal. Two stationary rows in the same
column are disjoint. -/
theorem successor_stationary_split (hA : ℵ₀ < #A) {B : Type} [Nonempty B]
    (hB : #B < #A) (hinit : ∀ a : A,#(Iio a)≤#B)
    {S : Set A} (hS : IsStationary S) :
    ∃ S₀ S₁ : Set A, IsStationary S₀ ∧ IsStationary S₁ ∧
      S₀⊆S ∧ S₁⊆S ∧ Disjoint S₀ S₁ := by
  classical
  let e : ∀ a : A, Iio a ↪ B := fun a => Classical.choice ((Cardinal.le_def _ _).1 (hinit a))
  let f : A→A→B := fun a δ => if h : a<δ then e δ ⟨a,h⟩ else Classical.choice ‹Nonempty B›
  have h : ∀ a : A, ∃ b : B,IsStationary ((S∩Ioi a)∩ f a ⁻¹' {b}) :=
    fun a => stationary_fiber hA hB (stationary_tail hA hS a) (f a)
  choose b hb using h
  have hni : ¬Injective b := fun h => hB.not_ge (mk_le_of_injective h)
  obtain ⟨a₀,a₁,he,hne⟩ := not_injective_iff.1 hni
  let S₀ := (S∩Ioi a₀)∩f a₀ ⁻¹' {b a₀}
  let S₁ := (S∩Ioi a₁)∩f a₁ ⁻¹' {b a₁}
  refine ⟨S₀,S₁,hb a₀,hb a₁,fun x hx=>hx.1.1,fun x hx=>hx.1.1,?_⟩
  rw [Set.disjoint_left]
  intro δ h₀ h₁
  have h₀' : f a₀ δ=b a₀ := h₀.2
  have h₁' : f a₁ δ=b a₁ := h₁.2
  change (if h : a₀<δ then e δ ⟨a₀,h⟩ else _) = b a₀ at h₀'
  change (if h : a₁<δ then e δ ⟨a₁,h⟩ else _) = b a₁ at h₁'
  rw [dite_eq_left (show a₀<δ from h₀.1.2)] at h₀'
  rw [dite_eq_left (show a₁<δ from h₁.1.2)] at h₁'
  exact hne (congrArg Subtype.val ((e δ).injective (h₀'.trans (he.trans h₁'.symm))))

end
end BaireGames
