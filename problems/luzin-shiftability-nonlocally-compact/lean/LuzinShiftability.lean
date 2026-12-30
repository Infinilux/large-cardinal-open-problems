import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-!
# Cieślak, Question 5.9 (arXiv:2609.28669v1)

The two ZFC clauses: the compact-generated ideal on the Baer--Specker
group, and the existence of a natural translation-invariant ideal with a
Luzin set which is not in its star. All sums are actual pointwise group
sums, and the spaces carry their usual product topologies.
-/

namespace LuzinShiftability

open Set Function
open scoped Pointwise Topology
noncomputable section

def IsSigmaIdeal {G : Type*} (I : Set G → Prop) : Prop :=
  (∀ x : G, I {x}) ∧
  (∀ ⦃A B : Set G⦄, A ⊆ B → I B → I A) ∧
  (∀ A : ℕ → Set G, (∀ n, I (A n)) → I (⋃ n, A n))

def IsLuzin {G : Type*} (I : Set G → Prop) (X : Set G) : Prop :=
  ¬ X.Countable ∧ ∀ A, I A → (X ∩ A).Countable

def InStar {G : Type*} [Add G] (I : Set G → Prop) (X : Set G) : Prop :=
  ∀ A, I A → X + A ≠ univ

def TranslationInvariant {G : Type*} [Add G] (I : Set G → Prop) : Prop :=
  ∀ (x : G) (A : Set G), I ((x + ·) '' A) ↔ I A

def ClosedGenerated {G : Type*} [TopologicalSpace G] (I : Set G → Prop) : Prop :=
  ∀ A, I A → ∃ F : ℕ → Set G, (∀ n, IsClosed (F n) ∧ I (F n)) ∧ A ⊆ ⋃ n, F n

abbrev BS := ℕ → ℤ

def KSigma (A : Set BS) : Prop :=
  ∃ K : ℕ → Set BS, (∀ n, IsCompact (K n)) ∧ A ⊆ ⋃ n, K n

theorem kSigma_ideal : IsSigmaIdeal KSigma := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨fun _ => {x}, fun _ => isCompact_singleton, subset_iUnion (fun _ : ℕ => {x}) 0⟩
  · intro A B h ⟨K,hK,hB⟩
    exact ⟨K,hK,h.trans hB⟩
  · intro A h
    choose K hK hA using h
    refine ⟨fun k => K (Nat.unpair k).1 (Nat.unpair k).2, fun _ => hK _ _, ?_⟩
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.1 hx
    obtain ⟨m,hm⟩ := mem_iUnion.1 (hA n hn)
    exact mem_iUnion.2 ⟨Nat.pair n m, by simpa using hm⟩

private lemma compact_bounds (K : ℕ → Set BS) (hK : ∀ n, IsCompact (K n)) :
    ∃ b : ℕ → ℤ, (∀ k, 0 < b k) ∧
      ∀ k n, n ≤ k → ∀ z ∈ K n, |z k| < b k := by
  have h : ∀ k : ℕ, ∃ b : ℤ, 0 < b ∧
      ∀ n ≤ k, ∀ z ∈ K n, |z k| < b := by
    intro k
    let C : Fin (k+1) → Set ℤ := fun n => (fun z : BS => |z k|) '' K n
    have hC : ∀ i, (C i).Finite := by
      intro i
      apply isCompact_iff_finite.mp
      exact (hK i).image (show Continuous (fun z : BS => |z k|) from
        (continuous_of_discreteTopology : Continuous (fun a : ℤ => |a|)).comp (continuous_apply k))
    obtain ⟨m,hm⟩ := (Set.finite_iUnion hC).bddAbove
    refine ⟨max 0 m + 1, by omega, ?_⟩
    intro n hn z hz
    have hh : |z k| ∈ ⋃ i, C i :=
      mem_iUnion.2 ⟨⟨n, by omega⟩, ⟨z,hz,rfl⟩⟩
    have hl : |z k| ≤ m := hm hh
    omega
  choose b hb using h
  exact ⟨b, fun k => (hb k).1, fun k => (hb k).2⟩

private def box (b : ℕ → ℤ) : Set BS :=
  {x | ∀ k, x k ∈ ({-b k, b k} : Set ℤ)}

private lemma compact_box (b : ℕ → ℤ) : IsCompact (box b) := by
  have h := isCompact_univ_pi (s := fun k => ({-b k, b k} : Set ℤ))
    (fun _ => (Set.toFinite _).isCompact)
  convert h using 1
  ext x
  simp [box]

/-- The compact product of two endpoints per coordinate suffices. Given a
countable family of translates, assign its (translate, compact-index) pairs
distinct coordinates beyond the compact-index, and choose the opposite
endpoint. This is the direct diagonal form of the relative Baire argument. -/
private lemma box_avoid_countable (K : ℕ → Set BS)
    (b : ℕ → ℤ) (hb : ∀ k, 0 < b k)
    (hbound : ∀ k n, n ≤ k → ∀ z ∈ K n, |z k| < b k)
    (t : ℕ → BS) :
    ∃ w ∈ box b, ∀ j n, ∀ z ∈ K n, w ≠ t j + z := by
  let w : BS := fun k => if 0 ≤ t (Nat.unpair k).1 k then -b k else b k
  refine ⟨w, ?_, ?_⟩
  · intro k
    unfold w
    split <;> simp
  · intro j n z hz he
    let k := Nat.pair j n
    have hn : n ≤ k := Nat.right_le_pair j n
    have hzk := hbound k n hn z hz
    have hh : w k = t j k + z k := congrFun he k
    have hh' : (if 0 ≤ t j k then -b k else b k) = t j k + z k := by
      simpa [w,k,Nat.unpair_pair] using hh
    have hb' := hb k
    rw [abs_lt] at hzk
    split at hh' <;> omega

/-- First ZFC clause of Q5.9, stronger than the Luzin formulation: the
uncountability requirement is not needed for the star conclusion. -/
theorem compact_generated_star {X : Set BS}
    (hX : ∀ A, KSigma A → (X ∩ A).Countable) : InStar KSigma X := by
  intro A hA hs
  obtain ⟨K,hK,hAK⟩ := hA
  obtain ⟨b,hb,hbound⟩ := compact_bounds K hK
  let B := box b
  have hcB : IsCompact B := compact_box b
  have hdiff : KSigma (⋃ n, B - K n) := by
    refine ⟨fun n => B - K n, ?_, subset_rfl⟩
    intro n
    have hh := (hcB.prod (hK n)).image
      (continuous_fst.sub continuous_snd : Continuous (fun p : BS × BS => p.1 - p.2))
    convert hh using 1
    ext x
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨(u,v),⟨hu,hv⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,h,rfl⟩
      exact ⟨u,h.1,v,h.2,rfl⟩
  let Y := X ∩ ⋃ n, B - K n
  have hY : Y.Countable := hX _ hdiff
  obtain ⟨t,ht⟩ := countable_iff_exists_subset_range.1 hY
  obtain ⟨w,hw,havoid⟩ := box_avoid_countable K b hb hbound t
  have hwSum : w ∈ X + A := by rw [hs]; trivial
  obtain ⟨x,hx,a,ha,rfl⟩ := Set.mem_add.1 hwSum
  obtain ⟨n,hn⟩ := mem_iUnion.1 (hAK ha)
  have hxY : x ∈ Y := by
    refine ⟨hx,mem_iUnion.2 ⟨n,?_⟩⟩
    exact Set.mem_sub.2 ⟨x+a,hw,a,hn,by abel⟩
  obtain ⟨j,hj⟩ := ht hxY
  exact havoid j n a hn (by rw [hj])

theorem question59_compact {X : Set BS} (h : IsLuzin KSigma X) :
    InStar KSigma X := compact_generated_star h.2

/-- The ideal is proper: in particular the entire group is not covered
by countably many compact subsets. -/
theorem kSigma_proper : ¬ KSigma (univ : Set BS) := by
  rintro ⟨K,hK,hcover⟩
  obtain ⟨b,hb,hbound⟩ := compact_bounds K hK
  obtain ⟨w,_,havoid⟩ := box_avoid_countable K b hb hbound (fun _ => 0)
  obtain ⟨n,hn⟩ := mem_iUnion.1 (hcover (mem_univ w))
  exact havoid 0 n w hn (by simp)

theorem kSigma_translation : TranslationInvariant KSigma := by
  have aux : ∀ (x : BS) (A : Set BS), KSigma A → KSigma ((x + ·) '' A) := by
    intro x A hA
    obtain ⟨K,hK,hAK⟩ := hA
    refine ⟨fun n => (x+·) '' K n, fun n => (hK n).image (continuous_const.add continuous_id), ?_⟩
    rintro z ⟨a,ha,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.1 (hAK ha)
    exact mem_iUnion.2 ⟨n,⟨a,hn,rfl⟩⟩
  intro x A
  refine ⟨fun h => ?_,aux x A⟩
  have h' := aux (-x) _ h
  simpa only [image_image, neg_add_cancel_left, image_id'] using h'

abbrev Cantor := ℕ → ZMod 2

def evenPart (x : Cantor) : Cantor := fun n => x (2*n)
def oddPart (x : Cantor) : Cantor := fun n => x (2*n+1)

def interleave (u v : Cantor) : Cantor :=
  fun n => if n % 2 = 0 then u (n/2) else v (n/2)

@[simp] lemma even_interleave (u v : Cantor) : evenPart (interleave u v) = u := by
  funext n
  unfold evenPart interleave
  have h : 2*n % 2 = 0 := by omega
  simp [h, show 2*n / 2 = n by omega]

@[simp] lemma odd_interleave (u v : Cantor) : oddPart (interleave u v) = v := by
  funext n
  unfold oddPart interleave
  simp [show (2*n+1)/2 = n by omega]

@[simp] lemma interleave_parts (x : Cantor) :
    interleave (evenPart x) (oddPart x) = x := by
  funext n
  unfold interleave evenPart oddPart
  split <;> congr 1 <;> omega

lemma even_cont : Continuous evenPart :=
  continuous_pi fun _ => continuous_apply _

lemma even_add (x y : Cantor) : evenPart (x+y) = evenPart x + evenPart y := rfl
lemma odd_add (x y : Cantor) : oddPart (x+y) = oddPart x + oddPart y := rfl

lemma cantor_uncountable : Uncountable Cantor := by
  rw [uncountable_iff_forall_not_surjective]
  intro e he
  let x : Cantor := fun n => e n n + 1
  obtain ⟨n,hn⟩ := he x
  have hh : e n n = e n n + 1 := congrFun hn n
  exact one_ne_zero (α := ZMod 2) (by linear_combination -hh)

def FiberIdeal (A : Set Cantor) : Prop := (evenPart '' A).Countable

def Horizontal : Set Cantor := {x | oddPart x = 0}
def Vertical : Set Cantor := {x | evenPart x = 0}

theorem fiber_ideal : IsSigmaIdeal FiberIdeal := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [FiberIdeal]
  · intro A B h hB
    exact hB.mono (image_mono h)
  · intro A h
    unfold FiberIdeal at *
    rw [image_iUnion]
    exact countable_iUnion h

theorem fiber_proper : ¬ FiberIdeal (univ : Set Cantor) := by
  intro h
  have hsurj : Surjective evenPart := fun y => ⟨interleave y 0,even_interleave _ _⟩
  have hall : evenPart '' (univ : Set Cantor) = univ := by
    rw [image_univ]
    exact range_eq_univ.2 hsurj
  have := cantor_uncountable
  change (evenPart '' (univ : Set Cantor)).Countable at h
  exact not_countable_univ (hall ▸ h)

theorem fiber_translation : TranslationInvariant FiberIdeal := by
  have aux : ∀ (x : Cantor) (A : Set Cantor), FiberIdeal A →
      FiberIdeal ((x+·) '' A) := by
    intro x A h
    unfold FiberIdeal at *
    simpa only [image_image, even_add] using h.image (evenPart x + ·)
  intro x A
  refine ⟨fun h => ?_,aux x A⟩
  simpa only [image_image,neg_add_cancel_left,image_id'] using aux (-x) _ h

theorem fiber_closed_generated : ClosedGenerated FiberIdeal := by
  intro A h
  obtain ⟨e,he⟩ := countable_iff_exists_subset_range.1 h
  let F : ℕ → Set Cantor := fun n => evenPart ⁻¹' {e n}
  refine ⟨F,fun n => ⟨isClosed_singleton.preimage even_cont,
    (countable_singleton (e n)).mono ?_⟩,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    exact hx
  · intro x hx
    obtain ⟨n,hn⟩ := he (mem_image_of_mem _ hx)
    exact mem_iUnion.2 ⟨n,hn.symm⟩

theorem horizontal_luzin : IsLuzin FiberIdeal Horizontal := by
  refine ⟨?_,?_⟩
  · intro hc
    have he : evenPart '' Horizontal = univ := by
      ext x
      constructor
      · intro _; trivial
      · intro _
        exact ⟨interleave x 0,odd_interleave _ _,even_interleave _ _⟩
    have := cantor_uncountable
    exact not_countable_univ (he ▸ hc.image evenPart)
  · intro S h
    have hinj : InjOn evenPart Horizontal := by
      intro x hx y hy he
      change oddPart x = 0 at hx
      change oddPart y = 0 at hy
      rw [← interleave_parts x, ← interleave_parts y,he,hx,hy]
    have himg : (evenPart '' (Horizontal ∩ S)).Countable :=
      h.mono (image_mono inter_subset_right)
    exact (mapsTo_image evenPart _).countable_of_injOn (hinj.mono inter_subset_left) himg

theorem vertical_small : FiberIdeal Vertical := by
  apply (countable_singleton (0 : Cantor)).mono
  rintro z ⟨x,hx,rfl⟩
  exact hx

theorem horizontal_vertical : Horizontal + Vertical = univ := by
  apply eq_univ_of_forall
  intro z
  refine Set.mem_add.2 ⟨interleave (evenPart z) 0,odd_interleave _ _,
    interleave 0 (oddPart z),even_interleave _ _,?_⟩
  rw [← interleave_parts (interleave (evenPart z) 0 + interleave 0 (oddPart z)),
    even_add,odd_add]
  simp

/-- The natural-ideal clause of Q5.9: a proper translation-invariant
sigma-ideal generated by closed fibers on the actual Cantor group. -/
theorem question59_natural :
    ∃ (I : Set Cantor → Prop) (X : Set Cantor),
      IsSigmaIdeal I ∧ ¬ I univ ∧ TranslationInvariant I ∧ ClosedGenerated I ∧
        IsLuzin I X ∧ ¬ InStar I X :=
  ⟨FiberIdeal,Horizontal,fiber_ideal,fiber_proper,fiber_translation,
    fiber_closed_generated,horizontal_luzin,fun h => h Vertical vertical_small horizontal_vertical⟩

example : PolishSpace BS := inferInstance
example : PolishSpace Cantor := by
  have h : ∀ _ : ℕ, PolishSpace (ZMod 2) := fun _ => inferInstance
  change PolishSpace (∀ _ : ℕ, ZMod 2)
  infer_instance

#print axioms compact_generated_star
#print axioms question59_compact
#print axioms question59_natural

end

end LuzinShiftability
