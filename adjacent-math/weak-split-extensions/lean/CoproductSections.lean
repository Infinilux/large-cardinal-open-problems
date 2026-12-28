import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Tactic

/-!
# Arbitrary coproducts of weak-split extensions

Ferrer–Hernández-Muñoz–Hernández-Paricio, arXiv:2606.08069v1,
Question 5.22 (published Question 1). The algebraic direct sum is
Mathlib's dependent finitely supported function type. We construct the
true topological Abelian group coproduct and prove its universal
property, not the topology induced from the product or box topology.

The neighbourhood basis allocates distinct natural-number slots to
the nonzero coordinates. For the sum of two points interleave the
slots, keeping the earlier slot when both use the same coordinate.
Nested half-neighbourhoods control those sums. This is a one-term-per-
coordinate version of the paper proof's first-slot construction.
-/

namespace WeakSplitCoproduct
open Set Filter Function DFinsupp
open scoped Topology Pointwise BigOperators Classical
noncomputable section
universe u v w
variable {ι : Type u}

section NeighbourhoodLemmas
variable {G : Type v} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- For any countable family of zero-neighbourhoods we can find a
decreasing sequence of zero-neighbourhoods whose doubled value lies
in the requested neighbourhood, and whose doubled next value lies
in the previous one. No countability of the group is imposed. -/
theorem nested_halves (D : ℕ → Set G) (hD : ∀ n, D n ∈ 𝓝 (0 : G)) :
    ∃ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (0 : G)) ∧
      (∀ n, U n + U n ⊆ D n) ∧
      (∀ n, U (n+1) + U (n+1) ⊆ U n) ∧ Antitone U := by
  let N := {S : Set G // S ∈ 𝓝 (0 : G)}
  have hhalf (S : N) : ∃ T : N, (T.1 + T.1 : Set G) ⊆ S.1 := by
    obtain ⟨T,hT,hs⟩ := exists_nhds_zero_half S.2
    exact ⟨⟨T,hT⟩,by rintro z ⟨x,hx,y,hy,rfl⟩; exact hs x hx y hy⟩
  let sh : N → N := fun S => (hhalf S).choose
  have hsh (S : N) : ((sh S).1+(sh S).1 : Set G) ⊆ S.1 := (hhalf S).choose_spec
  let T : ℕ → N := Nat.rec (sh ⟨D 0,hD 0⟩)
    (fun n T => sh ⟨D (n+1) ∩ T.1,inter_mem (hD (n+1)) T.2⟩)
  let U (n : ℕ) := (T n).1
  have hU (n : ℕ) : U n ∈ 𝓝 (0 : G) := (T n).2
  have hstep (n : ℕ) : U (n+1) + U (n+1) ⊆ D (n+1) ∩ U n :=
    hsh ⟨D (n+1) ∩ (T n).1,inter_mem (hD (n+1)) (T n).2⟩
  have hfirst (n : ℕ) : U n + U n ⊆ D n := by
    cases n with
    | zero => exact hsh ⟨D 0,hD 0⟩
    | succ n => exact (hstep n).trans inter_subset_left
  have hnest (n : ℕ) : U (n+1) + U (n+1) ⊆ U n := (hstep n).trans inter_subset_right
  have hant : Antitone U := by
    apply antitone_nat_of_succ_le
    intro n x hx
    have hz : (0 : G) ∈ U (n+1) := mem_of_mem_nhds (hU (n+1))
    exact hnest n ⟨x,hx,0,hz,add_zero x⟩
  exact ⟨U,hU,hfirst,hnest,hant⟩

omit [TopologicalSpace G] [IsTopologicalAddGroup G] in
/-- Finite sums with distinct slots, all no smaller than n, lie in
U_n+U_n. Proof is induction on a common bound for the slots. -/
theorem distinct_slot_sum_tail {J : Type w} (U : ℕ → Set G)
    (hz : ∀ n, (0 : G) ∈ U n)
    (hnest : ∀ n, U (n+1) + U (n+1) ⊆ U n)
    (e : J → ℕ) (a : J → G) (s : Finset J) (n k : ℕ)
    (hinj : Set.InjOn e (↑s : Set J))
    (hbound : ∀ j ∈ s, n ≤ e j ∧ e j < n+k)
    (ha : ∀ j ∈ s, a j ∈ U (e j)) :
    (∑ j ∈ s, a j) ∈ U n + U n := by
  induction k generalizing n s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => by
      have hb := hbound j hj
      omega)
    subst s
    simp only [Finset.sum_empty]
    exact ⟨0,hz n,0,hz n,zero_add 0⟩
  | succ k ih =>
    by_cases h : ∃ j ∈ s, e j = n
    · obtain ⟨j,hj,he⟩ := h
      have ht (r : J) (hr : r ∈ s.erase j) : n+1 ≤ e r ∧ e r < n+1+k := by
        have hr' := Finset.mem_of_mem_erase hr
        have hn' : e r ≠ n := by
          intro hne
          exact (Finset.ne_of_mem_erase hr) (hinj hr' hj (hne.trans he.symm))
        have hb := hbound r hr'
        omega
      have htail := ih (s.erase j) (n+1)
        (hinj.mono (fun _ hr => Finset.mem_of_mem_erase hr)) ht
        (fun r hr => ha r (Finset.mem_of_mem_erase hr))
      have ht' := hnest n htail
      have hah : a j ∈ U n := he ▸ ha j hj
      rw [← Finset.add_sum_erase _ _ hj]
      exact ⟨a j,hah,_,ht',rfl⟩
    · have ht (r : J) (hr : r ∈ s) : n+1 ≤ e r ∧ e r < n+1+k := by
        have hb := hbound r hr
        have hn' : e r ≠ n := fun he => h ⟨r,hr,he⟩
        omega
      have ht' := hnest n (ih s (n+1) hinj ht ha)
      exact ⟨_,ht',0,hz n,add_zero _⟩

omit [TopologicalSpace G] [IsTopologicalAddGroup G] in
theorem distinct_slot_sum_mem {J : Type w} (O : Set G) (U : ℕ → Set G)
    (hz : ∀ n, (0 : G) ∈ U n)
    (hnest : ∀ n, U (n+1) + U (n+1) ⊆ U n)
    (hO : U 0 + U 0 ⊆ O) (e : J → ℕ) (a : J → G) (s : Finset J)
    (hinj : Set.InjOn e (↑s : Set J))
    (ha : ∀ j ∈ s, a j ∈ U (e j)) : (∑ j ∈ s, a j) ∈ O := by
  apply hO
  apply distinct_slot_sum_tail U hz hnest e a s 0 (s.sup e + 1) hinj ?_ ha
  intro j hj
  have hle : e j ≤ s.sup e := Finset.le_sup hj
  omega

end NeighbourhoodLemmas

section SlotBasis
variable (A : ι → Type v) [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]

/-- Arbitrary choices of zero-neighbourhood at each coordinate and each
natural-number slot. -/
structure SlotFamily where
  U : ∀ i : ι, ℕ → Set (A i)
  mem_nhds : ∀ i n, U i n ∈ 𝓝 (0 : A i)

/-- The algebraic direct sum elements whose nonzero coordinates can be
assigned distinct slots in the given neighbourhood family. -/
def slotSet (D : SlotFamily A) : Set (Π₀ i, A i) :=
  {x | ∃ e : ι → ℕ, Set.InjOn e {i | x i ≠ 0} ∧
    ∀ i, x i ∈ D.U i (e i)}

theorem slotSet_zero (D : SlotFamily A) : 0 ∈ slotSet A D := by
  refine ⟨fun _ => 0,fun i hi => False.elim (hi (by simp)),?_⟩
  intro i
  simpa only [DFinsupp.zero_apply] using mem_of_mem_nhds (D.mem_nhds i 0)

theorem slotSet_mono {D E : SlotFamily A} (h : ∀ i n, D.U i n ⊆ E.U i n) :
    slotSet A D ⊆ slotSet A E := by
  rintro x ⟨e,he,hx⟩
  exact ⟨e,he,fun i => h i _ (hx i)⟩

theorem slotSet_single (D : SlotFamily A) {i : ι} {x : A i} (hx : x ∈ D.U i 0) :
    DFinsupp.single i x ∈ slotSet A D := by
  refine ⟨fun _ => 0,?_ ,?_⟩
  · intro j hj k hk _
    have hj' : j = i := by
      by_contra hn
      exact hj (DFinsupp.single_eq_of_ne hn)
    have hk' : k = i := by
      by_contra hn
      exact hk (DFinsupp.single_eq_of_ne hn)
    exact hj'.trans hk'.symm
  · intro j
    by_cases he : i = j
    · subst j
      simpa using hx
    · rw [DFinsupp.single_eq_of_ne (Ne.symm he)]
      exact mem_of_mem_nhds (D.mem_nhds j 0)

variable [∀ i, IsTopologicalAddGroup (A i)]

/-- The sum of two slot neighbourhoods can be controlled by one given
slot neighbourhood. The two injections are interleaved, and the
earlier assigned slot is used on overlap. -/
theorem slotSet_half (D : SlotFamily A) :
    ∃ E : SlotFamily A, slotSet A E + slotSet A E ⊆ slotSet A D := by
  choose U hU hhalf _hnest hanti using fun i => nested_halves (D.U i) (D.mem_nhds i)
  let E : SlotFamily A := ⟨fun i n => U i (2*n) ∩ U i (2*n+1),
    fun i n => inter_mem (hU i _) (hU i _)⟩
  refine ⟨E,?_⟩
  rintro z ⟨x,⟨e,he,hx⟩,y,⟨f,hf,hy⟩,rfl⟩
  let g (i : ι) : ℕ := if x i = 0 then 2*f i+1 else
    if y i = 0 then 2*e i else min (2*e i) (2*f i+1)
  have hg (i : ι) (hi : (x+y) i ≠ 0) :
      (x i ≠ 0 ∧ g i = 2*e i) ∨ (y i ≠ 0 ∧ g i = 2*f i+1) := by
    by_cases hxi : x i = 0
    · right
      refine ⟨?_,by simp [g,hxi]⟩
      intro hyi
      exact hi (by simp [DFinsupp.add_apply,hxi,hyi])
    · by_cases hyi : y i = 0
      · exact Or.inl ⟨hxi,by simp [g,hxi,hyi]⟩
      · by_cases hle : 2*e i ≤ 2*f i+1
        · exact Or.inl ⟨hxi,by simp [g,hxi,hyi,min_eq_left hle]⟩
        · exact Or.inr ⟨hyi,by simp [g,hxi,hyi,min_eq_right (Nat.le_of_not_ge hle)]⟩
  refine ⟨g,?_ ,?_⟩
  · intro i hi j hj hij
    rcases hg i hi with ⟨hxi,hgi⟩|⟨hyi,hgi⟩ <;>
      rcases hg j hj with ⟨hxj,hgj⟩|⟨hyj,hgj⟩
    · exact he hxi hxj (by omega)
    · omega
    · omega
    · exact hf hyi hyj (by omega)
  · intro i
    have hz (n : ℕ) : (0 : A i) ∈ U i n := mem_of_mem_nhds (hU i n)
    have hxi : x i ∈ U i (2*e i) := (hx i).1
    have hyi : y i ∈ U i (2*f i+1) := (hy i).2
    have hmem : x i + y i ∈ U i (g i) + U i (g i) := by
      refine ⟨x i,?_,y i,?_,rfl⟩
      · by_cases h : x i = 0
        · rw [h]
          exact hz _
        · apply hanti i ?_ hxi
          by_cases h' : y i = 0 <;> simp [g,h,h']
      · by_cases h : y i = 0
        · rw [h]
          exact hz _
        · apply hanti i ?_ hyi
          by_cases h' : x i = 0 <;> simp [g,h,h']
    exact hhalf i _ hmem

theorem slotSet_neg_half (D : SlotFamily A) :
    ∃ E : SlotFamily A, slotSet A E ⊆ (fun x => -x) ⁻¹' slotSet A D := by
  let E : SlotFamily A := ⟨fun i n => (fun x : A i => -x) ⁻¹' D.U i n,
    fun i n => (continuous_neg.continuousAt (x:=0)).tendsto (by simpa using D.mem_nhds i n)⟩
  refine ⟨E,?_⟩
  rintro x ⟨e,he,hx⟩
  refine ⟨e,?_ ,?_⟩
  · intro i hi j hj hh
    exact he (fun h => hi (by simp [h])) (fun h => hj (by simp [h])) hh
  · intro i
    exact hx i

/-- Actual additive group filter basis. -/
@[instance_reducible]
def slotFilterBasis : AddGroupFilterBasis (Π₀ i, A i) :=
  addGroupFilterBasisOfComm (Set.range (slotSet A))
    ⟨_,⟨⟨fun _ _ => Set.univ,fun _ _ => univ_mem⟩,rfl⟩⟩
    (by
      rintro _ _ ⟨D,rfl⟩ ⟨E,rfl⟩
      let F : SlotFamily A := ⟨fun i n => D.U i n ∩ E.U i n,
        fun i n => inter_mem (D.mem_nhds i n) (E.mem_nhds i n)⟩
      exact ⟨slotSet A F,⟨F,rfl⟩,Set.subset_inter (slotSet_mono A fun _ _ => inter_subset_left)
        (slotSet_mono A fun _ _ => inter_subset_right)⟩)
    (by rintro _ ⟨D,rfl⟩; exact slotSet_zero A D)
    (by rintro _ ⟨D,rfl⟩; obtain ⟨E,hE⟩ := slotSet_half A D; exact ⟨_,⟨E,rfl⟩,hE⟩)
    (by rintro _ ⟨D,rfl⟩; obtain ⟨E,hE⟩ := slotSet_neg_half A D; exact ⟨_,⟨E,rfl⟩,hE⟩)

/-- The coproduct topology, whose universal property is proved below. -/
def coproductTopology : AddGroupTopology (Π₀ i, A i) :=
  ⟨(slotFilterBasis A).topology, (slotFilterBasis A).isTopologicalAddGroup⟩

theorem coproduct_nhds_zero_iff (S : Set (Π₀ i, A i)) :
    S ∈ @nhds _ (coproductTopology A).toTopologicalSpace 0 ↔
      ∃ D : SlotFamily A, slotSet A D ⊆ S := by
  change S ∈ @nhds _ (slotFilterBasis A).topology 0 ↔ _
  rw [(slotFilterBasis A).nhds_zero_hasBasis.mem_iff]
  exact ⟨by rintro ⟨_,⟨D,rfl⟩,hD⟩; exact ⟨D,hD⟩,
    by rintro ⟨D,hD⟩; exact ⟨_,⟨D,rfl⟩,hD⟩⟩

theorem continuous_single (i : ι) :
    @Continuous (A i) (Π₀ i, A i) (inferInstance : TopologicalSpace (A i))
      (coproductTopology A).toTopologicalSpace (DFinsupp.single i) := by
  let _ : TopologicalSpace (Π₀ i, A i) := (coproductTopology A).toTopologicalSpace
  let _ : IsTopologicalAddGroup (Π₀ i, A i) := (coproductTopology A).toIsTopologicalAddGroup
  apply continuous_of_tendsto_nhds_zero (DFinsupp.singleAddHom A i)
  intro S hS
  obtain ⟨D,hD⟩ := (coproduct_nhds_zero_iff A S).mp hS
  change (DFinsupp.single i) ⁻¹' S ∈ 𝓝 (0 : A i)
  exact mem_of_superset (D.mem_nhds i 0) (fun x hx => hD (slotSet_single A D hx))

/-- Universal continuity test for additive homomorphisms from the
coproduct into any topological Abelian group. -/
theorem continuous_coproduct_hom_iff {G : Type w}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : (Π₀ i, A i) →+ G) :
    @Continuous _ _ (coproductTopology A).toTopologicalSpace
      (inferInstance : TopologicalSpace G) h ↔
        ∀ i, Continuous (fun x : A i => h (DFinsupp.single i x)) := by
  let _ : TopologicalSpace (Π₀ i, A i) := (coproductTopology A).toTopologicalSpace
  let _ : IsTopologicalAddGroup (Π₀ i, A i) := (coproductTopology A).toIsTopologicalAddGroup
  constructor
  · intro hh i
    exact hh.comp (continuous_single A i)
  · intro hh
    apply continuous_of_tendsto_nhds_zero h
    intro O hO
    obtain ⟨U,hU,hhalf,hnest,_⟩ := nested_halves (fun _ => O) (fun _ => hO)
    let D : SlotFamily A := ⟨fun i n => (fun x : A i => h (DFinsupp.single i x)) ⁻¹' U n,
      fun i n => ((hh i).continuousAt (x:=0)).tendsto (by simpa using hU n)⟩
    change h ⁻¹' O ∈ 𝓝 (0 : Π₀ i, A i)
    apply (coproduct_nhds_zero_iff A _).mpr
    refine ⟨D,?_⟩
    rintro x ⟨e,he,hx⟩
    have hinj : Set.InjOn e (↑x.support : Set ι) := he.mono (fun i hi => DFinsupp.mem_support_iff.mp hi)
    have hs : (∑ i ∈ x.support, DFinsupp.single i (x i)) = x := DFinsupp.sum_single
    have hsum : (∑ i ∈ x.support, h (DFinsupp.single i (x i))) = h x := by rw [← map_sum,hs]
    change h x ∈ O
    rw [← hsum]
    exact distinct_slot_sum_mem O U (fun n => mem_of_mem_nhds (hU n)) hnest
      (hhalf 0) e (fun i => h (DFinsupp.single i (x i))) x.support hinj (fun i _ => hx i)

/-- The true category-theoretic coproduct universal property, including
existence, continuity and uniqueness of the induced additive hom. -/
theorem coproduct_universal {G : Type w}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (f : ∀ i, A i →+ G) (hf : ∀ i, Continuous (f i)) :
    ∃! h : (Π₀ i, A i) →+ G, 
      @Continuous _ _ (coproductTopology A).toTopologicalSpace (inferInstance : TopologicalSpace G) h ∧
      ∀ i x, h (DFinsupp.single i x) = f i x := by
  let h := DFinsupp.liftAddHom f
  have hh (i : ι) (x : A i) : h (DFinsupp.single i x) = f i x :=
    DFinsupp.liftAddHom_apply_single f i x
  refine ⟨h,⟨(continuous_coproduct_hom_iff A h).mpr ?_,hh⟩,?_⟩
  · intro i
    simpa only [hh] using hf i
  · intro h' hh'
    exact DFinsupp.addHom_ext (fun i x => (hh'.2 i x).trans (hh i x).symm)

/-- No finer compatible group topology exists: any group topology
making all coordinate inclusions continuous is no finer than ours. -/
theorem coproduct_topology_finest (T : AddGroupTopology (Π₀ i, A i))
    (hT : ∀ i,
      @Continuous (A i) (Π₀ i, A i) (inferInstance : TopologicalSpace (A i))
        T.toTopologicalSpace (DFinsupp.single i)) :
    coproductTopology A ≤ T := by
  let _ : TopologicalSpace (Π₀ i, A i) := T.toTopologicalSpace
  let _ : IsTopologicalAddGroup (Π₀ i, A i) := T.toIsTopologicalAddGroup
  have hc := (continuous_coproduct_hom_iff A (AddMonoidHom.id (Π₀ i, A i))).mpr hT
  exact AddGroupTopology.toTopologicalSpace_le.mp (continuous_id_iff_le.mp hc)

/-- Explicit equality with the usual finest compatible group topology
definition, given by an infimum in the lattice ordered by reverse
inclusion of open sets. -/
theorem coproduct_topology_eq_sInf :
    coproductTopology A = sInf {T : AddGroupTopology (Π₀ i, A i) |
      ∀ i, @Continuous (A i) (Π₀ i, A i) (inferInstance : TopologicalSpace (A i))
        T.toTopologicalSpace (DFinsupp.single i)} := by
  exact le_antisymm (le_sInf (fun T h => coproduct_topology_finest A T h))
    (sInf_le (fun i => continuous_single A i))

#print axioms coproduct_universal
#print axioms coproduct_topology_eq_sInf

#print axioms nested_halves
#print axioms distinct_slot_sum_mem
#print axioms slotSet_half
#print axioms coproductTopology
#print axioms continuous_single
end SlotBasis

section PointedMaps
variable (A : ι → Type v) (B : ι → Type w)
  [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalAddGroup (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalAddGroup (B i)]

/-- Preservation of continuity at zero for arbitrary pointed maps, not
just homomorphisms. A slot injection for the input restricts to an
injection on the (possibly smaller) support of its image. -/
theorem tendsto_coproduct_pointed_zero (f : ∀ i, A i → B i)
    (h0 : ∀ i, f i 0 = 0) (hf : ∀ i, Tendsto (f i) (𝓝 0) (𝓝 0)) :
    Tendsto (DFinsupp.mapRange f h0)
      (@nhds _ (coproductTopology A).toTopologicalSpace 0)
      (@nhds _ (coproductTopology B).toTopologicalSpace 0) := by
  intro O hO
  obtain ⟨D,hD⟩ := (coproduct_nhds_zero_iff B O).mp hO
  let E : SlotFamily A := ⟨fun i n => (f i) ⁻¹' D.U i n,fun i n => hf i (D.mem_nhds i n)⟩
  apply (coproduct_nhds_zero_iff A _).mpr
  refine ⟨E,?_⟩
  rintro x ⟨e,he,hx⟩
  apply hD
  refine ⟨e,?_ ,?_⟩
  · intro i hi j hj hij
    apply he _ _ hij
    · intro h
      exact hi (by simp [DFinsupp.mapRange_apply,h,h0])
    · intro h
      exact hj (by simp [DFinsupp.mapRange_apply,h,h0])
  · intro i
    exact hx i

/-- KEY THEOREM: arbitrary coordinatewise continuous pointed maps lift
to a continuous map of genuine topological-Abelian-group coproducts.
No additivity is assumed for the component maps. -/
theorem continuous_coproduct_pointed (f : ∀ i, A i → B i)
    (h0 : ∀ i, f i 0 = 0) (hf : ∀ i, Continuous (f i)) :
    @Continuous _ _ (coproductTopology A).toTopologicalSpace
      (coproductTopology B).toTopologicalSpace (DFinsupp.mapRange f h0) := by
  let _ : TopologicalSpace (Π₀ i, A i) := (coproductTopology A).toTopologicalSpace
  let _ : IsTopologicalAddGroup (Π₀ i, A i) := (coproductTopology A).toIsTopologicalAddGroup
  let _ : TopologicalSpace (Π₀ i, B i) := (coproductTopology B).toTopologicalSpace
  let _ : IsTopologicalAddGroup (Π₀ i, B i) := (coproductTopology B).toIsTopologicalAddGroup
  let F := DFinsupp.mapRange f h0
  apply continuous_iff_continuousAt.mpr
  intro a
  let g (i : ι) (x : A i) : B i := f i (a i + x) - f i (a i)
  have hg0 (i : ι) : g i 0 = 0 := by simp [g]
  have hg (i : ι) : Continuous (g i) :=
    ((hf i).comp (continuous_const.add continuous_id)).sub continuous_const
  let G := DFinsupp.mapRange g hg0
  have ht : Tendsto G (𝓝 0) (𝓝 0) := tendsto_coproduct_pointed_zero A B g hg0
    (fun i => by simpa only [hg0 i] using ((hg i).continuousAt (x:=0)).tendsto)
  change Tendsto F (𝓝 a) (𝓝 (F a))
  rw [← map_add_left_nhds_zero a,Filter.tendsto_map'_iff]
  have heq : (fun t => F (a+t)) = fun t => F a + G t := by
    funext t
    apply DFinsupp.ext
    intro i
    change f i (a i + t i) = f i (a i) + (f i (a i+t i) - f i (a i))
    abel
  change Tendsto (fun t => F (a+t)) (𝓝 0) (𝓝 (F a))
  rw [heq]
  simpa only [add_zero] using ht.const_add (F a)

#print axioms continuous_coproduct_pointed
end PointedMaps

section Extension
variable {B X A : Type*}
  [AddCommGroup B] [AddCommGroup X] [AddCommGroup A]
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace A]

/-- Definitions 2.2 and 2.5 of the source. A kernel in TA is an
algebraically exact kernel equipped with the induced topology; a quotient
map is exactly Mathlib's IsQuotientMap. The section is a continuous
pointed function, not required to be a homomorphism. -/
def WeakSplit (j : B →+ X) (p : X →+ A) : Prop :=
  Topology.IsEmbedding j ∧ Topology.IsQuotientMap p ∧
    (∀ x : X, p x = 0 ↔ ∃ b : B, j b = x) ∧
    ∃ s : A → X, Continuous s ∧ s 0 = 0 ∧ Function.RightInverse s p

omit [TopologicalSpace A] in
/-- The explicit embedding/exactness condition is exactly that B be
isomorphic, as a topological Abelian group, to the canonical kernel
subgroup of p, with j the subgroup inclusion after that isomorphism. -/
theorem kernel_condition_iff_topological_kernel (j : B →+ X) (p : X →+ A) :
    (Topology.IsEmbedding j ∧ (∀ x : X, p x = 0 ↔ ∃ b : B, j b = x)) ↔
      ∃ e : B ≃+ p.ker, Continuous e ∧ Continuous e.symm ∧
        ∀ b : B, ((e b : p.ker) : X) = j b := by
  constructor
  · rintro ⟨hj,hex⟩
    have hjker (b : B) : j b ∈ p.ker := (hex _).mpr ⟨b,rfl⟩
    let J := j.codRestrict p.ker hjker
    have hJ : Function.Bijective J := by
      constructor
      · intro b c he
        exact hj.injective (congrArg Subtype.val he)
      · intro x
        obtain ⟨b,hb⟩ := (hex x.1).mp x.2
        exact ⟨b,Subtype.ext hb⟩
    let e := AddEquiv.ofBijective J hJ
    have he (b : B) : ((e b : p.ker) : X) = j b := rfl
    have hec : Continuous e := hj.continuous.subtype_mk hjker
    have hinv : Continuous e.symm := hj.isInducing.continuous_iff.mpr <| by
      have heq : (j : B → X) ∘ e.symm = (Subtype.val : p.ker → X) := by
        funext x
        change j (e.symm x) = x.1
        rw [← he,e.apply_symm_apply]
      rw [heq]
      exact continuous_subtype_val
    exact ⟨e,hec,hinv,he⟩
  · rintro ⟨e,hc,hinv,he⟩
    have hleft : Function.LeftInverse e.symm e := e.symm_apply_apply
    have hE : Topology.IsEmbedding e := hleft.isEmbedding hinv hc
    have heq : (j : B → X) = (Subtype.val : p.ker → X) ∘ e := funext (fun b => (he b).symm)
    have hJ : Topology.IsEmbedding j := heq.symm ▸ Topology.IsEmbedding.subtypeVal.comp hE
    refine ⟨hJ,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := e.surjective ⟨x,hx⟩
      exact ⟨b,(he b).symm.trans (congrArg Subtype.val hb)⟩
    · rintro ⟨b,rfl⟩
      rw [← he]
      exact (e b).2

omit [TopologicalSpace A] in
/-- In particular the kernel has its categorical universal property
among actual continuous additive homomorphisms. -/
theorem kernel_universal {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    (j : B →+ X) (p : X →+ A) (hj : Topology.IsEmbedding j)
    (hex : ∀ x : X, p x = 0 ↔ ∃ b : B, j b = x)
    (f : Y →+ X) (hf : Continuous f) (hzero : ∀ y, p (f y) = 0) :
    ∃! g : Y →+ B, Continuous g ∧ ∀ y, j (g y) = f y := by
  choose g hg using fun y => (hex (f y)).mp (hzero y)
  have h0 : g 0 = 0 := hj.injective (by rw [hg,map_zero,map_zero])
  have hadd (x y : Y) : g (x+y) = g x + g y :=
    hj.injective (by rw [hg,map_add,map_add,hg,hg])
  let G : Y →+ B := {toFun := g, map_zero' := h0, map_add' := hadd}
  have hGc : Continuous G := hj.isInducing.continuous_iff.mpr <| by
    have he : (j : B → X) ∘ G = f := funext hg
    rw [he]
    exact hf
  exact ⟨G,⟨hGc,hg⟩,fun H hH => AddMonoidHom.ext (fun y => hj.injective ((hH.2 y).trans (hg y).symm))⟩

#print axioms kernel_condition_iff_topological_kernel
#print axioms kernel_universal

variable [IsTopologicalAddGroup B] [IsTopologicalAddGroup X] [IsTopologicalAddGroup A]

omit [IsTopologicalAddGroup B] [IsTopologicalAddGroup A] in
/-- The canonical continuous pointed retraction associated with a weak
section, retaining the identity used to prove algebraic exactness. -/
theorem section_retraction (j : B →+ X) (p : X →+ A)
    (hj : Topology.IsEmbedding j) (hp : Continuous p)
    (hex : ∀ x : X, p x = 0 ↔ ∃ b : B, j b = x)
    (s : A → X) (hs : Continuous s) (h0 : s 0 = 0)
    (hsec : Function.RightInverse s p) :
    ∃ r : X → B, Continuous r ∧ r 0 = 0 ∧ Function.LeftInverse r j ∧
      ∀ x, j (r x) = x - s (p x) := by
  have hr (x : X) : ∃ b, j b = x - s (p x) := (hex _).mp
    (by rw [map_sub,hsec]; exact sub_self _)
  choose r hr using hr
  have hrc : Continuous r := hj.isInducing.continuous_iff.mpr <| by
    have he : (j : B → X) ∘ r = fun x => x - s (p x) := funext hr
    rw [he]
    exact continuous_id.sub (hs.comp hp)
  have hr0 : r 0 = 0 := hj.injective (by rw [hr,map_zero,h0,sub_zero,map_zero])
  have hleft : Function.LeftInverse r j := by
    intro b
    have hpj : p (j b) = 0 := (hex _).mpr ⟨b,rfl⟩
    exact hj.injective (by rw [hr,hpj,h0,sub_zero])
  exact ⟨r,hrc,hr0,hleft,hr⟩

omit [IsTopologicalAddGroup B] in
/-- A continuous pointed section of an additive hom makes it an open map.
For x in O the translated section a ↦ x+s(a-p(x)) takes p(x) into O
and is a local section at every a. No openness hypothesis on p is used. -/
theorem section_implies_open (p : X →+ A) (s : A → X) (hs : Continuous s)
    (h0 : s 0 = 0) (hsec : Function.RightInverse s p) : IsOpenMap p := by
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x,hx,rfl⟩
  let g (a : A) : X := x + s (a - p x)
  have hgc : Continuous g :=
    continuous_const.add (hs.comp (continuous_id.sub continuous_const))
  have hg0 : g (p x) = x := by simp [g,h0]
  have hopen : IsOpen (g ⁻¹' O) := hO.preimage hgc
  have hmem : p x ∈ g ⁻¹' O := by
    change g (p x) ∈ O
    rwa [hg0]
  refine mem_of_superset (hopen.mem_nhds hmem) ?_
  intro a ha
  refine ⟨g a,ha,?_⟩
  change p (x+s (a-p x)) = a
  rw [map_add,hsec]
  abel

#print axioms section_retraction
#print axioms section_implies_open
end Extension

section CoproductExtension
universe z
variable (B : ι → Type v) (X : ι → Type w) (A : ι → Type z)
  [∀ i, AddCommGroup (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalAddGroup (B i)]
  [∀ i, AddCommGroup (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
  [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalAddGroup (A i)]

/-- Local instance only, explicitly selecting the proven coproduct
topology on direct sums rather than the product topology. -/
local instance sumTopologicalSpace (C : ι → Type*) [∀ i, AddCommGroup (C i)]
    [∀ i, TopologicalSpace (C i)] [∀ i, IsTopologicalAddGroup (C i)] :
    TopologicalSpace (Π₀ i, C i) := (coproductTopology C).toTopologicalSpace

local instance sumTopologicalAddGroup (C : ι → Type*) [∀ i, AddCommGroup (C i)]
    [∀ i, TopologicalSpace (C i)] [∀ i, IsTopologicalAddGroup (C i)] :
    IsTopologicalAddGroup (Π₀ i, C i) := (coproductTopology C).toIsTopologicalAddGroup

theorem continuous_coproduct_map (j : ∀ i, B i →+ X i) (hj : ∀ i, Continuous (j i)) :
    Continuous (DFinsupp.mapRange.addMonoidHom j) :=
  continuous_coproduct_pointed B X (fun i => j i) (fun i => map_zero (j i)) hj

/-- Exact affirmative answer to Question 5.22: arbitrary families of
weak-split extensions give a weak-split extension on the coproducts.
The input and output are actual TA extensions with the respective
topologies, and the homomorphisms are precisely coordinatewise maps. -/
theorem coproduct_weak_split (j : ∀ i, B i →+ X i) (p : ∀ i, X i →+ A i)
    (h : ∀ i, WeakSplit (j i) (p i)) :
    WeakSplit (DFinsupp.mapRange.addMonoidHom j) (DFinsupp.mapRange.addMonoidHom p) := by
  choose s hs h0 hsec using fun i => (h i).2.2.2
  have hj (i : ι) : Topology.IsEmbedding (j i) := (h i).1
  have hp (i : ι) : Topology.IsQuotientMap (p i) := (h i).2.1
  have hex (i : ι) : ∀ x, p i x = 0 ↔ ∃ b, j i b = x := (h i).2.2.1
  choose r hr hr0 hrleft hreq using fun i =>
    section_retraction (j i) (p i) (hj i) (hp i).continuous (hex i) (s i) (hs i) (h0 i) (hsec i)
  let J := DFinsupp.mapRange.addMonoidHom j
  let P := DFinsupp.mapRange.addMonoidHom p
  let S := DFinsupp.mapRange s h0
  let R := DFinsupp.mapRange r hr0
  have hJ : Continuous J := continuous_coproduct_map B X j (fun i => (hj i).continuous)
  have hP : Continuous P := continuous_coproduct_map X A p (fun i => (hp i).continuous)
  have hS : Continuous S := continuous_coproduct_pointed A X s h0 hs
  have hR : Continuous R := continuous_coproduct_pointed X B r hr0 hr
  have hS0 : S 0 = 0 := DFinsupp.mapRange_zero s h0
  have hPS : Function.RightInverse S P := by
    intro a
    apply DFinsupp.ext
    intro i
    exact hsec i (a i)
  have hRJ : Function.LeftInverse R J := by
    intro b
    apply DFinsupp.ext
    intro i
    exact hrleft i (b i)
  have hker (x : Π₀ i, X i) : P x = 0 ↔ ∃ b, J b = x := by
    constructor
    · intro hp0
      refine ⟨R x,?_⟩
      apply DFinsupp.ext
      intro i
      change j i (r i (x i)) = x i
      have hpi : p i (x i) = 0 := congrArg (fun t : Π₀ i, A i => t i) hp0
      rw [hreq i,hpi,h0 i,sub_zero]
    · rintro ⟨b,rfl⟩
      apply DFinsupp.ext
      intro i
      exact (hex i (j i (b i))).mpr ⟨b i,rfl⟩
  have hOpen : IsOpenMap P := section_implies_open P S hS hS0 hPS
  have hquot : Topology.IsQuotientMap P := hOpen.isQuotientMap hP hPS.surjective
  exact ⟨hRJ.isEmbedding hR hJ,hquot,hker,S,hS,hS0,hPS⟩

/-- In particular the induced projection is an open surjection, as
required equivalently by Definition 2.2. -/
theorem coproduct_weak_split_open (j : ∀ i, B i →+ X i) (p : ∀ i, X i →+ A i)
    (h : ∀ i, WeakSplit (j i) (p i)) :
    IsOpenMap (DFinsupp.mapRange.addMonoidHom p) ∧
      Function.Surjective (DFinsupp.mapRange.addMonoidHom p) := by
  have hc := coproduct_weak_split B X A j p h
  obtain ⟨s,hs,h0,hsec⟩ := hc.2.2.2
  exact ⟨section_implies_open _ s hs h0 hsec,hsec.surjective⟩

#print axioms coproduct_weak_split
#print axioms coproduct_weak_split_open
end CoproductExtension

end
end WeakSplitCoproduct
