import CharacterBlocks

open Set
open scoped BigOperators Classical
namespace CompactIdealCounterexample
noncomputable section

/-- Cover cost divided by block dimension tends to zero; replacing real
limits by all reciprocal-natural thresholds gives exactly the same ideal. -/
def Small (S : Set Index) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∃ w : Finset (V k), (m+1)*w.card ≤ k+1 ∧ Covers S k w

theorem small_subset {S T : Set Index} (h : S ⊆ T) (ht : Small T) : Small S := by
  intro m
  obtain ⟨N,hN⟩ := ht m
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨w,hw,hc⟩ := hN k hk
  exact ⟨w,hw,covers_mono h hc⟩

theorem small_union {S T : Set Index} (hS : Small S) (hT : Small T) : Small (S ∪ T) := by
  intro m
  obtain ⟨N,hN⟩ := hS (2*m+1)
  obtain ⟨M,hM⟩ := hT (2*m+1)
  refine ⟨max N M,fun k hk => ?_⟩
  obtain ⟨w,hw,hcw⟩ := hN k ((le_max_left N M).trans hk)
  obtain ⟨z,hz,hcz⟩ := hM k ((le_max_right N M).trans hk)
  refine ⟨w ∪ z, ?_, covers_union hcw hcz⟩
  apply le_trans (Nat.mul_le_mul_left _ (Finset.card_union_le w z))
  have hw' : 2*((m+1)*w.card) ≤ k+1 := by
    convert hw using 1; ring
  have hz' : 2*((m+1)*z.card) ≤ k+1 := by
    convert hz using 1; ring
  rw [Nat.mul_add]
  omega

theorem small_finite {S : Set Index} (h : S.Finite) : Small S := by
  obtain ⟨N,hN⟩ := (h.image Sigma.fst).exists_le
  intro m
  refine ⟨N+1,fun k hk => ⟨∅,by simp,?_⟩⟩
  intro f hf
  exact (not_le_of_gt (by omega : N < k) (hN k ⟨⟨k,f⟩,hf,rfl⟩)).elim

theorem not_small_univ : ¬Small (Set.univ : Set Index) := by
  intro h
  obtain ⟨N,hN⟩ := h 1
  obtain ⟨w,hw,hc⟩ := hN N le_rfl
  have hl := covers_all_lower hc
  omega

theorem finite_initial_blocks (n : ℕ) : {j : Index | j.1 < n}.Finite := by
  apply Set.Finite.of_finite_fibers Sigma.fst
  · exact (Set.finite_lt_nat n).subset (fun _ hx => by obtain ⟨j,hj,rfl⟩ := hx; exact hj)
  · intro k _
    apply (Set.finite_range (fun f : B k => (⟨k,f⟩ : Index))).subset
    rintro ⟨l,f⟩ ⟨_,hl⟩
    change l = k at hl
    subst l
    exact ⟨f,rfl⟩

theorem small_bad_set (x : G) (ε : ℝ) (hε : 0 < ε) : Small {j | ε ≤ ‖character j x‖} := by
  intro m
  refine ⟨m, fun k hk => ⟨{x k},?_,bad_at_point_covered x ε hε k⟩⟩
  simpa using Nat.succ_le_succ hk

/-- Direct P-ideal diagonalization. At a sufficiently late block, add all
of the first n sets with each cost at most 1/(n+1)^2. The union has
normalized cost at most 1/(n+1), and the number n tends to infinity. -/
theorem small_p_ideal (S : ℕ → Set Index) (hS : ∀ i, Small (S i)) :
    ∃ T : Set Index, Small T ∧ ∀ i, (S i \ T).Finite := by
  have hcut (n : ℕ) : ∃ N : ℕ, n ≤ N ∧ ∀ k ≥ N, ∀ i < n,
      ∃ w : Finset (V k), (n+1)^2*w.card ≤ k+1 ∧ Covers (S i) k w := by
    have hi (i : ℕ) : ∃ N : ℕ, ∀ k ≥ N,
        ∃ w : Finset (V k), (n+1)^2*w.card ≤ k+1 ∧ Covers (S i) k w := by
      obtain ⟨N,hN⟩ := hS i ((n+1)^2-1)
      have hpos : 0 < (n+1)^2 := by positivity
      have he : (n+1)^2-1+1 = (n+1)^2 := by omega
      simpa only [he] using Exists.intro N hN
    let N := max n ((Finset.range n).sup (fun i => (hi i).choose))
    refine ⟨N,le_max_left _ _,?_⟩
    intro k hk i hil
    have hle := (Finset.le_sup (f := fun i => (hi i).choose) (Finset.mem_range.mpr hil)).trans
      ((le_max_right n _).trans hk)
    exact (hi i).choose_spec k hle
  choose cut hcut_ge hcover using hcut
  let eligible (k : ℕ) : Finset ℕ := (Finset.range (k+1)).filter (fun n => cut n ≤ k)
  let active (k : ℕ) : ℕ := (eligible k).sup id
  have active_ok (k : ℕ) (hn : 0 < active k) : cut (active k) ≤ k := by
    let P : Set ℕ := {n | n=0 ∨ cut n ≤ k}
    have hclosed : ∀ x ∈ P, ∀ y ∈ P, x ⊔ y ∈ P := by
      intro x hx y hy
      rcases le_total x y with hl | hl
      · simpa only [sup_eq_right.mpr hl] using hy
      · simpa only [sup_eq_left.mpr hl] using hx
    have h : active k ∈ P := Finset.sup_mem P (Or.inl rfl) hclosed (eligible k) id
      (fun n hn => Or.inr (Finset.mem_filter.mp hn).2)
    rcases h with he | he
    · omega
    · exact he
  have active_ge (m k : ℕ) (hk : cut m ≤ k) : m ≤ active k := by
    have hm : m ≤ k := (hcut_ge m).trans hk
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk⟩)
  let T : Set Index := {j | ∃ i < active j.1, j ∈ S i}
  refine ⟨T,?_,?_⟩
  · intro m
    refine ⟨cut (m+1),fun k hk => ?_⟩
    let n := active k
    have hn : m+1 ≤ n := active_ge (m+1) k hk
    have hnk : cut n ≤ k := active_ok k (by omega)
    have hh (i : ℕ) (hi : i < n) := hcover n k hnk i hi
    let w (i : ℕ) : Finset (V k) := if hi : i < n then (hh i hi).choose else ∅
    have hw (i : ℕ) (hi : i < n) : (n+1)^2*(w i).card ≤ k+1 ∧ Covers (S i) k (w i) := by
      simpa only [w,hi,↓reduceDIte] using (hh i hi).choose_spec
    let u := (Finset.range n).biUnion w
    refine ⟨u,?_,?_⟩
    · have hsum : (n+1)^2 * (∑ i ∈ Finset.range n, (w i).card) ≤ n*(k+1) := by
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ i ∈ Finset.range n, (k+1) := Finset.sum_le_sum (fun i hi => (hw i (Finset.mem_range.mp hi)).1)
          _ = n*(k+1) := by simp
      have hsum' : (n+1) * ((n+1) * (∑ i ∈ Finset.range n, (w i).card)) ≤ (n+1)*(k+1) := by
        rw [← Nat.mul_assoc,← pow_two]
        exact hsum.trans (Nat.mul_le_mul_right _ (by omega))
      have hsmall := Nat.le_of_mul_le_mul_left hsum' (by omega : 0<n+1)
      calc
        (m+1)*u.card ≤ (n+1)*(∑ i ∈ Finset.range n, (w i).card) :=
          Nat.mul_le_mul (by omega) Finset.card_biUnion_le
        _ ≤ k+1 := hsmall
    · have hc := covers_iUnion_finset (Finset.range n) S w
        (fun i hi => (hw i (Finset.mem_range.mp hi)).2)
      intro f hf
      change ∃ i < n, (⟨k,f⟩ : Index) ∈ S i at hf
      obtain ⟨i,hi,hf⟩ := hf
      exact hc f (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi,hf⟩⟩)
  · intro i
    apply (finite_initial_blocks (cut (i+1))).subset
    intro j hj
    by_contra hn
    have hi : i+1 ≤ active j.1 := active_ge (i+1) j.1 (by simpa only [Set.mem_ofPred_eq, not_lt] using hn)
    exact hj.2 ⟨i,by omega,hj.1⟩

#print axioms small_union
#print axioms not_small_univ
#print axioms small_p_ideal
end
end CompactIdealCounterexample
