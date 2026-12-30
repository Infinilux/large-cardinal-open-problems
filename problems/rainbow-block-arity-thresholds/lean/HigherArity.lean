import ComplementColoring
import LowerArity

/-! Every infinite supported subset contains infinitely many full blocks
outside its support. Consequently the explicit empty-supported
complement coloring defeats every such subset at every arity at least r.
-/
namespace RainbowBlocks
open scoped Classical
variable {k r m n : ℕ}

def FullBlocks (Y : Set (Atom k)) (E : Finset ℕ) : Set ℕ :=
  {i | i∉E ∧ (↑(block (k:=k) i) : Set (Atom k))⊆Y}

lemma full_of_member (Y : Set (Atom k)) (E : Finset ℕ)
    (hS : ∀ g : BlockPerm k,fixes E g → ∀ x,g.val x∈Y ↔ x∈Y)
    {x : Atom k} (hx : x∈Y) (he : x.1∉E) :
    x.1∈FullBlocks Y E := by
  refine ⟨he,?_⟩
  intro y hy
  have eq : x.1=y.1 := ((mem_block y x.1).mp hy).symm
  let g := localSwap x y eq
  have h := (hS g (localSwap_fixes E x y eq he) x).mpr hx
  have eg : g.val x=y := Equiv.swap_apply_left _ _
  rwa [eg] at h

theorem infinitely_many_full_blocks (Y : Set (Atom k)) (E : Finset ℕ)
    (hS : ∀ g : BlockPerm k,fixes E g → ∀ x,g.val x∈Y ↔ x∈Y)
    (hY : Y.Infinite) : (FullBlocks Y E).Infinite := by
  classical
  intro hf
  let F := E ∪ hf.toFinset
  have h : Y⊆↑(F.biUnion (block (k:=k))) := by
    intro x hx
    have hxF : x.1∈F := by
      by_cases he : x.1∈E
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (hf.mem_toFinset.mpr (full_of_member Y E hS hx he))
    exact Finset.mem_biUnion.mpr ⟨x.1,hxF,(mem_block x x.1).mpr rfl⟩
  exact hY ((F.biUnion (block (k:=k))).finite_toSet.subset h)

/-- Construct an ordinary finite set with exactly one r-point block
slice and all other occupied slices singletons, wholly in Y. -/
theorem qualifying_subset_exists (hr : 2≤r) (hm : r≤m)
    (Y : Set (Atom (2*r))) (hYS : SupportedSubset Y) (hY : Y.Infinite) :
    ∃ (S : MSet (2*r) m) (i : ℕ), (↑S.val : Set (Atom (2*r)))⊆Y ∧
      (↑(block (k:=2*r) i) : Set (Atom (2*r)))⊆Y ∧ qualifies S i ∧
      ∀ j,qualifies S j → j=i := by
  classical
  obtain ⟨E,hE⟩ := hYS
  have hI := infinitely_many_full_blocks Y E hE hY
  obtain ⟨i,hi⟩ := hI.nonempty
  have hI' : (FullBlocks Y E \ {i}).Infinite := hI.sdiff (Set.finite_singleton _)
  obtain ⟨J,hJ,hjc⟩ := hI'.exists_subset_card_eq (m-r)
  obtain ⟨base,hbase,hbc⟩ := Finset.exists_subset_card_eq
    (show r≤(block (k:=2*r) i).card by rw [card_block]; omega)
  let d : Fin (2*r) := ⟨0,by omega⟩
  let em : ℕ ↪ Atom (2*r) := ⟨fun j => (j,d),fun _ _ h => congrArg Prod.fst h⟩
  let extra : Finset (Atom (2*r)) := J.map em
  have extra_mem {x : Atom (2*r)} (hx : x∈extra) : x.1∈J ∧ x.2=d := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨hj,rfl⟩
  have extra_ne {x : Atom (2*r)} (hx : x∈extra) : x.1≠i :=
    (hJ (extra_mem hx).1).2
  have hd : Disjoint base extra := by
    rw [Finset.disjoint_left]
    intro x hx he
    exact extra_ne he ((mem_block x i).mp (hbase hx))
  let S : MSet (2*r) m := ⟨base∪extra,by
    rw [Finset.card_union_of_disjoint hd,hbc,show extra.card=J.card by simp [extra],hjc]
    omega⟩
  have hSY : (↑S.val : Set (Atom (2*r)))⊆Y := by
    intro x hx
    change x∈base∪extra at hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hi.2 (hbase h)
    · have hxI := (hJ (extra_mem h).1).1
      exact hxI.2 ((mem_block x x.1).mpr rfl)
  have slice_i : S.val∩block i=base := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hxi⟩ := Finset.mem_inter.mp hx
      change x∈base∪extra at hx
      exact (Finset.mem_union.mp hx).resolve_right (fun hx => extra_ne hx ((mem_block x i).mp hxi))
    · intro hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx,hbase hx⟩
  have hiq : qualifies S i := by unfold qualifies; rw [slice_i,hbc]
  refine ⟨S,i,hSY,hi.2,hiq,?_⟩
  intro j hj
  by_contra! hji
  have ss : S.val∩block j⊆{(j,d)} := by
    intro x hx
    obtain ⟨hx,hxj⟩ := Finset.mem_inter.mp hx
    change x∈base∪extra at hx
    have hjx := (mem_block x j).mp hxj
    have he := (Finset.mem_union.mp hx).resolve_left (fun hb => hji (hjx.symm.trans ((mem_block x i).mp (hbase hb))))
    exact Finset.mem_singleton.mpr (Prod.ext hjx (extra_mem he).2)
  have hc := Finset.card_le_card ss
  change (S.val∩block j).card=r at hj
  rw [hj,Finset.card_singleton] at hc
  omega

theorem no_infinite_rainbow (hr : 2≤r) (hm : r≤m) (Y : Set (Atom (2*r)))
    (hYS : SupportedSubset Y) (hY : Y.Infinite) : ¬RainbowOn (complementRel r m) Y := by
  intro hR
  obtain ⟨S,i,hSY,hBlock,hi,hUnique⟩ := qualifying_subset_exists hr hm Y hYS hY
  have h : ∃ j,qualifies S j := ⟨i,hi⟩
  have heq : Nat.find h=i := hUnique _ (Nat.find_spec h)
  have hs : star S=flipAt S i hi := by
    apply Subtype.ext
    rw [star,dite_eq_left h]
    change flipFinset (Nat.find h) S.val=flipFinset i S.val
    rw [heq]
  have hStar : (↑(star S).val : Set (Atom (2*r)))⊆Y := by
    rw [hs]
    intro x hx
    change x∈flipFinset i S.val at hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hSY (Finset.mem_sdiff.mp hx).1
    · exact hBlock (Finset.mem_sdiff.mp hx).1
  have ne : star S≠S := hs ▸ flipAt_ne (by omega) S i hi
  exact ne (hR S (star S) hSY hStar (Or.inr rfl)).symm

theorem high_arity_not_rrt (r m n : ℕ) (hr : 2≤r) (hm : r≤m) (hn : 2≤n) :
    ¬RRT (2*r) m n := by
  intro h
  have hB : Bounded (complementRel r m) n := fun S =>
    ⟨(complement_two_bounded r m S).1,(complement_two_bounded r m S).2.trans hn⟩
  obtain ⟨Y,hYS,hY,hR⟩ := h _ ⟨∅,complement_empty_supported⟩ hB
  exact no_infinite_rainbow hr hm Y hYS hY hR

/-- Uniform original question: every prescribed arity boundary is
witnessed by the model whose block size is twice the upper arity.
The same result holds for all bounds n in [2,2*r). -/
theorem question8_3 (r n : ℕ) (hr : 3≤r) (hn1 : 2≤n) (hn2 : n<2*r) :
    ∀ m≥2, RRT (2*r) m n ↔ m<r := by
  intro m _
  constructor
  · intro h
    by_contra! hc
    exact high_arity_not_rrt r m n (by omega) hc hn1 h
  · intro h
    exact low_arity_rrt r m n h hn2

theorem question8_3_all_pairs (m m' : ℕ) (hm : 2≤m) (h : m<m') :
    RRT (2*m') m 2 ∧ ¬RRT (2*m') m' 2 :=
  ⟨low_arity_rrt m' m 2 h (by omega),high_arity_not_rrt m' m' 2 (by omega) le_rfl le_rfl⟩

#print axioms infinitely_many_full_blocks
#print axioms no_infinite_rainbow
#print axioms question8_3
#print axioms question8_3_all_pairs
end RainbowBlocks
