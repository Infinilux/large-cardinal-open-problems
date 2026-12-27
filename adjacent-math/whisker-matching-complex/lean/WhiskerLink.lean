import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

namespace WhiskerMatching

abbrev Orig := Fin 6
abbrev All := Fin 12
abbrev Id := Fin 13

def coreAdj (i j : Orig) : Prop :=
  i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0)

instance : DecidableRel coreAdj := fun _ _ => by unfold coreAdj; infer_instance

def core : SimpleGraph Orig where
  Adj := coreAdj
  symm := ⟨by
    intro i j h
    refine ⟨Ne.symm h.1,?_⟩
    rcases h.2 with h | h | h
    · exact .inl h.symm
    · exact .inr (.inr ⟨h.2,h.1⟩)
    · exact .inr (.inl ⟨h.2,h.1⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def base (i : Orig) : All := ⟨i.val, by omega⟩
def leaf (i : Orig) : All := ⟨6+i.val, by omega⟩

def baseEmb : Orig ↪ All := ⟨base,by intro a b h; exact Fin.ext (congrArg (fun x : All => x.val) h)⟩

def leafEmb : Orig ↪ All := ⟨leaf, by
  intro a b h
  have hv := congrArg Fin.val h
  change 6+a.val = 6+b.val at hv
  exact Fin.ext (by omega)⟩

def src (e : Id) : All :=
  if 7 ≤ e.val then ⟨e.val-7, by omega⟩ else
    match e.val with
    | 0 => 0 | 1 => 0 | 2 => 1
    | 3 => 3 | 4 => 3 | 5 => 4
    | _ => 0

def dst (e : Id) : All :=
  if 7 ≤ e.val then ⟨6+(e.val-7), by omega⟩ else
    match e.val with
    | 0 => 1 | 1 => 2 | 2 => 2
    | 3 => 4 | 4 => 5 | 5 => 5
    | _ => 3

theorem edge_no_loop (e : Id) : src e ≠ dst e := by fin_cases e <;> decide

def whisker : SimpleGraph All where
  Adj a b := ∃ e : Id, (src e=a ∧ dst e=b) ∨ (src e=b ∧ dst e=a)
  symm := ⟨by intro a b; rintro ⟨e,h⟩; exact ⟨e,h.symm⟩⟩
  loopless := ⟨by intro a; rintro ⟨e,⟨hs,hd⟩ | ⟨hs,hd⟩⟩ <;>
    exact edge_no_loop e (hs.trans hd.symm)⟩

instance : DecidableRel whisker.Adj := fun _ _ => by unfold whisker; infer_instance

theorem base_edges : ∀ i j : Orig, whisker.Adj (base i) (base j) ↔ coreAdj i j := by decide

theorem cross_edges : ∀ i j : Orig, whisker.Adj (base i) (leaf j) ↔ i=j := by decide

theorem no_leaf_edge : ∀ i j : Orig, ¬ whisker.Adj (leaf i) (leaf j) := by decide

theorem base_leaf_exhaustive (a : All) : (∃ i, base i=a) ∨ (∃ i, leaf i=a) := by
  by_cases ha : a.val < 6
  · exact .inl ⟨⟨a.val,ha⟩, rfl⟩
  · refine .inr ⟨⟨a.val-6, by omega⟩, Fin.ext ?_⟩
    change 6+(a.val-6)=a.val
    omega

/-- Pairwise disjoint endpoints, i.e. graph-theoretic matching, not an
arbitrary selection of graph edges. -/
def Apart (e f : Id) : Prop :=
  src e ≠ src f ∧ src e ≠ dst f ∧ dst e ≠ src f ∧ dst e ≠ dst f

instance : DecidableRel Apart := fun _ _ => by unfold Apart; infer_instance

private theorem apart_symm {e f : Id} (h : Apart e f) : Apart f e :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

theorem edge_catalog_simple : ∀ e f : Id,
    ((src e=src f ∧ dst e=dst f) ∨ (src e=dst f ∧ dst e=src f)) → e=f := by decide

/-- Existence of a size-four matching in the induced finite subgraph. The
canonical edge indices are unique up to orientation (edge_catalog_simple). -/
def HasMatching (U : Finset All) : Prop :=
  ∃ M : List Id, M.length=4 ∧ M.Pairwise Apart ∧ ∀ e ∈ M, src e ∈ U ∧ dst e ∈ U

def MatchingFree (U : Finset All) : Prop := ¬ HasMatching U

theorem matching_free_downward {U V : Finset All} (h : MatchingFree V) (hs : U ⊆ V) :
    MatchingFree U := by
  rintro ⟨M,hl,hm,hv⟩
  exact h ⟨M,hl,hm,fun e he => ⟨hs (hv e he).1,hs (hv e he).2⟩⟩

def catalogue : List (List Id) :=
  ((List.finRange 13).sublistsLen 4).filter fun l => decide (l.Pairwise Apart)

theorem catalogue_iff_hasMatching (U : Finset All) :
    (∃ M ∈ catalogue, ∀ e ∈ M, src e ∈ U ∧ dst e ∈ U) ↔ HasMatching U := by
  constructor
  · rintro ⟨M,hM,hU⟩
    obtain ⟨hl,hd⟩ := List.mem_filter.mp hM
    exact ⟨M,(List.mem_sublistsLen.mp hl).2,of_decide_eq_true hd,hU⟩
  · rintro ⟨M,hl,hm,hU⟩
    have hn : M.Nodup := hm.imp (fun h e => h.1 (congrArg src e))
    obtain ⟨N,hperm,hs⟩ := hn.subperm (fun i _ => List.mem_finRange i)
    refine ⟨N, List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨hs, hperm.length_eq.trans hl⟩,
      decide_eq_true ((hperm.pairwise_iff apart_symm).mpr hm)⟩, ?_⟩
    intro e he
    exact hU e (hperm.mem_iff.mp he)

def allOriginal : Finset All := (Finset.univ : Finset Orig).map baseEmb

def withLeaves (T : Finset Orig) : Finset All := allOriginal ∪ T.map leafEmb

def cFace (T : Finset Orig) : Prop :=
  T ⊆ {0,1} ∨ T ⊆ {0,2} ∨ T ⊆ {3,4} ∨ T ⊆ {3,5}

instance : DecidablePred cFace := fun _ => by unfold cFace; infer_instance

/-- The list is itself computed by the proved catalogue predicate, not
assumed complete from an external program. -/
def compactCatalogue : List (List Id) := [
  [9, 10, 11, 12],
  [8, 10, 11, 12],
  [8, 9, 11, 12],
  [8, 9, 10, 12],
  [8, 9, 10, 11],
  [7, 10, 11, 12],
  [7, 9, 11, 12],
  [7, 9, 10, 12],
  [7, 9, 10, 11],
  [7, 8, 11, 12],
  [7, 8, 10, 12],
  [7, 8, 10, 11],
  [7, 8, 9, 12],
  [7, 8, 9, 11],
  [7, 8, 9, 10],
  [6, 9, 11, 12],
  [6, 8, 11, 12],
  [6, 8, 9, 12],
  [6, 8, 9, 11],
  [5, 8, 9, 10],
  [5, 7, 9, 10],
  [5, 7, 8, 10],
  [5, 7, 8, 9],
  [5, 6, 8, 9],
  [4, 8, 9, 11],
  [4, 7, 9, 11],
  [4, 7, 8, 11],
  [4, 7, 8, 9],
  [3, 8, 9, 12],
  [3, 7, 9, 12],
  [3, 7, 8, 12],
  [3, 7, 8, 9],
  [2, 10, 11, 12],
  [2, 7, 11, 12],
  [2, 7, 10, 12],
  [2, 7, 10, 11],
  [2, 6, 11, 12],
  [2, 5, 7, 10],
  [2, 4, 7, 11],
  [2, 3, 7, 12],
  [1, 10, 11, 12],
  [1, 8, 11, 12],
  [1, 8, 10, 12],
  [1, 8, 10, 11],
  [1, 5, 8, 10],
  [1, 4, 8, 11],
  [1, 3, 8, 12],
  [0, 10, 11, 12],
  [0, 9, 11, 12],
  [0, 9, 10, 12],
  [0, 9, 10, 11],
  [0, 5, 9, 10],
  [0, 4, 9, 11],
  [0, 3, 9, 12]
]

theorem catalogue_compact : catalogue = compactCatalogue := by decide

def matchingCheck (U : Finset All) : Bool :=
  compactCatalogue.any fun M => M.all fun e => decide (src e ∈ U ∧ dst e ∈ U)

theorem matchingCheck_correct (U : Finset All) :
    matchingCheck U = true ↔ HasMatching U := by
  simp only [matchingCheck,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
  rw [← catalogue_compact]
  exact catalogue_iff_hasMatching U

theorem finite_link_check :
    ∀ T ∈ (Finset.univ : Finset (Finset Orig)),
       matchingCheck (withLeaves T) = false ↔ cFace T := by decide

theorem link_iff_two_paths (T : Finset Orig) : MatchingFree (withLeaves T) ↔ cFace T := by
  unfold MatchingFree
  rw [← matchingCheck_correct, Bool.not_eq_true]
  exact finite_link_check T (Finset.mem_univ _)

end WhiskerMatching
