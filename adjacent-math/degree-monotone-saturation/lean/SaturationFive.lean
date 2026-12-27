import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

namespace SaturationFive

open SimpleGraph
open scoped Sym2

/-- Five distinct vertices, consecutive edges, and nondecreasing ambient degrees. -/
noncomputable def HasPath {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by
  classical
  exact ∃ (u v : V), ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = 5 ∧
    p.support.IsChain (fun a b ↦ (G.neighborSet a).ncard ≤ (G.neighborSet b).ncard)

def Saturated {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ¬HasPath G ∧ ∀ u v, u ≠ v → ¬G.Adj u v → HasPath (G ⊔ SimpleGraph.edge u v)

noncomputable def edgeCount {V : Type*} (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

theorem edgeCount_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

def IsNumber (n m : ℕ) : Prop :=
  (∃ G : SimpleGraph (Fin n), Saturated G ∧ edgeCount G = m) ∧
  ∀ G : SimpleGraph (Fin n), Saturated G → m ≤ edgeCount G

theorem n_le_four {n : Nat} (hn : n ≤ 4) : IsNumber n (n.choose 2) := by
  classical
  have hfree (G : SimpleGraph (Fin n)) : ¬HasPath G := by
    rintro ⟨u,v,p,hpath,hsize,_⟩
    have hb := hpath.support_nodup.length_le_card
    rw [hsize, Fintype.card_fin] at hb
    omega
  have hsat : Saturated (⊤ : SimpleGraph (Fin n)) := ⟨hfree _, fun u v hn hadj => (hadj ((top_adj u v).mpr hn)).elim⟩
  have hcount : edgeCount (⊤ : SimpleGraph (Fin n)) = n.choose 2 := by
    rw [edgeCount_edgeFinset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  refine ⟨⟨⊤,hsat,hcount⟩,?_⟩
  intro G hG
  have he : G = ⊤ := by
    ext u v
    rw [top_adj]
    refine ⟨fun h => G.ne_of_adj h,?_⟩
    intro huv
    by_contra h
    exact hfree _ (hG.2 u v huv h)
  simp [he,hcount]

def ListPath {V : Type*} (G : SimpleGraph V) (d : V → Nat) (path : List V) : Prop :=
  path.length = 5 ∧ path.Nodup ∧ path.IsChain (fun a b => G.Adj a b ∧ d a ≤ d b)

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → Nat) (l : List V) : Decidable (ListPath G d l) := by
  unfold ListPath
  infer_instance

theorem chain_of_walk {V : Type*} {G : SimpleGraph V} (d : V → Nat) {u v : V}
    (p : G.Walk u v) (h : p.support.IsChain (fun a b => d a ≤ d b)) :
    p.support.IsChain (fun a b => G.Adj a b ∧ d a ≤ d b) := by
  induction p with
  | nil => simp [Walk.support]
  | @cons a b c hab p ih =>
    cases p <;> simp_all [Walk.support, List.isChain_cons_cons]

theorem walk_of_chain {V : Type*} {G : SimpleGraph V} (d : V → Nat) (l : List V)
    (h : l.IsChain (fun a b => G.Adj a b ∧ d a ≤ d b)) (hn : l ≠ []) :
    ∃ (u v : V), ∃ p : G.Walk u v, p.support = l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases l with _ | ⟨b,l⟩
    · exact ⟨a,a,Walk.nil,rfl⟩
    · have hh := List.isChain_cons_cons.mp h
      obtain ⟨u,v,p,hp⟩ := ih hh.2 (by simp)
      have hu := congrArg List.head? hp
      have hh' : p.support.head? = some u := by cases p <;> rfl
      rw [hh'] at hu
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst u
      exact ⟨a,v,Walk.cons hh.1.1 p, by simp [hp]⟩

theorem hasPath_iff_listPath {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : HasPath G ↔ ∃ l, ListPath G (fun v => G.degree v) l := by
  simp only [HasPath, SimpleGraph.ncard_neighborSet]
  constructor
  · rintro ⟨u,v,p,hp,hlen,h⟩
    exact ⟨p.support,hlen,hp.support_nodup,chain_of_walk (fun v => G.degree v) p h⟩
  · rintro ⟨l,hl,hn,hch⟩
    have hempty : l ≠ [] := by rintro rfl; simp at hl
    obtain ⟨u,v,p,hp⟩ := walk_of_chain (fun v => G.degree v) l hch hempty
    refine ⟨u,v,p, (Walk.isPath_def _).mpr (hp ▸ hn), hp ▸ hl, ?_⟩
    rw [hp]
    exact hch.imp (fun _ _ h => h.2)

def block {n : Nat} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : Nat} (es : List (Fin n × Fin n)) : DecidableRel (block es).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)))

theorem block_insert {n : Nat} (es : List (Fin n × Fin n)) (u v : Fin n) :
    block ((u,v) :: es) = block es ⊔ SimpleGraph.edge u v := by
  ext a b
  simp only [block, List.mem_cons, Prod.mk.injEq, sup_adj, SimpleGraph.edge_adj]
  grind

abbrev R := Fin 5
abbrev E := R × R

def possibleEdges : List E := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem possibleEdges_mem : ∀ p : E, p ∈ possibleEdges ↔ p.1 < p.2 := by decide +kernel

theorem possibleEdges_nodup : possibleEdges.Nodup := by decide +kernel

theorem graph_from_possible (G : SimpleGraph R) [DecidableRel G.Adj] :
    block (possibleEdges.filter (fun p => decide (G.Adj p.1 p.2))) = G := by
  ext u v
  constructor
  · intro h
    rcases h.2 with hab | hba
    · exact of_decide_eq_true (List.mem_filter.mp hab).2
    · exact G.adj_symm (of_decide_eq_true (List.mem_filter.mp hba).2)
  · intro h
    have hi := G.ne_of_adj h
    refine ⟨hi,?_⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact Or.inl (List.mem_filter.mpr ⟨(possibleEdges_mem _).mpr hlt, decide_eq_true h⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨(possibleEdges_mem _).mpr hgt, decide_eq_true (G.adj_symm h)⟩)

theorem card_block {es : List E} (h : es.Sublist possibleEdges) :
    edgeCount (block es) = es.length := by
  classical
  have hsorted {p : E} (hp : p ∈ es) : p.1 < p.2 := (possibleEdges_mem p).mp (h.subset hp)
  let f : E → Sym2 R := fun p => s(p.1,p.2)
  have hinj : Set.InjOn f (↑es.toFinset : Set E) := by
    intro p hp q hq hpq
    have hp' := hsorted (List.mem_toFinset.mp hp)
    have hq' := hsorted (List.mem_toFinset.mp hq)
    rcases Sym2.mk_eq_mk_iff.mp hpq with he | he
    · exact he
    · subst p
      exact ((not_lt_of_ge hq'.le) hp').elim
  have hfin : es.toFinset.image f = (block es).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      constructor
      · intro hm
        obtain ⟨⟨u,v⟩,hm,hf⟩ := Finset.mem_image.mp hm
        have hm' := List.mem_toFinset.mp hm
        rw [← hf]
        exact SimpleGraph.mem_edgeFinset.mpr
          ⟨ne_of_lt (hsorted hm'), Or.inl hm'⟩
      · intro hm
        have hadj : (block es).Adj a b := SimpleGraph.mem_edgeFinset.mp hm
        rcases hadj.2 with hc | hc
        · exact Finset.mem_image.mpr ⟨(a,b),List.mem_toFinset.mpr hc,rfl⟩
        · exact Finset.mem_image.mpr ⟨(b,a),List.mem_toFinset.mpr hc,Sym2.eq_swap⟩
  rw [edgeCount_edgeFinset, ← hfin, Finset.card_image_of_injOn hinj,
    List.toFinset_card_of_nodup (possibleEdges_nodup.sublist h)]

def canWalk (es : List E) : Bool :=
  ((List.finRange 5).permutations').any (fun l => decide (ListPath (block es) (fun v => (block es).degree v) l))

theorem canWalk_iff (es : List E) : canWalk es = true ↔ HasPath (block es) := by
  rw [hasPath_iff_listPath]
  simp only [canWalk, List.any_eq_true, decide_eq_true_eq, List.mem_permutations']
  constructor
  · rintro ⟨l,_,hl⟩
    exact ⟨l,hl⟩
  · rintro ⟨l,h⟩
    have hperm : l.Perm (List.finRange 5) := by
      have hs : l.toFinset = (Finset.univ : Finset R) := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [List.toFinset_card_of_nodup h.2.1, h.1, Finset.card_univ, Fintype.card_fin]
      refine (List.perm_ext_iff_of_nodup h.2.1 (List.nodup_finRange 5)).mpr ?_
      intro i
      simpa using (show i ∈ l from List.mem_toFinset.mp (hs.symm ▸ Finset.mem_univ i))
    exact ⟨l,hperm,h⟩

def failWitness (es : List E) (p : E) : Bool :=
  !(decide (p ∈ es)) && !canWalk (p :: es)

def checkNonSaturator (es : List E) : Bool :=
  decide (9 ≤ es.length) || canWalk es || possibleEdges.any (failWitness es)

theorem checkNonSaturator_sound {es : List E} (hc : checkNonSaturator es = true)
    (hs : Saturated (block es)) (hsub : es.Sublist possibleEdges) :
    9 ≤ edgeCount (block es) := by
  simp only [checkNonSaturator, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (he|hc) | hx
  · simpa only [card_block hsub] using he
  · exact (hs.1 ((canWalk_iff _).mp hc)).elim
  · obtain ⟨⟨u,v⟩, hp, hw⟩ := List.any_eq_true.mp hx
    have hlt : u < v := (possibleEdges_mem _).mp hp
    simp only [failWitness, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hw
    have hm : ¬(block es).Adj u v := by
      rintro ⟨_,hp'|hp'⟩
      · exact hw.1 hp'
      · exact (not_lt_of_ge hlt.le) ((possibleEdges_mem _).mp (hsub.subset hp'))
    have hn := hs.2 u v (ne_of_lt hlt) hm
    rw [← block_insert] at hn
    exact (Bool.noConfusion (hw.2.symm.trans ((canWalk_iff _).mpr hn)))

def upperFiveEdges : List E := possibleEdges.tail

theorem upperFive_sat : Saturated (block upperFiveEdges) := by
  refine ⟨?_,?_⟩
  · intro h
    have he := (canWalk_iff _).mpr h
    have hn : canWalk upperFiveEdges = false := by decide +kernel
    exact Bool.noConfusion (hn.symm.trans he)
  · intro u v hne hG
    have hv : ∀ a b : R, a ≠ b → ¬(block upperFiveEdges).Adj a b →
        canWalk ((a,b) :: upperFiveEdges) = true := by decide +kernel
    rw [← block_insert]
    exact (canWalk_iff _).mp (hv u v hne hG)


private def firstEdges : List E := [(0,1),(0,2),(0,3),(0,4),(1,2)]
private def lastEdges : List E := [(1,3),(1,4),(2,3),(2,4),(3,4)]

private def prefixAt (i : Fin 32) := (firstEdges.sublists[i.val]?).getD []
private def checkChunk (i : Fin 32) :=
  lastEdges.sublists.all (fun tail => checkNonSaturator (prefixAt i ++ tail))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem chunk0 : checkChunk 0 = true := by decide +kernel
private theorem chunk1 : checkChunk 1 = true := by decide +kernel
private theorem chunk2 : checkChunk 2 = true := by decide +kernel
private theorem chunk3 : checkChunk 3 = true := by decide +kernel
private theorem chunk4 : checkChunk 4 = true := by decide +kernel
private theorem chunk5 : checkChunk 5 = true := by decide +kernel
private theorem chunk6 : checkChunk 6 = true := by decide +kernel
private theorem chunk7 : checkChunk 7 = true := by decide +kernel
private theorem chunk8 : checkChunk 8 = true := by decide +kernel
private theorem chunk9 : checkChunk 9 = true := by decide +kernel
private theorem chunk10 : checkChunk 10 = true := by decide +kernel
private theorem chunk11 : checkChunk 11 = true := by decide +kernel
private theorem chunk12 : checkChunk 12 = true := by decide +kernel
private theorem chunk13 : checkChunk 13 = true := by decide +kernel
private theorem chunk14 : checkChunk 14 = true := by decide +kernel
private theorem chunk15 : checkChunk 15 = true := by decide +kernel
private theorem chunk16 : checkChunk 16 = true := by decide +kernel
private theorem chunk17 : checkChunk 17 = true := by decide +kernel
private theorem chunk18 : checkChunk 18 = true := by decide +kernel
private theorem chunk19 : checkChunk 19 = true := by decide +kernel
private theorem chunk20 : checkChunk 20 = true := by decide +kernel
private theorem chunk21 : checkChunk 21 = true := by decide +kernel
private theorem chunk22 : checkChunk 22 = true := by decide +kernel
private theorem chunk23 : checkChunk 23 = true := by decide +kernel
private theorem chunk24 : checkChunk 24 = true := by decide +kernel
private theorem chunk25 : checkChunk 25 = true := by decide +kernel
private theorem chunk26 : checkChunk 26 = true := by decide +kernel
private theorem chunk27 : checkChunk 27 = true := by decide +kernel
private theorem chunk28 : checkChunk 28 = true := by decide +kernel
private theorem chunk29 : checkChunk 29 = true := by decide +kernel
private theorem chunk30 : checkChunk 30 = true := by decide +kernel
private theorem chunk31 : checkChunk 31 = true := by decide +kernel

private theorem check_chunk (i : Fin 32) : checkChunk i = true := by
  fin_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31

/-- Every graph with fewer than nine edges fails by the 5-path check
or by an explicit unsaturating insertion. The kernel checks the finite
certificate in small batches. -/
theorem all_edge_sets_checked : possibleEdges.sublists.all checkNonSaturator = true := by
  rw [show possibleEdges = firstEdges ++ lastEdges from rfl, List.sublists_append]
  apply List.all_eq_true.mpr
  intro es hm
  rw [List.bind_eq_flatMap] at hm
  obtain ⟨tail,ht,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨pre,hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  have hlen : firstEdges.sublists.length = 32 := by decide +kernel
  let fi : Fin 32 := Fin.cast hlen i
  have he : prefixAt fi = pre := by
    simpa [prefixAt, fi, List.getElem?_eq_getElem i.isLt] using hi
  have hh := List.all_eq_true.mp (check_chunk fi) tail ht
  simpa only [he] using hh

/-- The exceptional value h(5,5)=9, with a universal lower bound on
actual graphs (not just the output of an unchecked search). -/
theorem exact_order_five : IsNumber 5 9 := by
  classical
  have hu : upperFiveEdges.Sublist possibleEdges := List.tail_sublist _
  have hs : edgeCount (block upperFiveEdges) = 9 := by
    rw [card_block hu]
    rfl
  refine ⟨⟨_,upperFive_sat,hs⟩,?_⟩
  intro G hG
  let es := possibleEdges.filter (fun p => decide (G.Adj p.1 p.2))
  have hsub : es.Sublist possibleEdges := List.filter_sublist
  have he : block es = G := graph_from_possible G
  rw [← he] at hG ⊢
  apply checkNonSaturator_sound _ hG hsub
  exact List.all_eq_true.mp all_edge_sets_checked es (List.mem_sublists.mpr hsub)

#print axioms SaturationFive.n_le_four
#print axioms SaturationFive.exact_order_five

end SaturationFive


