import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange

namespace SaturationFour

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


end SaturationFour

namespace SaturationFour
open SimpleGraph

section Sums

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

noncomputable def dcount (G : SimpleGraph V) (v : V) := (G.neighborSet v).ncard

def step (G : SimpleGraph V) (u v : V) := G.Adj u v ∧ dcount G u ≤ dcount G v

theorem hasPath_iff_step [Fintype V] (G : SimpleGraph V) :
    HasPath G ↔ ∃ l : List V, l.length = 5 ∧ l.Nodup ∧ l.IsChain (step G) := by
  classical
  unfold step
  simpa only [ListPath, dcount, ncard_neighborSet] using hasPath_iff_listPath G

theorem shape5 {l : List V} (h : l.length = 5) :
    ∃ a b c d e : V, l = [a,b,c,d,e] := by
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,l⟩⟩⟩⟩⟩ <;> simp_all

@[simp] theorem dcount_sum_inl (u : V) :
    dcount (G ⊕g H) (.inl u) = dcount G u := by
  rw [dcount, neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
  rfl

@[simp] theorem dcount_sum_inr (u : W) :
    dcount (G ⊕g H) (.inr u) = dcount H u := by
  rw [dcount, neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
  rfl

@[simp] theorem step_sum_inl (u v : V) : step (G ⊕g H) (.inl u) (.inl v) ↔ step G u v := by
  simp [step]

@[simp] theorem step_sum_inr (u v : W) : step (G ⊕g H) (.inr u) (.inr v) ↔ step H u v := by
  simp [step]

@[simp] theorem step_sum_lr (u : V) (v : W) : ¬step (G ⊕g H) (.inl u) (.inr v) :=
  fun h => not_adj_sum_inl_inr u v h.1

@[simp] theorem step_sum_rl (u : W) (v : V) : ¬step (G ⊕g H) (.inr u) (.inl v) :=
  fun h => not_adj_sum_inl_inr v u h.1.symm

theorem edgeCount_sum [Fintype V] [Fintype W] :
    edgeCount (G ⊕g H) = edgeCount G + edgeCount H := by
  classical
  simp only [edgeCount, ← Set.fintypeCard_eq_ncard, Fintype.card_congr edgeSetSumEquiv,
    Fintype.card_sum]

theorem insert_same_left (x y : V) :
    (G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inl y) = (G ⊔ SimpleGraph.edge x y) ⊕g H := by
  ext (a | a) (b | b) <;> simp [sup_adj,SimpleGraph.edge_adj]

theorem insert_same_right (x y : W) :
    (G ⊕g H) ⊔ SimpleGraph.edge (.inr x) (.inr y) = G ⊕g (H ⊔ SimpleGraph.edge x y) := by
  ext (a | a) (b | b) <;> simp [sup_adj,SimpleGraph.edge_adj]

theorem lift_path_left [Fintype V] [Fintype W] (h : HasPath G) : HasPath (G ⊕g H) := by
  obtain ⟨l,hl,hn,hc⟩ := (hasPath_iff_step _).mp h
  exact (hasPath_iff_step _).mpr ⟨l.map Sum.inl, by simpa, hn.map Sum.inl_injective,
    List.isChain_map_of_isChain Sum.inl (fun u v => (step_sum_inl u v).mpr) hc⟩

theorem lift_path_right [Fintype V] [Fintype W] (h : HasPath H) : HasPath (G ⊕g H) := by
  obtain ⟨l,hl,hn,hc⟩ := (hasPath_iff_step _).mp h
  exact (hasPath_iff_step _).mpr ⟨l.map Sum.inr, by simpa, hn.map Sum.inr_injective,
    List.isChain_map_of_isChain Sum.inr (fun u v => (step_sum_inr u v).mpr) hc⟩

theorem sum_free [Fintype V] [Fintype W] (hg : ¬HasPath G) (hh : ¬HasPath H) :
    ¬HasPath (G ⊕g H) := by
  intro h
  obtain ⟨l,hl,hn,hc⟩ := (hasPath_iff_step _).mp h
  obtain ⟨a,b,c,d,e,rfl⟩ := shape5 hl
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    rcases d with d | d <;> rcases e with e | e <;> simp_all
  · apply hg ((hasPath_iff_step _).mpr ⟨[a,b,c,d,e], rfl, by simpa using hn, ?_⟩)
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  · apply hh ((hasPath_iff_step _).mpr ⟨[a,b,c,d,e], rfl, by simpa using hn, ?_⟩)
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true]

theorem dcount_insert_first [Finite V] (G : SimpleGraph V) {x y : V} (hne : x ≠ y) (hno : ¬G.Adj x y) :
    dcount (G ⊔ SimpleGraph.edge x y) x = dcount G x + 1 := by
  classical
  have hset : (G ⊔ SimpleGraph.edge x y).neighborSet x = insert y (G.neighborSet x) := by
    ext v
    by_cases hv : v = y
    · subst v
      simp [SimpleGraph.edge_adj,hne]
    · simp [SimpleGraph.edge_adj,hne,hv]
  simp only [dcount,hset]
  exact Set.ncard_insert_of_notMem hno

theorem dcount_insert_away (G : SimpleGraph V) {x y z : V} (hx : z ≠ x) (hy : z ≠ y) :
    dcount (G ⊔ SimpleGraph.edge x y) z = dcount G z := by
  suffices he : (G ⊔ SimpleGraph.edge x y).neighborSet z = G.neighborSet z by
    simp [dcount,he]
  ext v
  simp [SimpleGraph.edge_adj,hx,hy]

theorem dcount_insert [Finite V] [DecidableEq V] (G : SimpleGraph V) (z : V) {x y : V}
    (hne : x ≠ y) (hno : ¬G.Adj x y) :
    dcount (G ⊔ SimpleGraph.edge x y) z = dcount G z + (if z = x ∨ z = y then 1 else 0) := by
  by_cases hx : z = x
  · subst z
    simpa using dcount_insert_first G hne hno
  by_cases hy : z = y
  · subst z
    rw [edge_comm x y]
    simpa using dcount_insert_first G hne.symm (fun h => hno h.symm)
  simp [hx,hy,dcount_insert_away G hx hy]

def raiseStep [DecidableEq V] (G : SimpleGraph V) (x u v : V) : Prop :=
  G.Adj u v ∧ dcount G u + (if u = x then 1 else 0) ≤ dcount G v + (if v = x then 1 else 0)

/-- Every endpoint can be reached by a four-vertex path after raising its degree label. -/
def Prefixes [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ p : List V, p.length = 4 ∧ p.Nodup ∧ p.IsChain (raiseStep G x) ∧ p.getLast? = some x

variable [DecidableEq V] [DecidableEq W]

theorem raise_sum_left (a : V) {p : List V} (h : p.IsChain (raiseStep G a)) :
    (p.map Sum.inl).IsChain (raiseStep (G ⊕g H) (Sum.inl a)) := by
  apply List.isChain_map_of_isChain Sum.inl _ h
  intro x y h
  simpa [raiseStep] using h

theorem raise_sum_right (a : W) {p : List W} (h : p.IsChain (raiseStep H a)) :
    (p.map Sum.inr).IsChain (raiseStep (G ⊕g H) (Sum.inr a)) := by
  apply List.isChain_map_of_isChain Sum.inr _ h
  intro x y h
  simpa [raiseStep] using h

theorem prefixes_sum (hg : Prefixes G) (hh : Prefixes H) : Prefixes (G ⊕g H) := by
  intro x
  cases x with
  | inl x =>
    obtain ⟨p,hl,hn,hc,hj⟩ := hg x
    exact ⟨p.map Sum.inl, by simpa, hn.map Sum.inl_injective, raise_sum_left x hc,
      by simp [List.getLast?_map,hj]⟩
  | inr x =>
    obtain ⟨p,hl,hn,hc,hj⟩ := hh x
    exact ⟨p.map Sum.inr, by simpa, hn.map Sum.inr_injective, raise_sum_right x hc,
      by simp [List.getLast?_map,hj]⟩

theorem cross_left [Fintype V] [Fintype W] (x : V) (y : W) (hP : Prefixes G)
    (hle : dcount G x ≤ dcount H y) :
    HasPath ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)) := by
  let K := (G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)
  have hne : (Sum.inl x : V ⊕ W) ≠ Sum.inr y := by simp
  have hno : ¬(G ⊕g H).Adj (.inl x) (.inr y) := not_adj_sum_inl_inr _ _
  obtain ⟨p,hl,hn,hc,hj⟩ := hP x
  refine (hasPath_iff_step K).mpr ⟨p.map Sum.inl ++ [Sum.inr y], by simp [hl], ?_, ?_⟩
  · refine List.nodup_append'.mpr ⟨hn.map Sum.inl_injective, by simp, ?_⟩
    rintro a ha hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    simp at hb
  have hs : (p.map Sum.inl).IsChain (step K) := by
    apply List.isChain_map_of_isChain Sum.inl _ hc
    intro a b hh
    refine ⟨Or.inl (sum_adj_inl.mpr hh.1),?_⟩
    change dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _ ≤
      dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _
    rw [dcount_insert _ _ hne hno, dcount_insert _ _ hne hno]
    simpa using hh.2
  apply hs.append (by simp)
  intro a ha b hb
  have ea : Sum.inl x = a := by simpa [List.getLast?_map,hj] using ha
  have eb : Sum.inr y = b := by simpa using hb
  subst a b
  refine ⟨Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩),?_⟩
  change dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _ ≤
    dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _
  rw [dcount_insert _ _ hne hno, dcount_insert _ _ hne hno]
  simpa using Nat.add_le_add_right hle 1

theorem cross_right [Fintype V] [Fintype W] (x : V) (y : W) (hP : Prefixes H)
    (hle : dcount H y ≤ dcount G x) :
    HasPath ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)) := by
  let K := (G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)
  have hne : (Sum.inl x : V ⊕ W) ≠ Sum.inr y := by simp
  have hno : ¬(G ⊕g H).Adj (.inl x) (.inr y) := not_adj_sum_inl_inr _ _
  obtain ⟨p,hl,hn,hc,hj⟩ := hP y
  refine (hasPath_iff_step K).mpr ⟨p.map Sum.inr ++ [Sum.inl x], by simp [hl], ?_, ?_⟩
  · refine List.nodup_append'.mpr ⟨hn.map Sum.inr_injective, by simp, ?_⟩
    rintro a ha hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    simp at hb
  have hs : (p.map Sum.inr).IsChain (step K) := by
    apply List.isChain_map_of_isChain Sum.inr _ hc
    intro a b hh
    refine ⟨Or.inl (sum_adj_inr.mpr hh.1),?_⟩
    change dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _ ≤
      dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _
    rw [dcount_insert _ _ hne hno, dcount_insert _ _ hne hno]
    simpa using hh.2
  apply hs.append (by simp)
  intro a ha b hb
  have ea : Sum.inr y = a := by simpa [List.getLast?_map,hj] using ha
  have eb : Sum.inl x = b := by simpa using hb
  subst a b
  refine ⟨Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,hne.symm⟩),?_⟩
  change dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _ ≤
    dcount ((G ⊕g H) ⊔ edge (.inl x) (.inr y)) _
  rw [dcount_insert _ _ hne hno, dcount_insert _ _ hne hno]
  simpa using Nat.add_le_add_right hle 1

theorem saturated_sum [Fintype V] [Fintype W] (hg : Saturated G) (hh : Saturated H)
    (pg : Prefixes G) (ph : Prefixes H) : Saturated (G ⊕g H) := by
  refine ⟨sum_free hg.1 hh.1,?_⟩
  intro a b hne hn
  have hcross (x : V) (y : W) :
      HasPath ((G ⊕g H) ⊔ edge (Sum.inl x) (Sum.inr y)) := by
    rcases le_total (dcount G x) (dcount H y) with h|h
    · exact cross_left x y pg h
    · exact cross_right x y ph h
  rcases a with a | a <;> rcases b with b | b
  · rw [insert_same_left]
    exact lift_path_left (hg.2 _ _ (fun h => hne (congrArg Sum.inl h))
      (fun h => hn (sum_adj_inl.mpr h)))
  · exact hcross a b
  · rw [edge_comm]
    exact hcross b a
  · rw [insert_same_right]
    exact lift_path_right (hh.2 _ _ (fun h => hne (congrArg Sum.inr h))
      (fun h => hn (sum_adj_inr.mpr h)))

end Sums
end SaturationFour

namespace SaturationFour

open SimpleGraph

/-- The six-cycle with diameter 0--3. -/
def sixEdges : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,3)]

def fourEdges : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def sixRows : List ((Fin 6 × Fin 6) × List (Fin 6)) :=
  [((0,2),[5,4,3,2,0]), ((0,4),[1,2,3,4,0]), ((1,3),[4,5,0,1,3]),
   ((1,4),[2,1,0,3,4]), ((1,5),[2,1,5,0,3]), ((2,4),[1,0,3,2,4]),
   ((2,5),[1,0,3,2,5]), ((3,5),[2,1,0,5,3])]

def sixPath (x y : Fin 6) : List (Fin 6) :=
  ((sixRows.find? (fun r => r.1 == (x,y) || r.1 == (y,x))).map Prod.snd).getD []

def sixPrefixes : List (List (Fin 6)) :=
  [[1,2,3,0],[2,3,0,1],[1,0,3,2],[2,1,0,3],[1,0,3,4],[2,1,0,5]]

def fourPrefixes : List (List (Fin 4)) := [[1,2,3,0],[2,3,0,1],[3,0,1,2],[0,1,2,3]]

def verifyPrefix {n : Nat} (es : List (Fin n × Fin n)) (rows : List (List (Fin n))) :
    Prop :=
  ∀ x : Fin n, let p := rows[x.val]?.getD []
    p.length = 4 ∧ p.Nodup ∧ p.IsChain
      (fun u v => (block es).Adj u v ∧
        (block es).degree u + (if u = x then 1 else 0) ≤
        (block es).degree v + (if v = x then 1 else 0)) ∧
      p.getLast? = some x

instance {n : Nat} (es : List (Fin n × Fin n)) (r : List (List (Fin n))) :
    Decidable (verifyPrefix es r) := by
  unfold verifyPrefix
  infer_instance

theorem prefix_sound {n : Nat} (es : List (Fin n × Fin n)) (r : List (List (Fin n)))
    (h : verifyPrefix es r) : Prefixes (block es) := by
  intro x
  refine ⟨r[x.val]?.getD [],?_⟩
  unfold raiseStep dcount
  simpa only [ncard_neighborSet] using h x

theorem six_prefix : Prefixes (block sixEdges) := prefix_sound _ _ (show verifyPrefix _ sixPrefixes by
  decide +kernel)

theorem four_prefix : Prefixes (block fourEdges) := prefix_sound _ _ (show verifyPrefix _ fourPrefixes by
  decide +kernel)

theorem four_sat : Saturated (block fourEdges) := by
  refine ⟨?_,?_⟩
  · rintro ⟨u,v,p,hp,hs,_⟩
    have hh := hp.support_nodup.length_le_card
    simp [hs] at hh
  · intro u v hne hno
    have hi : ∀ u v : Fin 4, u ≠ v → (block fourEdges).Adj u v := by decide +kernel
    exact False.elim (hno (hi u v hne))

theorem six_sat : Saturated (block sixEdges) := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨p,hp⟩ := (hasPath_iff_listPath _).mp h
    obtain ⟨a,b,c,d,e,rfl⟩ := shape5 hp.1
    have hf : ∀ a b c d e, ¬ListPath (block sixEdges)
        (fun v => (block sixEdges).degree v) [a,b,c,d,e] := by decide +kernel
    exact hf _ _ _ _ _ hp
  · intro u v hne hno
    have hh : ∀ u v : Fin 6, u ≠ v → ¬(block sixEdges).Adj u v →
        ListPath (block ((u,v)::sixEdges)) (fun v' => (block ((u,v)::sixEdges)).degree v')
          (sixPath u v) := by decide +kernel
    rw [← block_insert]
    exact (hasPath_iff_listPath _).mpr ⟨_,hh u v hne hno⟩

theorem four_size : edgeCount (block fourEdges) = 6 := by
  rw [edgeCount_edgeFinset]
  decide +kernel

theorem six_size : edgeCount (block sixEdges) = 7 := by
  rw [edgeCount_edgeFinset]
  decide +kernel

/-- The actual saturated graph is a K4 plus t disjoint copies of the six-cycle with diameter. -/
theorem residue_four_upper (t : Nat) :
    ∃ (V : Type) (fv : Fintype V) (de : DecidableEq V) (G : SimpleGraph V),
      @Fintype.card V fv = 6*t+4 ∧ edgeCount G = 7*t+6 ∧
      @Saturated V fv G ∧ @Prefixes V de G := by
  induction t with
  | zero => exact ⟨Fin 4,inferInstance,inferInstance,block fourEdges,rfl,four_size,four_sat,four_prefix⟩
  | succ t ih =>
    obtain ⟨V,fv,de,G,hv,he,hs,hp⟩ := ih
    let _ := fv
    let _ := de
    refine ⟨Fin 6 ⊕ V,inferInstance,inferInstance,block sixEdges ⊕g G,?_,?_,
      saturated_sum six_sat hs six_prefix hp, prefixes_sum six_prefix hp⟩
    · rw [Fintype.card_sum,Fintype.card_fin,hv]
      omega
    · rw [edgeCount_sum,six_size,he]
      omega

#print axioms SaturationFour.residue_four_upper
end SaturationFour

