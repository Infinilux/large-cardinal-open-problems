import Std

namespace PlanarScramble.GridFan

/-! The graph consists of one hub, k² vertices in each of k grids, and k²
middle vertices per block. Edge identifiers are simple unordered edges,
represented by endpoints in a fixed orientation. -/

inductive Vertex (k : Nat) where
  | hub
  | grid (b r c : Fin k)
  | middle (b c t : Fin k)
  deriving DecidableEq, Repr

def top (c : Fin k) : Fin k := ⟨0, Nat.zero_lt_of_lt c.isLt⟩

inductive Edge (k : Nat) where
  | horizontal (b r c d : Fin k) (h : c.val + 1 = d.val)
  | vertical (b c r s : Fin k) (h : r.val + 1 = s.val)
  | inner (b c t : Fin k)
  | outer (b c t : Fin k)

def Edge.src : Edge k → Vertex k
  | .horizontal b r c _ _ => .grid b r c
  | .vertical b c r _ _ => .grid b r c
  | .inner _ _ _ => .hub
  | .outer b c t => .middle b c t

def Edge.dst : Edge k → Vertex k
  | .horizontal b r _ d _ => .grid b r d
  | .vertical b c _ s _ => .grid b s c
  | .inner b c t => .middle b c t
  | .outer b c _ => .grid b (top c) c

def Adj (v w : Vertex k) : Prop :=
  ∃ e : Edge k, (e.src = v ∧ e.dst = w) ∨ (e.src = w ∧ e.dst = v)

theorem adj_symm : Adj v w → Adj w v := by
  rintro ⟨e, he⟩
  exact ⟨e, he.symm⟩

theorem no_loops (v : Vertex k) : ¬ Adj v v := by
  rintro ⟨e, h | h⟩ <;> have he := h.1.trans h.2.symm <;>
    cases e <;> simp [Edge.src, Edge.dst] at he
  all_goals
    have := congrArg Fin.val he
    omega

inductive Within (S : Vertex k → Prop) : Vertex k → Vertex k → Prop
  | refl {u} : S u → Within S u u
  | tail {u v w} : Within S u v → Adj v w → S w → Within S u w

theorem Within.start (p : Within S u v) : S u := by
  induction p with
  | refl h => exact h
  | tail _ _ _ ih => exact ih

theorem Within.trans (a : Within S u v) (b : Within S v w) : Within S u w := by
  induction b with
  | refl _ => exact a
  | tail _ h hs ih => exact .tail ih h hs

theorem Within.finish (p : Within S u v) : S v := by
  cases p with
  | refl h => exact h
  | tail _ _ h => exact h

theorem Within.symm (a : Within S u v) : Within S v u := by
  induction a with
  | refl h => exact .refl h
  | tail a h hs ih => exact (Within.tail (.refl hs) (adj_symm h) a.finish).trans ih

theorem along (p : Fin k → Vertex k) (S : Vertex k → Prop)
    (points : ∀ i, S (p i))
    (step : ∀ i j : Fin k, i.val + 1 = j.val → Adj (p i) (p j))
    (i j : Fin k) : Within S (p i) (p j) := by
  let z : Fin k := top i
  have aux (n : Nat) (hn : n < k) : Within S (p z) (p ⟨n, hn⟩) := by
    induction n with
    | zero => exact .refl (points z)
    | succ n ih =>
      exact .tail (ih (by omega)) (step ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl) (points ⟨n + 1, hn⟩)
  exact (aux i.val i.isLt).symm.trans (aux j.val j.isLt)

structure Egg (k : Nat) (q : Nat) where
  block : Fin k
  points : Vertex k → Prop
  grid_only : ∀ v, points v → ∃ r c, v = .grid block r c
  connected : ∀ v w, points v → points w → Within points v w
  cols : List (Fin k)
  cols_nodup : cols.Nodup
  card : q ≤ cols.length
  top_present : ∀ c, c ∈ cols → points (.grid block (top c) c)

def rows (H : List (Vertex k)) (b : Fin k) : List (Fin k) :=
  H.filterMap fun
    | .grid b' r _ => if b' = b then some r else none
    | _ => none

def cols (H : List (Vertex k)) (b : Fin k) : List (Fin k) :=
  H.filterMap fun
    | .grid b' _ c => if b' = b then some c else none
    | _ => none

def inBlock (v : Vertex k) (b : Fin k) : Bool :=
  match v with
  | .grid b' _ _ => decide (b' = b)
  | _ => false

def localHits (H : List (Vertex k)) (b : Fin k) : List (Vertex k) :=
  H.filter (inBlock · b)

private theorem rows_len (H : List (Vertex k)) (b : Fin k) :
    (rows H b).length ≤ (localHits H b).length := by
  induction H with
  | nil => simp [rows, localHits]
  | cons v H ih =>
    cases v with
    | grid b' r c =>
      by_cases hb : b' = b <;> simp [rows, localHits, inBlock, hb] at * <;> omega
    | hub => simpa [rows, localHits, inBlock] using ih
    | middle => simpa [rows, localHits, inBlock] using ih

private theorem cols_len (H : List (Vertex k)) (b : Fin k) :
    (cols H b).length ≤ (localHits H b).length := by
  induction H with
  | nil => simp [cols, localHits]
  | cons v H ih =>
    cases v with
    | grid b' r c =>
      by_cases hb : b' = b <;> simp [cols, localHits, inBlock, hb] at * <;> omega
    | hub => simpa [cols, localHits, inBlock] using ih
    | middle => simpa [cols, localHits, inBlock] using ih

private theorem row_mem (h : Vertex.grid b r c ∈ H) : r ∈ rows H b :=
  List.mem_filterMap.mpr ⟨.grid b r c, h, by simp⟩

private theorem col_mem (h : Vertex.grid b r c ∈ H) : c ∈ cols H b :=
  List.mem_filterMap.mpr ⟨.grid b r c, h, by simp⟩

private theorem filter_nodup {l : List α} (h : l.Nodup) (f : α → Bool) :
    (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2

private theorem filter_partition (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter fun a => ! f a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h] <;> omega

def avoidCols (H : List (Vertex k)) (b : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun c => ! decide (c ∈ cols H b)

private theorem covered_cols_le (H : List (Vertex k)) (b : Fin k) :
    k ≤ (cols H b).length + (avoidCols H b).length := by
  let F := (List.finRange k).filter fun c => decide (c ∈ cols H b)
  have hf : F.length ≤ (cols H b).length :=
    (filter_nodup (List.nodup_finRange k) _).length_le_of_subset (fun _ h => by
      simpa using (List.mem_filter.mp h).2)
  have hp := filter_partition (List.finRange k) (fun c => decide (c ∈ cols H b))
  simp only [List.length_finRange] at hp
  change F.length + (avoidCols H b).length = k at hp
  omega

private theorem exists_row (H : List (Vertex k)) (b : Fin k)
    (h : (rows H b).length < k) : ∃ r : Fin k, r ∉ rows H b := by
  by_cases ht : ∃ r : Fin k, r ∉ rows H b
  · exact ht
  · have hle : k ≤ (rows H b).length := by
      have hin : List.finRange k ⊆ rows H b := by
        intro r _
        by_cases hm : r ∈ rows H b
        · exact hm
        · exact False.elim (ht ⟨r, hm⟩)
      simpa using (List.nodup_finRange k).length_le_of_subset hin
    omega

def cross (b r : Fin k) (cs : List (Fin k)) : Vertex k → Prop :=
  fun v => ∃ i j : Fin k, v = .grid b i j ∧ (i = r ∨ j ∈ cs)

theorem cross_connected {b r : Fin k} {cs : List (Fin k)} {v w : Vertex k}
    (hv : cross b r cs v) (hw : cross b r cs w) : Within (cross b r cs) v w := by
  have hr (j : Fin k) : cross b r cs (.grid b r j) := ⟨r, j, rfl, .inl rfl⟩
  have horiz (j j' : Fin k) : Within (cross b r cs) (.grid b r j) (.grid b r j') :=
    along (.grid b r) _ hr
      (fun s t h => ⟨.horizontal b r s t h, .inl ⟨rfl, rfl⟩⟩) j j'
  have vert (j : Fin k) (hj : j ∈ cs) (i i' : Fin k) :
      Within (cross b r cs) (.grid b i j) (.grid b i' j) :=
    along (fun i => .grid b i j) _ (fun i => ⟨i, j, rfl, .inr hj⟩)
      (fun s t h => ⟨.vertical b j s t h, .inl ⟨rfl, rfl⟩⟩) i i'
  have project {i j : Fin k} (h : i = r ∨ j ∈ cs) :
      Within (cross b r cs) (.grid b i j) (.grid b r j) := by
    rcases h with h | h
    · subst i; exact .refl (hr j)
    · exact vert j h i r
  rcases hv with ⟨i, j, rfl, h⟩
  rcases hw with ⟨i', j', rfl, h'⟩
  exact (project h).trans ((horiz j j').trans (project h').symm)

def crossEgg (b r : Fin k) (cs : List (Fin k)) (hn : cs.Nodup) (hq : q ≤ cs.length) : Egg k q where
  block := b
  points := cross b r cs
  grid_only _ := fun ⟨i, j, he, _⟩ => ⟨i, j, he⟩
  connected _ _ := cross_connected
  cols := cs
  cols_nodup := hn
  card := hq
  top_present c hc := ⟨top c, c, rfl, .inr hc⟩

theorem local_hitting_lower (H : List (Vertex k)) (b : Fin k)
    (hhalf : 2*q ≤ k+1)
    (hits : ∀ E : Egg k q, ∃ v, v ∈ H ∧ E.points v) :
    q ≤ (localHits H b).length := by
  by_cases hn : q ≤ (localHits H b).length
  · exact hn
  · exfalso
    have hl : (localHits H b).length < q := by omega
    have hr := rows_len H b
    obtain ⟨r, hr'⟩ := exists_row H b (by omega)
    have hc := cols_len H b
    have hd := covered_cols_le H b
    let cs := avoidCols H b
    have hs : q ≤ cs.length := by
      change k ≤ (cols H b).length + cs.length at hd
      omega
    have hd' : cs.Nodup := filter_nodup (List.nodup_finRange _) _
    rcases hits (crossEgg b r cs hd' hs) with ⟨v, hm, i, j, rfl, h | h⟩
    · subst i; exact hr' (row_mem hm)
    · have hj : j ∉ cols H b := by simpa [cs, avoidCols] using (List.mem_filter.mp h).2
      exact hj (col_mem hm)

private theorem inBlock_disjoint (a b : Fin k) (hn : a ≠ b) (v : Vertex k) :
    (inBlock v b && ! inBlock v a) = inBlock v b := by
  cases v with
  | hub => rfl
  | middle => rfl
  | grid t r c =>
    by_cases h : t = b
    · subst t
      have h' : b ≠ a := Ne.symm hn
      simp [inBlock, h']
    · simp [inBlock, h]

private theorem count_fibers (bs : List (Fin k)) (H : List (Vertex k))
    (hn : bs.Nodup) (hq : ∀ b, b ∈ bs → q ≤ (localHits H b).length) :
    bs.length * q ≤ H.length := by
  induction bs generalizing H with
  | nil => simp
  | cons a bs ih =>
    have apart := List.nodup_cons.mp hn
    let H' := H.filter fun v => ! inBlock v a
    have eq (b : Fin k) (hb : b ∈ bs) :
        localHits H' b = localHits H b := by
      have ha : a ≠ b := fun h => apart.1 (h ▸ hb)
      simp only [localHits, H', List.filter_filter]
      exact List.filter_congr (fun v _ => inBlock_disjoint a b ha v)
    have hbnd := ih H' apart.2 (fun b hb => eq b hb ▸ hq b (List.mem_cons_of_mem a hb))
    have hpart := filter_partition H (inBlock · a)
    change (localHits H a).length + H'.length = H.length at hpart
    rw [List.length_cons, Nat.succ_mul]
    have hal := hq a List.mem_cons_self
    omega

theorem hitting_lower (H : List (Vertex k)) (hhalf : 2*q ≤ k+1)
    (hits : ∀ E : Egg k q, ∃ v, v ∈ H ∧ E.points v) :
    k*q ≤ H.length := by
  simpa using count_fibers (List.finRange k) H (List.nodup_finRange k)
    (fun b _ => local_hitting_lower H b hhalf hits)

/- Pick exactly one cut edge from each length-two spoke. -/
def chosenEdge (s : Vertex k → Bool) (b c t : Fin k) : Edge k :=
  if s (.middle b c t) = s .hub then .outer b c t else .inner b c t

private theorem chosenEdge_injective (s : Vertex k → Bool) (b : Fin k)
    {c c' t t' : Fin k}
    (h : chosenEdge s b c t = chosenEdge s b c' t') : c = c' ∧ t = t' := by
  unfold chosenEdge at h
  split at h <;> split at h <;> simp_all

private theorem chosenEdge_crossing (s : Vertex k → Bool) (b c t : Fin k)
    (hn : s (.grid b (top c) c) ≠ s .hub) :
    s (chosenEdge s b c t).src ≠ s (chosenEdge s b c t).dst := by
  unfold chosenEdge
  split <;> simp_all [Edge.src, Edge.dst]
  all_goals exact Ne.symm (by assumption)

private theorem nodup_map_of_inj (f : α → β) (h : ∀ a b, f a = f b → a = b)
    (l : List α) (hn : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun neq he => neq (h _ _ he)) hn)

private theorem nodup_flat_of_disjoint (f : α → List β)
    (hc : ∀ a, (f a).Nodup)
    (hd : ∀ a a', a ≠ a' → ∀ b, b ∈ f a → b ∉ f a')
    (l : List α) (hn : l.Nodup) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hc a, ih h.2, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨a', ha', hx'⟩ := List.mem_flatMap.mp hy
    exact hd a a' (fun e => h.1 (e ▸ ha')) x hx hx'

private theorem chosen_list_length (s : Vertex k → Bool) (b : Fin k) (cs : List (Fin k)) :
    (cs.flatMap (fun c => (List.finRange k).map (chosenEdge s b c))).length = cs.length * k := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
      List.length_cons, ih, Nat.succ_mul]
    omega

theorem cut_lower (E : Egg k q) (s : Vertex k → Bool) (D : List (Edge k))
    (away : ∀ v, E.points v → s v ≠ s .hub)
    (covers : ∀ e : Edge k, s e.src ≠ s e.dst → e ∈ D) :
    k*q ≤ D.length := by
  let choices := E.cols.flatMap (fun c => (List.finRange k).map (chosenEdge s E.block c))
  have hnd : choices.Nodup := by
    apply nodup_flat_of_disjoint _ _ _ _ E.cols_nodup
    · intro c
      exact nodup_map_of_inj _ (fun t t' h => (chosenEdge_injective _ _ h).2)
        _ (List.nodup_finRange k)
    · intro c c' hc e he he'
      obtain ⟨t, _, ht⟩ := List.mem_map.mp he
      obtain ⟨t', _, ht'⟩ := List.mem_map.mp he'
      exact hc (chosenEdge_injective _ _ (ht.trans ht'.symm)).1
  have hle : choices.length ≤ D.length := by
    apply hnd.length_le_of_subset
    intro e he
    obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp he
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
    exact covers _ (chosenEdge_crossing _ _ _ _ (away _ (E.top_present _ hc)))
  have h := chosen_list_length s E.block E.cols
  change choices.length = E.cols.length * k at h
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right k E.card) (h ▸ hle)

/-- The paper's scramble, with its hitting and egg cut lower bounds. The latter
is first expressed for a separating vertex bipartition and its crossing edges. -/
theorem grid_fan_lower_bound (k : Nat) :
    let q := (k+1)/2
    (∀ H : List (Vertex k), (∀ E : Egg k q, ∃ v, v ∈ H ∧ E.points v) → k*q ≤ H.length) ∧
    (∀ (E F : Egg k q) (s : Vertex k → Bool) (D : List (Edge k)),
      (∀ v, E.points v → s v = true) → (∀ v, F.points v → s v = false) →
      (∀ e : Edge k, s e.src ≠ s e.dst → e ∈ D) → k*q ≤ D.length) := by
  dsimp
  constructor
  · intro H h
    exact hitting_lower H (by omega) h
  · intro E F s D he hf hc
    cases h : s .hub with
    | false => exact cut_lower E s D (by simpa [h] using he) hc
    | true => exact cut_lower F s D (by simpa [h] using hf) hc


theorem edge_unique {e f : Edge k}
    (h : (e.src = f.src ∧ e.dst = f.dst) ∨ (e.src = f.dst ∧ e.dst = f.src)) : e = f := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
    cases e <;> cases f <;> simp [Edge.src, Edge.dst] at hs hd
  all_goals
    try (rcases hs with ⟨rfl, rfl, rfl⟩; simp_all; done)
    try (rcases hs with ⟨rfl, rfl, rfl⟩; simp_all; omega)
    try (rcases hs with ⟨rfl, rfl, rfl⟩; rcases hd with ⟨rfl, rfl, rfl⟩; omega)
    try (rcases hd with ⟨rfl, rfl, rfl⟩; simp_all; done)

inductive Reach (D : List (Edge k)) : Vertex k → Vertex k → Prop
  | refl (u) : Reach D u u
  | forward (e : Edge k) {u} : Reach D u e.src → e ∉ D → Reach D u e.dst
  | backward (e : Edge k) {u} : Reach D u e.dst → e ∉ D → Reach D u e.src

theorem Reach.trans (p : Reach D u v) (q : Reach D v w) : Reach D u w := by
  induction q with
  | refl _ => exact p
  | forward e _ he ih => exact .forward e (ih p) he
  | backward e _ he ih => exact .backward e (ih p) he

theorem Reach.symm (p : Reach D u v) : Reach D v u := by
  induction p with
  | refl _ => exact .refl _
  | forward e _ he ih => exact (Reach.backward e (.refl _) he).trans ih
  | backward e _ he ih => exact (Reach.forward e (.refl _) he).trans ih

/-- The same cut lower bound in the paper's edge-deletion formulation. -/
theorem deletion_lower (E F : Egg k q) (D : List (Edge k))
    (separate : ∀ v w, E.points v → F.points w → ¬ Reach D v w) :
    k*q ≤ D.length := by
  classical
  let s (v : Vertex k) : Bool := if Reach D .hub v then true else false
  have sh : s .hub = true := by simp [s, Reach.refl]
  have cover (e : Edge k) (hc : s e.src ≠ s e.dst) : e ∈ D := by
    by_cases he : e ∈ D
    · exact he
    · exfalso
      apply hc
      have iff : Reach D .hub e.src ↔ Reach D .hub e.dst :=
        ⟨fun h => .forward e h he, fun h => .backward e h he⟩
      by_cases hd : Reach D .hub e.src
      · simp [s, hd, iff.mp hd]
      · have ht := mt iff.mpr hd
        simp [s, hd, ht]
  by_cases h : ∃ v, E.points v ∧ Reach D .hub v
  · obtain ⟨v, hv, hr⟩ := h
    apply cut_lower F s D _ cover
    intro w hw
    have hnr : ¬ Reach D .hub w := fun h' => separate v w hv hw (hr.symm.trans h')
    rw [sh]
    simp [s, hnr]
  · apply cut_lower E s D _ cover
    intro v hv
    have hnr : ¬ Reach D .hub v := fun hp => h ⟨v, hv, hp⟩
    rw [sh]
    simp [s, hnr]

def pairs (l : List α) (m : List β) : List (α × β) :=
  l.flatMap (fun a => m.map (Prod.mk a))

private theorem pairs_length (l : List α) (m : List β) :
    (pairs l m).length = l.length * m.length := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    simp [pairs, Nat.succ_mul, Nat.add_comm] at ih ⊢
    rw [ih]

private theorem pairs_nodup (l : List α) (m : List β) (hl : l.Nodup) (hm : m.Nodup) :
    (pairs l m).Nodup := by
  apply nodup_flat_of_disjoint _ _ _ _ hl
  · intro a
    exact nodup_map_of_inj _ (fun b b' h => congrArg Prod.snd h) _ hm
  · intro a a' hn x hx hx'
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hx
    obtain ⟨b', _, hb'⟩ := List.mem_map.mp hx'
    exact hn (congrArg Prod.fst (hb.trans hb'.symm))

private theorem mem_pairs (ha : a ∈ l) (hb : b ∈ m) : (a,b) ∈ pairs l m :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

def triples (k : Nat) : List (Fin k × Fin k × Fin k) :=
  pairs (List.finRange k) (pairs (List.finRange k) (List.finRange k))

def vertices (k : Nat) : List (Vertex k) :=
  .hub :: ((triples k).map (fun ⟨b,r,c⟩ => .grid b r c) ++
            (triples k).map (fun ⟨b,c,t⟩ => .middle b c t))

theorem vertices_length (k : Nat) : (vertices k).length = 2*k^3+1 := by
  simp [vertices, triples, pairs_length, Nat.pow_succ, Nat.mul_assoc, Nat.two_mul]

theorem vertices_exhaustive (v : Vertex k) : v ∈ vertices k := by
  cases v with
  | hub => simp [vertices]
  | grid b r c =>
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨b,r,c⟩,
      mem_pairs (List.mem_finRange b) (mem_pairs (List.mem_finRange r) (List.mem_finRange c)), rfl⟩
  | middle b c t =>
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨⟨b,c,t⟩,
      mem_pairs (List.mem_finRange b) (mem_pairs (List.mem_finRange c) (List.mem_finRange t)), rfl⟩

theorem vertices_nodup (k : Nat) : (vertices k).Nodup := by
  have h : (triples k).Nodup := pairs_nodup _ _ (List.nodup_finRange _)
    (pairs_nodup _ _ (List.nodup_finRange _) (List.nodup_finRange _))
  apply List.nodup_cons.mpr
  constructor
  · simp [List.mem_append, List.mem_map]
  · apply List.nodup_append.mpr
    refine ⟨nodup_map_of_inj _ ?_ _ h, nodup_map_of_inj _ ?_ _ h, ?_⟩
    · rintro ⟨b,r,c⟩ ⟨b',r',c'⟩ h
      simpa using h
    · rintro ⟨b,c,t⟩ ⟨b',c',t'⟩ h
      simpa using h
    · intro a ha b hb he
      obtain ⟨⟨b,r,c⟩, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨b',c',t'⟩, _, hb'⟩ := List.mem_map.mp hb
      cases hb'.trans he.symm

theorem grid_fan_construction (k : Nat) :
    ((vertices k).Nodup ∧ (∀ v : Vertex k, v ∈ vertices k) ∧ (vertices k).length = 2*k^3+1) ∧
    (let q := (k+1)/2
     (∀ H : List (Vertex k), (∀ E : Egg k q, ∃ v, v ∈ H ∧ E.points v) → k*q ≤ H.length) ∧
     (∀ (E F : Egg k q) (D : List (Edge k)),
       (∀ v w, E.points v → F.points w → ¬ Reach D v w) → k*q ≤ D.length)) := by
  exact ⟨⟨vertices_nodup k, vertices_exhaustive, vertices_length k⟩,
    ⟨fun H h => hitting_lower H (by omega) h, deletion_lower⟩⟩

#print axioms grid_fan_construction
#print axioms edge_unique


/-! An integer straight-line drawing. The hub is on level 0, every spoke
subdivision on level 1, and grid vertices have level row+2. -/

def pack (a : Nat) (i : Fin k) : Nat := a*k+i.val

private theorem pack_strict {a b : Nat} (h : a < b) (i j : Fin k) :
    pack a i < pack b j := by
  have hb := Nat.mul_le_mul_right k (show a+1 ≤ b by omega)
  rw [Nat.succ_mul] at hb
  unfold pack
  omega

private theorem pack_inj {a b : Nat} {i j : Fin k} (h : pack a i = pack b j) :
    a = b ∧ i = j := by
  have ha : a = b := by
    by_cases h1 : a < b
    · have := pack_strict h1 i j
      omega
    · by_cases h2 : b < a
      · have := pack_strict h2 j i
        omega
      · omega
  subst b
  unfold pack at h
  exact ⟨rfl, Fin.ext (by omega)⟩

def x : Vertex k → Nat
  | .hub => 0
  | .grid b _ c => pack b.val c
  | .middle b c t => pack (pack b.val c) t

def y : Vertex k → Nat
  | .hub => 0
  | .grid _ r _ => r.val+2
  | .middle _ _ _ => 1

theorem coords_injective (u v : Vertex k) (hx : x u = x v) (hy : y u = y v) : u = v := by
  cases u <;> cases v <;> simp [x, y] at hx hy ⊢
  · exact ⟨Fin.ext (pack_inj hx).1, Fin.ext (by omega), (pack_inj hx).2⟩
  · exact ⟨Fin.ext (pack_inj (pack_inj hx).1).1, (pack_inj (pack_inj hx).1).2, (pack_inj hx).2⟩

theorem unit_layer (e : Edge k) :
    (y e.dst = y e.src ∧ x e.dst = x e.src + 1) ∨ y e.dst = y e.src + 1 := by
  cases e <;> simp [Edge.src, Edge.dst, x, y, pack, top] <;> omega

def ordered (e f : Edge k) : Prop :=
  x e.src ≤ x f.src ∧ x e.dst ≤ x f.dst

theorem layer_coherence (e f : Edge k)
    (he : y e.dst = y e.src + 1) (hf : y f.dst = y f.src + 1)
    (hy : y e.src = y f.src) :
    ordered e f ∨ ordered f e := by
  cases e <;> cases f <;> simp [Edge.src, Edge.dst, y, top] at he hf hy <;>
    simp [ordered, Edge.src, Edge.dst, x]
  · exact Nat.le_total _ _
  · exact Nat.le_total _ _
  · rename_i b c t b' c' t'
    rcases Nat.lt_trichotomy (pack b.val c) (pack b'.val c') with h | h | h
    · exact .inl ⟨Nat.le_of_lt (pack_strict h t t'), Nat.le_of_lt h⟩
    · rw [h]
      simp
      exact Nat.le_total _ _
    · exact .inr ⟨Nat.le_of_lt (pack_strict h t' t), Nat.le_of_lt h⟩

def aff (d n u v : Nat) : Nat := (d-n)*u+n*v

theorem aff_const {d n u : Nat} (hn : n ≤ d) :
    aff d n u u = d*u := by
  rw [aff, ← Nat.add_mul, Nat.sub_add_cancel hn]

theorem aff_succ {d n u : Nat} (hn : n ≤ d) :
    aff d n u (u+1) = d*u+n := by
  rw [aff, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hn]

theorem packed_decode {d n u : Nat} (hn : n < d) :
    (d*u+n)/d = u ∧ (d*u+n)%d = n := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  simp

/-- A point in the open segment, with integer scaled coordinates X,Y and common denominator d. -/
def Interior (e : Edge k) (d X Y : Nat) : Prop :=
  ∃ n, 0 < n ∧ n < d ∧ X = aff d n (x e.src) (x e.dst) ∧ Y = aff d n (y e.src) (y e.dst)

theorem no_vertex_in_interior (e : Edge k) (v : Vertex k) (d : Nat) :
    ¬ Interior e d (d*x v) (d*y v) := by
  rintro ⟨n, hn, hnd, hx, hy⟩
  rcases unit_layer e with ⟨_, hx'⟩ | hy'
  · rw [hx', aff_succ (by omega)] at hx
    have heq := congrArg (fun a : Nat => a % d) hx
    change (d*x v)%d = (d*x e.src+n)%d at heq
    rw [Nat.mul_mod_right, (packed_decode hnd).2] at heq
    omega
  · rw [hy', aff_succ (by omega)] at hy
    have heq := congrArg (fun a : Nat => a % d) hy
    change (d*y v)%d = (d*y e.src+n)%d at heq
    rw [Nat.mul_mod_right, (packed_decode hnd).2] at heq
    omega

private theorem aff_injective_of_ordered {d n a b a' b' : Nat}
    (hn : 0 < n) (hnd : n < d) (ha : a ≤ a') (hb : b ≤ b')
    (h : aff d n a b = aff d n a' b') : a = a' ∧ b = b' := by
  unfold aff at h
  have hna : (d-n)*a ≤ (d-n)*a' := Nat.mul_le_mul_left _ ha
  have hnb : n*b ≤ n*b' := Nat.mul_le_mul_left _ hb
  have heqa : (d-n)*a = (d-n)*a' := by omega
  have heqb : n*b = n*b' := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) heqa, Nat.eq_of_mul_eq_mul_left hn heqb⟩

theorem disjoint_open_edges (e f : Edge k) (d X Y : Nat)
    (he : Interior e d X Y) (hf : Interior f d X Y) : e = f := by
  obtain ⟨n, hn, hnd, hx, hy⟩ := he
  obtain ⟨m, hm, hmd, hx', hy'⟩ := hf
  have hX := hx.symm.trans hx'
  have hY := hy.symm.trans hy'
  rcases unit_layer e with ⟨heY, heX⟩ | heY <;> rcases unit_layer f with ⟨hfY, hfX⟩ | hfY
  · rw [heX, hfX, aff_succ (by omega), aff_succ (by omega)] at hX
    rw [heY, hfY, aff_const (by omega), aff_const (by omega)] at hY
    have hsx := congrArg (fun a : Nat => a / d) hX
    change (d*x e.src+n)/d = (d*x f.src+m)/d at hsx
    rw [(packed_decode hnd).1, (packed_decode hmd).1] at hsx
    have hsy := Nat.eq_of_mul_eq_mul_left (by omega) hY
    exact edge_unique (.inl ⟨coords_injective _ _ hsx hsy,
      coords_injective _ _ (by omega) (by omega)⟩)
  · rw [heY, hfY, aff_const (by omega), aff_succ (by omega)] at hY
    have h := congrArg (fun a : Nat => a % d) hY
    change (d*y e.src)%d = (d*y f.src+m)%d at h
    rw [Nat.mul_mod_right, (packed_decode hmd).2] at h
    omega
  · rw [heY, hfY, aff_succ (by omega), aff_const (by omega)] at hY
    have h := congrArg (fun a : Nat => a % d) hY
    change (d*y e.src+n)%d = (d*y f.src)%d at h
    rw [(packed_decode hnd).2, Nat.mul_mod_right] at h
    omega
  · rw [heY, hfY, aff_succ (by omega), aff_succ (by omega)] at hY
    have hsy := congrArg (fun a : Nat => a / d) hY
    change (d*y e.src+n)/d = (d*y f.src+m)/d at hsy
    rw [(packed_decode hnd).1, (packed_decode hmd).1] at hsy
    have hnm : n = m := by rw [hsy] at hY; omega
    subst m
    have hXX : x e.src = x f.src ∧ x e.dst = x f.dst := by
      rcases layer_coherence e f heY hfY hsy with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact aff_injective_of_ordered hn hnd ha hb hX
      · have this := aff_injective_of_ordered hn hnd ha hb hX.symm
        exact ⟨this.1.symm, this.2.symm⟩
    exact edge_unique (.inl ⟨coords_injective _ _ hXX.1 hsy,
      coords_injective _ _ hXX.2 (by omega)⟩)

#print axioms no_vertex_in_interior
#print axioms disjoint_open_edges

end PlanarScramble.GridFan
