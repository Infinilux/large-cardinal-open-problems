import MarkerCompactness

namespace TraceIdeal
open Chromatic
abbrev Node := List Nat
abbrev Points := Nat → Prop

def Extends (b : Branch) : Node → Prop
  | [] => True
  | n :: s => b 0 = n ∧ Extends (fun i => b (i+1)) s

theorem extends_append {b : Branch} {s t : Node} (h : Extends b (s ++ t)) :
    Extends b s := by
  induction s generalizing b with
  | nil => trivial
  | cons n s ih => exact ⟨h.1,ih h.2⟩

def Trace (e : Nat → Branch) (X : Points) (s : Node) : Prop :=
  Unbounded (fun i => X i ∧ Extends (e i) s)

theorem trace_down {e : Nat → Branch} {X : Points} {s t : Node}
    (h : Trace e X (s ++ t)) : Trace e X s := by
  intro n
  obtain ⟨i,hi,hx,he⟩ := h n
  exact ⟨i,hi,hx,extends_append he⟩

theorem trace_mono {e : Nat → Branch} {X Y : Points} {s : Node}
    (h : Trace e X s) (hXY : ∀ i, X i → Y i) : Trace e Y s := by
  intro n
  obtain ⟨i,hi,hx,he⟩ := h n
  exact ⟨i,hi,hXY i hx,he⟩

theorem trace_union {e : Nat → Branch} {X Y : Points} {s : Node}
    (h : Trace e (fun i => X i ∨ Y i) s) : Trace e X s ∨ Trace e Y s := by
  classical
  by_cases hx : Trace e X s
  · exact Or.inl hx
  · right
    obtain ⟨N,hN⟩ := not_unbounded_bound hx
    intro n
    obtain ⟨i,hi,hxy,he⟩ := h (max N n)
    rcases hxy with hx | hy
    · exact False.elim (hN i (by omega) ⟨hx,he⟩)
    · exact ⟨i,by omega,hy,he⟩

-- A literal full infinitely branching tree with prescribed root. The
-- label at each step chooses an increasing list of actual child indices.
abbrev Labels := Node → Nat → Nat

def GoodLabels (f : Labels) : Prop := ∀ s, Increasing (f s)

def path (s : Node) (f : Labels) : Node → Node
  | [] => s
  | a :: p => path (s ++ [f [] a]) (fun q => f (a :: q)) p

theorem path_append (s : Node) (f : Labels) (p q : Node) :
    path s f (p ++ q) = path (path s f p) (fun t => f (p ++ t)) q := by
  induction p generalizing s f with
  | nil => rfl
  | cons a p ih => exact ih (s ++ [f [] a]) (fun q => f (a :: q))

theorem path_extension (s : Node) (f : Labels) (p : Node) (n : Nat) :
    path s f (p ++ [n]) = path s f p ++ [f p n] := by
  rw [path_append]
  simp [path]

theorem path_extends (s : Node) (f : Labels) (p : Node) :
    ∃ q, path s f p = s ++ q := by
  induction p generalizing s f with
  | nil => exact ⟨[],by simp [path]⟩
  | cons a p ih =>
    obtain ⟨q,hq⟩ := ih (s ++ [f [] a]) (fun q => f (a :: q))
    exact ⟨[f [] a] ++ q,by rw [← List.append_assoc]; exact hq⟩

def LaverPositive (e : Nat → Branch) (X : Points) (s : Node) : Prop :=
  ∃ f : Labels, GoodLabels f ∧ ∀ p, Trace e X (path s f p)

def LaverSmall (e : Nat → Branch) (X : Points) (s : Node) : Prop :=
  ¬ LaverPositive e X s

theorem positive_mono {e : Nat → Branch} {X Y : Points} {s : Node}
    (h : LaverPositive e X s) (he : ∀ i, X i → Y i) : LaverPositive e Y s := by
  obtain ⟨f,hf,htrace⟩ := h
  exact ⟨f,hf,fun p => trace_mono (htrace p) he⟩

theorem positive_subtree {e : Nat → Branch} {X : Points} {s : Node}
    {f : Labels} (hf : GoodLabels f) (ht : ∀ p, Trace e X (path s f p)) (p : Node) :
    LaverPositive e X (path s f p) := by
  refine ⟨fun q => f (p ++ q),fun q => hf _,fun q => ?_⟩
  rw [← path_append]
  exact ht _

-- Local equation of Theorem 8.2, in the paper's rooted Laver-tree
-- characterization of the trace ideal.
theorem local_equation {e : Nat → Branch} {X : Points} {s : Node} :
    LaverPositive e X s ↔ Unbounded (fun i => LaverPositive e X (s ++ [i])) := by
  constructor
  · rintro ⟨f,hf,ht⟩ n
    have hi : n ≤ f [] n := increasing_ge (hf []) n
    refine ⟨f [] n,hi,?_⟩
    exact positive_subtree hf ht [n]
  · intro h
    obtain ⟨a,ha,hm⟩ := unbounded_enumeration h
    let g : Nat → Labels := fun i => Classical.choose (hm i)
    have hg := fun i => Classical.choose_spec (hm i)
    let f : Labels := fun p => match p with
      | [] => a
      | i :: q => g i q
    refine ⟨f,fun p => ?_,fun p => ?_⟩
    · cases p with
      | nil => exact ha
      | cons i q => exact (hg i).1 q
    · cases p with
      | nil =>
        have ht : Trace e X (s ++ [a 0]) := (hg 0).2 []
        exact trace_down ht
      | cons i q => exact (hg i).2 q

-- A local section of X at child i is literally X restricted to the
-- corresponding cylinder, rather than an abstract positivity predicate.
def Section (e : Nat → Branch) (X : Points) (s : Node) : Points :=
  fun i => X i ∧ Extends (e i) s

theorem trace_section {e : Nat → Branch} {X : Points} {s t : Node} :
    Trace e (Section e X s) (s ++ t) ↔ Trace e X (s ++ t) := by
  constructor
  · intro h; exact trace_mono h (fun _ h => h.1)
  · intro h n
    obtain ⟨i,hi,hx,he⟩ := h n
    exact ⟨i,hi,⟨hx,extends_append he⟩,he⟩

theorem section_positive_iff {e : Nat → Branch} {X : Points} {s : Node} :
    LaverPositive e (Section e X s) s ↔ LaverPositive e X s := by
  constructor
  · intro h; exact positive_mono h (fun _ h => h.1)
  · rintro ⟨f,hf,htr⟩
    refine ⟨f,hf,fun p => ?_⟩
    obtain ⟨q,hq⟩ := path_extends s f p
    have ht := htr p
    rw [hq] at ht ⊢
    exact trace_section.mpr ht

theorem local_sections {e : Nat → Branch} {X : Points} {s : Node} :
    LaverPositive e X s ↔
      Unbounded (fun i => LaverPositive e (Section e X (s ++ [i])) (s ++ [i])) := by
  rw [local_equation]
  exact ⟨fun h n => by obtain ⟨i,hi,hp⟩ := h n; exact ⟨i,hi,section_positive_iff.mpr hp⟩,
    fun h n => by obtain ⟨i,hi,hp⟩ := h n; exact ⟨i,hi,section_positive_iff.mp hp⟩⟩


-- Pruning by reindexing children of an existing fully branching tree.
def walk (sel : Labels) (q : Node) : Node → Node
  | [] => q
  | a :: p => walk sel (q ++ [sel q a]) p

def pruneLabels (f sel : Labels) (q : Node) : Labels :=
  fun p i => f (walk sel q p) (sel (walk sel q p) i)

theorem walk_path (s : Node) (f sel : Labels) (q p : Node) :
    path (path s f q) (pruneLabels f sel q) p = path s f (walk sel q p) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    change path (path s f q ++ [f q (sel q a)]) (pruneLabels f sel (q ++ [sel q a])) p = _
    rw [← path_extension]
    exact ih (q ++ [sel q a])

theorem prune_good {f sel : Labels} (hf : GoodLabels f) (hs : GoodLabels sel) (q : Node) :
    GoodLabels (pruneLabels f sel q) :=
  fun _p i j h => hf _ _ _ (hs _ i j h)

-- The Laver-tree positive-set characterization is an ideal: finite
-- union closure is proved by pruning a putative union witness to nodes
-- that carry neither positive part.
theorem positive_union {e : Nat → Branch} {X Y : Points} {s : Node}
    (h : LaverPositive e (fun i => X i ∨ Y i) s) :
    LaverPositive e X s ∨ LaverPositive e Y s := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨f,hf,htrace⟩ := h
  let Bad := fun q : Node => ¬ LaverPositive e X (path s f q) ∧
    ¬ LaverPositive e Y (path s f q)
  have hroot : Bad [] := ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
  have hchild : ∀ q, Bad q → Unbounded (fun n => Bad (q ++ [n])) := by
    intro q hq
    have hX : ¬ Unbounded (fun i => LaverPositive e X (path s f q ++ [i])) :=
      fun h => hq.1 (local_equation.mpr h)
    have hY : ¬ Unbounded (fun i => LaverPositive e Y (path s f q ++ [i])) :=
      fun h => hq.2 (local_equation.mpr h)
    obtain ⟨N,hN⟩ := not_unbounded_bound hX
    obtain ⟨M,hM⟩ := not_unbounded_bound hY
    intro n
    let j := max n (max N M)
    have hj := increasing_ge (hf q) j
    refine ⟨j,by omega,?_⟩
    change ¬ LaverPositive e X (path s f (q ++ [j])) ∧
      ¬ LaverPositive e Y (path s f (q ++ [j]))
    rw [path_extension]
    exact ⟨hN (f q j) (by omega),hM (f q j) (by omega)⟩
  let sel : Labels := fun q =>
    if hq : Bad q then Classical.choose (unbounded_enumeration (hchild q hq)) else id
  have hsel : GoodLabels sel := by
    intro q
    by_cases hq : Bad q
    · simp only [sel,dite_eq_left hq]
      exact (Classical.choose_spec (unbounded_enumeration (hchild q hq))).1
    · simp only [sel,dite_eq_right hq]
      exact fun i j h => h
  have hstay : ∀ q, Bad q → ∀ p, Bad (walk sel q p) := by
    intro q hq p
    induction p generalizing q with
    | nil => exact hq
    | cons a p ih =>
      have hh : Bad (q ++ [sel q a]) := by
        simp only [sel,dite_eq_left hq]
        exact (Classical.choose_spec (unbounded_enumeration (hchild q hq))).2 a
      exact ih _ hh
  have hx : ∀ q, Bad q → Trace e X (path s f q) := by
    intro q hq
    apply Classical.byContradiction
    intro hnot
    apply hq.2
    refine ⟨pruneLabels f sel q,prune_good hf hsel q,fun p => ?_⟩
    rw [walk_path]
    have hbad := hstay q hq p
    have htr := htrace (walk sel q p)
    have hno : ¬ Trace e X (path s f (walk sel q p)) := by
      intro hh
      have hex : ∃ t, path s f (walk sel q p) = path s f q ++ t := by
        rw [← walk_path]
        exact path_extends _ _ _
      obtain ⟨t,ht⟩ := hex
      rw [ht] at hh
      exact hnot (trace_down hh)
    exact (trace_union htr).resolve_left hno
  apply hn
  left
  refine ⟨pruneLabels f sel [],prune_good hf hsel [],fun p => ?_⟩
  change Trace e X (path (path s f []) (pruneLabels f sel []) p)
  rw [walk_path]
  exact hx _ (hstay [] hroot p)

theorem small_union {e : Nat → Branch} {X Y : Points} {s : Node}
    (hx : LaverSmall e X s) (hy : LaverSmall e Y s) :
    LaverSmall e (fun i => X i ∨ Y i) s :=
  fun h => (positive_union h).elim hx hy

theorem small_mono {e : Nat → Branch} {X Y : Points} {s : Node}
    (h : LaverSmall e Y s) (he : ∀ i, X i → Y i) : LaverSmall e X s :=
  fun hh => h (positive_mono hh he)

theorem bounded_small {e : Nat → Branch} {X : Points} {s : Node} (h : ∃ N, ∀ n ≥ N, ¬X n) :
    LaverSmall e X s := by
  obtain ⟨N,hN⟩ := h
  rintro ⟨f,hf,ht⟩
  obtain ⟨i,hi,hx,_⟩ := ht [] N
  exact hN i hi hx

theorem empty_small (e : Nat → Branch) (s : Node) :
    LaverSmall e (fun _ => False) s :=
  bounded_small ⟨0,fun _ _ h => h⟩

theorem full_positive (e : Nat → Branch) (s : Node)
    (hd : ∀ t, Unbounded (fun i => Extends (e i) t)) :
    LaverPositive e (fun _ => True) s :=
  ⟨fun _ => id,fun _ i j h => h,fun p n => by
    obtain ⟨i,hi,he⟩ := hd (path s (fun _ => id) p) n
    exact ⟨i,hi,trivial,he⟩⟩

#print axioms local_equation
#print axioms local_sections
#print axioms small_union
end TraceIdeal
