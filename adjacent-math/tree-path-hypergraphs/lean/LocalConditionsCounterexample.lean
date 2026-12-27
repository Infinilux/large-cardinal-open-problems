import Std

/-! A finite certificate for the five-point counterexample to the three
conditions following Theorem 3.2 of Chudnovsky–Nguyen–Scott–Seymour. -/

namespace TreePathHypergraphs.LocalConditions

abbrev Vertex := Fin 5
abbrev Hyperedge := Fin 3
abbrev Adjacency := Vertex → Vertex → Bool
abbrev Order4 := Vertex × Vertex × Vertex × Vertex

/-- The points 0 and 1 are shared; 2, 3 and 4 play the roles a, b and c. -/
def InEdge (e : Hyperedge) (v : Vertex) : Prop :=
  v ≠ (if e = 0 then 4 else if e = 1 then 2 else 3)

instance (e : Hyperedge) (v : Vertex) : Decidable (InEdge e v) :=
  inferInstanceAs (Decidable (v ≠ (if e = 0 then 4 else if e = 1 then 2 else 3)))

def Intersects (e f : Hyperedge) : Prop :=
  ∃ v, InEdge e v ∧ InEdge f v

/-- Every pairwise-intersecting subfamily has a common vertex. -/
def Helly : Prop :=
  ∀ F : Hyperedge → Prop,
    (∀ e f, F e → F f → Intersects e f) →
    ∃ v, ∀ e, F e → InEdge e v

theorem helly : Helly :=
  fun _ _ => ⟨0, fun e _ => shared e⟩
where
  shared : ∀ e, InEdge e (0 : Vertex) := by decide +kernel

/-- The intersection graph is complete (in particular on distinct indices). -/
theorem intersection_complete : ∀ e f : Hyperedge, Intersects e f :=
  fun e f => ⟨0, helly.shared e, helly.shared f⟩

/-- Every simple cycle of length at least four in the intersection graph
has a chord. Indices of a cycle in this definition are in cyclic order. -/
def Chordal : Prop :=
  ∀ (n : Nat) (p : Fin n → Hyperedge), 4 ≤ n →
    (∀ i j, p i = p j → i = j) →
    (∀ i j, (j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0)) →
      Intersects (p i) (p j)) →
    ∃ i j, i.val + 1 < j.val ∧ (i.val ≠ 0 ∨ j.val + 1 ≠ n) ∧
      Intersects (p i) (p j)

private theorem pigeonhole :
    ∀ a b c d : Hyperedge,
      a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  decide +kernel

theorem chordal : Chordal := by
  intro n p hn inj _
  let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 4) hn⟩
  let i1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 4) hn⟩
  let i2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 4) hn⟩
  let i3 : Fin n := ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 4) hn⟩
  have neq01 : i0 ≠ i1 := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have neq02 : i0 ≠ i2 := fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
  have neq03 : i0 ≠ i3 := fun h => (by decide : (0 : Nat) ≠ 3) (congrArg Fin.val h)
  have neq12 : i1 ≠ i2 := fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)
  have neq13 : i1 ≠ i3 := fun h => (by decide : (1 : Nat) ≠ 3) (congrArg Fin.val h)
  have neq23 : i2 ≠ i3 := fun h => (by decide : (2 : Nat) ≠ 3) (congrArg Fin.val h)
  rcases pigeonhole (p i0) (p i1) (p i2) (p i3) with h | h | h | h | h | h
  · exact (neq01 (inj _ _ h)).elim
  · exact (neq02 (inj _ _ h)).elim
  · exact (neq03 (inj _ _ h)).elim
  · exact (neq12 (inj _ _ h)).elim
  · exact (neq13 (inj _ _ h)).elim
  · exact (neq23 (inj _ _ h)).elim

def Interval (Q : Vertex → Prop) (p : Fin 4 → Vertex) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → Q (p i) → Q (p k) → Q (p j)

def LocalInterval : Prop :=
  ∀ e : Hyperedge, ∃ p : Fin 4 → Vertex,
    (∀ i j, p i = p j → i = j) ∧
    (∀ v, InEdge e v ↔ ∃ i, p i = v) ∧
    ∀ f : Hyperedge, Interval (fun v => InEdge e v ∧ InEdge f v) p

def localOrder (e : Hyperedge) (i : Fin 4) : Vertex :=
  if i = 1 then 0 else if i = 2 then 1 else if i = 0 then
    (if e = 0 then 2 else if e = 1 then 3 else 4)
  else (if e = 0 then 3 else if e = 1 then 4 else 2)

private theorem localInjective :
    ∀ (e : Hyperedge) (i j : Fin 4), localOrder e i = localOrder e j → i = j := by
  decide +kernel

private theorem localExact :
    ∀ (e : Hyperedge) (v : Vertex), InEdge e v ↔ ∃ i, localOrder e i = v := by
  decide +kernel

private theorem localConsecutive :
    ∀ (e f : Hyperedge) (i j k : Fin 4), i ≤ j → j ≤ k →
     (InEdge e (localOrder e i) ∧ InEdge f (localOrder e i)) →
     (InEdge e (localOrder e k) ∧ InEdge f (localOrder e k)) →
     (InEdge e (localOrder e j) ∧ InEdge f (localOrder e j)) := by
  decide +kernel

theorem localIntervals : LocalInterval :=
  fun e => ⟨localOrder e, localInjective e, localExact e, localConsecutive e⟩

private def word (o : Order4) : List Vertex := [o.1, o.2.1, o.2.2.1, o.2.2.2]
private def includesPoint (o : Order4) (v : Vertex) : Prop :=
  v = o.1 ∨ v = o.2.1 ∨ v = o.2.2.1 ∨ v = o.2.2.2
instance (o : Order4) (v : Vertex) : Decidable (includesPoint o v) :=
  inferInstanceAs (Decidable (v = o.1 ∨ v = o.2.1 ∨ v = o.2.2.1 ∨ v = o.2.2.2))

private def fitting (e : Hyperedge) (o : Order4) : Prop :=
  o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2.1 ∧ o.1 ≠ o.2.2.2 ∧
  o.2.1 ≠ o.2.2.1 ∧ o.2.1 ≠ o.2.2.2 ∧ o.2.2.1 ≠ o.2.2.2 ∧
  ∀ v, InEdge e v ↔ includesPoint o v
instance (e : Hyperedge) (o : Order4) : Decidable (fitting e o) := by
  unfold fitting
  infer_instance

private def followFrom (adj : Adjacency) (a : Vertex) : List Vertex → Bool
  | [] => true
  | b :: tl => adj a b && followFrom adj b tl

private def follow (adj : Adjacency) : List Vertex → Bool
  | [] => true
  | a :: tl => followFrom adj a tl

/-- Since each given hyperedge has four elements, a path representation orders
its four distinct vertices with consecutive vertices adjacent. On an acyclic
graph, no nonconsecutive edge of this order can be present. -/
def PathOn (adj : Adjacency) (e : Hyperedge) : Prop :=
  ∃ o : Order4, fitting e o ∧ follow adj (word o) = true

private def reversed (o : Order4) : Order4 := (o.2.2.2, o.2.2.1, o.2.1, o.1)

private def ps0 : List Order4 := [
  (0, 1, 2, 3),
  (0, 1, 3, 2),
  (0, 2, 1, 3),
  (0, 2, 3, 1),
  (0, 3, 1, 2),
  (0, 3, 2, 1),
  (1, 0, 2, 3),
  (1, 0, 3, 2),
  (1, 2, 0, 3),
  (1, 3, 0, 2),
  (2, 0, 1, 3),
  (2, 1, 0, 3)]
private def ps1 : List Order4 := [
  (0, 1, 3, 4),
  (0, 1, 4, 3),
  (0, 3, 1, 4),
  (0, 3, 4, 1),
  (0, 4, 1, 3),
  (0, 4, 3, 1),
  (1, 0, 3, 4),
  (1, 0, 4, 3),
  (1, 3, 0, 4),
  (1, 4, 0, 3),
  (3, 0, 1, 4),
  (3, 1, 0, 4)]
private def ps2 : List Order4 := [
  (0, 1, 2, 4),
  (0, 1, 4, 2),
  (0, 2, 1, 4),
  (0, 2, 4, 1),
  (0, 4, 1, 2),
  (0, 4, 2, 1),
  (1, 0, 2, 4),
  (1, 0, 4, 2),
  (1, 2, 0, 4),
  (1, 4, 0, 2),
  (2, 0, 1, 4),
  (2, 1, 0, 4)]

private def orders (e : Hyperedge) : List Order4 :=
  if e = 0 then ps0 else if e = 1 then ps1 else ps2

/-- The table contains one of each order and its reversal. -/
private theorem orderTable :
    ∀ (e : Hyperedge) (a b c d : Vertex), fitting e (a,b,c,d) →
    (orders e).any (fun p => decide (p = (a,b,c,d))) = true ∨
    (orders e).any (fun p => decide (p = reversed (a,b,c,d))) = true := by
  decide +kernel

private theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

private theorem followReverse (adj : Adjacency)
    (symm : ∀ a b, adj a b = adj b a) (o : Order4)
    (h : follow adj (word o) = true) : follow adj (word (reversed o)) = true := by
  rcases o with ⟨a,b,c,d⟩
  change (adj a b && (adj b c && (adj c d && true))) = true at h
  change (adj d c && (adj c b && (adj b a && true))) = true
  obtain ⟨hab, hbc_cd⟩ := andTrue h
  obtain ⟨hbc, hcd_t⟩ := andTrue hbc_cd
  obtain ⟨hcd, _⟩ := andTrue hcd_t
  rw [← symm c d, ← symm b c, ← symm a b, hcd, hbc, hab]
  rfl

private theorem any_of_mem {α : Type} {p : α → Bool} {x : α} {l : List α}
    (hx : x ∈ l) (hp : p x = true) : l.any p = true := by
  induction hx with
  | head _ =>
    change (p x || _) = true
    rw [hp]
    rfl
  | tail a _ ih =>
    change (p a || _) = true
    rw [ih]
    cases p a <;> rfl

private theorem mem_of_any {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.any p = true → ∃ x ∈ l, p x = true
  | [], h => Bool.noConfusion h
  | a :: as, h => by
    cases ha : p a
    · change (p a || as.any p) = true at h
      rw [ha] at h
      obtain ⟨x, hx, hh⟩ := mem_of_any (l := as) h
      exact ⟨x, .tail a hx, hh⟩
    · exact ⟨a, .head as, ha⟩

private def hasPath (adj : Adjacency) (e : Hyperedge) : Bool :=
  (orders e).any fun o => follow adj (word o)

private theorem hasPath_of_path (adj : Adjacency)
    (symm : ∀ a b, adj a b = adj b a) (e : Hyperedge) :
    PathOn adj e → hasPath adj e = true := by
  intro ⟨⟨a,b,c,d⟩, hf, hp⟩
  cases orderTable e a b c d hf with
  | inl hm =>
    obtain ⟨p, hm', he⟩ := mem_of_any hm
    have hpe := of_decide_eq_true he
    exact any_of_mem hm' (hpe.symm ▸ hp)
  | inr hm =>
    obtain ⟨p, hm', he⟩ := mem_of_any hm
    have hpe := of_decide_eq_true he
    exact any_of_mem hm' (hpe.symm ▸ followReverse adj symm (a,b,c,d) hp)

private def distinctB : List Vertex → Bool
  | [] => true
  | a :: tl => !(tl.any (fun b => Nat.beq a.val b.val)) && distinctB tl

/-- No repeated vertex, and each edge in the closed list is present. -/
def Cycle (adj : Adjacency) (vs : List Vertex) : Bool :=
  match vs with
  | [] => false
  | a :: tl => Nat.ble 3 vs.length && distinctB vs && follow adj ((a :: tl) ++ [a])

/-- A forest has no simple cycle (of any length). A connected simple tree is
in particular acyclic in this sense. Connectivity is not needed below. -/
def Acyclic (adj : Adjacency) : Prop :=
  ∀ vs, Cycle adj vs = false

private def cycleCandidates : List (List Vertex) := [
  [0, 1, 2],
  [0, 1, 3],
  [0, 1, 4],
  [0, 2, 3],
  [0, 2, 4],
  [0, 3, 4],
  [1, 2, 3],
  [1, 2, 4],
  [1, 3, 4],
  [2, 3, 4],
  [0, 1, 2, 3],
  [0, 1, 2, 4],
  [0, 1, 3, 2],
  [0, 1, 3, 4],
  [0, 1, 4, 2],
  [0, 1, 4, 3],
  [0, 2, 1, 3],
  [0, 2, 1, 4],
  [0, 2, 3, 4],
  [0, 2, 4, 3],
  [0, 3, 1, 4],
  [0, 3, 2, 4],
  [1, 2, 3, 4],
  [1, 2, 4, 3],
  [1, 3, 2, 4],
  [0, 1, 2, 3, 4],
  [0, 1, 2, 4, 3],
  [0, 1, 3, 2, 4],
  [0, 1, 3, 4, 2],
  [0, 1, 4, 2, 3],
  [0, 1, 4, 3, 2],
  [0, 2, 1, 3, 4],
  [0, 2, 1, 4, 3],
  [0, 2, 3, 1, 4],
  [0, 2, 4, 1, 3],
  [0, 3, 1, 2, 4],
  [0, 3, 2, 1, 4]]

private def hasCycle (adj : Adjacency) : Bool := cycleCandidates.any (Cycle adj)

private theorem noCandidates (adj : Adjacency) (h : Acyclic adj) :
    hasCycle adj = false := by
  cases hc : hasCycle adj
  · rfl
  · obtain ⟨vs, _, hv⟩ := mem_of_any hc
    exact Bool.noConfusion ((h vs).symm.trans hv)

/-- These are the ten possible unordered edges; all simple graphs on five
fixed named vertices have precisely one such representation. -/
structure Mask where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e23 : Bool
  e24 : Bool
  e34 : Bool

private def Mask.adj (g : Mask) (a b : Vertex) : Bool :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => g.e01
  | 0, 2 | 2, 0 => g.e02
  | 0, 3 | 3, 0 => g.e03
  | 0, 4 | 4, 0 => g.e04
  | 1, 2 | 2, 1 => g.e12
  | 1, 3 | 3, 1 => g.e13
  | 1, 4 | 4, 1 => g.e14
  | 2, 3 | 3, 2 => g.e23
  | 2, 4 | 4, 2 => g.e24
  | 3, 4 | 4, 3 => g.e34
  | _, _ => false

private def pack (a : Adjacency) : Mask :=
  ⟨a 0 1,a 0 2,a 0 3,a 0 4,a 1 2,a 1 3,a 1 4,a 2 3,a 2 4,a 3 4⟩

private theorem vertexCases :
    ∀ v : Vertex, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide +kernel

private theorem adj_pack (a : Adjacency) (symm : ∀ i j, a i j = a j i)
    (loops : ∀ i, a i i = false) (i j : Vertex) : (pack a).adj i j = a i j := by
  rcases vertexCases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases vertexCases j with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact (loops _).symm | exact symm _ _

private theorem followFrom_congr (a b : Adjacency) (h : ∀ i j, a i j = b i j) :
    ∀ i vs, followFrom a i vs = followFrom b i vs
  | _, [] => rfl
  | i, j :: ls => by
    change (a i j && followFrom a j ls) = (b i j && followFrom b j ls)
    rw [h i j, followFrom_congr a b h j ls]

private theorem follow_congr (a b : Adjacency) (h : ∀ i j, a i j = b i j) :
    ∀ vs, follow a vs = follow b vs
  | [] => rfl
  | i :: ls => followFrom_congr a b h i ls

private theorem cycle_congr (a b : Adjacency) (h : ∀ i j, a i j = b i j) :
    ∀ vs, Cycle a vs = Cycle b vs
  | [] => rfl
  | i::ls => by
    change (_ && _ && follow a ((i :: ls) ++ [i])) =
           (_ && _ && follow b ((i :: ls) ++ [i]))
    rw [follow_congr a b h]

private def badMask (g : Mask) : Bool :=
  hasPath g.adj 0 && hasPath g.adj 1 && hasPath g.adj 2 && !(hasCycle g.adj)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem maskCertificate :
    ∀ a b c d e f g h i j : Bool, badMask ⟨a,b,c,d,e,f,g,h,i,j⟩ = false := by
  decide +kernel

private theorem noBadMask (g : Mask) : badMask g = false := by
  rcases g with ⟨a,b,c,d,e,f,g,h,i,j⟩
  exact maskCertificate a b c d e f g h i j

/-- On this five-point ground set **no** simple acyclic graph supports all
three prescribed paths, not just the specific graphs in an external search. -/
theorem noAcyclicPathSupport (adj : Adjacency)
    (symm : ∀ i j, adj i j = adj j i) (loops : ∀ i, adj i i = false)
    (acyclic : Acyclic adj) : ¬ (∀ e, PathOn adj e) := by
  intro paths
  let g := pack adj
  have eq := adj_pack adj symm loops
  have gs : ∀ i j, g.adj i j = g.adj j i :=
    fun i j => (eq i j).trans ((symm i j).trans (eq j i).symm)
  have ga : Acyclic g.adj :=
    fun vs => (cycle_congr g.adj adj eq vs).trans (acyclic vs)
  have gp (e : Hyperedge) : PathOn g.adj e := by
    obtain ⟨o, hf, hw⟩ := paths e
    exact ⟨o, hf, (follow_congr g.adj adj eq (word o)).trans hw⟩
  have h0 := hasPath_of_path g.adj gs 0 (gp 0)
  have h1 := hasPath_of_path g.adj gs 1 (gp 1)
  have h2 := hasPath_of_path g.adj gs 2 (gp 2)
  have hc := noCandidates g.adj ga
  have yes : badMask g = true := by
    unfold badMask
    rw [h0,h1,h2,hc]
    rfl
  exact Bool.noConfusion ((noBadMask g).symm.trans yes)

theorem fivePointCounterexample :
    Helly ∧ Chordal ∧ LocalInterval ∧
    ∀ adj : Adjacency, (∀ i j, adj i j = adj j i) →
      (∀ i, adj i i = false) → Acyclic adj → ¬ (∀ e, PathOn adj e) :=
  ⟨helly, chordal, localIntervals, noAcyclicPathSupport⟩

#print axioms helly
#print axioms chordal
#print axioms localIntervals
#print axioms orderTable
#print axioms vertexCases
#print axioms noBadMask
#print axioms adj_pack
#print axioms noAcyclicPathSupport
#print axioms maskCertificate
#print axioms fivePointCounterexample

end TreePathHypergraphs.LocalConditions

