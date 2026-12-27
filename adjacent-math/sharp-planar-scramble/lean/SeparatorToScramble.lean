import Std

namespace PlanarScramble.Upper

universe u v

/-- An explicitly enumerated, finite, simple undirected graph. Edge identifiers
are unique up to either orientation of their endpoints. -/
structure Graph (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V
  vertices : List V
  edges : List E
  vertex_complete : ∀ a, a ∈ vertices
  edge_complete : ∀ e, e ∈ edges
  vertex_nodup : vertices.Nodup
  edge_nodup : edges.Nodup
  no_loop : ∀ e, src e ≠ dst e
  simple : ∀ e f, ((src e = src f ∧ dst e = dst f) ∨
                  (src e = dst f ∧ dst e = src f)) → e = f

variable {V : Type u} {E : Type v} {G : Graph V E}

/-- Reachability using only permitted vertices and undirected edges. -/
inductive Walk (G : Graph V E) (vertices : V → Prop) (edges : E → Prop) : V → V → Prop
  | refl {a} : vertices a → Walk G vertices edges a a
  | forward {a} (e : E) : Walk G vertices edges a (G.src e) →
      edges e → vertices (G.dst e) → Walk G vertices edges a (G.dst e)
  | backward {a} (e : E) : Walk G vertices edges a (G.dst e) →
      edges e → vertices (G.src e) → Walk G vertices edges a (G.src e)

theorem Walk.finish (h : Walk G P K a b) : P b := by
  cases h with
  | refl h => exact h
  | forward _ _ _ h => exact h
  | backward _ _ _ h => exact h

theorem Walk.trans (h₁ : Walk G P K a b) (h₂ : Walk G P K b c) :
    Walk G P K a c := by
  induction h₂ with
  | refl _ => exact h₁
  | forward e _ he hp ih => exact .forward e ih he hp
  | backward e _ he hp ih => exact .backward e ih he hp

theorem Walk.mono (h : Walk G P K a b) (hP : ∀ x, P x → P' x)
    (hK : ∀ e, K e → K' e) : Walk G P' K' a b := by
  induction h with
  | refl hx => exact .refl (hP _ hx)
  | forward e _ he hp ih => exact .forward e ih (hK _ he) (hP _ hp)
  | backward e _ he hp ih => exact .backward e ih (hK _ he) (hP _ hp)

theorem Walk.keep_edges (h : Walk G P K a b)
    (hK : ∀ e, K e → P (G.src e) → P (G.dst e) → K' e) : Walk G P K' a b := by
  induction h with
  | refl ha => exact .refl ha
  | forward e h he hp ih => exact .forward e ih (hK e he h.finish hp) hp
  | backward e h he hp ih => exact .backward e ih (hK e he hp h.finish) hp

structure Scramble (G : Graph V E) where
  egg : (V → Prop) → Prop
  nonempty : ∀ A, egg A → ∃ a, A a
  connected : ∀ A, egg A → ∀ a b, A a → A b → Walk G A (fun _ => True) a b

def Hits (S : Scramble G) (H : List V) : Prop :=
  ∀ A, S.egg A → ∃ a, a ∈ H ∧ A a

def AfterDeletion (G : Graph V E) (D : List E) (a b : V) : Prop :=
  Walk G (fun _ => True) (fun e => e ∉ D) a b

/-- Two eggs wholly contained in different connected components after deleting D. -/
def EdgeCut (S : Scramble G) (D : List E) : Prop :=
  ∃ A B, S.egg A ∧ S.egg B ∧
    (∀ a a', A a → A a' → AfterDeletion G D a a') ∧
    (∀ b b', B b → B b' → AfterDeletion G D b b') ∧
    (∀ a b, A a → B b → ¬ AfterDeletion G D a b)

/-- The standard assertion that scramble order is at most m, phrased without
using an artificial finite value for an absent cut. -/
def OrderAtMost (S : Scramble G) (m : Nat) : Prop :=
  (∃ H : List V, Hits S H ∧ H.length ≤ m) ∨
  (∃ D : List E, EdgeCut S D ∧ D.length ≤ m)

noncomputable def component (G : Graph V E) (S : List V) (a : V) : List V := by
  classical
  exact G.vertices.filter fun b => decide (Walk G (· ∉ S) (fun _ => True) a b)

theorem mem_component :
    b ∈ component G S a ↔ Walk G (· ∉ S) (fun _ => True) a b := by
  classical
  simp [component, G.vertex_complete]

theorem component_nodup (G : Graph V E) (S : List V) (a : V) :
    (component G S a).Nodup := by
  classical
  exact G.vertex_nodup.filter _

def SmallComponents (G : Graph V E) (S : List V) (r : Nat) : Prop :=
  ∀ a, a ∉ S → (component G S a).length ≤ r

/-- All graph edges with one endpoint in A and the other in B. -/
def Between (G : Graph V E) (A B : List V) (e : E) : Prop :=
  (G.src e ∈ A ∧ G.dst e ∈ B) ∨ (G.dst e ∈ A ∧ G.src e ∈ B)

noncomputable def betweenEdges (G : Graph V E) (A B : List V) : List E := by
  classical
  exact G.edges.filter fun e => decide (Between G A B e)

theorem mem_betweenEdges :
    e ∈ betweenEdges G A B ↔ Between G A B e := by
  classical
  simp [betweenEdges, G.edge_complete]

theorem betweenEdges_nodup (G : Graph V E) (A B : List V) :
    (betweenEdges G A B).Nodup := by
  classical
  exact G.edge_nodup.filter _

/-- The planar bipartite sparsity premise. Kept explicit, not a postulate. -/
def BipartiteSparsity (G : Graph V E) : Prop :=
  ∀ A B : List V, A.Nodup → B.Nodup →
    (∀ x, x ∈ A → x ∉ B) →
    (betweenEdges G A B).length ≤ 2*(A.length+B.length)

/-- A path outside a vertex separator cannot leave its component. Conversely,
an edge from the component to any vertex outside it ends in the separator. -/
private theorem component_boundary (G : Graph V E) (a : V) (S : List V) (e : E) :
    (G.src e ∈ component G S a → G.dst e ∉ component G S a → G.dst e ∈ S) ∧
    (G.dst e ∈ component G S a → G.src e ∉ component G S a → G.src e ∈ S) := by
  constructor
  · intro hs hd
    by_cases h : G.dst e ∈ S
    · exact h
    · exact (hd (mem_component.mpr (.forward e (mem_component.mp hs) trivial h))).elim
  · intro hd hs
    by_cases h : G.src e ∈ S
    · exact h
    · exact (hs (mem_component.mpr (.backward e (mem_component.mp hd) trivial h))).elim

private theorem walk_keeps_subset {C : V → Prop} (h : Walk G P K a b)
    (hK : ∀ e, K e → (C (G.src e) ↔ C (G.dst e))) (ha : C a) : C b := by
  induction h with
  | refl _ => exact ha
  | forward e _ he _ ih => exact (hK e he).mp ih
  | backward e _ he _ ih => exact (hK e he).mpr ih

private theorem component_not_left (G : Graph V E) (a : V) (S : List V)
    (e : E) (he : e ∉ betweenEdges G (component G S a) S) :
    G.src e ∈ component G S a ↔ G.dst e ∈ component G S a := by
  have h := component_boundary G a S e
  constructor
  · intro hin
    by_cases hout : G.dst e ∈ component G S a
    · exact hout
    · exact (he (mem_betweenEdges.mpr (.inl ⟨hin, h.1 hin hout⟩))).elim
  · intro hin
    by_cases hout : G.src e ∈ component G S a
    · exact hout
    · exact (he (mem_betweenEdges.mpr (.inr ⟨hin, h.2 hin hout⟩))).elim

private theorem contained_in_component {T : Scramble G} (A : V → Prop) (hA : T.egg A) (ha : A a)
    (havoid : ∀ b, A b → b ∉ S) :
    ∀ b, A b → b ∈ component G S a := by
  intro b hb
  exact mem_component.mpr ((T.connected A hA a b ha hb).mono havoid (fun _ _ => trivial))

/-- The combinatorial separator-to-scramble implication, assuming only
the stated inter-part edge bound and a separator with components of size r.
In the cut alternative the edges really are deleted and the two eggs lie
in different connected components of the remaining graph. -/
theorem separator_order_bound (G : Graph V E) (T : Scramble G) (S : List V) (r : Nat)
    (hS : S.Nodup) (hsmall : SmallComponents G S r) (hbip : BipartiteSparsity G) :
    OrderAtMost T (2*(r+S.length)) := by
  classical
  by_cases hHit : Hits T S
  · exact .inl ⟨S, hHit, by omega⟩
  · have hA : ∃ A, T.egg A ∧ ∀ a, A a → a ∉ S := by
      by_cases h : ∃ A, T.egg A ∧ ∀ a, A a → a ∉ S
      · exact h
      · exfalso
        apply hHit
        intro A hA
        by_cases hh : ∃ a, a ∈ S ∧ A a
        · exact hh
        · exact (h ⟨A,hA,fun a ha hm => hh ⟨a,hm,ha⟩⟩).elim
    obtain ⟨A,hA,havoid⟩ := hA
    obtain ⟨a,ha⟩ := T.nonempty A hA
    let C := component G S a
    have hClen : C.length ≤ r := hsmall a (havoid a ha)
    have hAC : ∀ b, A b → b ∈ C := contained_in_component A hA ha havoid
    by_cases hh : Hits T (S ++ C)
    · exact .inl ⟨S ++ C, hh, by simp; omega⟩
    · have hB : ∃ B, T.egg B ∧ ∀ b, B b → b ∉ S ++ C := by
        by_cases hh' : ∃ B, T.egg B ∧ ∀ b, B b → b ∉ S ++ C
        · exact hh'
        · exfalso
          apply hh
          intro B hB
          by_cases hx : ∃ b, b ∈ S ++ C ∧ B b
          · exact hx
          · exact (hh' ⟨B,hB,fun b hb hm => hx ⟨b,hm,hb⟩⟩).elim
      obtain ⟨B,hB,hBavoid⟩ := hB
      let D := betweenEdges G C S
      have hdisj : ∀ b, b ∈ C → b ∉ S := fun _ hb => (mem_component.mp hb).finish
      have hD : D.length ≤ 2*(C.length+S.length) :=
        hbip C S (component_nodup G S a) hS hdisj
      have hCut : EdgeCut T D := by
        refine ⟨A,B,hA,hB,?_,?_,?_⟩
        · intro u v hu hv
          have p := T.connected A hA u v hu hv
          have p' : Walk G A (· ∉ D) u v := p.keep_edges (fun e _ hsrc hdst hin => by
            rcases mem_betweenEdges.mp hin with h | h
            · exact hdisj _ (hAC _ hdst) h.2
            · exact hdisj _ (hAC _ hsrc) h.2)
          exact p'.mono (fun _ _ => trivial) (fun _ h => h)
        · intro u v hu hv
          have p := T.connected B hB u v hu hv
          have p' : Walk G B (· ∉ D) u v := p.keep_edges (fun e _ hsrc hdst hin => by
            rcases mem_betweenEdges.mp hin with h | h
            · exact hBavoid _ hsrc (List.mem_append_right S h.1)
            · exact hBavoid _ hdst (List.mem_append_right S h.1))
          exact p'.mono (fun _ _ => trivial) (fun _ h => h)
        · intro u v hu hv hpath
          have hvC : v ∈ C := walk_keeps_subset hpath (component_not_left G a S) (hAC u hu)
          exact hBavoid v hv (List.mem_append_right S hvC)
      exact .inr ⟨D,hCut,by omega⟩

/-- An explicit family of separators with S.length ≤ c*t and r ≤ t gives
the bound 2(c+1)t; the intended choice is t ≈ N^(2/3). -/
theorem uniform_separator_order_bound (G : Graph V E) (T : Scramble G)
    (t c : Nat) (hbip : BipartiteSparsity G)
    (hsep : ∃ S : List V, S.Nodup ∧ S.length ≤ c*t ∧ SmallComponents G S t) :
    OrderAtMost T (2*(c+1)*t) := by
  obtain ⟨S, hS, hlen, hcomp⟩ := hsep
  have hlim : 2*(t+S.length) ≤ 2*(c+1)*t := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    omega
  rcases separator_order_bound G T S t hS hcomp hbip with ⟨H,hh,hH⟩ | ⟨D,hd,hD⟩
  · exact .inl ⟨H,hh,Nat.le_trans hH hlim⟩
  · exact .inr ⟨D,hd,Nat.le_trans hD hlim⟩

#print axioms separator_order_bound
#print axioms uniform_separator_order_bound

end PlanarScramble.Upper
