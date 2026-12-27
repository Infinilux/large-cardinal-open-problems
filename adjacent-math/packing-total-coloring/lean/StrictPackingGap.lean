import Std

namespace StrictPackingGap

/-- An undirected loopless graph presented by the two endpoints of each edge.
The endpoint order is immaterial. Parallel edges are permitted. -/
structure Graph (V : Type u) (E : Type v) where
  first : E → V
  second : E → V
  different : ∀ e, first e ≠ second e

variable {V : Type u} {E : Type v}

def Incident (G : Graph V E) (x : V) (e : E) : Prop :=
  x = G.first e ∨ x = G.second e

def Adj (G : Graph V E) (x y : V) : Prop :=
  x ≠ y ∧ ∃ e, Incident G x e ∧ Incident G y e

/-- The total graph: adjacency of original vertices, vertex/edge incidence,
or distinct edges with a shared endpoint. -/
def TotalAdj (G : Graph V E) : (V ⊕ E) → (V ⊕ E) → Prop
  | .inl x, .inl y => Adj G x y
  | .inl x, .inr f => Incident G x f
  | .inr e, .inl y => Incident G y e
  | .inr e, .inr f => e ≠ f ∧ ∃ x, Incident G x e ∧ Incident G x f

inductive Walk {α : Type w} (R : α → α → Prop) : α → α → Nat → Prop
  | nil : Walk R x x 0
  | cons : R x y → Walk R y z l → Walk R x z (l+1)

theorem Walk.one {α : Type w} {R : α → α → Prop} {x y : α} (h : R x y) :
    Walk R x y 1 := .cons h .nil

theorem Walk.snoc {α : Type w} {R : α → α → Prop} {x y z : α} {l : Nat}
    (w : Walk R x y l) (h : R y z) : Walk R x z (l+1) := by
  induction w with
  | nil => exact .one h
  | cons h₁ _ ih => exact .cons h₁ (ih h)

theorem Walk.rev {α : Type w} {R : α → α → Prop} {x y : α} {l : Nat}
    (hR : ∀ ⦃x y⦄, R x y → R y x) (w : Walk R x y l) :
    Walk R y x l := by
  induction w with
  | nil => exact .nil
  | cons h _ ih => exact ih.snoc (hR h)

theorem Walk.concat {α : Type w} {R : α → α → Prop} {x y z : α} {m n : Nat}
    (p : Walk R x y m) (q : Walk R y z n) : Walk R x z (m+n) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa only [Nat.succ_add] using Walk.cons h (ih q)

theorem vertex_walk {G : Graph V E} {x y : V} {l : Nat}
    (w : Walk (Adj G) x y l) : Walk (TotalAdj G) (.inl x) (.inl y) l := by
  induction w with
  | nil => exact .nil
  | cons h _ ih => exact .cons (show TotalAdj G (.inl _) (.inl _) from h) ih

theorem adj_symm {G : Graph V E} {x y : V} (h : Adj G x y) : Adj G y x := by
  obtain ⟨hn, e, hx, hy⟩ := h
  exact ⟨Ne.symm hn, e, hy, hx⟩

theorem total_adj_symm {G : Graph V E} {x y : V ⊕ E} (h : TotalAdj G x y) :
    TotalAdj G y x := by
  cases x <;> cases y
  · exact adj_symm h
  · exact h
  · exact h
  · obtain ⟨hn, a, hx, hy⟩ := h
    exact ⟨Ne.symm hn, a, hy, hx⟩

def Near {α : Type w} (R : α → α → Prop) (x y : α) (n : Nat) : Prop :=
  ∃ l, l ≤ n ∧ Walk R x y l

theorem Near.join {α : Type w} {R : α → α → Prop} {x y z : α} {m n : Nat}
    (p : Near R x y m) (q : Near R y z n) : Near R x z (m+n) := by
  obtain ⟨i, hi, wi⟩ := p
  obtain ⟨j, hj, wj⟩ := q
  exact ⟨i+j, Nat.add_le_add hi hj, wi.concat wj⟩

theorem shared_endpoint {G : Graph V E} {x : V} {e f : E}
    (he : Incident G x e) (hf : Incident G x f) :
    Near (TotalAdj G) (.inr e) (.inr f) 1 := by
  by_cases hh : e = f
  · subst f
    exact ⟨0, by decide, .nil⟩
  · exact ⟨1, Nat.le_refl _, .one ⟨hh, x, he, hf⟩⟩

theorem walk_between_edges {G : Graph V E} {x y : V} {l : Nat}
    (w : Walk (Adj G) x y l) {e f : E} (he : Incident G x e) (hf : Incident G y f) :
    Near (TotalAdj G) (.inr e) (.inr f) (l+1) := by
  induction w generalizing e with
  | nil => exact shared_endpoint he hf
  | cons h _ ih =>
    obtain ⟨_, g, hx, hy⟩ := h
    have h₁ := shared_endpoint he hx
    have h₂ := ih hy hf
    simpa only [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using h₁.join h₂

def Represents (G : Graph V E) (x : V) : V ⊕ E → Prop
  | .inl y => y = x
  | .inr e => Incident G x e

/-- A length-l vertex walk induces a total-graph walk of length at most l+1
between representatives, even when either representative is an edge. -/
theorem representatives_near {G : Graph V E} {x y : V} {l : Nat}
    (w : Walk (Adj G) x y l) {a b : V ⊕ E}
    (ha : Represents G x a) (hb : Represents G y b) :
    Near (TotalAdj G) a b (l+1) := by
  cases a with
  | inl a =>
    have ha' : a = x := ha
    subst a
    cases b with
    | inl b =>
      have hb' : b = y := hb
      subst b
      exact ⟨l, Nat.le_succ _, vertex_walk w⟩
    | inr b =>
      exact ⟨l+1, Nat.le_refl _, (vertex_walk w).snoc hb⟩
  | inr a =>
    cases b with
    | inl b =>
      have hb' : b = y := hb
      subst b
      exact ⟨l+1, Nat.le_refl _, .cons (show TotalAdj G (.inr a) (.inl x) from ha) (vertex_walk w)⟩
    | inr b => exact walk_between_edges w ha hb

def Packing {α : Type w} (R : α → α → Prop) (k : Nat) (c : α → Nat) : Prop :=
  (∀ x, 1 ≤ c x ∧ c x ≤ k) ∧
    ∀ x y l, x ≠ y → c x = c y → Walk R x y l → c x < l

def Colorable {α : Type w} (R : α → α → Prop) (k : Nat) : Prop :=
  ∃ c, Packing R k c

def Nonisolated (G : Graph V E) (x : V) : Prop := ∃ e, Incident G x e

theorem walk_head_nonisolated {G : Graph V E} {x y : V} {l : Nat}
    (w : Walk (Adj G) x y l) (hxy : x ≠ y) : Nonisolated G x := by
  cases w with
  | nil => exact (hxy rfl).elim
  | cons h _ =>
    obtain ⟨_, e, h, _⟩ := h
    exact ⟨e, h⟩

noncomputable def rep {G : Graph V E} (c : V ⊕ E → Nat) (x : V)
    (hx : Nonisolated G x) : V ⊕ E :=
  if c (.inl x) = 1 then .inr (Classical.choose hx) else .inl x

theorem rep_represents {G : Graph V E} (c : V ⊕ E → Nat) (x : V)
    (hx : Nonisolated G x) : Represents G x (rep c x hx) := by
  unfold rep
  split
  · exact Classical.choose_spec hx
  · exact rfl

theorem packing_adj_distinct {α : Type w} {R : α → α → Prop} {k : Nat}
    {c : α → Nat} (h : Packing R k c) {a b : α} (hne : a ≠ b) (hadj : R a b) :
    c a ≠ c b := by
  intro he
  have ht := h.2 a b 1 hne he (.one hadj)
  have hb := (h.1 a).1
  omega

theorem rep_color_at_least_two {G : Graph V E} {k : Nat}
    {c : V ⊕ E → Nat} (hc : Packing (TotalAdj G) k c) (x : V) (hx : Nonisolated G x) :
    2 ≤ c (rep c x hx) := by
  unfold rep
  split
  · rename_i h
    have hd : c (.inl x) ≠ c (.inr (Classical.choose hx)) :=
      packing_adj_distinct hc (by intro he; cases he) (Classical.choose_spec hx)
    have hb := (hc.1 (.inr (Classical.choose hx))).1
    omega
  · rename_i h
    have hb := (hc.1 (.inl x)).1
    omega

theorem reps_distinct {G : Graph V E} {k : Nat}
    {c : V ⊕ E → Nat} (hc : Packing (TotalAdj G) k c) {x y : V} (hxy : x ≠ y)
    (hx : Nonisolated G x) (hy : Nonisolated G y) : rep c x hx ≠ rep c y hy := by
  unfold rep
  by_cases cx : c (.inl x) = 1 <;> by_cases cy : c (.inl y) = 1 <;> simp [cx, cy]
  · intro he
    have hi : Incident G y (Classical.choose hx) := by
      rw [he]
      exact Classical.choose_spec hy
    have ha : TotalAdj G (.inl x) (.inl y) := ⟨hxy, _, Classical.choose_spec hx, hi⟩
    exact packing_adj_distinct hc (fun h => hxy (Sum.inl.inj h)) ha (cx.trans cy.symm)
  · exact hxy

open Classical in
noncomputable def vertexColors {G : Graph V E} (c : V ⊕ E → Nat) (x : V) : Nat :=
  if hx : Nonisolated G x then c (rep c x hx) - 1 else 1

theorem total_palette_two {G : Graph V E} {k : Nat} {c : V ⊕ E → Nat}
    (hc : Packing (TotalAdj G) k c) (e : E) : 2 ≤ k := by
  have hi : TotalAdj G (.inl (G.first e)) (.inr e) := Or.inl rfl
  have hd := packing_adj_distinct hc (by intro h; cases h) hi
  have ha := hc.1 (.inl (G.first e))
  have hb := hc.1 (.inr e)
  omega

/-- A total packing coloring with k colors on a graph having an edge always
yields a vertex packing coloring with k-1 colors, including isolated vertices. -/
theorem strict_total_gap (G : Graph V E) (e : E) (k : Nat) :
    Colorable (TotalAdj G) k → Colorable (Adj G) (k-1) := by
  rintro ⟨c, hc⟩
  have hk := total_palette_two hc e
  refine ⟨vertexColors (G := G) c, ?_, ?_⟩
  · intro x
    unfold vertexColors
    split
    · rename_i hx
      have h₁ := rep_color_at_least_two hc x hx
      have h₂ := (hc.1 (rep c x hx)).2
      omega
    · omega
  · intro x y l hxy he w
    have hx := walk_head_nonisolated w hxy
    have hy := walk_head_nonisolated (w.rev (fun {_ _} h => adj_symm h)) (Ne.symm hxy)
    have hr := reps_distinct hc hxy hx hy
    obtain ⟨s, hsl, ws⟩ :=
      representatives_near w (rep_represents c x hx) (rep_represents c y hy)
    simp only [vertexColors, dite_eq_left hx, dite_eq_left hy] at he
    simp only [vertexColors, dite_eq_left hx]
    have hcx := rep_color_at_least_two hc x hx
    have hcy := rep_color_at_least_two hc y hy
    have hcs : c (rep c x hx) = c (rep c y hy) := by omega
    have := hc.2 _ _ s hr hcs ws
    omega

#print axioms strict_total_gap

/-- The least feasible size of a finite palette, when such a palette exists. -/
def MinimumPalette {α : Type w} (R : α → α → Prop) (k : Nat) : Prop :=
  Colorable R k ∧ ∀ l, l < k → ¬ Colorable R l

theorem minimum_unique {α : Type w} {R : α → α → Prop} {a b : Nat}
    (ha : MinimumPalette R a) (hb : MinimumPalette R b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact (hb.2 a hab ha.1).elim
  · exact hab
  · exact (ha.2 b hab hb.1).elim

theorem vertex_minimum_lt_total (G : Graph V E) (e : E) {p k : Nat}
    (hp : MinimumPalette (Adj G) p) (hk : Colorable (TotalAdj G) k) : p < k := by
  have hc := strict_total_gap G e k hk
  have hb : p ≤ k-1 := Nat.le_of_not_gt fun h => hp.2 _ h hc
  obtain ⟨c, htc⟩ := hk
  have h₂ := total_palette_two htc e
  omega

theorem adj_empty {G : Graph V E} (he : ¬ Nonempty E) (x y : V) : ¬ Adj G x y := by
  rintro ⟨_, e, _, _⟩
  exact he ⟨e⟩

theorem total_adj_empty {G : Graph V E} (he : ¬ Nonempty E) (x y : V ⊕ E) :
    ¬ TotalAdj G x y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact adj_empty (G := G) he x y
    | inr e => exact (he ⟨e⟩).elim
  | inr e => exact (he ⟨e⟩).elim

theorem isolated_graph_one {α : Type w} {R : α → α → Prop} (a : α)
    (hR : ∀ x y, ¬ R x y) : MinimumPalette R 1 := by
  constructor
  · refine ⟨fun _ => 1, fun _ => ⟨Nat.le_refl 1, Nat.le_refl 1⟩, ?_⟩
    intro x y l hn _ w
    cases w with
    | nil => exact (hn rfl).elim
    | cons h _ => exact (hR _ _ h).elim
  · rintro l hl ⟨c, hc⟩
    have hb := hc.1 a
    omega

/-- For nonempty graphs with finite packing minima, equality holds exactly
when there are no edges. -/
theorem equality_iff_edgeless (G : Graph V E) (v : V) {p k : Nat}
    (hp : MinimumPalette (Adj G) p) (hk : MinimumPalette (TotalAdj G) k) :
    p = k ↔ ¬ Nonempty E := by
  constructor
  · intro he hh
    obtain ⟨e⟩ := hh
    have hl := vertex_minimum_lt_total G e hp hk.1
    omega
  · intro he
    have ha := minimum_unique hp (isolated_graph_one v (adj_empty he))
    have hb := minimum_unique hk (isolated_graph_one (.inl v) (total_adj_empty he))
    exact ha.trans hb.symm

#print axioms vertex_minimum_lt_total
#print axioms equality_iff_edgeless

end StrictPackingGap
