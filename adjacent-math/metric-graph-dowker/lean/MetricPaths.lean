import PathHomology

namespace VertexDowker
open Lean.Grind Std
variable {V C R : Type} [DecidableEq V] [IntModule C]
variable [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem scale_le_trans {a b c : R} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := IsPreorder.le_trans _ _ _ h h'

def Walk.cost {E : V → V → Prop} (w : V → V → R) {a b : V} (p : Walk E a b) : R :=
  match p with
  | .nil _ => 0
  | @Walk.step _ _ a b _ _ q => w a b + q.cost w

def Walk.join {E : V → V → Prop} {a b c : V} (p : Walk E a b) (q : Walk E b c) : Walk E a c :=
  match p with
  | .nil _ => q
  | .step h t => .step h (t.join q)

omit [DecidableEq V] in
omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Walk.cost_join {E : V → V → Prop} (w : V → V → R) {a b c : V}
    (p : Walk E a b) (q : Walk E b c) : (p.join q).cost w = p.cost w + q.cost w := by
  induction p with
  | nil a => simp [Walk.join,Walk.cost]; grind
  | step h p ih => simp only [Walk.join,Walk.cost,ih]; grind

structure MetricGraph (V R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] where
  E : V → V → Prop
  weight : V → V → R
  dist : V → V → R
  weight_nonneg : ∀ a b, E a b → 0 ≤ weight a b
  dist_nonneg : ∀ a b, 0 ≤ dist a b
  refl : ∀ a, dist a a = 0
  symm : ∀ a b, dist a b = dist b a
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c
  walk_lower : ∀ a b (p : Walk E a b), dist a b ≤ p.cost weight
  shortest : ∀ a b, ∃ p : Walk E a b, p.cost weight = dist a b

omit [DecidableEq V] in
theorem Walk.cost_nonneg (G : MetricGraph V R) {a b : V} (p : Walk G.E a b) :
    0 ≤ p.cost G.weight := by
  induction p with
  | nil a => exact (IsPreorder.le_refl _)
  | @step a b c h q ih =>
    have hw := G.weight_nonneg a b h
    change 0 ≤ G.weight a b + q.cost G.weight
    grind

omit [DecidableEq V] in
theorem Walk.diameter_le_cost (G : MetricGraph V R) {a b : V} (p : Walk G.E a b) :
    ∀ x y, x ∈ p.vertices → y ∈ p.vertices → G.dist x y ≤ p.cost G.weight := by
  induction p with
  | nil a =>
    intro x y hx hy
    simp [Walk.vertices] at hx hy
    subst x; subst y
    rw [G.refl]; exact (IsPreorder.le_refl _)
  | @step a b c h q ih =>
    intro x y hx hy
    have hn := Walk.cost_nonneg G q
    have hw := G.weight_nonneg a b h
    have he := G.walk_lower a b (.step h (.nil b))
    simp only [Walk.cost] at he
    change G.dist x y ≤ G.weight a b + q.cost G.weight
    rcases List.mem_cons.mp hx with hx' | hx'
    · subst x
      rcases List.mem_cons.mp hy with hy' | hy'
      · subst y; rw [G.refl]; grind
      · have hb := ih b y q.start_mem hy'
        have ht := G.triangle a b y
        grind
    · rcases List.mem_cons.mp hy with hy' | hy'
      · subst y
        have hb := ih x b hx' q.start_mem
        have ht := G.triangle x b a
        have hs := G.symm b a
        grind
      · have := ih x y hx' hy'
        grind

omit [DecidableEq V] in
theorem Walk.split_at (G : MetricGraph V R) {a b : V} (p : Walk G.E a b) {x : V}
    (hx : x ∈ p.vertices) :
    ∃ q : Walk G.E a x, ∃ r : Walk G.E x b,
      p.cost G.weight = q.cost G.weight + r.cost G.weight := by
  induction p with
  | nil a =>
    simp [Walk.vertices] at hx
    subst x
    exact ⟨.nil a,.nil a,by simp [Walk.cost]; grind⟩
  | @step a b c h p ih =>
    rcases List.mem_cons.mp hx with hx' | hx'
    · subst x; exact ⟨.nil a,.step h p,by simp [Walk.cost]; grind⟩
    · obtain ⟨q,r,he⟩ := ih hx'
      exact ⟨.step h q,r,by simp only [Walk.cost]; grind⟩

omit [DecidableEq V] in
theorem Walk.split_two (G : MetricGraph V R) {a b : V} (p : Walk G.E a b) {x y : V}
    (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) :
    (∃ l : Walk G.E a x, ∃ m : Walk G.E x y, ∃ r : Walk G.E y b,
      p.cost G.weight = l.cost G.weight + m.cost G.weight + r.cost G.weight) ∨
    (∃ l : Walk G.E a y, ∃ m : Walk G.E y x, ∃ r : Walk G.E x b,
      p.cost G.weight = l.cost G.weight + m.cost G.weight + r.cost G.weight) := by
  induction p with
  | nil a =>
    simp [Walk.vertices] at hx hy
    subst x; subst y
    exact Or.inl ⟨.nil a,.nil a,.nil a,by simp [Walk.cost]; grind⟩
  | @step a b c h p ih =>
    rcases List.mem_cons.mp hx with hx' | hx'
    · subst x
      obtain ⟨m,r,he⟩ := Walk.split_at G (.step h p) hy
      exact Or.inl ⟨.nil a,m,r,by simp only [Walk.cost] at he ⊢; grind⟩
    · rcases List.mem_cons.mp hy with hy' | hy'
      · subst y
        obtain ⟨m,r,he⟩ := Walk.split_at G (.step h p) (List.mem_cons.mpr (Or.inr hx'))
        exact Or.inr ⟨.nil a,m,r,by simp only [Walk.cost] at he ⊢; grind⟩
      · rcases ih hx' hy' with ⟨l,m,r,he⟩ | ⟨l,m,r,he⟩
        · exact Or.inl ⟨.step h l,m,r,by simp only [Walk.cost]; grind⟩
        · exact Or.inr ⟨.step h l,m,r,by simp only [Walk.cost]; grind⟩

omit [DecidableEq V] in
theorem Walk.cycle_diameter (G : MetricGraph V R) {a : V} (p : Walk G.E a a)
    {x y : V} (hx : x ∈ p.vertices) (hy : y ∈ p.vertices) :
    G.dist x y ≤ p.cost G.weight / 2 := by
  rcases Walk.split_two G p hx hy with ⟨l,m,r,he⟩ | ⟨l,m,r,he⟩
  · have h1 := G.walk_lower x y m
    have h2 := G.walk_lower y x (r.join l)
    rw [Walk.cost_join,G.symm y x] at h2
    grind
  · have h1 := G.walk_lower y x m
    have h2 := G.walk_lower x y (r.join l)
    rw [Walk.cost_join] at h2
    rw [G.symm y x] at h1
    grind

-- Relative path replacement: a chain of paths within the simplex of
-- an edge has its original boundary. All replacements can be coned
-- individually, then combined by the finite chain sum.
theorem replace_bounds {T : V → V → V → Prop} (z : Chain V C)
    (R : Edge V C → Chain V C)
    (h : ∀ e ∈ z, Bounds T ([e] ++ negChain (R e))) :
    Bounds T (z ++ negChain (z.flatMap R)) := by
  induction z with
  | nil => exact ⟨[],by simp [FacesIn],fun _ _ => rfl⟩
  | cons e z ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    apply bounds_congr (w := ([e] ++ negChain (R e)) ++ (z ++ negChain (z.flatMap R))) _
      (bounds_append he ht)
    intro x y
    simp only [List.flatMap_cons,eval_append,eval_neg]
    have he : eval (e::z) x y = eval [e] x y + eval z x y := by
      exact eval_append [e] z x y
    rw [he]
    grind

theorem expanded_boundary (z : Chain V C) (R : Edge V C → Chain V C)
    (h : ∀ e ∈ z, ∀ x, boundary (R e) x = vertexEval e x) :
    ∀ x, boundary (z.flatMap R) x = boundary z x := by
  intro x
  unfold boundary
  rw [sumBy_flatMap]
  exact sumBy_congr (fun e he => h e he x)

structure ClosedWalk {V : Type} (E : V → V → Prop) where
  base : V
  walk : Walk E base base

structure WeightedCycle {V : Type} (E : V → V → Prop) (C : Type) where
  loop : ClosedWalk E
  coeff : C

def basisChain {E : V → V → Prop} (a : List (WeightedCycle E C)) : Chain V C :=
  a.flatMap (fun t => t.loop.walk.chain t.coeff)

structure CycleBasis (G : MetricGraph V R) (C : Type) [IntModule C] where
  cycles : List (ClosedWalk G.E)
  spans : ∀ z : Chain V C, EdgesIn G.E z → Cycle z →
    ∃ a : List (WeightedCycle G.E C),
      (∀ t ∈ a, t.loop ∈ cycles) ∧ ChainEq z (basisChain a)
  maxLength : R
  nonneg : 0 ≤ maxLength
  length_bound : ∀ p ∈ cycles, p.walk.cost G.weight ≤ maxLength

#print axioms Walk.cycle_diameter
#print axioms replace_bounds
end VertexDowker
