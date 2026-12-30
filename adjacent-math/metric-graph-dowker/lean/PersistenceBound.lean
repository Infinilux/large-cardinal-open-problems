import MetricPaths

namespace VertexDowker
open Lean.Grind Std
variable {V C R : Type} [DecidableEq V] [IntModule C]
variable [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def RipsE (G : MetricGraph V R) (r : R) (a b : V) : Prop := G.dist a b ≤ r
def RipsT (G : MetricGraph V R) (r : R) (a b c : V) : Prop :=
  RipsE G r a b ∧ RipsE G r a c ∧ RipsE G r b c

def DowkerE (G : MetricGraph V R) (r : R) (L : V → Prop) (a b : V) : Prop :=
  L a ∧ L b ∧ ∃ w, G.dist a w ≤ r ∧ G.dist b w ≤ r

def DowkerT (G : MetricGraph V R) (r : R) (L : V → Prop) (a b c : V) : Prop :=
  L a ∧ L b ∧ L c ∧ ∃ w, G.dist a w ≤ r ∧ G.dist b w ≤ r ∧ G.dist c w ≤ r

noncomputable def geo (G : MetricGraph V R) (a b : V) : Walk G.E a b :=
  Classical.choose (G.shortest a b)

omit [DecidableEq V] in
theorem geo_cost (G : MetricGraph V R) (a b : V) : (geo G a b).cost G.weight = G.dist a b :=
  Classical.choose_spec (G.shortest a b)

omit [DecidableEq V] in
theorem geo_diam (G : MetricGraph V R) {a b x y : V}
    (hx : x ∈ (geo G a b).vertices) (hy : y ∈ (geo G a b).vertices) :
    G.dist x y ≤ G.dist a b := by
  have h := Walk.diameter_le_cost G (geo G a b) x y hx hy
  simpa only [geo_cost] using h

theorem Walk.cycle_is_cycle {E : V → V → Prop} {a : V} (p : Walk E a a) (k : C) :
    Cycle (p.chain k) := by
  intro x
  rw [p.boundary_eq]
  simp [vertexEval,AddCommGroup.sub_self]

theorem Walk.mapped_cycle {E : V → V → Prop} {a : V} (p : Walk E a a) (k : C) (f : V → V) :
    Cycle (mapChain f (p.chain k)) := by
  intro x
  rw [p.mapped_boundary]
  simp [vertexEval,AddCommGroup.sub_self]

theorem rips_basis_bounds (G : MetricGraph V R) (B : CycleBasis G C) (r : R)
    (hr : B.maxLength/2 ≤ r) (a : List (WeightedCycle G.E C))
    (ha : ∀ t ∈ a, t.loop ∈ B.cycles) : Bounds (RipsT G r) (basisChain a) := by
  induction a with
  | nil => exact ⟨[],by simp [FacesIn],fun _ _ => rfl⟩
  | cons t a ih =>
    have hB := B.length_bound t.loop (ha t (by simp))
    apply bounds_append _ (ih (fun x hx => ha x (by simp [hx])))
    apply cone_bounds t.loop.base (Walk.cycle_is_cycle t.loop.walk t.coeff)
    intro e he
    obtain ⟨hu,hv⟩ := t.loop.walk.edge_vertices t.coeff he
    have h1 := Walk.cycle_diameter G t.loop.walk t.loop.walk.start_mem hu
    have h2 := Walk.cycle_diameter G t.loop.walk t.loop.walk.start_mem hv
    have h3 := Walk.cycle_diameter G t.loop.walk hu hv
    exact ⟨by unfold RipsE; grind,by unfold RipsE; grind,by unfold RipsE; grind⟩

theorem rips_H1_zero (G : MetricGraph V R) (B : CycleBasis G C) (r : R)
    (hr : B.maxLength/2 ≤ r) : H1Zero (C := C) (RipsE G r) (RipsT G r) := by
  intro z hz hcyc
  let R := fun e : Edge V C => (geo G e.src e.dst).chain e.coeff
  let w := z.flatMap R
  have hgraph : EdgesIn G.E w := by
    intro e h
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp h
    exact (geo G a.src a.dst).edges_in a.coeff e he
  have hcycle : Cycle w := fun x => (expanded_boundary z R
    (fun e _ x => Walk.boundary_eq _ _ _) x).trans (hcyc x)
  obtain ⟨a,ha,he⟩ := B.spans w hgraph hcycle
  have hw := bounds_congr he (rips_basis_bounds G B r hr a ha)
  apply bounds_transfer (w := w) _ hw
  apply replace_bounds z R
  intro e he
  have hdist := hz e he
  apply cone_bounds e.src
  · intro x
    rw [boundary_append,boundary_neg,Walk.boundary_eq]
    change vertexEval e x + 0 + -vertexEval ⟨e.src,e.dst,e.coeff⟩ x = 0
    cases e; grind
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      subst t
      have h0 := G.refl e.src
      have hnon := G.dist_nonneg e.src e.dst
      exact ⟨by unfold RipsE at *; grind,hdist,hdist⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      obtain ⟨ha,hb⟩ := (geo G e.src e.dst).edge_vertices e.coeff hv
      exact ⟨scale_le_trans (geo_diam G (geo G e.src e.dst).start_mem ha) hdist,
        scale_le_trans (geo_diam G (geo G e.src e.dst).start_mem hb) hdist,
        scale_le_trans (geo_diam G ha hb) hdist⟩

structure Sample (V : Type) (G : MetricGraph V R) (L : V → Prop) (eps : R) where
  project : V → V
  lands : ∀ a, L (project a)
  retraction : ∀ a, L a → project a = a
  close : ∀ a, G.dist (project a) a ≤ eps

noncomputable def witness (G : MetricGraph V R) (r : R) (L : V → Prop) (a b : V) : V := by
  classical
  exact if h : DowkerE G r L a b then Classical.choose h.2.2 else a

omit [DecidableEq V] in
theorem witness_spec {G : MetricGraph V R} {r : R} {L : V → Prop} {a b : V}
    (h : DowkerE G r L a b) :
    G.dist a (witness G r L a b) ≤ r ∧ G.dist b (witness G r L a b) ≤ r := by
  unfold witness
  rw [dite_eq_left h]
  exact Classical.choose_spec h.2.2

omit [DecidableEq V] in
theorem Walk.join_vertices {E : V → V → Prop} {a b c : V} (p : Walk E a b) (q : Walk E b c) :
    ∀ x, x ∈ (p.join q).vertices → x ∈ p.vertices ∨ x ∈ q.vertices := by
  induction p with
  | nil a => exact fun x hx => Or.inr hx
  | step h p ih =>
    intro x hx
    rcases List.mem_cons.mp hx with h | hx
    · exact Or.inl (List.mem_cons.mpr (Or.inl h))
    · rcases ih q x hx with hh | hh
      · exact Or.inl (List.mem_cons.mpr (Or.inr hh))
      · exact Or.inr hh

noncomputable def witPath (G : MetricGraph V R) (r : R) (L : V → Prop) (a b : V) :
    Walk G.E a b := (geo G a (witness G r L a b)).join (geo G (witness G r L a b) b)

omit [DecidableEq V] in
theorem witPath_near {G : MetricGraph V R} {r : R} {L : V → Prop} {a b : V}
    (h : DowkerE G r L a b) {x : V} (hx : x ∈ (witPath G r L a b).vertices) :
    G.dist x (witness G r L a b) ≤ r := by
  let w := witness G r L a b
  have hs := witness_spec h
  rcases Walk.join_vertices (geo G a w) (geo G w b) x hx with h1 | h2
  · exact scale_le_trans (geo_diam G h1 (geo G a w).end_mem) hs.1
  · have hh := geo_diam G h2 (geo G w b).start_mem
    rw [G.symm w b] at hh
    exact scale_le_trans hh hs.2

omit [DecidableEq V] in
theorem projected_near {G : MetricGraph V R} {L : V → Prop} {eps r : R}
    (P : Sample V G L eps) {x w : V} (h : G.dist x w ≤ r) :
    G.dist (P.project x) w ≤ r+eps := by
  have h1 := G.triangle (P.project x) x w
  have h2 := P.close x
  grind

theorem dowker_basis_bounds (G : MetricGraph V R) (B : CycleBasis G C)
    {L : V → Prop} {eps s : R} (P : Sample V G L eps)
    (hs : B.maxLength/2+eps ≤ s) (a : List (WeightedCycle G.E C))
    (ha : ∀ t ∈ a, t.loop ∈ B.cycles) :
    Bounds (DowkerT G s L) (mapChain P.project (basisChain a)) := by
  induction a with
  | nil => exact ⟨[],by simp [FacesIn],fun _ _ => rfl⟩
  | cons t a ih =>
    change Bounds _ (mapChain P.project (t.loop.walk.chain t.coeff ++ basisChain a))
    rw [mapChain,List.map_append]
    apply bounds_append _ (ih (fun x hx => ha x (by simp [hx])))
    apply cone_bounds (P.project t.loop.base) (Walk.mapped_cycle t.loop.walk t.coeff P.project)
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨hu,hv⟩ := t.loop.walk.edge_vertices t.coeff hx
    have hb := B.length_bound t.loop (ha t (by simp))
    have h0 := Walk.cycle_diameter G t.loop.walk t.loop.walk.start_mem t.loop.walk.start_mem
    have h1 := Walk.cycle_diameter G t.loop.walk hu t.loop.walk.start_mem
    have h2 := Walk.cycle_diameter G t.loop.walk hv t.loop.walk.start_mem
    exact ⟨P.lands _,P.lands _,P.lands _,t.loop.base,
      scale_le_trans (projected_near P (r := B.maxLength/2) (by grind)) hs,
      scale_le_trans (projected_near P (r := B.maxLength/2) (by grind)) hs,
      scale_le_trans (projected_near P (r := B.maxLength/2) (by grind)) hs⟩

omit [DecidableEq V] [IntModule C] in
theorem map_flatMap {A : Type} (p : V → V) (R : A → Chain V C) (z : List A) :
    mapChain p (z.flatMap R) = z.flatMap (fun e => mapChain p (R e)) := by
  induction z with
  | nil => rfl
  | cons e z ih =>
    change mapChain p (R e ++ z.flatMap R) = mapChain p (R e) ++ z.flatMap (fun e => mapChain p (R e))
    rw [mapChain,List.map_append]
    exact congrArg (fun q => mapChain p (R e) ++ q) ih

-- Actual zero map on first cycles induced by increasing the Dowker scale.
theorem dowker_zero_map (G : MetricGraph V R) (B : CycleBasis G C)
    (vertices : List V) (hN : vertices.Nodup) (hAll : ∀ x, x ∈ vertices)
    {L : V → Prop} {eps r s : R} (P : Sample V G L eps)
    (hsr : r+eps ≤ s) (hsM : B.maxLength/2+eps ≤ s) (z : Chain V C)
    (hz : EdgesIn (DowkerE G r L) z) (hcyc : Cycle z) :
    Bounds (DowkerT G s L) z := by
  let R := fun e : Edge V C => (witPath G r L e.src e.dst).chain e.coeff
  let w := z.flatMap R
  let mapR := fun e => mapChain P.project (R e)
  have hgraph : EdgesIn G.E w := by
    intro e h
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp h
    exact (witPath G r L a.src a.dst).edges_in a.coeff e he
  have hcycle : Cycle w := fun x => (expanded_boundary z R
    (fun e _ x => Walk.boundary_eq _ _ _) x).trans (hcyc x)
  obtain ⟨a,ha,he⟩ := B.spans w hgraph hcycle
  have hw := bounds_congr (map_chainEq P.project vertices hN hAll he)
    (dowker_basis_bounds G B P hsM a ha)
  have hw' : Bounds (DowkerT G s L) (z.flatMap mapR) := by
    rw [← map_flatMap P.project R z]; exact hw
  apply bounds_transfer _ hw'
  apply replace_bounds z mapR
  intro e he
  have hE := hz e he
  have hsrc := P.retraction e.src hE.1
  have hdst := P.retraction e.dst hE.2.1
  let w := witness G r L e.src e.dst
  have hsample : ∀ x, x ∈ (witPath G r L e.src e.dst).vertices →
      G.dist (P.project x) w ≤ s :=
    fun x hx => scale_le_trans (projected_near P (witPath_near hE hx)) hsr
  have ha : G.dist e.src w ≤ s := by
    have hh := hsample _ (witPath G r L e.src e.dst).start_mem
    rwa [hsrc] at hh
  have hb : G.dist e.dst w ≤ s := by
    have hh := hsample _ (witPath G r L e.src e.dst).end_mem
    rwa [hdst] at hh
  apply cone_bounds e.src
  · intro x
    rw [boundary_append,boundary_neg]
    change boundary [e] x + -boundary (mapChain P.project ((witPath G r L e.src e.dst).chain e.coeff)) x = 0
    rw [Walk.mapped_boundary,hsrc,hdst]
    cases e
    simp only [boundary,sumBy,AddCommMonoid.add_zero]
    grind
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      subst t
      exact ⟨hE.1,hE.1,hE.2.1,w,ha,ha,hb⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      obtain ⟨h1,h2⟩ := (witPath G r L e.src e.dst).edge_vertices e.coeff hu
      exact ⟨hE.1,P.lands _,P.lands _,w,ha,hsample _ h1,hsample _ h2⟩

#print axioms rips_H1_zero
#print axioms dowker_zero_map
end VertexDowker
