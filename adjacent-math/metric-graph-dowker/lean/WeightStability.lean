import LandmarkRealization

namespace VertexDowker
open Lean.Grind Std
variable {V R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Walk.edgeCount {E : V → V → Prop} {a b : V} (p : Walk E a b) : Nat :=
  match p with
  | .nil _ => 0
  | .step _ q => q.edgeCount+1

theorem Walk.vertices_length {E : V → V → Prop} {a b : V} (p : Walk E a b) :
    p.vertices.length = p.edgeCount+1 := by
  induction p with
  | nil a => rfl
  | step h p ih => simp [Walk.vertices,Walk.edgeCount,ih]

theorem shortest_simple (G : MetricGraph V R) (hp : ∀ a b, G.E a b → 0 < G.weight a b)
    {a b : V} (p : Walk G.E a b) (hcost : p.cost G.weight = G.dist a b) :
    p.vertices.Nodup := by
  induction p with
  | nil a => simp [Walk.vertices]
  | @step a b c h q ih =>
    change (a :: q.vertices).Nodup
    rw [List.nodup_cons]
    have hqcost : q.cost G.weight = G.dist b c := by
      obtain ⟨r,hr⟩ := G.shortest b c
      have h1 := G.walk_lower b c q
      have h2 := G.walk_lower a c (.step h r)
      change G.dist a c ≤ G.weight a b + r.cost G.weight at h2
      change G.weight a b + q.cost G.weight = G.dist a c at hcost
      grind
    refine ⟨?_,ih hqcost⟩
    intro ha
    obtain ⟨l,r,he⟩ := Walk.split_at G q ha
    have hn := Walk.cost_nonneg G l
    have hw := hp a b h
    have hr := G.walk_lower a c r
    change G.weight a b + q.cost G.weight = G.dist a c at hcost
    grind

theorem nodup_length_le {A : Type} [DecidableEq A] {L M : List A}
    (hL : L.Nodup) (_hM : M.Nodup) (hsub : ∀ a ∈ L, a ∈ M) :
    L.length ≤ M.length := hL.length_le_of_subset hsub

-- Change the edge predicate using its pointwise equivalence, keeping
-- the vertex sequence, edge count and weights exactly.
def Walk.relabel {E E' : V → V → Prop} (hE : ∀ a b, E a b → E' a b)
    {a b : V} (p : Walk E a b) : Walk E' a b :=
  match p with
  | .nil a => .nil a
  | .step h q => .step (hE _ _ h) (q.relabel hE)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Walk.relabel_cost {E E' : V → V → Prop} (hE : ∀ a b, E a b → E' a b)
    {a b : V} (p : Walk E a b) (w : V → V → R) :
    (p.relabel hE).cost w = p.cost w := by
  induction p with
  | nil a => rfl
  | step h q ih => simp [Walk.relabel,Walk.cost,ih]

theorem Walk.cost_perturbation {E : V → V → Prop} {w w' : V → V → R} {eta : R}
    (h : ∀ a b, E a b → w' a b ≤ w a b + eta) {a b : V} (p : Walk E a b) :
    p.cost w' ≤ p.cost w + countR p.edgeCount*eta := by
  induction p with
  | nil a => simp [Walk.cost,Walk.edgeCount,countR,Semiring.zero_mul,AddCommMonoid.add_zero]
  | @step a b c he q ih =>
    have hw := h a b he
    change w' a b + q.cost w' ≤ w a b + q.cost w + (countR q.edgeCount+1)*eta
    grind

theorem countR_mono_forWeight {i j : Nat} (h : i ≤ j) : (countR i : R) ≤ countR j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i; exact IsPreorder.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact IsPreorder.le_refl _
    · have hl := ih (by omega)
      change (countR i : R) ≤ countR j+1
      have := OrderedRing.zero_lt_one (R := R)
      grind

theorem modified_dist_upper [DecidableEq V] (G G' : MetricGraph V R) (F : FiniteVertices V)
    (hE : ∀ a b, G.E a b ↔ G'.E a b)
    (hp : ∀ a b, G.E a b → 0 < G.weight a b) {eta : R} (hn : 0 ≤ eta)
    (h : ∀ a b, G.E a b → G'.weight a b ≤ G.weight a b + eta) (a b : V) :
    G'.dist a b ≤ G.dist a b + countR (F.vertices.length-1)*eta := by
  obtain ⟨p,hp'⟩ := G.shortest a b
  have hsimple := shortest_simple G hp p hp'
  have hlen := nodup_length_le hsimple F.nodup (fun x _ => F.cover x)
  rw [Walk.vertices_length] at hlen
  have hl : p.edgeCount ≤ F.vertices.length-1 := by omega
  have hle := OrderedRing.mul_le_mul_of_nonneg_right (countR_mono_forWeight (R := R) hl) hn
  have h' := Walk.cost_perturbation h p
  rw [hp'] at h'
  let q := p.relabel (fun a b h => (hE a b).mp h)
  have hdist := G'.walk_lower a b q
  have heq : q.cost G'.weight = p.cost G'.weight := Walk.relabel_cost _ _ _
  rw [heq] at hdist
  grind


def DistanceGap (G G' : MetricGraph V R) (delta : R) : Prop :=
  ∀ a b, G'.dist a b ≤ G.dist a b + delta ∧ G.dist a b ≤ G'.dist a b + delta

theorem weight_distanceGap [DecidableEq V] (G G' : MetricGraph V R) (F : FiniteVertices V)
    (hE : ∀ a b, G.E a b ↔ G'.E a b)
    (hp : ∀ a b, G.E a b → 0 < G.weight a b)
    (hp' : ∀ a b, G'.E a b → 0 < G'.weight a b)
    {eta : R} (hn : 0 ≤ eta)
    (h : ∀ a b, G.E a b → G'.weight a b ≤ G.weight a b+eta ∧ G.weight a b ≤ G'.weight a b+eta) :
    DistanceGap G G' (countR (F.vertices.length-1)*eta) :=
  fun a b => ⟨modified_dist_upper G G' F hE hp hn (fun a b hE => (h a b hE).1) a b,
    modified_dist_upper G' G F (fun a b => (hE a b).symm) hp' hn
      (fun a b hh => (h a b ((hE a b).mpr hh)).2) a b⟩

-- Arbitrary finite simplex (a list of landmark vertices) has a common witness.
def DowkerFace (G : MetricGraph V R) (r : R) (W L : V → Prop) (s : List V) : Prop :=
  (∀ x ∈ s, L x) ∧ ∃ w, W w ∧ ∀ x ∈ s, G.dist x w ≤ r

theorem face_inclusion {G G' : MetricGraph V R} {delta : R}
    (h : DistanceGap G G' delta) (r : R) (W L : V → Prop) (s : List V)
    (hs : DowkerFace G r W L s) : DowkerFace G' (r+delta) W L s := by
  obtain ⟨hL,w,hW,hws⟩ := hs
  refine ⟨hL,w,hW,fun x hx => ?_⟩
  have h1 := (h x w).1
  have h2 := hws x hx
  grind

-- Actual interleaving by identity inclusions, in all simplicial dimensions.
-- Composition is the literal double-shift inclusion because the vertex
-- maps are identities.
theorem dowker_weight_interleaving [DecidableEq V]
    (G G' : MetricGraph V R) (F : FiniteVertices V)
    (hE : ∀ a b, G.E a b ↔ G'.E a b)
    (hp : ∀ a b, G.E a b → 0 < G.weight a b)
    (hp' : ∀ a b, G'.E a b → 0 < G'.weight a b)
    {eta : R} (hn : 0 ≤ eta)
    (h : ∀ a b, G.E a b → G'.weight a b ≤ G.weight a b+eta ∧ G.weight a b ≤ G'.weight a b+eta)
    (W L : V → Prop) :
    let delta := countR (F.vertices.length-1)*eta
    ∀ r s, (DowkerFace G r W L s → DowkerFace G' (r+delta) W L s) ∧
      (DowkerFace G' r W L s → DowkerFace G (r+delta) W L s) := by
  intro delta r s
  have hgap := weight_distanceGap G G' F hE hp hp' hn h
  exact ⟨face_inclusion hgap r W L s,
    face_inclusion (fun a b => (hgap a b).symm) r W L s⟩

#print axioms modified_dist_upper
#print axioms dowker_weight_interleaving
end VertexDowker
