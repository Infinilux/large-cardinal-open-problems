import CutMatching

namespace AffineWidth

structure Vertex (n r s : Nat) where
  cloud : Fin n
  packet : Fin r
  layer : Fin s
  deriving DecidableEq

variable {n r s : Nat}

def layerGraph (G : Graph (Fin n)) (k : Nat) (j : Fin s) : Graph (Fin n) :=
  if j.val<k then G else completeGraph (Fin n)

/-- The paper's packet-clique construction, with k original layers
and the remaining complete-graph layers. -/
def cloudAdj (G : Graph (Fin n)) (k : Nat) (a b : Vertex n r s) : Prop :=
  (a.cloud=b.cloud ∧ a.packet=b.packet ∧ a.layer≠b.layer) ∨
  (a.layer=b.layer ∧ (layerGraph G k a.layer).adj a.cloud b.cloud)

def cloudGraph (G : Graph (Fin n)) (k : Nat) : Graph (Vertex n r s) where
  adj := cloudAdj G k
  sym := by
    intro a b h
    rcases h with h|h
    · exact .inl ⟨h.1.symm,h.2.1.symm,Ne.symm h.2.2⟩
    · exact .inr ⟨h.1.symm,h.1 ▸ (layerGraph G k a.layer).sym h.2⟩
  loopless := by
    intro a h
    rcases h with h|h
    · exact h.2.2 rfl
    · exact (layerGraph G k a.layer).loopless _ h.2

def wholeCut (A : Cut (Fin n)) : Cut (Vertex n r s) := fun x => A x.cloud

def project (e : Edge (Vertex n r s)) : Edge (Fin n) := (e.1.cloud,e.2.cloud)

def allVertices (n r s : Nat) : List (Vertex n r s) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange r).flatMap fun p =>
      (List.finRange s).map fun j => ⟨v,p,j⟩

theorem mem_allVertices (a : Vertex n r s) : a∈allVertices n r s := by
  rcases a with ⟨v,p,j⟩
  exact List.mem_flatMap.mpr ⟨v,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨p,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩⟩

theorem cloud_bound (G : Graph (Fin n)) (k : Nat) (A : Cut (Vertex n r s)) (m : Mode)
    (l : List (Edge (Vertex n r s))) (h : Matching (cloudGraph G k) A m l) :
    l.length≤(allVertices n r s).length := by
  have hh := (matching_left_nodup h).length_le_of_subset
    (show l.map Prod.fst ⊆ allVertices n r s from fun a _ => mem_allVertices a)
  simpa using hh

noncomputable def cloudValue (G : Graph (Fin n)) (k : Nat)
    (A : Cut (Vertex n r s)) (m : Mode) : Nat :=
  Classical.choose (finite_optimal _ A m (allVertices n r s).length (cloud_bound G k A m))

theorem cloudValue_optimal (G : Graph (Fin n)) (k : Nat)
    (A : Cut (Vertex n r s)) (m : Mode) :
    Optimal (cloudGraph G k) A m (cloudValue G k A m) :=
  Classical.choose_spec (finite_optimal _ A m _ (cloud_bound G k A m))

/-- On a whole-cloud cut, every crossing edge is horizontal. -/
theorem horizontal_of_cross {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {e : Edge (Vertex n r s)} (h : Cross (cloudGraph G k) (wholeCut A) e) :
    e.1.layer=e.2.layer ∧ (layerGraph G k e.1.layer).adj e.1.cloud e.2.cloud := by
  rcases h.2.2 with h'|h'
  · have he : A e.1.cloud=true := h.1
    rw [h'.1,show A e.2.cloud=false from h.2.1] at he
    contradiction
  · exact h'

theorem project_cross {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {j : Fin s} {e : Edge (Vertex n r s)}
    (he : e.1.layer=j) (h : Cross (cloudGraph G k) (wholeCut A) e) :
    Cross (layerGraph G k j) A (project e) := by
  have hh := horizontal_of_cross h
  exact ⟨h.1,h.2.1,he ▸ hh.2⟩

theorem same_layer_adj {G : Graph (Fin n)} {k : Nat} {j : Fin s} {a b : Vertex n r s}
    (ha : a.layer=j) (hb : b.layer=j) :
    (cloudGraph G k).adj a b ↔ (layerGraph G k j).adj a.cloud b.cloud := by
  change cloudAdj G k a b ↔ _
  simp [cloudAdj,ha,hb]

theorem project_compatible {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {j : Fin s} {e f : Edge (Vertex n r s)} {m : Mode}
    (he : e.1.layer=j) (hf : f.1.layer=j)
    (he' : Cross (cloudGraph G k) (wholeCut A) e)
    (hf' : Cross (cloudGraph G k) (wholeCut A) f)
    (h : Compatible (cloudGraph G k) m e f) :
    Compatible (layerGraph G k j) m (project e) (project f) := by
  have he2 := (horizontal_of_cross he').1.symm.trans he
  have hf2 := (horizontal_of_cross hf').1.symm.trans hf
  exact ⟨fun hh => h.1 ((same_layer_adj he hf2).mpr hh),
    fun hh => h.2.1 ((same_layer_adj hf he2).mpr hh),
    fun hm hh => h.2.2.1 hm ((same_layer_adj he hf).mpr hh),
    fun hm hh => h.2.2.2 hm ((same_layer_adj he2 hf2).mpr hh)⟩

def layerEdges (j : Fin s) (l : List (Edge (Vertex n r s))) : List (Edge (Vertex n r s)) :=
  l.filter fun e => decide (e.1.layer=j)

theorem projected_matching {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {m : Mode} {l : List (Edge (Vertex n r s))}
    (h : Matching (cloudGraph G k) (wholeCut A) m l) (j : Fin s) :
    Matching (layerGraph G k j) A m ((layerEdges j l).map project) := by
  have hh := matching_sublist h (show (layerEdges j l).Sublist l from List.filter_sublist)
  apply matching_map project hh
  · intro e he hcross
    exact project_cross (decide_eq_true_eq.mp (List.mem_filter.mp he).2) hcross
  · intro e he f hf hc
    exact project_compatible (decide_eq_true_eq.mp (List.mem_filter.mp he).2)
      (decide_eq_true_eq.mp (List.mem_filter.mp hf).2) (hh.1 e he) (hh.1 f hf) hc

/-- Each cloud has one distinct, wholly available packet for every
layer, on its assigned original cut side. General cuts satisfying
this condition (not just whole-cloud cuts) admit the lift. -/
structure PacketChoice (A : Cut (Fin n)) (B : Cut (Vertex n r s)) where
  packet : Fin n → Fin s → Fin r
  distinct : ∀ v j j',j≠j' → packet v j≠packet v j'
  side : ∀ v j t,B ⟨v,packet v j,t⟩=A v

def embed {A : Cut (Fin n)} {B : Cut (Vertex n r s)}
    (P : PacketChoice A B) (j : Fin s) (v : Fin n) : Vertex n r s :=
  ⟨v,P.packet v j,j⟩

def liftEdge {A : Cut (Fin n)} {B : Cut (Vertex n r s)}
    (P : PacketChoice A B) (j : Fin s) (e : Edge (Fin n)) : Edge (Vertex n r s) :=
  (embed P j e.1,embed P j e.2)

def wholeChoice (A : Cut (Fin n)) (h : s≤r) : PacketChoice A (wholeCut (r:=r) (s:=s) A) where
  packet _ j := ⟨j.val,by omega⟩
  distinct _ j j' he hp := he (Fin.ext (congrArg (fun a : Fin r => a.val) hp))
  side _ _ _ := rfl

theorem embed_adj {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {B : Cut (Vertex n r s)} (P : PacketChoice A B) (j : Fin s) (u v : Fin n) :
    (cloudGraph G k).adj (embed P j u) (embed P j v) ↔ (layerGraph G k j).adj u v :=
  same_layer_adj rfl rfl

theorem embed_nonadj_different {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {B : Cut (Vertex n r s)} (P : PacketChoice A B) {j t : Fin s}
    (h : j≠t) (u v : Fin n) :
    ¬(cloudGraph G k).adj (embed P j u) (embed P t v) := by
  intro he
  rcases he with he|he
  · have huv : u=v := he.1
    subst v
    exact P.distinct u j t h he.2.1
  · exact h he.1

theorem lift_matching {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {B : Cut (Vertex n r s)} (P : PacketChoice A B) {j : Fin s} {m : Mode}
    {l : List (Edge (Fin n))} (h : Matching (layerGraph G k j) A m l) :
    Matching (cloudGraph G k) B m (l.map (liftEdge P j)) := by
  apply matching_map _ h
  · intro e _ he
    refine ⟨?_,?_,(embed_adj P j _ _).mpr he.2.2⟩
    · exact (P.side e.1 j j).trans he.1
    · exact (P.side e.2 j j).trans he.2.1
  · intro e _ f _ hc
    exact ⟨fun he => hc.1 ((embed_adj P j _ _).mp he),
      fun he => hc.2.1 ((embed_adj P j _ _).mp he),
      fun hm he => hc.2.2.1 hm ((embed_adj P j _ _).mp he),
      fun hm he => hc.2.2.2 hm ((embed_adj P j _ _).mp he)⟩

theorem lift_compatible_different {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {B : Cut (Vertex n r s)} (P : PacketChoice A B) {j t : Fin s}
    (h : j≠t) (m : Mode) (e f : Edge (Fin n)) :
    Compatible (cloudGraph G k) m (liftEdge P j e) (liftEdge P t f) :=
  ⟨embed_nonadj_different P h _ _,embed_nonadj_different P (Ne.symm h) _ _,
    fun _ => embed_nonadj_different P h _ _,fun _ => embed_nonadj_different P h _ _⟩

theorem matching_layers {G : Graph (Fin n)} {k : Nat} {A : Cut (Fin n)}
    {B : Cut (Vertex n r s)} (P : PacketChoice A B) (m : Mode)
    (L : Fin s → List (Edge (Fin n))) (h : ∀ j,Matching (layerGraph G k j) A m (L j))
    (js : List (Fin s)) (hn : js.Nodup) :
    Matching (cloudGraph G k) B m (js.flatMap fun j => (L j).map (liftEdge P j)) := by
  induction js with
  | nil => exact matching_nil _ _ _
  | cons j js ih =>
    have hh := List.nodup_cons.mp hn
    apply matching_append (lift_matching P (h j)) (ih hh.2)
    intro e he f hf
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨t,ht,hh'⟩ := List.mem_flatMap.mp hf
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hh'
    exact lift_compatible_different P (fun (he : j=t) => hh.1 (he.symm ▸ ht)) m a b

#print axioms projected_matching
#print axioms matching_layers
end AffineWidth
