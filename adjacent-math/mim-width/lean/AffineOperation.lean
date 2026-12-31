import OrdinaryWidth

namespace AffineWidth
open Tree

variable {n r s : Nat}

/-- The graph enumeration contains exactly n*r*s distinct vertices. -/
theorem allVertices_length (n r s : Nat) : (allVertices n r s).length=n*r*s := by
  unfold allVertices
  rw [List.length_flatMap]
  have he (v : Fin n) :
      ((List.finRange r).flatMap fun p => (List.finRange s).map fun j => (⟨v,p,j⟩ : Vertex n r s)).length=r*s := by
    rw [List.length_flatMap,sum_map_congr _ (g:=fun _ => s) (by intro p _; simp),
      sum_const,List.length_finRange]
  rw [sum_map_congr _ (fun v _ => he v),sum_const,List.length_finRange,Nat.mul_assoc]

theorem allVertices_nodup (n r s : Nat) : (allVertices n r s).Nodup := by
  unfold allVertices
  apply flatMap_leaves_nodup _ _ (List.nodup_finRange _)
  · intro v _
    apply flatMap_leaves_nodup _ _ (List.nodup_finRange _)
    · intro p _
      exact nodup_map_inj_tree _ _ (List.nodup_finRange _) (fun _ _ he => congrArg Vertex.layer he)
    · intro p _ q _ hp x hx hx'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨t,_,he⟩ := List.mem_map.mp hx'
      exact hp (congrArg Vertex.packet he).symm
  · intro v _ u _ hv x hx hx'
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hx'
    obtain ⟨t,_,he⟩ := List.mem_map.mp hq
    exact hv (congrArg Vertex.cloud he).symm

theorem operation_vertex_count (n k l : Nat) :
    (allVertices n (packetCount n k l) (layerCount k l)).length=
      n*(6*((k+l)*n+(k+l)))*(k+l) := by
  rw [allVertices_length,packetCount,layerCount]

/-- Edgeless graphs have width zero, including the empty graph. -/
theorem edgeless_width (G : Graph (Fin n)) (h : ∀ a b,¬G.adj a b) (j : Kind) :
    ordinaryWidth G j=0 := by
  classical
  by_cases hn : 0<n
  · have hz (A : Cut (Fin n)) (m : Mode) : value G A m=0 := by
      obtain ⟨L,hL,hLen⟩ := (value_optimal G A m).1
      cases L with
      | nil => exact hLen.symm
      | cons e L => exact False.elim (h _ _ (hL.1 e (by simp)).2.2)
    have hmeasure (A : Cut (Fin n)) : measure G A j=0 := by cases j <;> simp [measure,hz]
    obtain ⟨t,ht,_⟩ := exists_base_tree G j hn
    have hw := (ordinary_optimal G j hn).2 0 ⟨t,ht,fun C _ => by simp [hmeasure]⟩
    exact Nat.eq_zero_of_le_zero hw
  · simp [ordinaryWidth,hn]

theorem K2_width (j : Kind) : ordinaryWidth (completeGraph (Fin 2)) j=1 := by
  have hG : (completeGraph (Fin 2)).adj 0 1 := by change (0 : Fin 2)≠1; decide
  have hn : 0<2 := by decide
  have hopt := ordinary_optimal (completeGraph (Fin 2)) j hn
  obtain ⟨t,ht,hb⟩ := hopt.1
  have hlo := nonempty_graph_width_pos ht hb hG
  have hup : ∀ A : Cut (Fin 2), measure (completeGraph (Fin 2)) A j≤1 := by
    intro A
    classical
    by_cases hA : NontrivialCut A
    · cases j <;> simp [measure,complete_value A _ hA]
    · rw [measure_trivial_zero _ hA]; decide
  have h1 : WidthWitness (completeGraph (Fin 2)) j 1 := by
    exact ⟨finiteTree 1,⟨by rw [finiteTree_leaves]; exact List.nodup_finRange _,
      fun v => by rw [finiteTree_leaves]; exact List.mem_finRange _⟩,fun C _ => hup _⟩
  exact Nat.le_antisymm (hopt.2 1 h1) hlo

/-- The edgeless-input branch of the paper's operation is verified:
zero increment leaves it unchanged, and a positive increment is
realized by packing K2 with l original layers and no added layers. -/
theorem edgeless_operation (G : Graph (Fin n)) (h : ∀ a b,¬G.adj a b) (k l : Nat) :
    (l=0 → ∀ j,ordinaryWidth G j=k*ordinaryWidth G j+l) ∧
    (0<l → ∀ j,ordinaryCloudWidth (completeGraph (Fin 2)) l
        (packetCount 2 l 0) (layerCount l 0) j=k*ordinaryWidth G j+l) := by
  constructor
  · intro hzero j
    simp [edgeless_width G h j,hzero]
  · intro hl j
    have he : (completeGraph (Fin 2)).adj 0 1 := by change (0 : Fin 2)≠1; decide
    rw [actual_packet_operation _ he l 0 hl j,K2_width,edgeless_width G h j]
    simp

/-- One result type for the actual graph operation: original graph
if the input is edgeless and l=0, or a graph with explicit finite
packet/layer vertices in the two other cases. -/
inductive Output where
  | original (n : Nat) (G : Graph (Fin n))
  | packed (n : Nat) (G : Graph (Fin n)) (k r s : Nat)

def Output.carrier : Output → Type
  | .original n _ => Fin n
  | .packed n _ _ r s => Vertex n r s

def Output.graph (H : Output) : Graph H.carrier :=
  match H with
  | .original _ G => G
  | .packed _ G k _ _ => cloudGraph G k

noncomputable def Output.width : Output → Kind → Nat
  | .original _ G,j => ordinaryWidth G j
  | .packed _ G k r s,j => ordinaryCloudWidth G k r s j

noncomputable def affineOperation (G : Graph (Fin n)) (k l : Nat) : Output := by
  classical
  exact if h : ∃ a b,G.adj a b then
    .packed n G k (packetCount n k l) (layerCount k l)
  else if l=0 then .original n G
    else .packed 2 (completeGraph (Fin 2)) l (packetCount 2 l 0) (layerCount l 0)

/-- All integer affine operations requested in the ordinary source
question: the same actual graph works for all four width parameters,
including arbitrary edgeless and empty inputs. -/
theorem affine_operation_exact (G : Graph (Fin n)) (k l : Nat) (hk : 0<k) (j : Kind) :
    (affineOperation G k l).width j=k*ordinaryWidth G j+l := by
  classical
  unfold affineOperation
  split
  · rename_i h
    obtain ⟨a,b,he⟩ := h
    exact actual_packet_operation G he k l hk j
  · rename_i h
    have hz : ∀ a b,¬G.adj a b := fun a b he => h ⟨a,b,he⟩
    split
    · rename_i he
      exact (edgeless_operation G hz k l).1 he j
    · rename_i he
      exact (edgeless_operation G hz k l).2 (by omega) j

/-- Exact fixed-threshold reduction follows with no approximation
or arithmetic slack. Complexity of the source base problem is a
separate literature fact; this theorem proves the width equivalence. -/
theorem threshold_equivalence (G : Graph (Fin n)) (k l c : Nat) (hk : 0<k) (j : Kind) :
    (affineOperation G k l).width j≤k*c+l ↔ ordinaryWidth G j≤c := by
  rw [affine_operation_exact G k l hk]
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h) hk
  · intro h
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k h) l

/-- The operation has an executable finite branch test for input
graphs with decidable adjacency, rather than requiring a choice of
an edge or a proof of its absence. -/
def hasEdge (G : Graph (Fin n)) [DecidableRel G.adj] : Bool :=
  (List.finRange n).any fun a => (List.finRange n).any fun b => decide (G.adj a b)

theorem hasEdge_iff (G : Graph (Fin n)) [DecidableRel G.adj] :
    hasEdge G=true ↔ ∃ a b,G.adj a b := by
  simp [hasEdge,List.any_eq_true,List.mem_finRange]

def affineOperationExec (G : Graph (Fin n)) [DecidableRel G.adj] (k l : Nat) : Output :=
  if hasEdge G then .packed n G k (packetCount n k l) (layerCount k l)
  else if l=0 then .original n G
    else .packed 2 (completeGraph (Fin 2)) l (packetCount 2 l 0) (layerCount l 0)

theorem exec_eq (G : Graph (Fin n)) [DecidableRel G.adj] (k l : Nat) :
    affineOperationExec G k l=affineOperation G k l := by
  classical
  unfold affineOperationExec affineOperation
  by_cases h : hasEdge G=true
  · rw [ite_eq_left h,dite_eq_left ((hasEdge_iff G).mp h)]
  · rw [ite_eq_right h,dite_eq_right (fun hn => h ((hasEdge_iff G).mpr hn))]

theorem executable_affine_exact (G : Graph (Fin n)) [DecidableRel G.adj]
    (k l : Nat) (hk : 0<k) (j : Kind) :
    (affineOperationExec G k l).width j=k*ordinaryWidth G j+l := by
  rw [exec_eq,affine_operation_exact G k l hk]

#print axioms executable_affine_exact
#print axioms affine_operation_exact
#print axioms threshold_equivalence
#print axioms operation_vertex_count
end AffineWidth
