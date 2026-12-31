import LowerTree

namespace AffineWidth
open Tree

variable {V : Type} {n r s : Nat}

/-- Reversing a cut exchanges the two one-sided flags and preserves
the actual matching correspondence. Thus orienting cuts by a root
does not change any of the four ordinary source measures. -/
def flip (m : Mode) : Mode := ⟨m.right,m.left⟩
def complement (A : Cut V) : Cut V := fun v => !A v
def reverseEdge (e : Edge V) : Edge V := (e.2,e.1)

theorem reverse_matching {G : Graph V} {A : Cut V} {m : Mode} {L : List (Edge V)}
    (h : Matching G A m L) :
    Matching G (complement A) (flip m) (L.map reverseEdge) := by
  refine ⟨?_,pairwise_map_on reverseEdge L h.2 ?_⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    have hh := h.1 d hd
    exact ⟨by simp [complement,reverseEdge,hh.2.1],by simp [complement,reverseEdge,hh.1],G.sym hh.2.2⟩
  · intro e _ f _ hc
    exact ⟨fun he => hc.2.1 (G.sym he),fun he => hc.1 (G.sym he),
      hc.2.2.2,hc.2.2.1⟩

theorem complement_involution (A : Cut V) : complement (complement A)=A := by
  funext v; simp [complement]

theorem flip_involution (m : Mode) : flip (flip m)=m := by cases m; rfl

theorem optimum_reverse {G : Graph V} {A : Cut V} {m : Mode} {w : Nat}
    (h : Optimal G A m w) : Optimal G (complement A) (flip m) w := by
  obtain ⟨L,hL,hLen⟩ := h.1
  refine ⟨⟨L.map reverseEdge,reverse_matching hL,by simp [hLen]⟩,?_⟩
  intro R hR
  have hh := reverse_matching hR
  rw [complement_involution,flip_involution] at hh
  simpa using h.2 _ hh

theorem value_reverse (G : Graph (Fin n)) (A : Cut (Fin n)) (m : Mode) :
    value G (complement A) (flip m)=value G A m :=
  optimal_unique (value_optimal _ _ _) (optimum_reverse (value_optimal _ _ _))

theorem cloudValue_reverse (G : Graph (Fin n)) (k : Nat)
    (A : Cut (Vertex n r s)) (m : Mode) :
    cloudValue G k (complement A) (flip m)=cloudValue G k A m :=
  optimal_unique (cloudValue_optimal _ _ _ _) (optimum_reverse (cloudValue_optimal _ _ _ _))

theorem measure_reverse (G : Graph (Fin n)) (A : Cut (Fin n)) (j : Kind) :
    measure G (complement A) j=measure G A j := by
  cases j
  · exact value_reverse G A mim
  · change min (value G (complement A) (flip upperRight)) (value G (complement A) (flip upperLeft))=_
    rw [value_reverse,value_reverse,Nat.min_comm]; rfl
  · change max (value G (complement A) (flip upperRight)) (value G (complement A) (flip upperLeft))=_
    rw [value_reverse,value_reverse,Nat.max_comm]; rfl
  · exact value_reverse G A sim

theorem cloudMeasure_reverse (G : Graph (Fin n)) (k : Nat)
    (A : Cut (Vertex n r s)) (j : Kind) :
    cloudMeasure G k (complement A) j=cloudMeasure G k A j := by
  cases j
  · exact cloudValue_reverse G k A mim
  · change min (cloudValue G k (complement A) (flip upperRight))
      (cloudValue G k (complement A) (flip upperLeft))=_
    rw [cloudValue_reverse,cloudValue_reverse,Nat.min_comm]; rfl
  · change max (cloudValue G k (complement A) (flip upperRight))
      (cloudValue G k (complement A) (flip upperLeft))=_
    rw [cloudValue_reverse,cloudValue_reverse,Nat.max_comm]; rfl
  · exact cloudValue_reverse G k A sim

/-- Elementary least-witness principle on natural numbers. -/
theorem nat_min_witness (p : Nat → Prop) (h : ∃ w,p w) :
    ∃ w,p w ∧ ∀ z,p z → w≤z := by
  classical
  have aux (w : Nat) : p w → ∃ a,p a ∧ ∀ z,p z → a≤z := by
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hw
      by_cases he : ∃ z,z<w ∧ p z
      · obtain ⟨z,hz,hp⟩ := he
        exact ih z hz hp
      · exact ⟨w,hw,fun z hz => by
          by_cases hn : w≤z
          · exact hn
          · exact False.elim (he ⟨z,by omega,hz⟩)⟩
  obtain ⟨w,hw⟩ := h
  exact aux w hw

def WidthWitness (G : Graph (Fin n)) (j : Kind) (w : Nat) : Prop :=
  ∃ t : Tree (Fin n),ValidTree t ∧ TreeBound G t j w

def CloudWidthWitness (G : Graph (Fin n)) (k : Nat) (r s : Nat) (j : Kind) (w : Nat) : Prop :=
  ∃ t : Tree (Vertex n r s),ValidTree t ∧ CloudTreeBound G k t j w

theorem exists_base_tree (G : Graph (Fin n)) (j : Kind) (hn : 0<n) :
    WidthWitness G j n := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨finiteTree n,⟨?_,?_⟩,?_⟩
    · rw [finiteTree_leaves]; exact List.nodup_finRange _
    · intro v; rw [finiteTree_leaves]; exact List.mem_finRange _
    · intro C _; exact measure_le_vertex_count _ _ _

theorem cloud_value_bound (G : Graph (Fin n)) (k : Nat) (B : Cut (Vertex n r s)) (m : Mode) :
    cloudValue G k B m≤(allVertices n r s).length := by
  obtain ⟨L,hL,hLen⟩ := (cloudValue_optimal G k B m).1
  rw [← hLen]
  exact cloud_bound _ _ _ _ _ hL

theorem cloud_measure_bound (G : Graph (Fin n)) (k : Nat) (B : Cut (Vertex n r s)) (j : Kind) :
    cloudMeasure G k B j≤(allVertices n r s).length := by
  cases j
  · exact cloud_value_bound _ _ _ _
  · exact Nat.le_trans (Nat.min_le_left _ _) (cloud_value_bound _ _ _ _)
  · exact Nat.max_le.mpr ⟨cloud_value_bound _ _ _ _,cloud_value_bound _ _ _ _⟩
  · exact cloud_value_bound _ _ _ _

theorem exists_cloud_tree (G : Graph (Fin n)) (k : Nat) (j : Kind) (hn : 0<n) :
    CloudWidthWitness G k (r+1) (s+1) j (allVertices n (r+1) (s+1)).length := by
  obtain ⟨t,ht,_⟩ := exists_base_tree G j hn
  exact ⟨t.bind (cloudTree (r:=r) (s:=s)),expand_valid ht,fun C _ => cloud_measure_bound _ _ _ _⟩

/-- The actual minimum over all valid rooted binary decompositions.
The empty graph's value is defined to be zero. -/
noncomputable def ordinaryWidth (G : Graph (Fin n)) (j : Kind) : Nat := by
  classical
  exact if hn : 0<n then Classical.choose (nat_min_witness (WidthWitness G j)
    ⟨n,exists_base_tree G j hn⟩) else 0

theorem ordinary_optimal (G : Graph (Fin n)) (j : Kind) (hn : 0<n) :
    WidthWitness G j (ordinaryWidth G j) ∧
      ∀ w,WidthWitness G j w → ordinaryWidth G j≤w := by
  unfold ordinaryWidth
  rw [dite_eq_left hn]
  exact Classical.choose_spec (nat_min_witness (WidthWitness G j) ⟨n,exists_base_tree G j hn⟩)

noncomputable def ordinaryCloudWidth (G : Graph (Fin n)) (k r s : Nat) (j : Kind) : Nat := by
  classical
  exact if h : ∃ w,CloudWidthWitness G k r s j w then
    Classical.choose (nat_min_witness _ h) else 0

theorem ordinary_cloud_optimal (G : Graph (Fin n)) (k : Nat) (j : Kind) (hn : 0<n) :
    CloudWidthWitness G k (r+1) (s+1) j (ordinaryCloudWidth G k (r+1) (s+1) j) ∧
      ∀ w,CloudWidthWitness G k (r+1) (s+1) j w → ordinaryCloudWidth G k (r+1) (s+1) j≤w := by
  have hex : ∃ w,CloudWidthWitness G k (r+1) (s+1) j w := ⟨_,exists_cloud_tree G k j hn⟩
  unfold ordinaryCloudWidth
  rw [dite_eq_left hex]
  exact Classical.choose_spec (nat_min_witness _ hex)

/-- Full exact ordinary affine width theorem for the actual packet
graph, with both optimum decompositions internally constructed. -/
theorem ordinary_affine_exact (G : Graph (Fin n)) {a b : Fin n} (hedge : G.adj a b)
    (k l : Nat) (hk : 0<k) (he : s+1=k+l)
    (hr : r+1=6*((s+1)*n+(s+1))) (hM : 2≤totalWeight r s) (j : Kind) :
    ordinaryCloudWidth G k (r+1) (s+1) j=k*ordinaryWidth G j+l := by
  have hn : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hbase := ordinary_optimal G j hn
  have hcloud := ordinary_cloud_optimal (r:=r) (s:=s) G k j hn
  obtain ⟨t,ht,hb⟩ := hbase.1
  have hw := nonempty_graph_width_pos ht hb hedge
  have hrs : s+1≤r+1 := by rw [hr]; omega
  obtain ⟨hvalid,hupper⟩ := affine_upper_tree ht j hb hw k l he hrs
  apply Nat.le_antisymm (hcloud.2 _ ⟨_,hvalid,hupper⟩)
  obtain ⟨T,hT,hB⟩ := hcloud.1
  let W := ordinaryCloudWidth G k (r+1) (s+1) j
  obtain ⟨u,hu,hlower⟩ := affine_lower_tree hedge T hT j he hr hM hB
  have hl : l≤W := by
    have hh := hlower u.leaves (leaf_cluster u)
    omega
  have hdiv : TreeBound G u j ((W-l)/k) := by
    intro C hC
    have hh := hlower C hC
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_comm]
    omega
  have hh := hbase.2 _ ⟨u,hu,hdiv⟩
  have hmul := Nat.mul_le_mul_left k hh
  have hcancel := Nat.mul_div_le (W-l) k
  omega

/-- Explicit polynomial replication count and layer count from the
paper. The minus-one parameters are for nonempty finite comb trees. -/
def layerCount (k l : Nat) : Nat := k+l
def packetCount (n k l : Nat) : Nat := 6*((k+l)*n+(k+l))

theorem actual_packet_operation (G : Graph (Fin n)) {a b : Fin n}
    (hedge : G.adj a b) (k l : Nat) (hk : 0<k) (j : Kind) :
    ordinaryCloudWidth G k (packetCount n k l) (layerCount k l) j=
      k*ordinaryWidth G j+l := by
  have hn : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have hs : 0<layerCount k l := by unfold layerCount; omega
  have hr : 0<packetCount n k l := by unfold packetCount; omega
  obtain ⟨r,hr'⟩ : ∃ r,packetCount n k l=r+1 := ⟨packetCount n k l-1,by omega⟩
  obtain ⟨s,hs'⟩ : ∃ s,layerCount k l=s+1 := ⟨layerCount k l-1,by omega⟩
  rw [hr',hs']
  have he : s+1=k+l := hs'.symm
  have hr'' : r+1=6*((s+1)*n+(s+1)) := by rw [he,← hr']; rfl
  have hM : 2≤totalWeight r s := by
    unfold totalWeight
    have hh : 2≤r+1 := by rw [hr'']; omega
    have hm := Nat.mul_le_mul_right (s+1) hh
    have hn' := Nat.mul_le_mul_left 2 (show 1≤s+1 by omega)
    simp at hn'
    omega
  exact ordinary_affine_exact G hedge k l hk he hr'' hM j

#print axioms ordinary_affine_exact
#print axioms actual_packet_operation
#print axioms measure_reverse
end AffineWidth
