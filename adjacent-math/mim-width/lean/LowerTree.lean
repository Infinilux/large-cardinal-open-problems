import RepresentativeTree

namespace AffineWidth
open Tree

variable {n r s : Nat} {t : Tree (BigVertex n r s)}

/-- Every assigned representative side contains at least a third of
its cloud. The path case split treats equal, nested, and incomparable
edge locations, without a hidden geometric attachment assumption. -/
theorem Placement.fit_side_size (P : Placement t) (ht : ValidTree t)
    {q : Path} {u : Tree (BigVertex n r s)} (hq : t.atPath q=some u)
    {C : List (Fin n)} (hfit : P.Fits q C) (v : Fin n) :
    (s+1)*(r+1)≤3*cloudSideCount (cutOfList u.leaves) v (cutOfList C v) := by
  classical
  have hnu := (atPath_leaves_sublist hq).nodup ht.1
  have hnv := (atPath_leaves_sublist (P.valid v)).nodup ht.1
  have heq := weight_count v u.leaves hnu
  have htotal := two_cloud_counts (cutOfList u.leaves) v
  have hlo := P.low v
  have hhi := P.high v
  change totalWeight r s≤3*weight v (P.subtree v).leaves at hlo
  rw [Nat.mul_comm (s+1) (r+1)]
  change totalWeight r s≤_
  by_cases hv : v∈C
  · have hp := hfit.2 v hv
    have hsub := atPath_nested hq (P.valid v) hp
    have hw := weight_mono v hnv hsub.subset
    rw [heq] at hw
    simp [cutOfList,hv]
    omega
  · have hh : ¬q.IsPrefix (P.loc v) ∨ P.loc v=q := by
      by_cases h : q.IsPrefix (P.loc v)
      · by_cases e : P.loc v=q
        · exact .inr e
        · exact False.elim (hv (hfit.1 v h e))
      · exact .inl h
    have hvside : cutOfList C v=false := by simp [cutOfList,hv]
    rw [hvside]
    by_cases hn : (P.loc v).IsPrefix q
    · have hw := weight_mono v hnu (atPath_nested (P.valid v) hq hn).subset
      rw [heq] at hw
      omega
    · have hnot : ¬q.IsPrefix (P.loc v) := by
        rcases hh with hh|he
        · exact hh
        · exact False.elim (hn (by rw [he]; exact ⟨[],by simp⟩))
      have hd := atPath_disjoint ht.1 (P.valid v) hq hn hnot
      have hw := weight_disjoint_bound v hnv hnu hd
      omega

theorem value_le_vertex_count {G : Graph (Fin n)} (A : Cut (Fin n)) (m : Mode) :
    value G A m≤n := by
  obtain ⟨l,hl,hLen⟩ := (value_optimal G A m).1
  rw [← hLen]; exact matching_bound hl

theorem measure_le_vertex_count (G : Graph (Fin n)) (A : Cut (Fin n)) (t : Kind) :
    measure G A t≤n := by
  cases t
  · exact value_le_vertex_count _ _
  · exact Nat.le_trans (Nat.min_le_left _ _) (value_le_vertex_count _ _)
  · exact Nat.max_le.mpr ⟨value_le_vertex_count _ _,value_le_vertex_count _ _⟩
  · exact value_le_vertex_count _ _

theorem value_singleton_bound (G : Graph (Fin n)) (v : Fin n) (m : Mode) :
    value G (cutOfList [v]) m≤1 := by
  obtain ⟨L,hL,hLen⟩ := (value_optimal G (cutOfList [v]) m).1
  rw [← hLen]
  have hsub : L.map Prod.fst ⊆ [v] := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact decide_eq_true_eq.mp (hL.1 e he).1
  simpa using (matching_left_nodup hL).length_le_of_subset hsub

theorem measure_singleton_bound (G : Graph (Fin n)) (v : Fin n) (t : Kind) :
    measure G (cutOfList [v]) t≤1 := by
  cases t
  · exact value_singleton_bound G v _
  · exact Nat.le_trans (Nat.min_le_left _ _) (value_singleton_bound G v _)
  · exact Nat.max_le.mpr ⟨value_singleton_bound G v _,value_singleton_bound G v _⟩
  · exact value_singleton_bound G v _

theorem value_trivial_zero (G : Graph (Fin n)) {A : Cut (Fin n)} (h : ¬NontrivialCut A) (m : Mode) :
    value G A m=0 := by
  obtain ⟨L,hL,hLen⟩ := (value_optimal G A m).1
  cases L with
  | nil => exact hLen.symm
  | cons e l =>
    have he := hL.1 e (by simp)
    exact False.elim (h ⟨⟨e.1,he.1⟩,e.2,he.2.1⟩)

theorem measure_trivial_zero (G : Graph (Fin n)) {A : Cut (Fin n)} (h : ¬NontrivialCut A) (t : Kind) :
    measure G A t=0 := by cases t <;> simp [measure,value_trivial_zero G h]

/-- Dependent-size wrapper for the one-third lower cut bound. -/
theorem representative_cut_layers {G : Graph (Fin n)} {A : Cut (Fin n)}
    (h : NontrivialCut A) (k l : Nat) {B : Cut (Vertex n r s)} (kind : Kind)
    (he : s=k+l) (hs : 0<s) (hr : r=6*(s*n+s))
    (hw : cloudMeasure G k B kind≤s*n)
    (hsize : ∀ v,s*r≤3*cloudSideCount B v (A v)) :
    k*measure G A kind+l≤cloudMeasure G k B kind := by
  subst s
  exact representative_cut_bound h k l kind hs hr hw hsize

theorem Placement.fit_cut_bound (P : Placement t) (ht : ValidTree t)
    {G : Graph (Fin n)} {k l : Nat} (kind : Kind) {W : Nat}
    (he : s+1=k+l) (hr : r+1=6*((s+1)*n+(s+1)))
    (hw : W≤(s+1)*n) (hb : CloudTreeBound G k t kind W)
    {q : Path} {u : Tree (BigVertex n r s)} (hq : t.atPath q=some u)
    {C : List (Fin n)} (hfit : P.Fits q C) (hnon : NontrivialCut (cutOfList C)) :
    k*measure G (cutOfList C) kind+l≤W := by
  have hcl := hb u.leaves (atPath_cluster hq)
  exact Nat.le_trans (representative_cut_layers hnon k l kind he (by omega) hr
    (Nat.le_trans hcl hw) (P.fit_side_size ht hq hfit)) hcl

/-- Two distinct original vertices can be separated at one of their
balanced edges. Marks sharing that edge can be separated by the
subdivision; if paths are nested, choose the deeper one. -/
theorem Placement.separating_fit (P : Placement t) {a b : Fin n} (hne : a≠b) :
    ∃ q u C,t.atPath q=some u ∧ P.Fits q C ∧
      ((a∈C ∧ b∉C) ∨ (b∈C ∧ a∉C)) := by
  classical
  have aux (v w : Fin n) (hvw : v≠w)
      (h : ¬((P.loc v).IsPrefix (P.loc w) ∧ P.loc w≠P.loc v)) :
      ∃ q u C,t.atPath q=some u ∧ P.Fits q C ∧ v∈C ∧ w∉C := by
    let p := P.loc v
    let C := (List.finRange n).filter fun z => decide ((p.IsPrefix (P.loc z) ∧ P.loc z≠p) ∨ z=v)
    have hC (z : Fin n) : z∈C ↔ (p.IsPrefix (P.loc z) ∧ P.loc z≠p) ∨ z=v := by simp [C]
    refine ⟨p,P.subtree v,C,P.valid v,?_,(hC v).mpr (.inr rfl),?_⟩
    · refine ⟨fun z hz hn => (hC z).mpr (.inl ⟨hz,hn⟩),?_⟩
      intro z hz
      rcases (hC z).mp hz with he|rfl
      · exact he.1
      · exact ⟨[],by simp [p]⟩
    · intro hm
      rcases (hC w).mp hm with he|he
      · exact h he
      · exact hvw he.symm
  by_cases h : (P.loc a).IsPrefix (P.loc b) ∧ P.loc b≠P.loc a
  · have h' : ¬((P.loc b).IsPrefix (P.loc a) ∧ P.loc a≠P.loc b) := by
      intro hh
      have he := List.IsPrefix.eq_of_length h.1 (Nat.le_antisymm h.1.length_le hh.1.length_le)
      exact h.2 he.symm
    obtain ⟨q,u,C,hq,hC,hb,ha⟩ := aux b a (Ne.symm hne) h'
    exact ⟨q,u,C,hq,hC,.inr ⟨hb,ha⟩⟩
  · obtain ⟨q,u,C,hq,hC,ha,hb⟩ := aux a b hne h
    exact ⟨q,u,C,hq,hC,.inl ⟨ha,hb⟩⟩

/-- At least one real separating representative cut has an original
edge, so W≥s+1 also covers the new singleton-leaf cuts. -/
theorem Placement.width_ge_layers (P : Placement t) (ht : ValidTree t)
    {G : Graph (Fin n)} {a b : Fin n} (hedge : G.adj a b) {k l : Nat}
    (kind : Kind) {W : Nat}
    (he : s+1=k+l) (hr : r+1=6*((s+1)*n+(s+1)))
    (hw : W≤(s+1)*n) (hb : CloudTreeBound G k t kind W) :
    s+1≤W := by
  have hne : a≠b := by intro h; subst b; exact G.loopless a hedge
  obtain ⟨q,u,C,hq,hC,hsep⟩ := P.separating_fit hne
  have aux (e : Edge (Fin n)) (hx : Cross G (cutOfList C) e) : s+1≤W := by
    have hnon : NontrivialCut (cutOfList C) := ⟨⟨e.1,hx.1⟩,e.2,hx.2.1⟩
    have hh := P.fit_cut_bound ht kind he hr hw hb hq hC hnon
    have hv := measure_pos_of_edge kind hx
    have hz := Nat.mul_le_mul_left k hv
    rw [Nat.mul_one] at hz
    omega
  rcases hsep with ⟨ha,hb'⟩|⟨hb',ha⟩
  · exact aux (a,b) ⟨by simp [cutOfList,ha],by simp [cutOfList,hb'],hedge⟩
  · exact aux (b,a) ⟨by simp [cutOfList,hb'],by simp [cutOfList,ha],G.sym hedge⟩

/-- Entire lower-decomposition construction in the bounded-width
case. The recovered tree has actual distinct/exhaustive base leaves.
For each original edge cut, the lower affine inequality is proved. -/
theorem affine_lower_tree_small {G : Graph (Fin n)} {a b : Fin n} (hedge : G.adj a b)
    (t : Tree (BigVertex n r s)) (ht : ValidTree t)
    (kind : Kind) {k l W : Nat} (he : s+1=k+l)
    (hr : r+1=6*((s+1)*n+(s+1))) (hM : 2≤totalWeight r s)
    (hw : W≤(s+1)*n) (hb : CloudTreeBound G k t kind W) :
    ∃ u : Tree (Fin n),ValidTree u ∧ ∀ C∈u.clusters,k*measure G (cutOfList C) kind+l≤W := by
  let P := choosePlacement t ht hM
  obtain ⟨u,hu,hvalid⟩ := P.build_root_valid (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)
  have hW := P.width_ge_layers ht hedge kind he hr hw hb
  refine ⟨u,hvalid,?_⟩
  intro C hC
  have hcl : C∈oClusters (P.build t []) := by rw [hu]; exact hC
  rcases P.build_clusters t [] rfl hcl with ⟨v,rfl⟩|⟨q,w,hq,hfit⟩
  · have h1 := measure_singleton_bound G v kind
    have hh := Nat.mul_le_mul_left k h1
    rw [Nat.mul_one] at hh
    omega
  · classical
    by_cases hnon : NontrivialCut (cutOfList C)
    · exact P.fit_cut_bound ht kind he hr hw hb hq hfit hnon
    · rw [measure_trivial_zero G hnon kind,Nat.mul_zero,Nat.zero_add]
      omega

/-- If the enlarged decomposition has very large width, use the
universal base vertex-count bound and any valid original tree. -/
theorem affine_lower_tree {G : Graph (Fin n)} {a b : Fin n} (hedge : G.adj a b)
    (t : Tree (BigVertex n r s)) (ht : ValidTree t)
    (kind : Kind) {k l W : Nat} (he : s+1=k+l)
    (hr : r+1=6*((s+1)*n+(s+1))) (hM : 2≤totalWeight r s)
    (hb : CloudTreeBound G k t kind W) :
    ∃ u : Tree (Fin n),ValidTree u ∧ ∀ C∈u.clusters,k*measure G (cutOfList C) kind+l≤W := by
  by_cases hw : W≤(s+1)*n
  · exact affine_lower_tree_small hedge t ht kind he hr hM hw hb
  · have hn : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
    have hlarge : k*n+l≤W := by
      have hh := Nat.mul_le_mul_left l (show 1≤n by omega)
      rw [Nat.mul_one] at hh
      have hp : (s+1)*n=k*n+l*n := by rw [he,Nat.add_mul]
      omega
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨finiteTree n,⟨?_,?_⟩,?_⟩
      · rw [finiteTree_leaves]; exact List.nodup_finRange _
      · intro v; rw [finiteTree_leaves]; exact List.mem_finRange _
      · intro C _
        exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (measure_le_vertex_count G _ _)) l) hlarge

#print axioms affine_lower_tree
#print axioms Placement.fit_side_size
end AffineWidth
