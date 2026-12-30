import ExactGraphBurning

namespace BranchBurning

theorem maxCore_step (k t : Nat) (ht : 2≤t) : maxCore k t<maxCore k (t+1) := by
  unfold maxCore
  have he : t+1-1=(t-1)+1 := by omega
  have hdiv : (t-2)/(k-2)≤(t+1-2)/(k-2) := Nat.div_le_div_right (by omega)
  rw [he,List.range_succ,sumN_append]
  simp only [sumN,Nat.add_zero]
  have hp := ballSize_pos k (t-1)
  omega

theorem maxCore_mono (k s t : Nat) (hs : 2≤s) (hst : s≤t) :
    maxCore k s≤maxCore k t := by
  have aux : ∀ n, maxCore k s≤maxCore k (s+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (maxCore_step k (s+n) (by omega)))
  have h := aux (t-s)
  have he : s+(t-s)=t := by omega
  rwa [he] at h

theorem maxCore_strict (k s t : Nat) (hs : 2≤s) (hst : s<t) :
    maxCore k s<maxCore k t :=
  Nat.lt_of_lt_of_le (maxCore_step k s hs) (maxCore_mono k (s+1) t (by omega) (by omega))

theorem volume_sum_ge (k : Nat) (L : List Nat) : L.length≤sumN (ballSize k) L := by
  induction L with
  | nil => simp [sumN]
  | cons a L ih =>
    have := ballSize_pos k a
    simp only [List.length_cons,sumN]
    omega

theorem maxCore_unbounded (k m : Nat) (hm : 1≤m) : m≤maxCore k (m+1) := by
  have h := volume_sum_ge k (List.range m)
  rw [List.length_range] at h
  unfold maxCore
  have he : m+1-1=m := by omega
  rw [he]
  exact Nat.le_trans h (Nat.le_add_right _ _)

theorem graph_walk_zero {G : FiniteGraph} {u v : Nat} (h : GraphWalk G u v 0) : u=v := by
  cases h
  rfl

theorem legal_zero_empty {G : FiniteGraph} (h : GraphLegal G 0 []) : G.verts=[] := by
  cases h with
  | done hc =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨b,hb,_⟩ := hc v hv
    simp at hb

theorem legal_one_order {G : FiniteGraph} (h : GraphLegal G 1 []) : G.verts.length≤1 := by
  cases h with
  | @ignite r P c hc hn h =>
    cases h with
    | done hc' =>
      have hsub : ∀ v∈G.verts, v∈([c] : List Nat) := by
        intro v hv
        obtain ⟨b,hb,n,hn,hw⟩ := hc' v hv
        have he := List.mem_singleton.mp hb
        subst b
        have heN : n=0 := by omega
        subst n
        exact List.mem_singleton.mpr (graph_walk_zero hw).symm
      have hh := G.nodup.length_le_of_subset hsub
      simpa using hh
  | stop hc =>
    have he : G.verts=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨b,hb,_⟩ := hc v hv
      simp at hb
    simp [he]

theorem legal_short_order {G : FiniteGraph} {t : Nat} (ht : t<2) (h : GraphLegal G t []) :
    G.verts.length≤1 := by
  have he : t=0 ∨ t=1 := by omega
  rcases he with rfl | rfl
  · rw [legal_zero_empty h]; simp
  · exact legal_one_order h

def ExactBurning (G : FiniteGraph) (t : Nat) : Prop :=
    GraphLegal G t [] ∧ ∀ s<t, ¬GraphLegal G s []

theorem maxCore_ge_one (k t : Nat) (ht : 2≤t) : 1≤maxCore k t := by
  have h := volume_sum_ge k (List.range (t-1))
  rw [List.length_range] at h
  unfold maxCore
  exact Nat.le_trans (by omega : 1≤t-1) (Nat.le_trans h (Nat.le_add_right _ _))

-- The largest order at any *exact* burning number t is attained.
theorem general_exact_maximum (k t : Nat) (hk : 3≤k) (ht : 2≤t) :
    (∃ G : FiniteGraph, IsTree G ∧ Branching G k ∧
      ExactBurning G t ∧ G.verts.length=(k-1)*maxCore k t+2) ∧
    ∀ G : FiniteGraph, IsTree G → Branching G k → ExactBurning G t →
      G.verts.length≤(k-1)*maxCore k t+2 := by
  have hm := maxCore_ge_one k t ht
  obtain ⟨G,hT,hB,ho,hr⟩ := (general_burning_order_iff k t (maxCore k t) hk ht hm).mpr (Nat.le_refl _)
  refine ⟨⟨G,hT,hB,⟨hr,?_⟩,ho⟩,fun G hT hB h => general_burning_upper G k t hk ht hT hB h.1⟩
  intro s hs hS
  by_cases hs2 : 2≤s
  · have hU := general_burning_upper G k s hk hs2 hT hB hS
    have hlt := maxCore_strict k s t hs2 hs
    have hmult := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0<k-1)
    omega
  · have hU := legal_short_order (by omega : s<2) hS
    omega

-- The least integer in the paper's inverse formula exists.
theorem least_threshold (k m : Nat) (hm : 1≤m) :
    ∃ t, 2≤t ∧ m≤maxCore k t ∧ ∀ s, 2≤s → m≤maxCore k s → t≤s := by
  have aux : ∀ n, 2≤n → m≤maxCore k n →
      ∃ t, 2≤t ∧ m≤maxCore k t ∧ ∀ s, 2≤s → m≤maxCore k s → t≤s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn hm'
      by_cases h : ∃ s<n, 2≤s ∧ m≤maxCore k s
      · obtain ⟨s,hs,hs2,hsM⟩ := h
        exact ih s hs hs2 hsM
      · exact ⟨n,hn,hm',fun s hs hsM => Nat.le_of_not_gt (fun hn => h ⟨s,hn,hs,hsM⟩)⟩
  exact aux (m+1) (by omega) (maxCore_unbounded k m hm)

theorem general_minimum_formula (k m : Nat) (hk : 3≤k) (hm : 1≤m) :
    ∃ t, (2≤t ∧ m≤maxCore k t ∧ ∀ s, 2≤s → m≤maxCore k s → t≤s) ∧
      (∃ G : FiniteGraph, IsTree G ∧ Branching G k ∧ G.verts.length=(k-1)*m+2 ∧ ExactBurning G t) ∧
      ∀ G : FiniteGraph, IsTree G → Branching G k → G.verts.length=(k-1)*m+2 →
        ∀ s, GraphLegal G s [] → t≤s := by
  obtain ⟨t,ht,htM,htmin⟩ := least_threshold k m hm
  obtain ⟨G,hT,hB,ho,hL⟩ := (general_burning_order_iff k t m hk ht hm).mpr htM
  have lower : ∀ H : FiniteGraph, IsTree H → Branching H k → H.verts.length=(k-1)*m+2 →
      ∀ s, GraphLegal H s [] → t≤s := by
    intro H hHT hHB hHo s hL
    by_cases hs : 2≤s
    · exact htmin s hs ((general_burning_order_iff k s m hk hs hm).mp ⟨H,hHT,hHB,hHo,hL⟩)
    · have hshort := legal_short_order (by omega : s<2) hL
      omega
  exact ⟨t,⟨ht,htM,htmin⟩,⟨G,hT,hB,ho,⟨hL,fun s hs h => by have := lower G hT hB ho s h; omega⟩⟩,lower⟩



-- The exceptional order-two case (an edge in the tree class).
theorem two_vertex_exact (G : FiniteGraph) (h : G.verts.length=2) : ExactBurning G 2 := by
  classical
  have hex : ∃ a b, G.verts=[a,b] := by
    cases he : G.verts with
    | nil => rw [he] at h; simp at h
    | cons a l =>
      rw [he] at h
      have hl : l.length=1 := by simp at h; omega
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl
      exact ⟨a,b,rfl⟩
  obtain ⟨a,b,he⟩ := hex
  have hn : a≠b := by have hd := G.nodup; rw [he] at hd; simpa using hd
  have ha : a∈G.verts := by rw [he]; simp
  have hb : b∈G.verts := by rw [he]; simp
  refine ⟨?_,fun s hs hL => by have := legal_short_order hs hL; omega⟩
  apply GraphLegal.ignite (r := 1) ha (by intro h; obtain ⟨x,hx,_⟩ := h; simp at hx)
  apply GraphLegal.ignite (r := 0) hb
  · intro hB
    obtain ⟨x,hx,n,hn',hw⟩ := hB
    have heq := List.mem_singleton.mp hx
    subst x
    have hn0 : n=0 := by omega
    subst n
    exact hn (graph_walk_zero hw)
  · apply GraphLegal.done
    intro v hv
    rw [he] at hv
    rcases List.mem_cons.mp hv with heq | hv
    · subst v; exact ⟨(a,1),by simp,0,Nat.zero_le _,.nil ha⟩
    · have heq := List.mem_singleton.mp hv
      subst v
      exact ⟨(b,0),by simp,0,Nat.zero_le _,.nil hb⟩

#print axioms general_exact_maximum
#print axioms general_minimum_formula
#print axioms two_vertex_exact
end BranchBurning
