import GeneralBranching

namespace BranchBurning

structure Ranked (G : FiniteGraph) where
  height : Nat → Nat
  edgeStep : ∀ {u v}, G.edge u v →
    height u=height v+1 ∨ height v=height u+1
  lowerUnique : ∀ {u a b}, G.edge u a → G.edge u b →
    height a≤height u → height b≤height u → a=b

theorem path_nil_end {G : FiniteGraph} {r v : Nat} (h : SimplePath G r [] v) : r=v :=
  (path_endpoint h)

theorem path_nonempty_end_ne_root {G : FiniteGraph} {r v : Nat} {p : Vertex}
    (h : SimplePath G r p v) (hn : p≠[]) : v≠r := by
  cases h with
  | nil => contradiction
  | snoc hp hn' hv he =>
    intro hEq
    exact hn' (List.mem_cons.mpr (Or.inl hEq))

theorem path_head_inv {G : FiniteGraph} {r v a : Nat} {p : Vertex}
    (h : SimplePath G r (a::p) v) :
    G.edge r a ∧ SimplePath G a p v := by
  generalize heq : a::p=q at h
  induction h generalizing a p with
  | nil => simp at heq
  | @snoc q u v h hn hv he ih =>
    cases q with
    | nil =>
      simp at heq
      obtain ⟨rfl,rfl⟩ := heq
      have hru := path_nil_end h
      subst u
      exact ⟨he,.nil hv⟩
    | cons b q =>
      simp only [List.cons_append,List.cons.injEq] at heq
      obtain ⟨rfl,rfl⟩ := heq
      obtain ⟨hra,ht⟩ := ih rfl
      refine ⟨hra,.snoc ht ?_ hv he⟩
      intro hmem
      exact hn (List.mem_cons.mpr (Or.inr hmem))

theorem path_height_bound {G : FiniteGraph} (R : Ranked G) {r v : Nat} {p : Vertex}
    (h : SimplePath G r p v) :
    ∀ x∈r::p, R.height x≤max (R.height r) (R.height v) := by
  induction h with
  | nil hr =>
    intro x hx
    have he := List.mem_singleton.mp hx
    subst x; omega
  | @snoc p u v h hn hv he ih =>
    have hbound : R.height u≤max (R.height r) (R.height v) := by
      by_cases hu : R.height u≤max (R.height r) (R.height v)
      · exact hu
      · by_cases hp : p=[]
        · subst p
          have hru := path_nil_end h
          subst u; omega
        · obtain ⟨q,a,hqa⟩ := snoc_decomposition hp
          have huA := path_endpoint h
          rw [hqa,List.getLastD_concat] at huA
          subst a
          rw [hqa] at h
          obtain ⟨w,hw,hwu⟩ := path_snoc_inv h
          have hm : w∈r::p := by
            rw [hqa]
            change w∈(r::q)++[u]
            exact List.mem_append.mpr (Or.inl (path_end_in_nodes hw))
          have hwh := ih w hm
          have hwu' : R.height w≤R.height u := by omega
          have hvu : R.height v≤R.height u := by omega
          have heq := R.lowerUnique (G.symm hwu) he hwu' hvu
          exact False.elim (hn (heq ▸ hm))
    intro x hx
    change x∈(r::p)++[v] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have hh := ih x hx
      omega
    · have heq := List.mem_singleton.mp hx
      subst x; omega

theorem ranked_path_unique {G : FiniteGraph} (R : Ranked G)
    {r v : Nat} {p q : Vertex} (hp : SimplePath G r p v) (hq : SimplePath G r q v) : p=q := by
  generalize he : p.length+q.length=n
  induction n using Nat.strongRecOn generalizing r v p q with
  | ind n ih =>
    by_cases hrv : r=v
    · subst v
      have h1 : p=[] := by
        by_cases h : p=[]; exact h
        exact False.elim (path_nonempty_end_ne_root hp h rfl)
      have h2 : q=[] := by
        by_cases h : q=[]; exact h
        exact False.elim (path_nonempty_end_ne_root hq h rfl)
      rw [h1,h2]
    · have hpn : p≠[] := fun h => hrv (path_nil_end (h ▸ hp))
      have hqn : q≠[] := fun h => hrv (path_nil_end (h ▸ hq))
      by_cases hheight : R.height r≤R.height v
      · obtain ⟨p',a,he1⟩ := snoc_decomposition hpn
        obtain ⟨q',b,he2⟩ := snoc_decomposition hqn
        rw [he1] at hp
        rw [he2] at hq
        have hpa := path_endpoint hp
        have hqb := path_endpoint hq
        rw [List.getLastD_concat] at hpa hqb
        subst a; subst b
        obtain ⟨u,hu,huv⟩ := path_snoc_inv hp
        obtain ⟨w,hw,hwv⟩ := path_snoc_inv hq
        have hmemU : u∈r::(p'++[v]) := by
          change u∈(r::p')++[v]
          exact List.mem_append.mpr (Or.inl (path_end_in_nodes hu))
        have hmemW : w∈r::(q'++[v]) := by
          change w∈(r::q')++[v]
          exact List.mem_append.mpr (Or.inl (path_end_in_nodes hw))
        have hH1 := path_height_bound R hp u hmemU
        have hH2 := path_height_bound R hq w hmemW
        have heq := R.lowerUnique (G.symm huv) (G.symm hwv) (by omega) (by omega)
        subst w
        have hmeasure : p'.length+q'.length<n := by simp [he1,he2] at he; omega
        have hEq := ih _ hmeasure hu hw rfl
        rw [he1,he2,hEq]
      · cases p with
        | nil => contradiction
        | cons a p =>
          cases q with
          | nil => contradiction
          | cons b q =>
            obtain ⟨hra,htp⟩ := path_head_inv hp
            obtain ⟨hrb,htq⟩ := path_head_inv hq
            have hH1 := path_height_bound R hp a (by simp)
            have hH2 := path_height_bound R hq b (by simp)
            have heq := R.lowerUnique hra hrb (by omega) (by omega)
            subst b
            have hmeasure : p.length+q.length<n := by simp at he; omega
            exact congrArg (a::·) (ih _ hmeasure htp htq rfl)

inductive GraphWalk (G : FiniteGraph) (r : Nat) : Nat → Nat → Prop where
  | nil (hr : r∈G.verts) : GraphWalk G r r 0
  | snoc {u v n} (h : GraphWalk G r u n) (hv : v∈G.verts)
      (he : G.edge u v) : GraphWalk G r v (n+1)

theorem graph_walk_end {G : FiniteGraph} {r v n} (h : GraphWalk G r v n) :
    v∈G.verts := by cases h <;> assumption

theorem graph_walk_simple {G : FiniteGraph} {r v n} (h : GraphWalk G r v n) :
    ∃ p, SimplePath G r p v ∧ p.length≤n := by
  classical
  induction h with
  | nil hr => exact ⟨[],.nil hr,by simp⟩
  | @snoc u v n h hv he ih =>
    obtain ⟨p,hp,hplen⟩ := ih
    by_cases hm : v∈r::p
    · obtain ⟨q,hq,hqpath⟩ := path_node_prefix hp hm
      exact ⟨q,hqpath,by have := pref_length hq; omega⟩
    · exact ⟨p++[v],.snoc hp hm hv he,by simp; omega⟩

theorem ranked_is_tree {G : FiniteGraph} (R : Ranked G)
    (h : ∀ r∈G.verts, ∀ v∈G.verts, ∃ n, GraphWalk G r v n) : IsTree G := by
  intro r hr v hv
  obtain ⟨n,hw⟩ := h r hr v hv
  obtain ⟨p,hp,_⟩ := graph_walk_simple hw
  exact ⟨p,hp,fun q hq => ranked_path_unique R hq hp⟩

#print axioms ranked_is_tree
end BranchBurning
