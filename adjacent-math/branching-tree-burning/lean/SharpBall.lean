import FullGraph

namespace BranchBurning

def words (b : Nat) : Nat → List Vertex
  | 0 => [[]]
  | n+1 => [] :: (List.range b).flatMap (fun i => (words b n).map (i::·))

theorem mem_words {b n : Nat} {v : Vertex} :
    v ∈ words b n ↔ v.length≤n ∧ ∀ i∈v, i<b := by
  induction n generalizing v with
  | zero =>
    cases v <;> simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons i v =>
      simp [words,List.mem_flatMap,List.mem_map,ih]
      constructor
      · rintro ⟨h1,h2,h3⟩
        exact ⟨h2,h1,h3⟩
      · rintro ⟨h1,h2,h3⟩
        exact ⟨h2,h1,h3⟩

theorem words_nodup (b n : Nat) : (words b n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hv
      cases he
    · have aux : ∀ L : List Nat, L.Nodup →
          (L.flatMap (fun i => (words b n).map (i::·))).Nodup := by
        intro L hL
        induction L with
        | nil => exact List.Pairwise.nil
        | cons i L ihL =>
          obtain ⟨hi,hn⟩ := List.nodup_cons.mp hL
          rw [List.flatMap_cons,List.nodup_append]
          refine ⟨nodup_map_inj ih _ (fun a b h => (List.cons.inj h).2),ihL hn,?_⟩
          intro a ha c hc he
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
          obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
          obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
          exact hi ((List.cons.inj he).1.symm ▸ hj)
      exact aux _ List.nodup_range

theorem pref_mem {v w : Vertex} (h : Pref v w) {i : Nat} (hi : i∈v) : i∈w := by
  obtain ⟨q,rfl⟩ := h
  exact List.mem_append.mpr (Or.inl hi)

theorem pref_distance_mono {c v w : Vertex} (h : Pref v w) (hn : ¬Pref v c) :
    dist c v≤dist c w := by
  obtain ⟨q,rfl⟩ := h
  have aux : ∀ L : List Nat, dist c v≤dist c (v++L.reverse) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.reverse_cons,←List.append_assoc]
      have hp : ¬Pref ((v++L.reverse)++[a]) c := by
        intro h
        exact hn (pref_trans ⟨L.reverse++[a],by simp [List.append_assoc]⟩ h)
      have hd := dist_append (x := c) (y := v++L.reverse) a
      rw [ite_eq_right hp] at hd
      omega
  simpa using aux q.reverse

theorem dist_nil (c : Vertex) : dist c [] = c.length := by cases c <;> simp [dist,common]

def boundaryCenter (r : Nat) : Vertex := List.replicate r 0

noncomputable def boundaryVerts (k r : Nat) : List Vertex :=
  select (words (k-1) (2*r)) (fun v => dist (boundaryCenter r) v≤r)

theorem boundary_mem {k r : Nat} {v : Vertex} :
    v∈boundaryVerts k r ↔
      (∀ i∈v, i<k-1) ∧ dist (boundaryCenter r) v≤r := by
  rw [boundaryVerts,mem_select,mem_words]
  constructor
  · rintro ⟨⟨hl,ha⟩,hd⟩; exact ⟨ha,hd⟩
  · rintro ⟨ha,hd⟩
    have hle := common_le_left (boundaryCenter r) v
    have hlen : (boundaryCenter r).length=r := List.length_replicate
    unfold dist at hd
    exact ⟨⟨by omega,ha⟩,by unfold dist; exact hd⟩

noncomputable def boundaryBall (k r : Nat) : Tree where
  verts := boundaryVerts k r
  nodup := select_nodup (words_nodup _ _) _
  root := boundary_mem.mpr ⟨by simp,by rw [dist_nil]; simp [boundaryCenter]⟩
  closed := by
    intro v w hw hp
    obtain ⟨ha,hd⟩ := boundary_mem.mp hw
    apply boundary_mem.mpr
    refine ⟨fun i hi => ha i (pref_mem hp hi),?_⟩
    by_cases h : Pref v (boundaryCenter r)
    · have hc := (common_eq_length_iff _ _).mpr h
      have hl := pref_length h
      unfold dist
      rw [common_symm (boundaryCenter r) v,hc]
      simp [boundaryCenter] at hl ⊢
      omega
    · exact Nat.le_trans (pref_distance_mono hp h) hd



theorem center_mem (k r : Nat) (hk : 2≤k) :
    boundaryCenter r ∈ (boundaryBall k r).verts := by
  apply boundary_mem.mpr
  refine ⟨?_,by rw [dist_self]; exact Nat.zero_le _⟩
  intro i hi
  have he := (List.mem_replicate.mp hi).2
  omega

theorem childCount_interior (k r : Nat) {v : Vertex}
    (hv : v∈(boundaryBall k r).verts)
    (hd : dist (boundaryCenter r) v<r) :
    childCount (boundaryBall k r) v=k-1 := by
  let T := boundaryBall k r
  let L := select T.verts (ParentEdge v)
  let M := (List.range (k-1)).map (fun i => v++[i])
  have hm : ∀ w, w∈L ↔ w∈M := by
    intro w
    constructor
    · intro hw
      obtain ⟨hwT,he⟩ := mem_select.mp hw
      obtain ⟨i,rfl⟩ := (parent_edge_iff _ _).mp he
      have ha := (boundary_mem.mp hwT).1 i (by simp)
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr ha,rfl⟩
    · intro hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have ha := (boundary_mem.mp hv).1
      have hdist := dist_triangle (boundaryCenter r) v (v++[i])
      rw [dist_adjacent] at hdist
      apply mem_select.mpr
      refine ⟨boundary_mem.mpr ⟨?_,by omega⟩,(parent_edge_iff _ _).mpr ⟨i,rfl⟩⟩
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact ha j hj
      · have he := List.mem_singleton.mp hj
        subst j; exact List.mem_range.mp hi
  have hn : M.Nodup := nodup_map_inj List.nodup_range _ (fun i j h => by simpa using h)
  have h1 := (select_nodup T.nodup _).length_le_of_subset (fun w hw => (hm w).mp hw)
  have h2 := hn.length_le_of_subset (fun w hw => (hm w).mpr hw)
  have he : L.length=M.length := Nat.le_antisymm h1 h2
  change L.length=k-1
  rw [he]; simp [M]

theorem childCount_boundary_nonroot (k r : Nat) {v : Vertex}
    (_hv : v∈(boundaryBall k r).verts) (hn : v≠[])
    (hd : dist (boundaryCenter r) v=r) :
    childCount (boundaryBall k r) v=0 := by
  have hp : ¬Pref v (boundaryCenter r) := by
    intro h
    have hl := pref_length h
    have hc := (common_eq_length_iff _ _).mpr h
    have hlen : (boundaryCenter r).length=r := List.length_replicate
    have hvp : 0<v.length := List.length_pos_iff.mpr hn
    unfold dist at hd
    rw [common_symm,hc] at hd
    omega
  have he : select (boundaryBall k r).verts (ParentEdge v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨hwT,hwE⟩ := mem_select.mp hw
    obtain ⟨a,rfl⟩ := (parent_edge_iff _ _).mp hwE
    have hp' : ¬Pref (v++[a]) (boundaryCenter r) := fun h => hp (pref_trans ⟨[a],rfl⟩ h)
    have hdist := dist_append (x := boundaryCenter r) (y := v) a
    rw [ite_eq_right hp'] at hdist
    have hbound := (boundary_mem.mp hwT).2
    omega
  simp [childCount,he]

theorem root_childCount (k r : Nat) (hk : 2≤k) (hr : 0<r) :
    childCount (boundaryBall k r) []=1 := by
  let L := select (boundaryBall k r).verts (ParentEdge [])
  have h0 : ([0] : Vertex)∈L := by
    apply mem_select.mpr
    refine ⟨boundary_mem.mpr ⟨?_,?_⟩,(parent_edge_iff _ _).mpr ⟨0,rfl⟩⟩
    · intro i hi; have he := List.mem_singleton.mp hi; omega
    · have hp : Pref ([]++[0]) (boundaryCenter r) := by
        cases r with
        | zero => omega
        | succ r => exact ⟨List.replicate r 0,rfl⟩
      have hh := dist_append (x := boundaryCenter r) (y := []) 0
      rw [ite_eq_left hp,dist_nil] at hh
      change (boundaryCenter r).length = dist (boundaryCenter r) [0]+1 at hh
      have he : (boundaryCenter r).length=r := List.length_replicate
      omega
  have h1 : L.length≤([[0]] : List Vertex).length :=
    (select_nodup (boundaryBall k r).nodup _).length_le_of_subset (fun w hw => by
      obtain ⟨hwT,hwE⟩ := mem_select.mp hw
      obtain ⟨a,rfl⟩ := (parent_edge_iff _ _).mp hwE
      have hp : Pref ([]++[a]) (boundaryCenter r) := by
        by_cases h : Pref ([]++[a]) (boundaryCenter r)
        · exact h
        · have hh := dist_append (x := boundaryCenter r) (y := []) a
          rw [ite_eq_right h,dist_nil] at hh
          have he : (boundaryCenter r).length=r := List.length_replicate
          have hd := (boundary_mem.mp hwT).2
          omega
      have ha : a=0 := by
        obtain ⟨q,hq⟩ := hp
        cases r with
        | zero => omega
        | succ r =>
          simp [boundaryCenter,List.replicate_succ] at hq
          exact hq.1.symm
      subst a; simp)
  have h2 := List.length_pos_of_mem h0
  simp at h1
  change L.length=1
  omega



theorem boundary_degree_interior (k r : Nat) (hk : 2≤k) {v : Vertex}
    (hv : v∈(boundaryBall k r).verts) (hd : dist (boundaryCenter r) v<r) :
    degree (boundaryBall k r) v=k := by
  have hn : v≠[] := by
    intro he; subst v; rw [dist_nil] at hd
    simp [boundaryCenter] at hd
  rw [degree_eq_child _ hv,childCount_interior k r hv hd,ite_eq_right hn]
  omega

theorem adjacent_layers (c : Vertex) {v w : Vertex} (h : Adj v w) :
    dist c v=dist c w+1 ∨ dist c w=dist c v+1 := by
  classical
  rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have hh := dist_append (x := c) (y := v) i
    split at hh
    · exact Or.inl hh
    · exact Or.inr hh
  · have hh := dist_append (x := c) (y := w) i
    split at hh
    · exact Or.inr hh
    · exact Or.inl hh

theorem closer_unique (c v : Vertex) {x y : Vertex}
    (hx : Adj v x) (hy : Adj v y)
    (hxd : dist c x+1=dist c v) (hyd : dist c y+1=dist c v) :
    x=y := by
  classical
  have hchild : ∀ a, dist c (v++[a])+1=dist c v → Pref (v++[a]) c := by
    intro a ha
    by_cases hp : Pref (v++[a]) c
    · exact hp
    · have hh := dist_append (x := c) (y := v) a
      rw [ite_eq_right hp] at hh
      omega
  have hpar : ∀ p a, v=p++[a] → dist c p+1=dist c v → ¬Pref v c := by
    intro p a he hh
    subst v
    intro hp
    have hh' := dist_append (x := c) (y := p) a
    rw [ite_eq_left hp] at hh'
    omega
  rcases hx with ⟨a,ha⟩ | ⟨a,ha⟩ <;> rcases hy with ⟨b,hb⟩ | ⟨b,hb⟩
  · subst x; subst y
    exact pref_equal_of_length (hchild a hxd) (hchild b hyd) (by simp)
  · subst x
    exact False.elim (hpar y b hb hyd (pref_trans ⟨[a],rfl⟩ (hchild a hxd)))
  · subst y
    exact False.elim (hpar x a ha hxd (pref_trans ⟨[b],rfl⟩ (hchild b hyd)))
  · have h1 := congrArg parent ha
    have h2 := congrArg parent hb
    rw [parent_snoc] at h1 h2
    exact h1.symm.trans h2

theorem outward_count (T : Tree) {c u : Vertex} (hc : c∈T.verts)
    (hu : u∈T.verts) (r : Nat) (hd : dist c u=r) :
    (select T.verts (fun v => Adj u v ∧ dist c v=r+1)).length =
      degree T u-(if r=0 then 0 else 1) := by
  classical
  let L := select T.verts (Adj u)
  let O := select T.verts (fun v => Adj u v ∧ dist c v=r+1)
  let I := select T.verts (fun v => Adj u v ∧ dist c v+1=r)
  have he : L.length=O.length+I.length := by
    change (select T.verts (Adj u)).length=_
    rw [←select_disj T.verts (fun v => Adj u v ∧ dist c v=r+1)
        (fun v => Adj u v ∧ dist c v+1=r) (by intro v hv h; omega)]
    congr 1
    apply select_congr
    intro v hv
    constructor
    · intro ha
      have h := adjacent_layers c ha
      rw [hd] at h
      exact h.elim (fun h => Or.inr ⟨ha,h.symm⟩) (fun h => Or.inl ⟨ha,h⟩)
    · exact fun h => h.elim And.left And.left
  by_cases hr : r=0
  · have hin : I=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have hh := (mem_select.mp hv).2.2
      omega
    change O.length=L.length-_
    rw [ite_eq_left hr,he,hin]
    simp
  · have hne : c≠u := fun h => by subst u; rw [dist_self] at hd; exact hr hd.symm
    obtain ⟨w,hw,ha,hD⟩ := closer_neighbor T hc hu hne
    have hmem : w∈I := mem_select.mpr ⟨hw,ha,by omega⟩
    have h1 : I.length≤([w] : List Vertex).length :=
      (select_nodup T.nodup _).length_le_of_subset (fun v hv => by
        obtain ⟨_,hA,hvD⟩ := mem_select.mp hv
        exact List.mem_singleton.mpr (closer_unique c u hA ha (by omega) hD))
    have h2 := List.length_pos_of_mem hmem
    simp at h1
    change O.length=L.length-_
    rw [ite_eq_right hr,he]
    omega



theorem sphere_exact_step (T : Tree) {c : Vertex} (hc : c∈T.verts) (r k : Nat)
    (hdeg : ∀ u∈sphere T c r, degree T u=k) :
    (sphere T c (r+1)).length =
      (sphere T c r).length * (k-(if r=0 then 0 else 1)) := by
  classical
  let L := sphere T c (r+1)
  let M := sphere T c r
  have hnear : ∀ v∈L, ∃ u∈M, Adj v u := by
    intro v hv
    obtain ⟨hvT,hvD⟩ := mem_select.mp hv
    have hne : c≠v := fun h => by rw [←h,dist_self] at hvD; omega
    obtain ⟨u,hu,hA,hD⟩ := closer_neighbor T hc hvT hne
    exact ⟨u,mem_select.mpr ⟨hu,by omega⟩,hA⟩
  let f := fun v => if h : v∈L then Classical.choose (hnear v h) else c
  have hf : ∀ v∈L, f v∈M ∧ Adj v (f v) := by
    intro v hv
    simp only [f,dite_eq_left hv]
    exact Classical.choose_spec (hnear v hv)
  change L.length=M.length*_
  rw [fiber_count L M (select_nodup T.nodup _) f (fun v hv => (hf v hv).1),←sumN_const M]
  apply sumN_congr
  intro u hu
  have h := outward_count T hc (mem_select.mp hu).1 r (mem_select.mp hu).2
  rw [hdeg u hu] at h
  rw [←h]
  congr 1
  rw [show L=select T.verts (fun v => dist c v=r+1) from rfl,select_select]
  apply select_congr
  intro v hv
  constructor
  · rintro ⟨hd,he⟩
    have hvL : v∈L := mem_select.mpr ⟨hv,hd⟩
    exact ⟨he ▸ adj_symm (hf v hvL).2,hd⟩
  · rintro ⟨ha,hd⟩
    have hvL : v∈L := mem_select.mpr ⟨hv,hd⟩
    have hfd := (mem_select.mp (hf v hvL).1).2
    have hud := (mem_select.mp hu).2
    exact ⟨hd,closer_unique c v (hf v hvL).2 (adj_symm ha) (by omega) (by omega)⟩

theorem boundary_sphere_exact (k R r : Nat) (hk : 3≤k) (hr : r<R) :
    (sphere (boundaryBall k R) (boundaryCenter R) (r+1)).length=k*(k-1)^r := by
  have hc := center_mem k R (by omega)
  have deg : ∀ j<R, ∀ u∈sphere (boundaryBall k R) (boundaryCenter R) j,
      degree (boundaryBall k R) u=k := by
    intro j hj u hu
    exact boundary_degree_interior k R (by omega) (mem_select.mp hu).1 (by
      have h := (mem_select.mp hu).2; omega)
  induction r with
  | zero =>
    have he := sphere_exact_step (boundaryBall k R) hc 0 k (deg 0 hr)
    simpa [sphere_zero _ hc] using he
  | succ r ih =>
    have he := sphere_exact_step (boundaryBall k R) hc (r+1) k (deg _ hr)
    rw [ite_eq_right (by omega : r+1≠0),ih (by omega)] at he
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact he

theorem boundary_ball_exact (k R r : Nat) (hk : 3≤k) (hr : r≤R) :
    (ball (boundaryBall k R) (boundaryCenter R) r).length=ballSize k r := by
  induction r with
  | zero =>
    have he : ball (boundaryBall k R) (boundaryCenter R) 0 =
      sphere (boundaryBall k R) (boundaryCenter R) 0 := select_congr _ _ _ (fun v _ => by omega)
    rw [he,sphere_zero _ (center_mem k R (by omega))]; rfl
  | succ r ih =>
    let T := boundaryBall k R
    let c := boundaryCenter R
    have hpart := select_partition (ball T c (r+1)) (fun v => dist c v≤r)
    rw [ball,select_select,select_select] at hpart
    have h1 : select T.verts (fun v => dist c v≤r+1 ∧ dist c v≤r) = ball T c r :=
      select_congr _ _ _ (fun _ _ => by omega)
    have h2 : select T.verts (fun v => dist c v≤r+1 ∧ ¬dist c v≤r) = sphere T c (r+1) :=
      select_congr _ _ _ (fun _ _ => by omega)
    rw [h1,h2] at hpart
    change _+_=(ball T c (r+1)).length at hpart
    change (ball T c (r+1)).length=_
    rw [←hpart,ih (by omega),boundary_sphere_exact k R r hk (by omega),ballSize]

theorem boundary_order_exact (k r : Nat) (hk : 3≤k) :
    (boundaryBall k r).verts.length=ballSize k r := by
  have he : ball (boundaryBall k r) (boundaryCenter r) r = (boundaryBall k r).verts := by
    have h : ball (boundaryBall k r) (boundaryCenter r) r =
        select (boundaryBall k r).verts (fun _ => True) := by
      apply select_congr
      intro v hv
      exact ⟨fun _ => trivial,fun _ => (boundary_mem.mp hv).2⟩
    rw [h,select_all]
  rw [←he,boundary_ball_exact k r r hk (Nat.le_refl _)]

#print axioms boundary_order_exact
end BranchBurning
