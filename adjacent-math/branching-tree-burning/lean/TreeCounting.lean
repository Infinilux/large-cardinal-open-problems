import PrefixTree

namespace BranchBurning

noncomputable def select {X : Type} (L : List X) (P : X → Prop) : List X := by
  classical
  exact L.filter (fun x => decide (P x))

def sumN {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | a::L => f a+sumN f L

theorem mem_select {X : Type} {L : List X} {P : X → Prop} {x : X} :
    x ∈ select L P ↔ x ∈ L ∧ P x := by
  classical
  simp [select]

theorem select_nodup {X : Type} {L : List X} (h : L.Nodup) (P : X → Prop) :
    (select L P).Nodup := by
  classical
  exact h.sublist (List.filter_sublist ..)

theorem select_length_le {X : Type} (L : List X) (P : X → Prop) :
    (select L P).length ≤ L.length := by
  classical
  exact List.length_filter_le _ _

theorem select_mono {X : Type} {L : List X} (hL : L.Nodup) {P Q : X → Prop}
    (h : ∀ x ∈ L, P x → Q x) :
    (select L P).length ≤ (select L Q).length :=
  (select_nodup hL _).length_le_of_subset (fun x hx => mem_select.mpr
    ⟨(mem_select.mp hx).1,h x (mem_select.mp hx).1 (mem_select.mp hx).2⟩)

-- Exact partition counts, for arbitrary list predicates.
theorem select_partition {X : Type} (L : List X) (P : X → Prop) :
    (select L P).length + (select L (fun x => ¬P x)).length = L.length := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : P a <;> simp [select,h] at ih ⊢ <;> omega

theorem select_select {X : Type} (L : List X) (P Q : X → Prop) :
    select (select L P) Q = select L (fun x => P x ∧ Q x) := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [select,hp,hq] at ih ⊢ <;> exact ih

theorem select_congr {X : Type} (L : List X) (P Q : X → Prop)
    (h : ∀ x ∈ L, P x ↔ Q x) : select L P = select L Q := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hh := ih (fun x hx => h x (by simp [hx]))
    have he := h a (by simp)
    by_cases hp : P a
    · have hq := he.mp hp
      simp [select,hp,hq] at hh ⊢
      exact hh
    · have hq : ¬Q a := fun h => hp (he.mpr h)
      simp [select,hp,hq] at hh ⊢
      exact hh

theorem sumN_add {X : Type} (f g : X → Nat) (L : List X) :
    sumN (fun x => f x+g x) L = sumN f L+sumN g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [sumN,ih]; omega

theorem sumN_mono {X : Type} (L : List X) {f g : X → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : sumN f L ≤ sumN g L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change f a+sumN f L ≤ g a+sumN g L
    omega

theorem sumN_const {X : Type} (L : List X) (n : Nat) :
    sumN (fun _ => n) L = L.length*n := by
  induction L with
  | nil => simp [sumN]
  | cons a L ih => simp only [sumN,ih,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

-- Fiber counting by a finite summation, independent of enumeration.
theorem fiber_count {X Y : Type} [DecidableEq Y] (L : List X) (M : List Y)
    (hM : M.Nodup) (f : X → Y) (h : ∀ x ∈ L, f x ∈ M) :
    L.length = sumN (fun y => (select L (fun x => f x = y)).length) M := by
  classical
  induction M generalizing L with
  | nil =>
    cases L with
    | nil => rfl
    | cons x L => exact False.elim (by have := h x (by simp); simp at this)
  | cons a M ih =>
    obtain ⟨ha,hM'⟩ := List.nodup_cons.mp hM
    let A := select L (fun x => f x = a)
    let B := select L (fun x => f x ≠ a)
    have hB : ∀ x ∈ B, f x ∈ M := by
      intro x hx
      have hh := mem_select.mp hx
      exact (List.mem_cons.mp (h x hh.1)).resolve_left hh.2
    have hcount := ih B hM' hB
    have hsum : sumN (fun y => (select B (fun x => f x = y)).length) M =
        sumN (fun y => (select L (fun x => f x = y)).length) M := by
      have hEq : ∀ y ∈ M, select B (fun x => f x = y) = select L (fun x => f x = y) := by
        intro y hy
        change select (select L (fun x => f x ≠ a)) _ = _
        rw [select_select]
        exact select_congr L _ _ (fun x _ => ⟨fun h => h.2,fun he => ⟨fun h => ha ((he.symm.trans h) ▸ hy),he⟩⟩)
      apply Nat.le_antisymm
      · apply sumN_mono
        intro y hy; rw [hEq y hy]; exact Nat.le_refl _
      · apply sumN_mono
        intro y hy; rw [hEq y hy]; exact Nat.le_refl _
    rw [hsum] at hcount
    have hpart := select_partition L (fun x => f x = a)
    change (select L (fun x => f x = a)).length + B.length = L.length at hpart
    change L.length = A.length + sumN _ M
    rw [← hcount]
    exact hpart.symm

theorem fiber_bound {X Y : Type} [DecidableEq Y] (L : List X) (M : List Y)
    (hM : M.Nodup) (f : X → Y) (h : ∀ x ∈ L, f x ∈ M)
    (k : Nat) (hk : ∀ y ∈ M, (select L (fun x => f x=y)).length ≤ k) :
    L.length ≤ M.length*k := by
  rw [fiber_count L M hM f h,← sumN_const M k]
  exact sumN_mono M hk

def parent (x : Vertex) : Vertex := x.dropLast

theorem parent_snoc (x : Vertex) (a : Nat) : parent (x++[a])=x := by
  induction x with
  | nil => rfl
  | cons n x ih => cases x <;> simp_all [parent,List.dropLast]

def ParentEdge (x y : Vertex) : Prop := y ≠ [] ∧ parent y = x

theorem parent_edge_iff (x y : Vertex) : ParentEdge x y ↔ ∃ a, y=x++[a] := by
  constructor
  · intro h
    obtain ⟨p,a,rfl⟩ := snoc_decomposition h.1
    have he := h.2
    rw [parent_snoc] at he
    subst p; exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨by simp,parent_snoc x a⟩

theorem parent_mem (T : Tree) {v : Vertex} (hv : v ∈ T.verts) (hn : v ≠ []) :
    parent v ∈ T.verts := by
  obtain ⟨p,a,rfl⟩ := snoc_decomposition hn
  rw [parent_snoc]
  exact T.closed hv ⟨[a],rfl⟩

noncomputable def degree (T : Tree) (v : Vertex) : Nat :=
  (select T.verts (Adj v)).length

noncomputable def childCount (T : Tree) (v : Vertex) : Nat :=
  (select T.verts (ParentEdge v)).length

theorem degree_eq_child (T : Tree) {v : Vertex} (hv : v ∈ T.verts) :
    degree T v = childCount T v + if v = [] then 0 else 1 := by
  classical
  have disj : ∀ u, ¬ (ParentEdge v u ∧ ParentEdge u v) := by
    intro u hh
    obtain ⟨a,ha⟩ := (parent_edge_iff _ _).mp hh.1
    obtain ⟨b,hb⟩ := (parent_edge_iff _ _).mp hh.2
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hb
    simp at h1 h2; omega
  have hsplit : ∀ L : List Vertex,
      (select L (Adj v)).length =
        (select L (ParentEdge v)).length + (select L (fun u => ParentEdge u v)).length := by
    intro L
    induction L with
    | nil => rfl
    | cons u L ih =>
      have hh : Adj v u ↔ ParentEdge v u ∨ ParentEdge u v :=
        or_congr (parent_edge_iff _ _).symm (parent_edge_iff _ _).symm
      by_cases ha : ParentEdge v u <;> by_cases hb : ParentEdge u v
      · exact False.elim (disj u ⟨ha,hb⟩)
      · simp [select,hh,ha,hb] at ih ⊢ <;> omega
      · simp [select,hh,ha,hb] at ih ⊢ <;> omega
      · simp [select,hh,ha,hb] at ih ⊢ <;> omega
  rw [degree,hsplit,childCount]
  by_cases hroot : v=[]
  · subst v
    have he : select T.verts (fun u => ParentEdge u []) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      exact (mem_select.mp hu).2.1 rfl
    simp [he]
  · have he : select T.verts (fun u => ParentEdge u v) = [parent v] := by
      have hmem : ∀ u, u ∈ select T.verts (fun u => ParentEdge u v) ↔ u = parent v := by
        intro u
        constructor
        · intro h; exact (mem_select.mp h).2.2.symm
        · intro h; subst u; exact mem_select.mpr ⟨parent_mem T hv hroot,hroot,rfl⟩
      have hn := select_nodup T.nodup (fun u => ParentEdge u v)
      let L := select T.verts (fun u => ParentEdge u v)
      have h1 : L.length ≤ 1 := by
        have hh := hn.length_le_of_subset (l₂ := [parent v]) (fun u hu => List.mem_singleton.mpr ((hmem u).mp hu))
        exact hh
      have h2 : parent v ∈ L := (hmem _).mpr rfl
      cases hl : L with
      | nil => rw [hl] at h2; simp at h2
      | cons u l =>
        have he : l=[] := by rw [hl] at h1; simpa using h1
        subst l
        rw [hl] at h2
        simp at h2
        change L = [parent v]
        rw [hl,h2]
    simp [he,hroot]

noncomputable def sphere (T : Tree) (c : Vertex) (r : Nat) : List Vertex :=
  select T.verts (fun v => dist c v = r)

noncomputable def ball (T : Tree) (c : Vertex) (r : Nat) : List Vertex :=
  select T.verts (fun v => dist c v ≤ r)

theorem sphere_zero (T : Tree) {c : Vertex} (hc : c ∈ T.verts) :
    (sphere T c 0).length = 1 := by
  have h1 : (sphere T c 0).length ≤ ([c] : List Vertex).length :=
    (select_nodup T.nodup _).length_le_of_subset (fun v hv =>
      List.mem_singleton.mpr ((dist_eq_zero.mp (mem_select.mp hv).2).symm))
  have h2 : ([c] : List Vertex).length ≤ (sphere T c 0).length :=
    (by simp : ([c] : List Vertex).Nodup).length_le_of_subset (fun v hv => by
      have he := List.mem_singleton.mp hv
      subst v; exact mem_select.mpr ⟨hc,dist_self c⟩)
  simp at h1 h2
  omega

theorem sphere_step (T : Tree) {c : Vertex} (hc : c ∈ T.verts) (r k : Nat)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k) :
    (sphere T c (r+1)).length ≤ (sphere T c r).length * (if r=0 then k else k-1) := by
  classical
  let L := sphere T c (r+1)
  let M := sphere T c r
  have hnear : ∀ v ∈ L, ∃ u, u∈M ∧ Adj u v := by
    intro v hv
    obtain ⟨hvT,hvD⟩ := mem_select.mp hv
    have hne : c ≠ v := fun he => by rw [← he,dist_self] at hvD; omega
    obtain ⟨u,hu,hA,hD⟩ := closer_neighbor T hc hvT hne
    exact ⟨u,mem_select.mpr ⟨hu,by omega⟩,adj_symm hA⟩
  let f := fun v => if h : v ∈ L then Classical.choose (hnear v h) else c
  have hf : ∀ v∈L, f v ∈ M ∧ Adj (f v) v := by
    intro v hv
    simp only [f,dite_eq_left hv]
    exact Classical.choose_spec (hnear v hv)
  apply fiber_bound L M (select_nodup T.nodup _) f (fun v hv => (hf v hv).1)
  intro u hu
  obtain ⟨huT,huD⟩ := mem_select.mp hu
  let N := select T.verts (Adj u)
  have hsub : ∀ v ∈ select L (fun v => f v=u), v ∈ N := by
    intro v hv
    obtain ⟨hv,hfu⟩ := mem_select.mp hv
    exact mem_select.mpr ⟨(mem_select.mp hv).1,hfu ▸ (hf v hv).2⟩
  have hcount := (select_nodup (select_nodup T.nodup _) _).length_le_of_subset hsub
  by_cases hr : r=0
  · rw [ite_eq_left hr]; exact Nat.le_trans hcount (hdeg u huT)
  · rw [ite_eq_right hr]
    have hne : c ≠ u := fun he => by rw [← he,dist_self] at huD; exact hr huD.symm
    obtain ⟨w,hw,hA,hD⟩ := closer_neighbor T hc huT hne
    have hwN : w ∈ N := mem_select.mpr ⟨hw,hA⟩
    have hsub' : ∀ v ∈ select L (fun v => f v=u), v ∈ N.erase w := by
      intro v hv
      have hvN := hsub v hv
      have hne : v ≠ w := by
        intro he
        have ht : dist c v = r+1 := (mem_select.mp (mem_select.mp hv).1).2
        rw [he] at ht
        omega
      rw [List.mem_erase_of_ne hne]
      exact hvN
    have hcnt := (select_nodup (select_nodup T.nodup _) _).length_le_of_subset hsub'
    rw [List.length_erase_of_mem hwN] at hcnt
    exact Nat.le_trans hcnt (by have := hdeg u huT; change N.length ≤ k at this; omega)

def ballSize (k : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => ballSize k n + k*(k-1)^n

theorem sphere_bound (T : Tree) {c : Vertex} (hc : c ∈ T.verts) (k r : Nat)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k) :
    (sphere T c (r+1)).length ≤ k*(k-1)^r := by
  induction r with
  | zero =>
    have h := sphere_step T hc 0 k hdeg
    simpa [sphere_zero T hc] using h
  | succ r ih =>
    have h := sphere_step T hc (r+1) k hdeg
    have hm := Nat.mul_le_mul_right (k-1) ih
    rw [ite_eq_right (by omega : r+1 ≠ 0)] at h
    rw [Nat.pow_succ,← Nat.mul_assoc] -- rearrange target
    exact Nat.le_trans h hm

theorem ball_bound (T : Tree) {c : Vertex} (hc : c ∈ T.verts) (k r : Nat)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k) :
    (ball T c r).length ≤ ballSize k r := by
  induction r with
  | zero =>
    have he : ball T c 0 = sphere T c 0 := select_congr _ _ _ (fun v _ => by omega)
    rw [he,sphere_zero T hc]; exact Nat.le_refl _
  | succ r ih =>
    have hpart := select_partition (ball T c (r+1)) (fun v => dist c v ≤ r)
    rw [ball,select_select,select_select] at hpart
    have h1 : select T.verts (fun v => dist c v ≤ r+1 ∧ dist c v ≤ r) = ball T c r :=
      select_congr _ _ _ (fun _ _ => by omega)
    have h2 : select T.verts (fun v => dist c v ≤ r+1 ∧ ¬ dist c v ≤ r) = sphere T c (r+1) :=
      select_congr _ _ _ (fun _ _ => by omega)
    rw [h1,h2] at hpart
    change (ball T c r).length + (sphere T c (r+1)).length = (ball T c (r+1)).length at hpart
    rw [← hpart,ballSize]
    exact Nat.add_le_add ih (sphere_bound T hc k r hdeg)

#print axioms degree_eq_child
#print axioms ball_bound
end BranchBurning
