import SharpBall

namespace BranchBurning

theorem pref_append_cancel {s x y : Vertex} : Pref (s++x) (s++y) ↔ Pref x y := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,List.append_cancel_left (as := s) (by simpa only [List.append_assoc] using h)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,by simp [List.append_assoc]⟩

theorem pref_compare {x y z : Vertex} (hx : Pref x z) (hy : Pref y z) :
    Pref x y ∨ Pref y x := by
  induction x generalizing y z with
  | nil => exact Or.inl ⟨y,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => exact Or.inr ⟨a::x,rfl⟩
    | cons b y =>
      cases z with
      | nil => have := pref_length hx; simp at this
      | cons c z =>
        obtain ⟨h1,hx1⟩ := pref_cons_iff.mp hx
        obtain ⟨h2,hy1⟩ := pref_cons_iff.mp hy
        subst c; subst b
        exact (ih hx1 hy1).imp (fun h => pref_cons_iff.mpr ⟨rfl,h⟩)
          (fun h => pref_cons_iff.mpr ⟨rfl,h⟩)

theorem common_prefix (s x y : Vertex) : common (s++x) (s++y)=s.length+common x y := by
  induction s with
  | nil => simp
  | cons a s ih => simp [common,ih]; omega

theorem dist_prefix (s x y : Vertex) : dist (s++x) (s++y)=dist x y := by
  simp only [dist,common_prefix,List.length_append]; omega

theorem pref_dist {x y : Vertex} (h : Pref x y) : dist x y=y.length-x.length := by
  have h1 := pref_length h
  have h2 := (common_eq_length_iff _ _).mpr h
  unfold dist; omega

theorem dist_attach_center (q : Vertex) (a : Nat) (r : Nat) :
    dist q ((q++[a])++boundaryCenter r)=r+1 := by
  rw [pref_dist ⟨[a]++boundaryCenter r,by simp [List.append_assoc]⟩]
  simp [boundaryCenter]

def Fresh (T : Tree) (s : Vertex) : Prop := ∀ v∈T.verts, ¬Pref s v

theorem fresh_exists (T : Tree) (q : Vertex) : ∃ a : Nat, Fresh T (q++[a]) := by
  have aux : ∀ L : List Vertex, ∃ m : Nat, ∀ v∈L, ∀ i∈v, i<m := by
    intro L
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons v L ih =>
      obtain ⟨m,hm⟩ := ih
      have hb : ∃ n : Nat, ∀ i∈v, i<n := by
        induction v with
        | nil => exact ⟨0,by simp⟩
        | cons a v ih =>
          obtain ⟨n,hn⟩ := ih
          refine ⟨max (a+1) n,?_⟩
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · omega
          · have := hn i hi; omega
      obtain ⟨n,hn⟩ := hb
      refine ⟨max m n,?_⟩
      intro w hw i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · have := hn i hi; omega
      · have := hm w hw i hi; omega
  obtain ⟨a,ha⟩ := aux T.verts
  exact ⟨a,fun v hv hp => (Nat.lt_irrefl a) (ha v hv a (pref_mem hp (by simp)))⟩

def graft (T B : Tree) (q : Vertex) (a : Nat) (hq : q∈T.verts)
    (hf : Fresh T (q++[a])) : Tree where
  verts := T.verts ++ B.verts.map ((q++[a])++·)
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨T.nodup,nodup_map_inj B.nodup _ (fun x y h => List.append_cancel_left h),?_⟩
    intro x hx y hy he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact hf x hx ⟨v,he⟩
  root := List.mem_append.mpr (Or.inl T.root)
  closed := by
    intro v w hw hp
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append.mpr (Or.inl (T.closed hw hp))
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      rcases pref_compare hp (show Pref (q++[a]) ((q++[a])++x) from ⟨x,rfl⟩) with h | h
      · have hl := pref_length h
        by_cases he : v.length=(q++[a]).length
        · have hv := pref_same_length h he
          subst v
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨[],B.root,by simp⟩))
        · have hh : Pref v q := by
            rcases pref_compare h (show Pref q (q++[a]) from ⟨[a],rfl⟩) with hh | hh
            · exact hh
            · have hlen := pref_length hh
              simp at hl he
              have heq : q.length=v.length := by omega
              exact (pref_same_length hh heq) ▸ pref_refl q
          exact List.mem_append.mpr (Or.inl (T.closed hq hh))
      · obtain ⟨y,rfl⟩ := h
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y,B.closed hx (pref_append_cancel.mp hp),rfl⟩))

theorem graft_mem_old {T B : Tree} {q : Vertex} {a : Nat} {hq hf} {v : Vertex}
    (hv : v∈T.verts) : v∈(graft T B q a hq hf).verts :=
  List.mem_append.mpr (Or.inl hv)

theorem graft_mem_new {T B : Tree} {q : Vertex} {a : Nat} {hq hf} {v : Vertex}
    (hv : v∈B.verts) : (q++[a])++v∈(graft T B q a hq hf).verts :=
  List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨v,hv,rfl⟩))

theorem graft_order (T B : Tree) (q : Vertex) (a : Nat) (hq hf) :
    (graft T B q a hq hf).verts.length=T.verts.length+B.verts.length := by simp [graft]

theorem adj_prefix (s x y : Vertex) : Adj (s++x) (s++y) ↔ Adj x y := by
  constructor
  · rintro (⟨a,h⟩ | ⟨a,h⟩)
    · exact Or.inl ⟨a,List.append_cancel_left (as := s) (by simpa only [List.append_assoc] using h)⟩
    · exact Or.inr ⟨a,List.append_cancel_left (as := s) (by simpa only [List.append_assoc] using h)⟩
  · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact Or.inl ⟨a,by simp [List.append_assoc]⟩
    · exact Or.inr ⟨a,by simp [List.append_assoc]⟩

theorem graft_cross {T : Tree} {q : Vertex} {a : Nat} (hf : Fresh T (q++[a]))
    {v x : Vertex} (hv : v∈T.verts) :
    Adj v ((q++[a])++x) ↔ v=q ∧ x=[] := by
  constructor
  · rintro (⟨i,h⟩ | ⟨i,h⟩)
    · have hp : Pref (q++[a]) (v++[i]) := ⟨x,h.symm⟩
      rcases pref_compare hp (show Pref v (v++[i]) from ⟨[i],rfl⟩) with h1 | h2
      · exact False.elim (hf v hv h1)
      · have hl := pref_length h2
        have hq : Pref q v := by
          rcases pref_compare h2 (show Pref q (q++[a]) from ⟨[a],rfl⟩) with h3 | h3
          · have hlen := pref_length h3
            exact (pref_same_length h3 (by have := congrArg List.length h; simp at this hl; omega)) ▸ pref_refl q
          · exact h3
        have hlen := pref_length hq
        have hh := congrArg List.length h
        simp at hl hh
        have he : v.length=q.length := by
          by_cases h' : v.length=q.length+1
          · have he := pref_same_length h2 (by simpa using h')
            exact False.elim (hf v hv (he ▸ pref_refl v))
          · omega
        have hvq := (pref_same_length hq he.symm).symm
        exact ⟨hvq,List.length_eq_zero_iff.mp (by omega)⟩
    · exact False.elim (hf v hv ⟨x++[i],by simpa [List.append_assoc] using h⟩)
  · rintro ⟨rfl,rfl⟩
    exact Or.inl ⟨a,by simp⟩

theorem select_append {X : Type} (L M : List X) (P : X → Prop) :
    select (L++M) P=select L P++select M P := by
  classical
  simp [select,List.filter_append]

theorem select_map {X Y : Type} (L : List X) (f : X → Y) (P : Y → Prop) :
    select (L.map f) P=(select L (fun x => P (f x))).map f := by
  classical
  simp [select,List.filter_map,Function.comp_def]

theorem select_singleton_len {X : Type} (L : List X) (hL : L.Nodup) (a : X) (ha : a∈L) :
    (select L (fun x => x=a)).length=1 := by
  have h1 : (select L (fun x => x=a)).length ≤ ([a] : List X).length :=
    (select_nodup hL _).length_le_of_subset (fun x hx => List.mem_singleton.mpr (mem_select.mp hx).2)
  have h2 := List.length_pos_of_mem (mem_select.mpr ⟨ha,rfl⟩ : a∈select L (fun x => x=a))
  simp at h1
  omega

theorem select_false_len {X : Type} (L : List X) (P : X → Prop) (h : ∀ x∈L, ¬P x) :
    (select L P).length=0 := by
  have he : select L P=[] := List.eq_nil_iff_forall_not_mem.mpr
    (fun x hx => h x (mem_select.mp hx).1 (mem_select.mp hx).2)
  simp [he]

theorem graft_degree_old (T B : Tree) (q : Vertex) (a : Nat) (hq hf)
    {v : Vertex} (hv : v∈T.verts) :
    degree (graft T B q a hq hf) v=degree T v+(if v=q then 1 else 0) := by
  classical
  unfold degree
  change (select (T.verts++B.verts.map ((q++[a])++·)) (Adj v)).length=_
  rw [select_append,List.length_append,select_map,List.length_map]
  congr 1
  by_cases h : v=q
  · rw [ite_eq_left h]
    rw [select_congr _ _ (fun x => x=[]) (fun x _ => (graft_cross hf hv).trans (by simp [h]))]
    exact select_singleton_len B.verts B.nodup [] B.root
  · rw [ite_eq_right h]
    exact select_false_len _ _ (fun x _ hx => h ((graft_cross hf hv).mp hx).1)

theorem graft_degree_new (T B : Tree) (q : Vertex) (a : Nat) (hq hf)
    {x : Vertex} (_hx : x∈B.verts) :
    degree (graft T B q a hq hf) ((q++[a])++x)=degree B x+(if x=[] then 1 else 0) := by
  classical
  unfold degree
  change (select (T.verts++B.verts.map ((q++[a])++·)) (Adj ((q++[a])++x))).length=_
  rw [select_append,List.length_append,select_map,List.length_map]
  rw [select_congr B.verts _ (Adj x) (fun v _ => adj_prefix _ _ _)]
  rw [Nat.add_comm]
  congr 1
  by_cases h : x=[]
  · rw [ite_eq_left h]
    rw [select_congr T.verts _ (fun v => v=q) (fun v hv =>
      (show Adj ((q++[a])++x) v ↔ Adj v ((q++[a])++x) from ⟨adj_symm,adj_symm⟩).trans
        ((graft_cross hf hv).trans (by simp [h])))]
    exact select_singleton_len T.verts T.nodup q hq
  · rw [ite_eq_right h]
    exact select_false_len _ _ (fun v hv he => h ((graft_cross hf hv).mp (adj_symm he)).2)

#print axioms graft_degree_old
#print axioms graft_degree_new
end BranchBurning
