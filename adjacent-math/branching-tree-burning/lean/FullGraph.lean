import BurningCore

namespace BranchBurning

noncomputable def localVerts (T : Tree) (k : Nat) (v : Vertex) : List FullVertex :=
  .core v :: (List.range (k-degree T v)).map (.leaf v)

noncomputable def fullVerts (T : Tree) (k : Nat) : List FullVertex :=
  T.verts.flatMap (localVerts T k)

theorem mem_local {T : Tree} {k : Nat} {v : Vertex} {a : FullVertex} :
    a ∈ localVerts T k v ↔ anchor a=v ∧
        (match a with | .core _ => True | .leaf w i => i<k-degree T w) := by
  cases a with
  | core w => simp [localVerts,anchor]
  | leaf w i =>
    simp [localVerts,anchor]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨h,rfl⟩

theorem mem_fullVerts {T : Tree} {k : Nat} {a : FullVertex} :
    a ∈ fullVerts T k ↔ OnFull T k a := by
  constructor
  · intro h
    obtain ⟨v,hv,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨h1,h2⟩ := mem_local.mp ha
    cases a <;> simp [anchor] at h1 h2 <;> subst v
    · exact hv
    · exact ⟨hv,h2⟩
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨anchor a,anchor_onFull h,mem_local.mpr ⟨rfl,?_⟩⟩
    cases a
    · trivial
    · exact h.2

theorem nodup_map_inj {X Y : Type} {L : List X} (h : L.Nodup) (f : X → Y)
    (hf : ∀ a b, f a=f b → a=b) : (L.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun h he => h (hf _ _ he))

theorem local_nodup (T : Tree) (k : Nat) (v : Vertex) : (localVerts T k v).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    cases he
  · exact nodup_map_inj List.nodup_range _ (fun a b h => (FullVertex.leaf.inj h).2)

theorem full_nodup (T : Tree) (k : Nat) : (fullVerts T k).Nodup := by
  unfold fullVerts
  have aux : ∀ L : List Vertex, L.Nodup → (L.flatMap (localVerts T k)).Nodup := by
    intro L h
    induction L with
    | nil => exact List.Pairwise.nil
    | cons v L ih =>
      obtain ⟨hv,hL⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨local_nodup T k v,ih hL,?_⟩
      intro a ha b hb he
      subst b
      obtain ⟨w,hw,hwa⟩ := List.mem_flatMap.mp hb
      exact hv (((mem_local.mp hwa).1.symm.trans (mem_local.mp ha).1) ▸ hw)
  exact aux _ T.nodup

theorem select_all (T : Tree) : select T.verts (fun _ => True) = T.verts := by
  classical
  simp [select]

theorem select_none (T : Tree) : select T.verts (fun _ => False) = [] := by
  classical
  simp [select]

theorem root_true_length (T : Tree) : (roots T (fun _ => True)).length=1 := by
  have he : roots T (fun _ => True) = select T.verts (fun v => v=[]) := by
    apply select_congr; intro v hv; simp [IsRoot]
  rw [he]
  have hn : (select T.verts (fun v => v=[])).length ≤ ([[]] : List Vertex).length :=
      (select_nodup T.nodup _).length_le_of_subset (fun v hv => List.mem_singleton.mpr (mem_select.mp hv).2)
  have hm : [] ∈ select T.verts (fun v => v=[]) := mem_select.mpr ⟨T.root,rfl⟩
  have hp := List.length_pos_of_mem hm
  simp at hn
  omega

theorem sum_core_degrees (T : Tree) :
    sumN (degree T) T.verts + 2 = 2*T.verts.length := by
  have h := root_count_degree T (fun _ => True)
  rw [select_all,root_true_length] at h
  have he : roots T (fun _ => ¬True) = [] := by
    have h' : roots T (fun _ => ¬True) = select T.verts (fun _ => False) := by
      apply select_congr; intro v hv; simp [IsRoot]
    rw [h',select_none]
  rw [he] at h
  simp at h
  omega

theorem full_order (T : Tree) (k : Nat) (hk : 2≤k)
    (hdeg : ∀ v ∈ T.verts, degree T v ≤ k) :
    (fullVerts T k).length = (k-1)*T.verts.length+2 := by
  have hlen : (fullVerts T k).length =
      sumN (fun v => 1+(k-degree T v)) T.verts := by
    unfold fullVerts
    generalize T.verts = L
    induction L with
    | nil => rfl
    | cons v L ih =>
      simp [List.flatMap_cons,List.length_append,localVerts,sumN,ih,Nat.add_comm]
      omega
  have hs : sumN (degree T) T.verts + sumN (fun v => k-degree T v) T.verts = T.verts.length*k := by
    rw [←sumN_add,←sumN_const T.verts k]
    apply sumN_congr
    intro v hv
    have := hdeg v hv
    omega
  have hm : (k-1)*T.verts.length + T.verts.length = T.verts.length*k := by
    calc
      (k-1)*T.verts.length + T.verts.length = ((k-1)+1)*T.verts.length := by rw [Nat.add_mul,Nat.one_mul]
      _ = T.verts.length*k := by rw [Nat.sub_add_cancel (by omega : 1≤k),Nat.mul_comm]
  have hd := sum_core_degrees T
  rw [hlen,sumN_add,sumN_const,Nat.mul_one]
  omega

theorem full_burning_order_upper (T : Tree) (k t : Nat) (hk : 3≤k) (ht : 2≤t)
    (hdeg : ∀ v∈T.verts, degree T v≤k)
    (S : List (FullVertex × Nat)) (h : ActualCover T k S) (hR : Radii S t) :
    (fullVerts T k).length ≤ (k-1)*maxCore k t+2 := by
  rw [full_order T k (by omega) hdeg]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (burning_core_upper T k t hk ht hdeg S h hR)) _



noncomputable def fullDegree (T : Tree) (k : Nat) (a : FullVertex) : Nat :=
  (select (fullVerts T k) (FullAdj a)).length

theorem full_leaf_degree (T : Tree) (k : Nat) {v : Vertex} {i : Nat}
    (ha : OnFull T k (.leaf v i)) : fullDegree T k (.leaf v i)=1 := by
  let L := select (fullVerts T k) (FullAdj (.leaf v i))
  have h1 : L.length ≤ ([.core v] : List FullVertex).length :=
    (select_nodup (full_nodup T k) _).length_le_of_subset (fun a ha => by
      have h := (mem_select.mp ha).2
      cases a with
      | core w => exact List.mem_singleton.mpr (congrArg FullVertex.core (Eq.symm h))
      | leaf w j => exact False.elim h)
  have hm : FullVertex.core v ∈ L := mem_select.mpr ⟨mem_fullVerts.mpr ha.1,rfl⟩
  have h2 := List.length_pos_of_mem hm
  simp at h1
  change L.length=1
  omega

theorem full_core_degree (T : Tree) (k : Nat) {v : Vertex} (hv : v∈T.verts)
    (hdeg : degree T v≤k) : fullDegree T k (.core v)=k := by
  let A := (select T.verts (Adj v)).map FullVertex.core
  let B := (List.range (k-degree T v)).map (FullVertex.leaf v)
  let L := select (fullVerts T k) (FullAdj (.core v))
  have hAB : ∀ a, a∈L ↔ a∈A++B := by
    intro a
    cases a with
    | core w =>
      change FullVertex.core w ∈ select (fullVerts T k) (FullAdj (.core v)) ↔ _
      rw [mem_select,mem_fullVerts]
      change (w∈T.verts ∧ Adj v w) ↔ _
      simp [A,B,mem_select]
    | leaf w i =>
      rw [show L = select (fullVerts T k) (FullAdj (.core v)) from rfl,mem_select,mem_fullVerts]
      change ((w∈T.verts ∧ i<k-degree T w) ∧ v=w) ↔ _
      simp [A,B]
      intro he
      subst w
      simp [hv]
  have hn : (A++B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_inj (select_nodup T.nodup _) _ (fun x y h => FullVertex.core.inj h),
      nodup_map_inj List.nodup_range _ (fun x y h => (FullVertex.leaf.inj h).2),?_⟩
    intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    cases he
  have h1 := hn.length_le_of_subset (fun x hx => (hAB x).mpr hx)
  have h2 := (select_nodup (full_nodup T k) _).length_le_of_subset (fun x hx => (hAB x).mp hx)
  change L.length ≤ (A++B).length at h2
  have hlen : L.length = (A++B).length := Nat.le_antisymm h2 h1
  change L.length=k
  rw [hlen,List.length_append]
  have ha : A.length = degree T v := by simp [A,degree]
  have hb : B.length = k-degree T v := by simp [B]
  omega

theorem full_degrees (T : Tree) (k : Nat) (hdeg : ∀ v∈T.verts, degree T v≤k)
    {a : FullVertex} (ha : OnFull T k a) : fullDegree T k a=1 ∨ fullDegree T k a=k := by
  cases a with
  | core v => exact Or.inr (full_core_degree T k ha (hdeg v ha))
  | leaf v i => exact Or.inl (full_leaf_degree T k ha)



def height (a : FullVertex) : Nat := (anchor a).length+depth a

theorem height_adj {a b : FullVertex} (h : FullAdj a b) :
    height a=height b+1 ∨ height b=height a+1 := by
  cases a with
  | core v =>
    cases b with
    | core w =>
      rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact Or.inr (by simp [height,anchor,depth])
      · exact Or.inl (by simp [height,anchor,depth])
    | leaf w i =>
      change v=w at h
      subst w; exact Or.inr (by simp [height,anchor,depth])
  | leaf v i =>
    cases b with
    | core w =>
      change v=w at h
      subst w; exact Or.inl (by simp [height,anchor,depth])
    | leaf w j => exact False.elim h

def lower (a : FullVertex) : FullVertex :=
  match a with | .core v => .core (parent v) | .leaf v _ => .core v

theorem lower_neighbor {a b : FullVertex} (h : FullAdj a b) (hl : height b≤height a) :
    b = lower a := by
  cases a with
  | core v =>
    cases b with
    | core w =>
      rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · simp [height,anchor,depth] at hl; omega
      · simp [lower,parent_snoc]
    | leaf w i =>
      change v=w at h
      subst w; simp [height,anchor,depth] at hl; omega
  | leaf v i =>
    cases b with
    | core w =>
      change v=w at h
      subst w; rfl
    | leaf w j => exact False.elim h

theorem exists_max_height (L : List FullVertex) (hn : L ≠ []) :
    ∃ a∈L, ∀ b∈L, height b≤height a := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases h : L=[]
    · subst L
      refine ⟨a,by simp,?_⟩
      intro b hb
      have he : b=a := by simpa using hb
      subst b
      exact Nat.le_refl _
    · obtain ⟨c,hc,hm⟩ := ih h
      by_cases he : height c≤height a
      · refine ⟨a,by simp,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm b hb) he
      · refine ⟨c,by simp [hc],?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact hm b hb

-- Every finite nonempty induced subgraph has a vertex with at most one
-- distinct neighbor. In particular the graph has no simple cycle.
theorem forest_property (L : List FullVertex) (hn : L≠[]) :
    ∃ a∈L, ∀ b∈L, ∀ c∈L, FullAdj a b → FullAdj a c → b=c := by
  obtain ⟨a,ha,hm⟩ := exists_max_height L hn
  exact ⟨a,ha,fun b hb c hc h1 h2 =>
    (lower_neighbor h1 (hm b hb)).trans (lower_neighbor h2 (hm c hc)).symm⟩

theorem ballSize_pos (k r : Nat) : 1≤ballSize k r := by
  induction r with
  | zero => simp [ballSize]
  | succ r ih => simp only [ballSize]; omega

theorem ballSize_identity (k r : Nat) (hk : 3≤k) :
    (k-2)*ballSize k r+2 = k*(k-1)^r := by
  induction r with
  | zero => simp [ballSize]; omega
  | succ r ih =>
    calc
      (k-2)*ballSize k (r+1)+2 =
          ((k-2)*ballSize k r+2)+(k-2)*(k*(k-1)^r) := by
        rw [ballSize,Nat.mul_add]
        omega
      _ = (1+(k-2))*(k*(k-1)^r) := by rw [ih,Nat.add_mul,Nat.one_mul]
      _ = k*(k-1)^(r+1) := by
        have he : 1+(k-2)=k-1 := by omega
        rw [he,Nat.pow_succ,Nat.mul_left_comm (k-1),Nat.mul_comm (k-1)]

theorem ballSize_closed (k r : Nat) (hk : 3≤k) :
    ballSize k r = 1+k*((k-1)^r-1)/(k-2) := by
  have h := ballSize_identity k r hk
  have hp := ballSize_pos k r
  have hm : (k-2)*(ballSize k r-1)=k*((k-1)^r-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_one]
    omega
  rw [←hm,Nat.mul_div_cancel_left _ (by omega : 0<k-2)]
  omega

#print axioms full_burning_order_upper
#print axioms full_degrees
#print axioms forest_property
#print axioms ballSize_closed
end BranchBurning
