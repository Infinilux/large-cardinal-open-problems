import Glue

namespace BranchBurning

theorem boundary_root_degree (k r : Nat) (hk : 3≤k) :
    degree (boundaryBall k r) []≤1 := by
  rw [degree_eq_child _ (boundaryBall k r).root]
  simp only [ite_true,Nat.add_zero]
  by_cases hr : r=0
  · subst r
    have h : select (boundaryBall k 0).verts (ParentEdge [])=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      obtain ⟨hvT,hvE⟩ := mem_select.mp hv
      have hd := (boundary_mem.mp hvT).2
      have he : v=[] := by
        have h0 : dist [] v=0 := Nat.eq_zero_of_le_zero hd
        exact (dist_eq_zero.mp h0).symm
      exact hvE.1 he
    simp [childCount,h]
  · rw [root_childCount k r (by omega) (by omega)]
    exact Nat.le_refl _

theorem boundary_nonroot_degree (k r : Nat) (hk : 3≤k) {v : Vertex}
    (hv : v∈(boundaryBall k r).verts) (hn : v≠[]) :
    degree (boundaryBall k r) v≤k := by
  have hd := (boundary_mem.mp hv).2
  by_cases he : dist (boundaryCenter r) v<r
  · rw [boundary_degree_interior k r (by omega) hv he]
    exact Nat.le_refl _
  · rw [degree_eq_child _ hv,childCount_boundary_nonroot k r hv hn (by omega),ite_eq_right hn]
    omega

-- A finite sequence of attached balls with the stated radii. The witness
-- includes all centers and the exact degree and coverage information.
structure Assembly (T : Tree) (k : Nat) (slots : List Vertex) (rs : List Nat) where
  tree : Tree
  balls : List (Vertex × Nat)
  old : ∀ v∈T.verts, v∈tree.verts
  order : tree.verts.length=T.verts.length+sumN (ballSize k) rs
  radii : balls.map Prod.snd=rs
  centers : ∀ b∈balls, b.1∈tree.verts
  oldDegree : ∀ v∈T.verts, degree tree v=degree T v+slots.count v
  newDegree : ∀ v∈tree.verts, v∉T.verts → degree tree v≤k
  newCover : ∀ v∈tree.verts, v∉T.verts → ∃ b∈balls, dist b.1 v≤b.2
  slotCover : ∀ v∈slots, ∃ b∈balls, dist b.1 v≤b.2+1

def emptyAssembly (T : Tree) (k : Nat) : Assembly T k [] [] where
  tree := T
  balls := []
  old := fun _ h => h
  order := by simp [sumN]
  radii := rfl
  centers := by simp
  oldDegree := by simp
  newDegree := fun v hv hn => False.elim (hn hv)
  newCover := fun v hv hn => False.elim (hn hv)
  slotCover := by simp

-- One ball contributes exactly its volume, increases only the chosen
-- old degree, and covers every newly introduced vertex.
noncomputable def oneAssembly (T : Tree) (k r : Nat) (hk : 3≤k)
    (q : Vertex) (hq : q∈T.verts) : Assembly T k [q] [r] := by
  classical
  let a := Classical.choose (fresh_exists T q)
  have hf := Classical.choose_spec (fresh_exists T q)
  let B := boundaryBall k r
  let U := graft T B q a hq hf
  let s := q++[a]
  let c := s++boundaryCenter r
  refine ⟨U,[(c,r)],?_,?_,rfl,?_,?_,?_,?_,?_⟩
  · exact fun v hv => graft_mem_old hv
  · rw [graft_order, boundary_order_exact k r hk]
    simp [sumN]
  · intro b hb
    have he := List.mem_singleton.mp hb
    subst b
    exact graft_mem_new (center_mem k r (by omega))
  · intro v hv
    rw [graft_degree_old T B q a hq hf hv,List.count_cons]
    by_cases he : v=q <;> simp [he,Ne.symm]
  · intro v hv hn
    rcases List.mem_append.mp hv with hv | hv
    · exact False.elim (hn hv)
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      rw [graft_degree_new T B q a hq hf hx]
      by_cases he : x=[]
      · subst x; rw [ite_eq_left rfl]
        have hroot : degree B []≤1 := boundary_root_degree k r hk
        omega
      · rw [ite_eq_right he,Nat.add_zero]
        exact boundary_nonroot_degree k r hk hx he
  · intro v hv hn
    rcases List.mem_append.mp hv with hv | hv
    · exact False.elim (hn hv)
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      refine ⟨(c,r),by simp,?_⟩
      change dist (s++boundaryCenter r) (s++x)≤r
      rw [dist_prefix]
      exact (boundary_mem.mp hx).2
  · intro v hv
    have he := List.mem_singleton.mp hv
    subst v
    exact ⟨(c,r),by simp,by change dist c q≤r+1; rw [dist_symm c q,dist_attach_center]; exact Nat.le_refl _⟩

theorem sumN_append {X : Type} (f : X → Nat) (L M : List X) :
    sumN f (L++M)=sumN f L+sumN f M := by
  induction L with
  | nil => simp [sumN]
  | cons a L ih => simp only [List.cons_append,sumN,ih]; omega

-- Composition where the second batch uses old attachment sites only.
def Assembly.compose {T : Tree} {k : Nat} {sl1 sl2 : List Vertex} {rs1 rs2 : List Nat}
    (A : Assembly T k sl1 rs1) (B : Assembly A.tree k sl2 rs2)
    (hsl : ∀ v∈sl2, v∈T.verts) : Assembly T k (sl1++sl2) (rs1++rs2) where
  tree := B.tree
  balls := A.balls++B.balls
  old := fun v hv => B.old v (A.old v hv)
  order := by
    rw [B.order,A.order]
    rw [sumN_append]; omega
  radii := by simp [List.map_append,A.radii,B.radii]
  centers := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact B.old _ (A.centers b hb)
    · exact B.centers b hb
  oldDegree := by
    intro v hv
    rw [B.oldDegree v (A.old v hv),A.oldDegree v hv,List.count_append]
    omega
  newDegree := by
    intro v hv hn
    by_cases ha : v∈A.tree.verts
    · rw [B.oldDegree v ha,List.count_eq_zero.mpr (fun h => hn (hsl v h)),Nat.add_zero]
      exact A.newDegree v ha hn
    · exact B.newDegree v hv ha
  newCover := by
    intro v hv hn
    by_cases ha : v∈A.tree.verts
    · obtain ⟨b,hb,hd⟩ := A.newCover v ha hn
      exact ⟨b,List.mem_append.mpr (Or.inl hb),hd⟩
    · obtain ⟨b,hb,hd⟩ := B.newCover v hv ha
      exact ⟨b,List.mem_append.mpr (Or.inr hb),hd⟩
  slotCover := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨b,hb,hd⟩ := A.slotCover v hv
      exact ⟨b,List.mem_append.mpr (Or.inl hb),hd⟩
    · obtain ⟨b,hb,hd⟩ := B.slotCover v hv
      exact ⟨b,List.mem_append.mpr (Or.inr hb),hd⟩



theorem oneAssembly_low_root (T : Tree) (k r : Nat) (hk : 3≤k)
    (q : Vertex) (hq : q∈T.verts) :
    ∃ v∈(oneAssembly T k r hk q hq).tree.verts,
      v∉T.verts ∧ degree (oneAssembly T k r hk q hq).tree v≤2 := by
  classical
  let a := Classical.choose (fresh_exists T q)
  have hf := Classical.choose_spec (fresh_exists T q)
  let B := boundaryBall k r
  let U := graft T B q a hq hf
  change ∃ v∈U.verts, v∉T.verts ∧ degree U v≤2
  refine ⟨(q++[a])++[],graft_mem_new B.root,?_,?_⟩
  · intro h; exact hf _ h ⟨[],rfl⟩
  · rw [graft_degree_new T B q a hq hf B.root]
    have hh : degree B []≤1 := boundary_root_degree k r hk
    simp only [ite_true]; omega

-- Attach a chain at exactly one old slot; the root of each new ball
-- is a boundary vertex of degree at most two after its first attachment.
noncomputable def chainAssembly (k : Nat) (hk : 3≤k) (rs : List Nat)
    (hr : rs≠[]) (T : Tree) (q : Vertex) (hq : q∈T.verts) :
    Assembly T k [q] rs := by
  induction rs generalizing T q with
  | nil => contradiction
  | cons r rs ih =>
    let A := oneAssembly T k r hk q hq
    by_cases ht : rs=[]
    · subst rs; exact A
    · let p := Classical.choose (oneAssembly_low_root T k r hk q hq)
      have hspec := Classical.choose_spec (oneAssembly_low_root T k r hk q hq)
      have hp : p∈A.tree.verts := hspec.1
      have hpn : p∉T.verts := hspec.2.1
      have hpd : degree A.tree p≤2 := hspec.2.2
      let B := ih ht A.tree p hp
      refine ⟨B.tree,A.balls++B.balls,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact fun v hv => B.old v (A.old v hv)
      · rw [B.order,A.order]
        simp only [sumN]
        omega
      · simp [List.map_append,A.radii,B.radii]
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact B.old _ (A.centers b hb)
        · exact B.centers b hb
      · intro v hv
        rw [B.oldDegree v (A.old v hv),A.oldDegree v hv]
        have he : ([p] : List Vertex).count v=0 :=
          List.count_eq_zero.mpr (fun h => hpn (List.mem_singleton.mp h ▸ hv))
        rw [he,Nat.add_zero]
      · intro v hv hn
        by_cases ha : v∈A.tree.verts
        · rw [B.oldDegree v ha]
          by_cases he : v=p
          · subst v
            have hh : ([p] : List Vertex).count p=1 := by simp
            rw [hh]; omega
          · rw [List.count_eq_zero.mpr (by simpa using he),Nat.add_zero]
            exact A.newDegree v ha hn
        · exact B.newDegree v hv ha
      · intro v hv hn
        by_cases ha : v∈A.tree.verts
        · obtain ⟨b,hb,hd⟩ := A.newCover v ha hn
          exact ⟨b,List.mem_append.mpr (Or.inl hb),hd⟩
        · obtain ⟨b,hb,hd⟩ := B.newCover v hv ha
          exact ⟨b,List.mem_append.mpr (Or.inr hb),hd⟩
      · intro v hv
        obtain ⟨b,hb,hd⟩ := A.slotCover v hv
        exact ⟨b,List.mem_append.mpr (Or.inl hb),hd⟩

-- All slots receive a ball. Any extra radii go into a chain at the
-- final slot. No degree increment accrues to an old vertex except
-- precisely its multiplicity among the slots.
noncomputable def batchAssembly (k : Nat) (hk : 3≤k) (sl : List Vertex)
    (rs : List Nat) (hs : sl≠[]) (hlen : sl.length≤rs.length)
    (T : Tree) (hsl : ∀ v∈sl, v∈T.verts) : Assembly T k sl rs := by
  induction sl generalizing rs T with
  | nil => contradiction
  | cons q sl ih =>
    by_cases ht : sl=[]
    · subst sl
      exact chainAssembly k hk rs (by intro h; subst rs; simp at hlen) T q (hsl q (by simp))
    · cases rs with
      | nil => simp at hlen
      | cons r rs =>
        let A := oneAssembly T k r hk q (hsl q (by simp))
        have hlen' : sl.length≤rs.length := by simpa using hlen
        let B := ih rs ht hlen' A.tree (fun v hv => A.old v (hsl v (by simp [hv])))
        exact A.compose B (fun v hv => hsl v (by simp [hv]))

#print axioms batchAssembly
end BranchBurning
