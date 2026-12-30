import SevenProfiles

/-! Relabeling the order-ten case and the exact removable-vertex condition. -/
namespace SingleVertexJoin.Seven

def mask10 (i j : Fin 10) : BitVec 10 := BitVec.ofNat 10 (2^i.val+2^j.val)

def sep10 (a : Fin 10 → BitVec 10) (i j : Fin 10) : BitVec 10 :=
  (a i ^^^ a j) ||| mask10 i j

def key10 (a : Fin 10 → BitVec 10) (j : Fin 7) : BitVec 4 :=
  BitVec.ofBool ((a 7).getLsbD j.val) ++ BitVec.ofBool ((a 8).getLsbD j.val) ++
    BitVec.ofBool ((a 9).getLsbD j.val) ++ BitVec.ofBool ((a 7).getLsbD j.val)

structure Profile10 where
  a : Fin 10 → BitVec 10
  diag : ∀ i, (a i).getLsbD i.val = true
  symm : ∀ i j, (a i).getLsbD j.val = (a j).getLsbD i.val
  base : ∀ i j, i ≠ j → 4 ≤ ((sep10 a i j) &&& 127#10).cpop
  large : ∀ i, 3 ≤ (a i).cpop
  sorted : ∀ i j, i < j → key10 a i ≤ key10 a j

def safeOld (P : Profile10) (z : Fin 10) : Prop :=
  (∀ i j, i ≠ j → (sep10 P.a i j).cpop = 4 → (sep10 P.a i j).getLsbD z.val = false) ∧
  (∀ i, (P.a i).cpop = 3 → (P.a i).getLsbD z.val = false)

def safeLast (P : Profile10) : Prop := ∀ i, (P.a i).cpop ≠ 3

private theorem mask10_get : ∀ i j z : Fin 10, i ≠ j →
    (mask10 i j).getLsbD z.val = decide (z = i ∨ z = j) := by decide
private theorem baseMask_get : ∀ i : Fin 10, (127#10).getLsbD i.val = decide (i.val < 7) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem cpop10_all : ∀ b : BitVec 10,
    b.cpop.toNat = (List.finRange 10).countP (fun i => b.getLsbD i.val) := by decide

private theorem delete_size {n : Nat} (P : Fin n → Bool) (z : Fin n) :
    size (fun w => P w && decide (w ≠ z)) + (if P z then 1 else 0) = size P :=
  Six.remove_count P z

theorem delete_generator {n : Nat} {G : Graph n} (z : Fin n)
    (hg : Generator G 4 (fun _ => true))
    (hs : ∀ x y, x ≠ y → size (sep G x y) = 4 → sep G x y z = false) :
    Generator G 4 (fun w => decide (w ≠ z)) := by
  intro x y hxy
  have hh := hg x y hxy
  change 4 ≤ size (sep G x y) at hh
  have h := delete_size (sep G x y) z
  have he : (fun w => decide (w ≠ z) && sep G x y w) = fun w => sep G x y w && decide (w ≠ z) := by
    funext w; exact Bool.and_comm ..
  unfold hits
  rw [he]
  cases hz : sep G x y z
  · rw [hz] at h
    change size (fun w => sep G x y w && decide (w ≠ z)) + 0 = _ at h
    omega
  · have heq : size (sep G x y) ≠ 4 := fun e => by have := hs x y hxy e; simp_all
    rw [hz] at h
    change size (fun w => sep G x y w && decide (w ≠ z)) + 1 = _ at h
    omega

theorem size_delete {n : Nat} (z : Fin n) : size (fun w => decide (w ≠ z)) = n-1 := by
  have h := delete_size (fun _ => true) z
  have hn : 1 ≤ n := by have := z.isLt; omega
  change size (fun w => decide (w ≠ z)) + 1 = size (fun _ : Fin n => true) at h
  have ht : size (fun _ : Fin n => true) = n := by simp [size]
  omega

/-- A checked finite fact about every order-ten signature profile implies
that every feasible order-ten graph with seven landmarks has a generator
of size ten after adjoining a universal vertex. -/
theorem order_ten_of_safe
    (check : ∀ P : Profile10, (∃ z, safeOld P z) ∨ safeLast P)
    (G : Graph 10) (S : Fin 10 → Bool) (hg : Generator G 4 S) (hs : size S = 7)
    (hj : ∃ C, Generator G.joinVertex 4 C) :
    ∃ C, Generator G.joinVertex 4 C ∧ size C = 10 := by
  let X := (List.finRange 10).filter fun z => !S z
  have hcount := count_split (List.finRange 10) (fun _ => true) S
  change size S + size (fun z => !S z) = size (fun _ : Fin 10 => true) at hcount
  have hX : X.length = 3 := by
    change X.length = _
    have hsize : size (fun z => !S z) = X.length := by simp [X,size,List.countP_eq_length_filter]
    have ht : size (fun _ : Fin 10 => true) = 10 := by simp [size]
    omega
  let x : Fin 3 → Fin 10 := label X (by omega)
  let x4 : Fin 4 → Fin 10 := fun i => if h : i.val < 3 then x ⟨i.val,h⟩ else x 0
  let L := sortedBasis G S x4
  have hL : L.length = 7 := (sortedBasis_len G S x4).trans hs
  let V := L ++ X
  have hV : V.length = 10 := by simp [V,hL,hX]
  have hperm : V.Perm (List.finRange 10) := by
    exact ((sortedBasis_perm G S x4).append_right X).trans (List.filter_append_perm S _)
  have hnd : V.Nodup := hperm.symm.nodup (List.nodup_finRange 10)
  let b : Fin 10 → Fin 10 := label V (by omega)
  have hbi (i j : Fin 10) (he : b i = b j) : i = j := label_inj V (by omega) hnd i j he
  have hsurj (z : Fin 10) : ∃ i, b i = z := by
    have hm : z ∈ V := hperm.mem_iff.mpr (List.mem_finRange z)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    exact ⟨⟨i.val,by have := i.isLt; omega⟩,hi⟩
  have hbL (i : Fin 7) : b ⟨i.val,by omega⟩ = label L (by omega) i := by
    unfold b label
    exact List.getElem_append_left (by change i.val < L.length; omega)
  have hbX (i : Fin 3) : b ⟨7+i.val,by omega⟩ = x i := by
    unfold b x label
    rw [List.getElem_append_right (by omega : L.length ≤ 7+i.val)]
    simp [hL]
  have hbS (i : Fin 10) : S (b i) = decide (i.val < 7) := by
    by_cases hi : i.val < 7
    · have he : i = ⟨i.val,by omega⟩ := Fin.ext rfl
      have hm := (sortedBasis_mem G S x4 _).mp (label_mem L (by omega) (⟨i.val,hi⟩ : Fin 7))
      have hb := hbL ⟨i.val,hi⟩
      rw [← he] at hb
      rw [hb,hm]
      simp [hi]
    · let j : Fin 3 := ⟨i.val-7,by omega⟩
      have he : i = ⟨7+j.val,by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hb := hbX j
      rw [← he] at hb
      have hm := (List.mem_filter.mp (label_mem X (by omega) j)).2
      change !S (x j) = true at hm
      rw [hb]
      simp [hi]
      simpa using hm
  let a := fun i : Fin 10 => bits V hV (B G (b i))
  have hbit (i j : Fin 10) : (a i).getLsbD j.val = B G (b i) (b j) := bits_get V hV _ j
  have hcountBits (v : BitVec 10) (p : Fin 10 → Bool)
      (hv : ∀ i : Fin 10, v.getLsbD i.val = p (b i)) : v.cpop.toNat = size p := by
    rw [cpop10_all]
    have he : (fun i : Fin 10 => v.getLsbD i.val) = fun i => p (b i) := funext hv
    rw [he,label_count V hV]
    exact hperm.countP_eq p
  have sepBit (i j k : Fin 10) (hij : i ≠ j) :
      (sep10 a i j).getLsbD k.val = sep G (b i) (b j) (b k) := by
    rw [sep10,BitVec.getLsbD_or,BitVec.getLsbD_xor,hbit,hbit,mask10_get _ _ _ hij,
      separator_exact G _ _ _ (fun he => hij (hbi i j he))]
    have he1 : b k = b i ↔ k = i := ⟨hbi k i,congrArg b⟩
    have he2 : b k = b j ↔ k = j := ⟨hbi k j,congrArg b⟩
    cases h1 : B G (b i) (b k) <;> cases h2 : B G (b j) (b k) <;> simp [he1,he2]
  have hrow (i : Fin 10) : (a i).cpop.toNat = size (B G (b i)) :=
    hcountBits _ _ (hbit i)
  have hsep (i j : Fin 10) (hij : i ≠ j) :
      (sep10 a i j).cpop.toNat = size (sep G (b i) (b j)) :=
    hcountBits _ _ (fun k => sepBit i j k hij)
  have hbase (i j : Fin 10) (hij : i ≠ j) :
      4 ≤ ((sep10 a i j) &&& 127#10).cpop := by
    change 4 ≤ ((sep10 a i j) &&& 127#10).cpop.toNat
    rw [hcountBits _ (fun z => S z && sep G (b i) (b j) z) (by
      intro k
      rw [BitVec.getLsbD_and,sepBit _ _ _ hij,baseMask_get,← hbS]
      exact Bool.and_comm ..)]
    exact hg _ _ (fun e => hij (hbi i j e))
  have hsorted (i j : Fin 7) (hij : i < j) : key10 a i ≤ key10 a j := by
    have hh := List.pairwise_iff_getElem.mp (sortedBasis_order G S x4) i.val j.val
      (by change i.val < L.length; omega) (by change j.val < L.length; omega) hij
    have he (k : Fin 7) : key10 a k = key G x4 (label L (by omega) k) := by
      unfold key10 key
      rw [hbit 7 (⟨k.val,by omega⟩ : Fin 10),hbit 8 (⟨k.val,by omega⟩ : Fin 10),
        hbit 9 (⟨k.val,by omega⟩ : Fin 10)]
      have h7 := hbX (0 : Fin 3)
      have h8 := hbX (1 : Fin 3)
      have h9 := hbX (2 : Fin 3)
      change b 7 = x 0 at h7
      change b 8 = x 1 at h8
      change b 9 = x 2 at h9
      rw [h7,h8,h9,hbL]
      rfl
    rw [he,he]
    exact hh
  let P : Profile10 := ⟨a, (fun i => by rw [hbit]; simp [B,G.loopless]),
    (fun i j => by rw [hbit,hbit]; simp [B,G.symm (b i) (b j)]),
    hbase, (fun i => by
      change 3 ≤ (a i).cpop.toNat
      rw [hrow]
      have := B_large hj (b i)
      omega), hsorted⟩
  obtain ⟨C,hC⟩ := hj
  have hall := generator_mono hC (R := fun _ => true) (fun _ _ => rfl)
  have hfull : liftSet (fun _ : Fin 10 => true) = (fun _ => true) := by
    funext w
    exact Fin.lastCases (lift_last _) (fun t => lift_old _ t) w
  have hOldSize (i j : Fin 10) :
      size (sep G.joinVertex i.castSucc j.castSucc) = size (sep G i j) := by
    have h := hits_join_old G (fun _ => true) i j
    rw [hfull] at h
    exact h
  have hLastSize (i : Fin 10) :
      size (sep G.joinVertex (Fin.last 10) i.castSucc) = size (B G i)+1 := by
    have h := hits_join_last G (fun _ => true) i
    rw [hfull] at h
    exact h
  have hRev (i j : Fin 11) :
      size (sep G.joinVertex i j) = size (sep G.joinVertex j i) := by
    apply congrArg size
    funext z
    exact sep_comm G.joinVertex i j z
  rcases check P with ⟨k,hk⟩ | hk
  · let z := (b k).castSucc
    have old (i j : Fin 10) (hij : i ≠ j)
        (hh : size (sep G.joinVertex i.castSucc j.castSucc) = 4) :
        sep G.joinVertex i.castSucc j.castSucc z = false := by
      obtain ⟨ii,hi⟩ := hsurj i
      obtain ⟨jj,hj'⟩ := hsurj j
      subst i
      subst j
      have hij' : ii ≠ jj := fun h => hij (congrArg b h)
      have hp : (sep10 a ii jj).cpop = 4 := by
        apply BitVec.eq_of_toNat_eq
        rw [hsep _ _ hij',← hOldSize]
        exact hh
      have ht := hk.1 ii jj hij' hp
      change (sep10 a ii jj).getLsbD k.val = false at ht
      rw [sepBit _ _ _ hij'] at ht
      simpa [z,sep,dist_join_old] using ht
    have last (i : Fin 10)
        (hh : size (sep G.joinVertex (Fin.last 10) i.castSucc) = 4) :
        sep G.joinVertex (Fin.last 10) i.castSucc z = false := by
      obtain ⟨ii,hi⟩ := hsurj i
      subst i
      have hb := hLastSize (b ii)
      have hp : (a ii).cpop = 3 := by
        apply BitVec.eq_of_toNat_eq
        rw [hrow]
        change size (B G (b ii)) = 3
        omega
      have ht := hk.2 ii hp
      change (a ii).getLsbD k.val = false at ht
      rw [hbit] at ht
      rw [show z = (b k).castSucc by rfl,sep_join_last]
      exact ht
    refine ⟨(fun w => decide (w ≠ z)),delete_generator z hall ?_,?_⟩
    · intro i j hij hh
      refine Fin.lastCases ?_ (fun a => ?_) i hij hh
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro h _
          exact False.elim (h rfl)
        · intro _ h
          exact last b h
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro _ h
          rw [sep_comm G.joinVertex a.castSucc (Fin.last 10)]
          exact last a ((hRev _ _).symm.trans h)
        · intro h hsize
          exact old a b (fun he => h (congrArg Fin.castSucc he)) hsize
    · exact size_delete z
  · have last (i : Fin 10) (hh : size (sep G.joinVertex (Fin.last 10) i.castSucc) = 4) : False := by
      obtain ⟨ii,hi⟩ := hsurj i
      subst i
      have hb := hLastSize (b ii)
      have hp : (a ii).cpop = 3 := by
        apply BitVec.eq_of_toNat_eq
        rw [hrow]
        change size (B G (b ii)) = 3
        omega
      exact hk ii hp
    refine ⟨(fun w => decide (w ≠ Fin.last 10)),delete_generator _ hall ?_,?_⟩
    · intro i j hij hh
      refine Fin.lastCases ?_ (fun a => ?_) i hij hh
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro h _
          exact False.elim (h rfl)
        · intro _ h
          exact False.elim (last b h)
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro _ h
          exact False.elim (last a ((hRev _ _).symm.trans h))
        · intro _ _
          rw [sep,dist_join_old_last,dist_join_old_last]; rfl
    · exact size_delete (Fin.last 10)

#print axioms order_ten_of_safe

end SingleVertexJoin.Seven
