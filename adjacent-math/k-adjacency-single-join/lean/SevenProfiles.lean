import SixBound

/-! Reduction of actual seven-element generators to finite signature constraints. -/
namespace SingleVertexJoin.Seven

def label {α : Type} (L : List α) {m : Nat} (h : m ≤ L.length) (i : Fin m) : α :=
  L[i.val]'(by omega)

theorem label_mem {α : Type} (L : List α) {m : Nat} (h : m ≤ L.length) (i : Fin m) :
    label L h i ∈ L := List.getElem_mem _

theorem label_inj {α : Type} (L : List α) {m : Nat} (h : m ≤ L.length)
    (hd : L.Nodup) (i j : Fin m) (he : label L h i = label L h j) : i = j := by
  have hp : List.Pairwise (fun a b : α => a ≠ b) L := hd
  have h' := List.pairwise_iff_getElem.mp hp
  by_cases hlt : i.val < j.val
  · exact False.elim (h' _ _ (by omega) (by omega) hlt he)
  · by_cases hgt : j.val < i.val
    · exact False.elim (h' _ _ (by omega) (by omega) hgt he.symm)
    · exact Fin.ext (by omega)

theorem label_all {α : Type} (L : List α) {m : Nat} (h : L.length = m) :
    (List.finRange m).map (label L (by omega)) = L := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [label]

theorem label_count {α : Type} (L : List α) {m : Nat} (h : L.length = m) (p : α → Bool) :
    (List.finRange m).countP (fun i => p (label L (by omega) i)) = L.countP p := by
  change (List.finRange m).countP (p ∘ label L (by omega)) = L.countP p
  rw [← List.countP_map, label_all L h]

def bits {α : Type} (L : List α) {m : Nat} (h : L.length = m) (p : α → Bool) : BitVec m :=
  BitVec.cast (by simp [h]) (BitVec.ofBoolListLE (L.map p))

theorem bits_get {α : Type} (L : List α) {m : Nat} (h : L.length = m)
    (p : α → Bool) (i : Fin m) : (bits L h p).getLsbD i.val = p (label L (by omega) i) := by
  rw [bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [h]),List.getElem_map]
  rfl

theorem cpop7_all : ∀ b : BitVec 7,
    b.cpop.toNat = (List.finRange 7).countP (fun i => b.getLsbD i.val) := by decide

theorem bits_count {α : Type} (L : List α) (h : L.length = 7) (p : α → Bool) :
    (bits L h p).cpop.toNat = L.countP p := by
  rw [cpop7_all]
  have he : (fun i : Fin 7 => (bits L h p).getLsbD i.val) = fun i => p (label L (by omega) i) := by
    funext i; exact bits_get L h p i
  rw [he,label_count L h]

def key {n : Nat} (G : Graph n) (x : Fin 4 → Fin n) (z : Fin n) : BitVec 4 :=
  BitVec.ofBool (B G (x 0) z) ++ BitVec.ofBool (B G (x 1) z) ++
    BitVec.ofBool (B G (x 2) z) ++ BitVec.ofBool (B G (x 3) z)

def sortedBasis {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n) : List (Fin n) :=
  ((List.finRange n).filter S).mergeSort fun a b => decide (key G x a ≤ key G x b)

theorem sortedBasis_perm {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n) :
    (sortedBasis G S x).Perm ((List.finRange n).filter S) := List.mergeSort_perm ..

theorem sortedBasis_len {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n) :
    (sortedBasis G S x).length = size S := by
  rw [(sortedBasis_perm G S x).length_eq, size, List.countP_eq_length_filter]

theorem sortedBasis_nodup {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n) :
    (sortedBasis G S x).Nodup :=
  (sortedBasis_perm G S x).symm.nodup ((List.filter_sublist).nodup (List.nodup_finRange n))

theorem sortedBasis_mem {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n) (z : Fin n) :
    z ∈ sortedBasis G S x ↔ S z = true := by
  rw [(sortedBasis_perm G S x).mem_iff,List.mem_filter]
  simp [List.mem_finRange]

theorem sortedBasis_order {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n) :
    (sortedBasis G S x).Pairwise (fun a b => key G x a ≤ key G x b) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (key G x a ≤ key G x b))
    (fun a b c h1 h2 => decide_eq_true (BitVec.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact BitVec.le_total ..) ((List.finRange n).filter S)
  simpa [sortedBasis] using h

theorem sortedBasis_count {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin 4 → Fin n)
    (p : Fin n → Bool) : (sortedBasis G S x).countP p = size (fun z => S z && p z) := by
  rw [(sortedBasis_perm G S x).countP_eq p,List.countP_filter]
  simp [size,Bool.and_comm]

/-- For distinct vertices, the separator signature is symmetric difference
of the closed non-neighborhood masks plus the two endpoint coordinates. -/
theorem separator_exact {n : Nat} (G : Graph n) (x y z : Fin n) (hxy : x ≠ y) :
    sep G x y z = (decide (B G x z ≠ B G y z) || decide (z = x ∨ z = y)) := by
  by_cases hx : x = z
  · subst z
    cases ha : G.adj y x <;> simp [sep,dist,Ne.symm hxy,ha]
  · by_cases hy : y = z
    · subst z
      cases ha : G.adj x y <;> simp [sep,dist,hxy,ha]
    · cases ha : G.adj x z <;> cases hb : G.adj y z <;>
        simp [sep,dist,B,hx,hy,Ne.symm hx,Ne.symm hy,ha,hb]


def pairMask (i j : Fin 7) : BitVec 7 := BitVec.ofNat 7 (2^i.val+2^j.val)
def oneMask (i : Fin 7) : BitVec 7 := BitVec.ofNat 7 (2^i.val)

private theorem pairMask_get_all :
    ∀ i j z : Fin 7, i ≠ j → (pairMask i j).getLsbD z.val = decide (z = i ∨ z = j) := by decide
private theorem oneMask_get_all :
    ∀ i z : Fin 7, (oneMask i).getLsbD z.val = decide (z = i) := by decide

def keyOf (u : Fin 4 → BitVec 7) (j : Fin 7) : BitVec 4 :=
  BitVec.ofBool ((u 0).getLsbD j.val) ++ BitVec.ofBool ((u 1).getLsbD j.val) ++
    BitVec.ofBool ((u 2).getLsbD j.val) ++ BitVec.ofBool ((u 3).getLsbD j.val)

/-- The finite conditions on seven basis rows and four exterior signatures.
They include the full internal/mixed/exterior separation requirements. -/
structure Profile7 where
  a : Fin 7 → BitVec 7
  u : Fin 4 → BitVec 7
  diag : ∀ i, (a i).getLsbD i.val = true
  symm : ∀ i j, (a i).getLsbD j.val = (a j).getLsbD i.val
  inner : ∀ i j, i ≠ j → 4 ≤ (((a i) ^^^ (a j)) ||| pairMask i j).cpop
  mixed : ∀ i j, 4 ≤ (((a i) ^^^ (u j)) ||| oneMask i).cpop
  outer : ∀ i j, i ≠ j → 4 ≤ ((u i) ^^^ (u j)).cpop
  sorted : ∀ i j, i < j → keyOf u i ≤ keyOf u j

/-- Every graph with a seven-element 4-generator and at least eleven
vertices produces a sorted finite profile. This is the completeness
direction of the reduction, not an assumption about the finite certificate. -/
theorem profile_of_large_graph {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (hs : size S = 7) (hn : 11 ≤ n) : Nonempty Profile7 := by
  let X := (List.finRange n).filter fun z => !S z
  have hcount := count_split (List.finRange n) (fun _ => true) S
  change size S + size (fun z => !S z) = size (fun _ : Fin n => true) at hcount
  have ht : size (fun _ : Fin n => true) = n := by simp [size]
  rw [hs,ht] at hcount
  have hX : 4 ≤ X.length := by
    rw [show X.length = size (fun z => !S z) by simp [X,size,List.countP_eq_length_filter]]
    omega
  let x : Fin 4 → Fin n := label X hX
  have hxS (i : Fin 4) : S (x i) = false := by
    have h := (List.mem_filter.mp (label_mem X hX i)).2
    simpa using h
  have hxinj (i j : Fin 4) (he : x i = x j) : i = j :=
    label_inj X hX ((List.filter_sublist).nodup (List.nodup_finRange n)) i j he
  let L := sortedBasis G S x
  have hL : L.length = 7 := (sortedBasis_len G S x).trans hs
  let b : Fin 7 → Fin n := label L (by omega)
  have hbS (i : Fin 7) : S (b i) = true :=
    (sortedBasis_mem G S x _).mp (label_mem L (by omega) i)
  have hbinj (i j : Fin 7) (he : b i = b j) : i = j :=
    label_inj L (by omega) (sortedBasis_nodup G S x) i j he
  have hbx (i : Fin 7) (j : Fin 4) : b i ≠ x j := fun e => by
    have h1 := hbS i
    have h2 := hxS j
    rw [e,h2] at h1
    contradiction
  let row := fun y : Fin n => bits L hL (B G y)
  let a := row ∘ b
  let u := row ∘ x
  have hbit (y : Fin n) (i : Fin 7) : (row y).getLsbD i.val = B G y (b i) :=
    bits_get L hL _ i
  have hcp (v : BitVec 7) (p : Fin n → Bool)
      (hv : ∀ i : Fin 7, v.getLsbD i.val = p (b i)) :
      v.cpop.toNat = L.countP p := by
    rw [cpop7_all]
    have he : (fun i : Fin 7 => v.getLsbD i.val) = fun i => p (b i) := funext hv
    rw [he]
    exact label_count L hL p
  have hsepCount (y z : Fin n) (hyz : y ≠ z) :
      4 ≤ L.countP (sep G y z) := by
    rw [sortedBasis_count G S x]
    exact hg y z hyz
  refine ⟨⟨a,u,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    change (row (b i)).getLsbD i.val = true
    rw [hbit]
    simp [B,G.loopless]
  · intro i j
    change (row (b i)).getLsbD j.val = (row (b j)).getLsbD i.val
    rw [hbit,hbit]
    simp [B,G.symm (b i) (b j)]
  · intro i j hij
    have hbi : b i ≠ b j := fun he => hij (hbinj i j he)
    change 4 ≤ (((row (b i)) ^^^ (row (b j))) ||| pairMask i j).cpop.toNat
    rw [hcp _ (sep G (b i) (b j)) (by
      intro k
      rw [BitVec.getLsbD_or,BitVec.getLsbD_xor,hbit,hbit,pairMask_get_all _ _ _ hij,
        separator_exact G _ _ _ hbi]
      have he1 : b k = b i ↔ k = i := ⟨hbinj k i,congrArg b⟩
      have he2 : b k = b j ↔ k = j := ⟨hbinj k j,congrArg b⟩
      cases h1 : B G (b i) (b k) <;> cases h2 : B G (b j) (b k) <;> simp [he1,he2])]
    exact hsepCount _ _ hbi
  · intro i j
    change 4 ≤ (((row (b i)) ^^^ (row (x j))) ||| oneMask i).cpop.toNat
    rw [hcp _ (sep G (b i) (x j)) (by
      intro k
      rw [BitVec.getLsbD_or,BitVec.getLsbD_xor,hbit,hbit,oneMask_get_all,
        separator_exact G _ _ _ (hbx i j)]
      have he1 : b k = b i ↔ k = i := ⟨hbinj k i,congrArg b⟩
      cases h1 : B G (b i) (b k) <;> cases h2 : B G (x j) (b k) <;> simp [he1,hbx])]
    exact hsepCount _ _ (hbx i j)
  · intro i j hij
    have hxi : x i ≠ x j := fun he => hij (hxinj i j he)
    change 4 ≤ ((row (x i)) ^^^ (row (x j))).cpop.toNat
    rw [hcp _ (sep G (x i) (x j)) (by
      intro k
      rw [BitVec.getLsbD_xor,hbit,hbit,separator_exact G _ _ _ hxi]
      cases h1 : B G (x i) (b k) <;> cases h2 : B G (x j) (b k) <;> simp [hbx])]
    exact hsepCount _ _ hxi
  · intro i j hij
    have hh := List.pairwise_iff_getElem.mp (sortedBasis_order G S x) i.val j.val (by change i.val < L.length; omega) (by change j.val < L.length; omega) hij
    change key G x (b i) ≤ key G x (b j) at hh
    have he (k : Fin 7) : keyOf u k = key G x (b k) := by
      simp only [keyOf,key,u,Function.comp_def,hbit]
    rw [he,he]
    exact hh

#print axioms profile_of_large_graph

end SingleVertexJoin.Seven
