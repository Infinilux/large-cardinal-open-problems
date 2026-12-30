import Std

/-! Khan–Hayat–Haidar, arXiv:2612.29991v1, Remark 7.4.
An eleven-vertex graph has 4-adjacency dimension 8, and its join with
one vertex has dimension 12. All finite certificates use kernel reduction. -/

namespace SingleVertexJoin

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ x y, adj x y = adj y x
  loopless : ∀ x, adj x x = false

def Graph.joinVertex {n : Nat} (G : Graph n) : Graph (n + 1) where
  adj x y := if hx : x.val < n then
    if hy : y.val < n then G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else true
    else decide (x ≠ y)
  symm x y := by
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp [hx, hy, G.symm]
    · simp [hx, hy]
      intro he
      subst y
      contradiction
    · simp [hx, hy]
      intro he
      subst y
      contradiction
    · simp [hx, hy, ne_comm]
  loopless x := by
    by_cases hx : x.val < n <;> simp [hx, G.loopless]

def dist {n : Nat} (G : Graph n) (x z : Fin n) : Nat :=
  if x = z then 0 else if G.adj x z then 1 else 2

def sep {n : Nat} (G : Graph n) (x y z : Fin n) : Bool :=
  decide (dist G x z ≠ dist G y z)

def size {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

def hits {n : Nat} (G : Graph n) (S : Fin n → Bool) (x y : Fin n) : Nat :=
  size (fun z => S z && sep G x y z)

def Generator {n : Nat} (G : Graph n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∀ x y, x ≠ y → k ≤ hits G S x y

-- Optimum over every subset, not only a finite search list of candidates.
def IsDimension {n : Nat} (G : Graph n) (k d : Nat) : Prop :=
  (∃ S, Generator G k S ∧ size S = d) ∧
  ∀ S, Generator G k S → d ≤ size S

def nonneighbors (x : Fin 11) : List Nat :=
  match x.val with
  | 0 => [0,1,2]
  | 1 => [0,1,2,4,7,8,9]
  | 2 => [0,1,2,5,8,10]
  | 3 => [3,4,5]
  | 4 => [1,3,4,5,7,8,9]
  | 5 => [2,3,4,5,8,10]
  | 6 => [6,7,9]
  | 7 => [1,4,6,7,8]
  | 8 => [1,2,4,5,7,8,10]
  | 9 => [1,4,6,9,10]
  | _ => [2,5,8,9,10]

def adj11 (x y : Fin 11) : Bool := !(nonneighbors x).contains y.val

def H : Graph 11 where
  adj := adj11
  symm := by decide
  loopless := by decide

def basis : Fin 11 → Bool := fun x => !([0,3,6] : List Nat).contains x.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem basis_generator : Generator H 4 basis := by
  unfold Generator
  decide

-- Two pairs with disjoint separating sets demand disjoint sets of witnesses.
private theorem count_two {α : Type} (l : List α) (S p q : α → Bool)
    (hd : ∀ a, (p a && q a) = false) :
    l.countP (fun a => S a && p a) + l.countP (fun a => S a && q a) ≤
      l.countP S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have h := hd a
    cases hs : S a <;> cases hp : p a <;> cases hq : q a <;>
      simp_all <;> omega

theorem H_dimension : IsDimension H 4 8 := by
  refine ⟨⟨basis, basis_generator, by decide⟩, ?_⟩
  intro S hg
  have h := count_two (List.finRange 11) S (sep H 0 3) (sep H 7 9)
    (by decide)
  have h1 := hg 0 3 (by decide)
  have h2 := hg 7 9 (by decide)
  unfold hits size at h1 h2
  unfold size
  omega

-- A separating set of size exactly k is contained in every k-generator.
private theorem mandatory {n k : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G k S) {x y z : Fin n} (hxy : x ≠ y)
    (hk : size (sep G x y) = k) (hz : sep G x y z = true) : S z = true := by
  let L := (List.finRange n).filter (sep G x y)
  have hL : L.length = k := by
    rw [← hk, size, List.countP_eq_length_filter]
  have hcount : L.countP S = hits G S x y := by
    simp [L, List.countP_filter, hits, size]
  have heq : L.countP S = L.length := by
    have h₁ := hg x y hxy
    have h₂ := List.countP_le_length (p := S) (l := L)
    omega
  exact List.countP_eq_length.mp heq z (List.mem_filter.mpr ⟨List.mem_finRange z, hz⟩)

abbrev J := H.joinVertex

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem join_generator : Generator J 4 (fun _ => true) := by
  unfold Generator
  decide

theorem join_dimension : IsDimension J 4 12 := by
  refine ⟨⟨fun _ => true, join_generator, by decide⟩, ?_⟩
  intro S hg
  have hall : ∀ z : Fin 12,
      sep J 11 0 z = true ∨ sep J 11 3 z = true ∨
      sep J 11 6 z = true ∨ sep J 7 9 z = true := by decide
  have hm : ∀ z, S z = true := by
    intro z
    rcases hall z with h | h | h | h
    · exact mandatory hg (by decide : (11 : Fin 12) ≠ 0) (by decide) h
    · exact mandatory hg (by decide : (11 : Fin 12) ≠ 3) (by decide) h
    · exact mandatory hg (by decide : (11 : Fin 12) ≠ 6) (by decide) h
    · exact mandatory hg (by decide : (7 : Fin 12) ≠ 9) (by decide) h
  have heq := (List.countP_eq_length (l := List.finRange 12) (p := S)).mpr
    (fun z _ => hm z)
  simpa [size] using Nat.le_of_eq heq.symm

/-- Entire eleven-vertex existence subquestion of Remark 7.4. -/
theorem remark_7_4 :
    ∃ G : Graph 11, ∃ d e, IsDimension G 4 d ∧
      IsDimension G.joinVertex 4 e ∧ e > d + 3 :=
  ⟨H, 8, 12, H_dimension, join_dimension, by decide⟩

#print axioms remark_7_4

end SingleVertexJoin
