import ElevenVertex

/-! Uniform adjacency-dimension bounds for a one-vertex join. -/
namespace SingleVertexJoin

private theorem count_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a, p a = true → q a = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem count_union {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun a => p a || q a) + l.countP (fun a => p a && q a) =
    l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem count_split {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun a => p a && q a) + l.countP (fun a => p a && !q a) = l.countP p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem size_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ a, p a = true → q a = true) : size p ≤ size q :=
  count_mono _ _ _ h

private theorem size_contains_le {n : Nat} (l : List (Fin n)) :
    size (fun a => l.contains a) ≤ l.length := by
  rw [size, List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset ((List.filter_sublist).nodup (List.nodup_finRange n))
  intro a ha
  simpa using (List.mem_filter.mp ha).2

private theorem size_contains {n : Nat} (l : List (Fin n)) (hd : l.Nodup) :
    size (fun a => l.contains a) = l.length := by
  apply Nat.le_antisymm (size_contains_le l)
  rw [size, List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset hd
  intro a ha
  exact List.mem_filter.mpr ⟨List.mem_finRange a, by simpa using ha⟩

def B {n : Nat} (G : Graph n) (x : Fin n) : Fin n → Bool :=
  fun z => !G.adj x z

def A {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin n) : Fin n → Bool :=
  fun z => S z && B G x z

private theorem dist_join_old {n : Nat} (G : Graph n) (x z : Fin n) :
    dist G.joinVertex x.castSucc z.castSucc = dist G x z := by
  have he : x.castSucc = z.castSucc ↔ x = z := ⟨fun h => Fin.ext (congrArg (fun a : Fin (n+1) => a.val) h), congrArg Fin.castSucc⟩
  simp [dist, Graph.joinVertex, x.isLt, z.isLt, he]

private theorem dist_join_last_old {n : Nat} (G : Graph n) (z : Fin n) :
    dist G.joinVertex (Fin.last n) z.castSucc = 1 := by
  have h : Fin.last n ≠ z.castSucc := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  simp [dist, Graph.joinVertex, h]

private theorem dist_join_old_last {n : Nat} (G : Graph n) (x : Fin n) :
    dist G.joinVertex x.castSucc (Fin.last n) = 1 := by
  have h : x.castSucc ≠ Fin.last n := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  simp [dist, Graph.joinVertex, x.isLt, h]

private theorem sep_comm {n : Nat} (G : Graph n) (x y z : Fin n) :
    sep G x y z = sep G y x z := by simp [sep, ne_comm]

def liftSet {n : Nat} (S : Fin n → Bool) : Fin (n+1) → Bool := Fin.lastCases true S

@[simp] theorem lift_old {n : Nat} (S : Fin n → Bool) (x : Fin n) :
    liftSet S x.castSucc = S x := by simp [liftSet]

@[simp] theorem lift_last {n : Nat} (S : Fin n → Bool) :
    liftSet S (Fin.last n) = true := by simp [liftSet]

private theorem size_lift {n : Nat} (S : Fin n → Bool) :
    size (liftSet S) = size S + 1 := by
  rw [size, List.finRange_succ_last, List.countP_append, List.countP_map]
  simp [size, Function.comp_def]

private theorem hits_join_old {n : Nat} (G : Graph n) (S : Fin n → Bool) (x y : Fin n) :
    hits G.joinVertex (liftSet S) x.castSucc y.castSucc = hits G S x y := by
  unfold hits size
  rw [List.finRange_succ_last, List.countP_append, List.countP_map]
  simp [Function.comp_def, sep, dist_join_old, dist_join_old_last]

private theorem sep_join_last {n : Nat} (G : Graph n) (x z : Fin n) :
    sep G.joinVertex (Fin.last n) x.castSucc z.castSucc = B G x z := by
  rw [sep, dist_join_last_old, dist_join_old]
  by_cases he : x = z
  · subst z
    simp [dist, B, G.loopless]
  · cases ha : G.adj x z <;> simp [dist, B, he, ha]

private theorem hits_join_last {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin n) :
    hits G.joinVertex (liftSet S) (Fin.last n) x.castSucc = size (A G S x) + 1 := by
  unfold hits size
  rw [List.finRange_succ_last, List.countP_append, List.countP_map]
  simp [Function.comp_def, sep_join_last]
  have h : x.castSucc ≠ Fin.last n := by
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  simp [sep, dist, Graph.joinVertex, h, x.isLt]
  rfl

private theorem hits_join_last_rev {n : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin n) :
    hits G.joinVertex (liftSet S) x.castSucc (Fin.last n) = size (A G S x) + 1 := by
  have he : (fun z => liftSet S z && sep G.joinVertex x.castSucc (Fin.last n) z) =
      (fun z => liftSet S z && sep G.joinVertex (Fin.last n) x.castSucc z) := by
    funext z
    rw [sep_comm G.joinVertex x.castSucc (Fin.last n)]
  unfold hits
  rw [he]
  exact hits_join_last G S x

private theorem generator_mono {n k : Nat} {G : Graph n} {S R : Fin n → Bool}
    (hg : Generator G k S) (h : ∀ a, S a = true → R a = true) :
    Generator G k R := by
  intro x y he
  apply Nat.le_trans (hg x y he)
  apply size_mono
  intro z hz
  simp only [Bool.and_eq_true] at hz ⊢
  exact ⟨h z hz.1, hz.2⟩

private theorem join_of_repair {n k : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G k S) (h : ∀ x, k ≤ size (A G S x) + 1) :
    Generator G.joinVertex k (liftSet S) := by
  intro x y he
  refine Fin.lastCases ?_ (fun a => ?_) x he
  · refine Fin.lastCases ?_ (fun b => ?_) y
    · intro e
      contradiction
    · intro _
      rw [hits_join_last]
      exact h b
  · refine Fin.lastCases ?_ (fun b => ?_) y
    · intro _
      rw [hits_join_last_rev]
      exact h a
    · intro e
      rw [hits_join_old]
      exact hg a b (fun hab => e (congrArg Fin.castSucc hab))

private theorem B_large {n k : Nat} {G : Graph n}
    (h : ∃ S, Generator G.joinVertex k S) (x : Fin n) : k ≤ size (B G x) + 1 := by
  obtain ⟨S, hg⟩ := h
  have hg' := generator_mono hg (R := liftSet (fun _ => true)) (by
    intro a _
    exact Fin.lastCases (by simp) (fun i => by simp) a)
  have he : Fin.last n ≠ x.castSucc := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  have hh := hg' _ _ he
  rw [hits_join_last] at hh
  exact hh

-- Every distinguishing landmark belongs to at least one closed nonneighborhood.
private theorem sep_in_union {n : Nat} (G : Graph n) (x y z : Fin n) :
    sep G x y z = true → (B G x z || B G y z) = true := by
  intro h
  by_cases hx : x = z
  · subst z
    simp [B, G.loopless]
  · by_cases hy : y = z
    · subst z
      simp [B, G.loopless]
    · cases hax : G.adj x z <;> cases hay : G.adj y z <;>
        simp_all [sep, dist, B]

theorem pair_count {n k : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G k S) (x y : Fin n) (hxy : x ≠ y) :
    k + size (fun z => A G S x z && A G S y z) ≤ size (A G S x) + size (A G S y) := by
  have hu : hits G S x y ≤ size (fun z => A G S x z || A G S y z) := by
    apply size_mono
    intro z hz
    simp only [Bool.and_eq_true] at hz
    have hS := hz.1
    have hB := sep_in_union G x y z hz.2
    simp [A, hS, hB]
  have hh := hg x y hxy
  have hcount := count_union (List.finRange n) (A G S x) (A G S y)
  unfold size at hu hcount ⊢
  omega

private theorem packing {n w : Nat} (D : List (Fin n)) (P : Fin n → Fin n → Bool)
    (S : Fin n → Bool) (hd : D.Nodup)
    (hsub : ∀ x ∈ D, ∀ z, P x z = true → S z = true)
    (hdisj : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ z, (P x z && P y z) = false)
    (hw : ∀ x ∈ D, size (P x) = w) : w * D.length ≤ size S := by
  induction D generalizing S with
  | nil => simp
  | cons x D ih =>
    have hxd := List.nodup_cons.mp hd
    have hx : x ∈ x :: D := by simp
    let R := fun z => S z && !P x z
    have hrec := ih R hxd.2
      (by
        intro y hy z hP
        have hS := hsub y (by simp [hy]) z hP
        have hxy : x ≠ y := fun h => hxd.1 (h ▸ hy)
        have hd := hdisj x hx y (by simp [hy]) hxy z
        cases h : P x z <;> simp_all [R])
      (fun y hy z hz h => hdisj y (by simp [hy]) z (by simp [hz]) h)
      (fun y hy => hw y (by simp [hy]))
    have he : (fun z => S z && P x z) = P x := by
      funext z
      cases h : P x z with
      | false => simp
      | true => simp [hsub x hx z h]
    have hs := count_split (List.finRange n) S (P x)
    change size (fun z => S z && P x z) + size R = size S at hs
    rw [he, hw x hx] at hs
    simp only [List.length_cons, Nat.mul_succ]
    omega

private theorem sum_const_bound {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

def repairList {n : Nat} (G : Graph n) (S : Fin n → Bool) (t : Nat) (x : Fin n) :
    List (Fin n) :=
  ((List.finRange n).filter fun z => B G x z && !S z).take (t - size (A G S x))

private theorem repair_nodup {n t : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin n) :
    (repairList G S t x).Nodup :=
  (List.take_sublist _ _).nodup ((List.filter_sublist).nodup (List.nodup_finRange n))

private theorem repair_mem {n t : Nat} {G : Graph n} {S : Fin n → Bool} {x z : Fin n}
    (h : z ∈ repairList G S t x) : B G x z = true ∧ S z = false := by
  have hm := (List.mem_filter.mp (List.mem_of_mem_take h)).2
  simp_all

private theorem repair_length {n t : Nat} (G : Graph n) (S : Fin n → Bool) (x : Fin n)
    (hB : t ≤ size (B G x)) : (repairList G S t x).length = t-size (A G S x) := by
  have hsplit := count_split (List.finRange n) (B G x) S
  have he : (fun z => B G x z && S z) = A G S x := by funext z; simp [A, Bool.and_comm]
  rw [he, List.countP_eq_length_filter] at hsplit
  -- Rewrite only the second count to the length of the eligible list.
  change (List.filter (A G S x) (List.finRange n)).length +
    (List.finRange n).countP (fun z => B G x z && !S z) = size (B G x) at hsplit
  rw [← List.countP_eq_length_filter] at hsplit
  unfold repairList
  rw [List.length_take, ← List.countP_eq_length_filter]
  change min (t-size (A G S x)) (size (fun z => B G x z && !S z)) = _
  change size (A G S x) + size (fun z => B G x z && !S z) = size (B G x) at hsplit
  omega

def augmented {n : Nat} (S : Fin n → Bool) (L : List (Fin n)) : Fin n → Bool :=
  fun z => S z || L.contains z

private theorem aug_mono {n : Nat} (S : Fin n → Bool) (L : List (Fin n)) (z : Fin n)
    (h : S z = true) : augmented S L z = true := by simp [augmented, h]

private theorem aug_size {n : Nat} (S : Fin n → Bool) (L : List (Fin n)) :
    size (augmented S L) ≤ size S + L.length := by
  have h := count_union (List.finRange n) S (fun z => L.contains z)
  have hl := size_contains_le L
  change size (augmented S L) + size (fun z => S z && L.contains z) =
    size S + size (fun z => L.contains z) at h
  omega

private theorem aug_A_mono {n : Nat} (G : Graph n) (S : Fin n → Bool) (L : List (Fin n)) (x : Fin n) :
    size (A G S x) ≤ size (A G (augmented S L) x) := by
  apply size_mono
  intro z hz
  simp [A, augmented] at hz ⊢
  exact ⟨Or.inl hz.1, hz.2⟩

private theorem repaired {n t : Nat} (G : Graph n) (S : Fin n → Bool) (L : List (Fin n)) (x : Fin n)
    (hB : t ≤ size (B G x)) (hsub : repairList G S t x ⊆ L) :
    t ≤ size (A G (augmented S L) x) := by
  let R := repairList G S t x
  let Q := fun z => R.contains z
  have hQ : size Q = t - size (A G S x) :=
    (size_contains R (repair_nodup G S x)).trans (repair_length G S x hB)
  have hdis : (fun z => A G S x z && Q z) = (fun _ => false) := by
    funext z
    cases h : Q z
    · simp
    · have hz : z ∈ R := by simpa [Q] using h
      have hr := repair_mem hz
      simp [A, hr.2]
  have hcount := count_union (List.finRange n) (A G S x) Q
  change size (fun z => A G S x z || Q z) + size (fun z => A G S x z && Q z) =
    size (A G S x) + size Q at hcount
  rw [hdis] at hcount
  have hf : size (fun _ : Fin n => false) = 0 := by simp [size]
  rw [hf] at hcount
  have hle : size (fun z => A G S x z || Q z) ≤ size (A G (augmented S L) x) := by
    apply size_mono
    intro z hz
    simp only [Bool.or_eq_true] at hz
    rcases hz with h | h
    · simp [A, augmented] at h ⊢
      exact ⟨Or.inl h.1, h.2⟩
    · have hz : z ∈ R := by simpa [Q] using h
      have hr := repair_mem hz
      have hL : z ∈ L := hsub hz
      simp [A, augmented, hr.1, hL]
  omega

private theorem deficient_pair {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (x y : Fin n) (hxy : x ≠ y)
    (hx : size (A G S x) < 3) (hy : size (A G S y) < 3) :
    size (A G S x) = 2 ∧ size (A G S y) = 2 ∧
      ∀ z, (A G S x z && A G S y z) = false := by
  have h := pair_count hg x y hxy
  have hz : size (fun z => A G S x z && A G S y z) = 0 := by omega
  refine ⟨by omega, by omega, ?_⟩
  intro z
  have hm := List.countP_eq_zero.mp hz z (List.mem_finRange z)
  cases he : A G S x z && A G S y z <;> simp_all

/-- The exact upper bound of the paper proof at k=4, from any generator.
No connectedness or minimum-cardinality assumption is needed. -/
theorem repair_four {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (hj : ∃ C, Generator G.joinVertex 4 C) :
    ∃ C, Generator G.joinVertex 4 C ∧ size C ≤ size S + max 4 (1 + size S / 2) := by
  classical
  let D := (List.finRange n).filter fun x => decide (size (A G S x) < 3)
  let L := D.flatMap (repairList G S 3)
  have hD (x : Fin n) : x ∈ D ↔ size (A G S x) < 3 := by simp [D, List.mem_finRange]
  have hd : D.Nodup := (List.filter_sublist).nodup (List.nodup_finRange n)
  have hB (x : Fin n) : 3 ≤ size (B G x) := by have := B_large hj x; omega
  have hlen (x : Fin n) : (repairList G S 3 x).length = 3 - size (A G S x) :=
    repair_length G S x (hB x)
  have hcost : L.length ≤ max 3 (size S / 2) := by
    by_cases hsmall : ∃ x ∈ D, size (A G S x) < 2
    · obtain ⟨x, hx, hs⟩ := hsmall
      have hsingle : D ⊆ [x] := by
        intro y hy
        by_cases he : x = y
        · simp [he]
        · have h := deficient_pair hg x y he ((hD x).mp hx) ((hD y).mp hy)
          omega
      have hdl := hd.length_le_of_subset hsingle
      have hsum := sum_const_bound D (fun y => (repairList G S 3 y).length) 3
        (fun y _ => by rw [hlen]; omega)
      rw [List.length_flatMap]
      have hle : 3 * D.length ≤ 3 := by simp at hdl; omega
      omega
    · have h2 (x : Fin n) (hx : x ∈ D) : size (A G S x) = 2 := by
        have hlt := (hD x).mp hx
        by_cases he : size (A G S x) < 2
        · exact False.elim (hsmall ⟨x, hx, he⟩)
        · omega
      have hp := packing D (A G S) S hd
        (fun x _ z h => by simp [A] at h; exact h.1)
        (fun x hx y hy he => (deficient_pair hg x y he ((hD x).mp hx) ((hD y).mp hy)).2.2)
        h2
      have hsum := sum_const_bound D (fun y => (repairList G S 3 y).length) 1
        (fun y hy => by rw [hlen, h2 y hy]; decide)
      rw [List.length_flatMap]
      omega
  refine ⟨liftSet (augmented S L), ?_, ?_⟩
  · apply join_of_repair (generator_mono hg (aug_mono S L))
    intro x
    by_cases hx : x ∈ D
    · have h := repaired G S L x (hB x) (fun z hz => List.mem_flatMap.mpr ⟨x, hx, hz⟩)
      omega
    · have h := aug_A_mono G S L x
      have he : ¬size (A G S x) < 3 := fun h => hx ((hD x).mpr h)
      omega
  · rw [size_lift]
    have h := aug_size S L
    omega

private theorem intersection_small {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 5 S) {x y : Fin n} (hxy : x ≠ y)
    (hx : size (A G S x) < 4) (hy : size (A G S y) < 4) :
    size (fun z => A G S x z && A G S y z) ≤ 1 := by
  have := pair_count hg x y hxy
  omega

private theorem disjoint_small_five {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 5 S) {x y : Fin n} (hxy : x ≠ y)
    (hx : size (A G S x) ≤ 2) (hy : size (A G S y) < 4) :
    ∀ z, (A G S x z && A G S y z) = false := by
  have h := pair_count hg x y hxy
  have hz : size (fun z => A G S x z && A G S y z) = 0 := by omega
  intro z
  have hm := List.countP_eq_zero.mp hz z (List.mem_finRange z)
  cases he : A G S x z && A G S y z <;> simp_all

private theorem intersection_endpoint {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 5 S) {x y : Fin n} (hxy : x ≠ y)
    (hx : size (A G S x) < 4) (hy : size (A G S y) < 4)
    (hne : ∃ z, (A G S x z && A G S y z) = true) :
    ∃ z, (A G S x z && A G S y z) = true ∧ sep G x y z = true := by
  classical
  by_cases hex : ∃ z, (A G S x z && A G S y z) = true ∧ sep G x y z = true
  · exact hex
  · exfalso
    let P := fun z => A G S x z && A G S y z
    let Q := fun z => S z && sep G x y z
    have hP : 0 < size P := by
      obtain ⟨z, hz⟩ := hne
      exact List.countP_pos_iff.mpr ⟨z, List.mem_finRange z, hz⟩
    have he : (fun z => P z && Q z) = (fun _ => false) := by
      funext z
      by_cases h : (P z && Q z) = true
      · simp only [Bool.and_eq_true] at h
        have h2 := h.2
        simp only [Q, Bool.and_eq_true] at h2
        exact False.elim (hex ⟨z, h.1, h2.2⟩)
      · cases hh : P z && Q z <;> simp_all
    have hle : size (fun z => P z || Q z) ≤ size (fun z => A G S x z || A G S y z) := by
      apply size_mono
      intro z hz
      simp only [Bool.or_eq_true] at hz
      rcases hz with hh | hh
      · simp only [P, Bool.and_eq_true] at hh
        simp [hh.1]
      · simp only [Q, Bool.and_eq_true] at hh
        have hB := sep_in_union G x y z hh.2
        simp [A, hh.1, hB]
    have h1 := count_union (List.finRange n) P Q
    change size (fun z => P z || Q z) + size (fun z => P z && Q z) = size P + size Q at h1
    rw [he] at h1
    have hf : size (fun _ : Fin n => false) = 0 := by simp [size]
    rw [hf] at h1
    have h2 := count_union (List.finRange n) (A G S x) (A G S y)
    change size (fun z => A G S x z || A G S y z) + size P =
      size (A G S x) + size (A G S y) at h2
    have hq : 5 ≤ size Q := hg x y hxy
    omega

private theorem intersecting_five {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 5 S) {x y : Fin n} (hxy : x ≠ y)
    (hx : size (A G S x) < 4) (hy : size (A G S y) < 4)
    (hne : ∃ z, (A G S x z && A G S y z) = true) :
    S x ≠ S y ∧ B G x y = true ∧ B G y x = true := by
  obtain ⟨z, hz, hsep⟩ := intersection_endpoint hg hxy hx hy hne
  have zprop : S z = true ∧ B G x z = true ∧ B G y z = true := by
    simp [A] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2.2⟩
  have hend : z = x ∨ z = y := by
    by_cases he : z = x
    · exact Or.inl he
    · by_cases he' : z = y
      · exact Or.inr he'
      · have hax : G.adj x z = false := by simpa [B] using zprop.2.1
        have hay : G.adj y z = false := by simpa [B] using zprop.2.2
        simp [sep, dist, Ne.symm he, Ne.symm he', hax, hay] at hsep
  have hb : B G x y = true ∧ B G y x = true := by
    rcases hend with he | he
    · subst z
      exact ⟨by simpa [B, G.symm x y] using zprop.2.2, zprop.2.2⟩
    · subst z
      exact ⟨zprop.2.1, by simpa [B, G.symm y x] using zprop.2.1⟩
  have hneq : S x ≠ S y := by
    intro he
    have hsx : S x = true := by
      rcases hend with h | h
      · simpa [h] using zprop.1
      · rw [he]
        simpa [h] using zprop.1
    have hsy : S y = true := he ▸ hsx
    let P := fun z => A G S x z && A G S y z
    have hP₁ : P x = true := by simp [P, A, B, G.loopless, hsx, show G.adj y x = false by simpa [B] using hb.2]
    have hP₂ : P y = true := by simp [P, A, B, G.loopless, hsy, show G.adj x y = false by simpa [B] using hb.1]
    have hlist : ([x,y] : List (Fin n)).Nodup := by simp [hxy]
    have hc := size_contains [x,y] hlist
    have hl : size (fun a => ([x,y] : List (Fin n)).contains a) ≤ size P := by
      apply size_mono
      intro a ha
      simp at ha
      rcases ha with h | h
      · simpa [h] using hP₁
      · simpa [h] using hP₂
    have hsmall := intersection_small hg hxy hx hy
    change size P ≤ 1 at hsmall
    change size (fun a => ([x,y] : List (Fin n)).contains a) = 2 at hc
    omega
  exact ⟨hneq, hb⟩

private theorem repaired_one {n : Nat} (G : Graph n) (S : Fin n → Bool)
    (L : List (Fin n)) (x z : Fin n) (hz : z ∈ L) (hzS : S z = false)
    (hzB : B G x z = true) (hA : size (A G S x) = 3) :
    4 ≤ size (A G (augmented S L) x) := by
  let P := fun a : Fin n => decide (a = z)
  have hP : size P = 1 := by
    have he : P = (fun a => ([z] : List (Fin n)).contains a) := by
      funext a
      simp [P]
    rw [he]
    exact size_contains [z] (by simp)
  have hdis : (fun a => A G S x a && P a) = (fun _ => false) := by
    funext a
    by_cases he : a = z
    · subst a; simp [A, P, hzS]
    · simp [P, he]
  have hcount := count_union (List.finRange n) (A G S x) P
  change size (fun a => A G S x a || P a) + size (fun a => A G S x a && P a) =
    size (A G S x) + size P at hcount
  rw [hdis] at hcount
  have hf : size (fun _ : Fin n => false) = 0 := by simp [size]
  rw [hf, hA, hP] at hcount
  have hle : size (fun a => A G S x a || P a) ≤ size (A G (augmented S L) x) := by
    apply size_mono
    intro a h
    simp [P, A] at h
    rcases h with h | h
    · simp [A, augmented, h.1, h.2]
    · subst a; simp [A, augmented, hz, hzB]
  omega

/-- Exact upper bound for five-landmark adjacency generation. -/
theorem repair_five {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 5 S) (hj : ∃ C, Generator G.joinVertex 5 C) :
    ∃ C, Generator G.joinVertex 5 C ∧
      size C ≤ size S + max 5 (3 + (size S - 2) / 3) := by
  classical
  let D := (List.finRange n).filter fun x => decide (size (A G S x) < 4)
  have hD (x : Fin n) : x ∈ D ↔ size (A G S x) < 4 := by simp [D, List.mem_finRange]
  have hd : D.Nodup := (List.filter_sublist).nodup (List.nodup_finRange n)
  have hB (x : Fin n) : 4 ≤ size (B G x) := by have := B_large hj x; omega
  have hlen (x : Fin n) : (repairList G S 4 x).length = 4 - size (A G S x) :=
    repair_length G S x (hB x)
  by_cases hsmall : ∃ x ∈ D, size (A G S x) < 2
  · obtain ⟨x, hx, hs⟩ := hsmall
    let L := D.flatMap (repairList G S 4)
    have hsingle : D ⊆ [x] := by
      intro y hy
      by_cases he : x = y
      · simp [he]
      · have h := pair_count hg x y he
        have hh := (hD y).mp hy
        omega
    have hdl := hd.length_le_of_subset hsingle
    have hsum := sum_const_bound D (fun y => (repairList G S 4 y).length) 4
      (fun y _ => by rw [hlen]; omega)
    have hcost : L.length ≤ 4 := by
      rw [List.length_flatMap]
      simp at hdl
      omega
    refine ⟨liftSet (augmented S L), ?_, ?_⟩
    · apply join_of_repair (generator_mono hg (aug_mono S L))
      intro y
      by_cases hy : y ∈ D
      · have h := repaired G S L y (hB y) (fun z hz => List.mem_flatMap.mpr ⟨y, hy, hz⟩)
        omega
      · have h := aug_A_mono G S L y
        have he : ¬size (A G S y) < 4 := fun h => hy ((hD y).mpr h)
        omega
    · rw [size_lift]
      have h := aug_size S L
      omega
  · let O := (List.finRange n).filter fun x => decide (size (A G S x) = 3) && !S x
    let I := (List.finRange n).filter fun x => decide (size (A G S x) = 3) && S x && !(O.any (B G x))
    let E := (List.finRange n).filter fun x => decide (size (A G S x) = 2)
    let F := O ++ I
    let L := O ++ I.flatMap (repairList G S 4) ++ E.flatMap (repairList G S 4)
    have hO (x : Fin n) : x ∈ O ↔ size (A G S x) = 3 ∧ S x = false := by simp [O, List.mem_finRange]
    have hI (x : Fin n) : x ∈ I ↔ size (A G S x) = 3 ∧ S x = true ∧ O.any (B G x) = false := by
      simp [I, List.mem_finRange, and_assoc]
    have hE (x : Fin n) : x ∈ E ↔ size (A G S x) = 2 := by simp [E, List.mem_finRange]
    have hF (x : Fin n) (hx : x ∈ F) : size (A G S x) = 3 := by
      rcases List.mem_append.mp hx with h | h
      · exact ((hO x).mp h).1
      · exact ((hI x).mp h).1
    have hdF : F.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨(List.filter_sublist).nodup (List.nodup_finRange n),
        (List.filter_sublist).nodup (List.nodup_finRange n), ?_⟩
      intro a ha b hb he
      have h1 := ((hO a).mp ha).2
      have h2 := ((hI b).mp hb).2.1
      rw [he] at h1
      simp_all
    have hpair (x : Fin n) (hx : x ∈ F) (y : Fin n) (hy : y ∈ F) (hxy : x ≠ y) (z : Fin n) :
        (A G S x z && A G S y z) = false := by
      cases he : A G S x z && A G S y z with
      | false => rfl
      | true =>
        have h := intersecting_five hg hxy (by rw [hF x hx]; decide)
          (by rw [hF y hy]; decide) ⟨z, he⟩
        rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
        · exact False.elim (h.1 (((hO x).mp hx).2.trans ((hO y).mp hy).2.symm))
        · exact False.elim ((List.any_eq_false.mp ((hI y).mp hy).2.2) x hx h.2.2)
        · exact False.elim ((List.any_eq_false.mp ((hI x).mp hx).2.2) y hy h.2.1)
        · exact False.elim (h.1 (((hI x).mp hx).2.1.trans ((hI y).mp hy).2.1.symm))
    have hsub (x : Fin n) (_ : x ∈ F) (z : Fin n) (h : A G S x z = true) : S z = true := by
      simp [A] at h
      exact h.1
    have hsumI := sum_const_bound I (fun y => (repairList G S 4 y).length) 1
      (fun y hy => by rw [hlen, ((hI y).mp hy).1]; decide)
    have hsumE := sum_const_bound E (fun y => (repairList G S 4 y).length) 2
      (fun y hy => by rw [hlen, (hE y).mp hy]; decide)
    have hL : L.length ≤ F.length + 2 * E.length := by
      simp only [L, F, List.length_append, List.length_flatMap]
      omega
    have hcost : L.length ≤ 2 + (size S - 2) / 3 := by
      by_cases hEempty : E = []
      · have hp := packing F (A G S) S hdF hsub hpair hF
        rw [hEempty] at hL
        simp at hL
        omega
      · obtain ⟨x, hx⟩ : ∃ x, x ∈ E := by
          cases he : E with
          | nil => exact False.elim (hEempty he)
          | cons a l => exact ⟨a, by simp⟩
        have hx2 := (hE x).mp hx
        have hsingle : E ⊆ [x] := by
          intro y hy
          by_cases he : x = y
          · simp [he]
          · have h := pair_count hg x y he
            have hy2 := (hE y).mp hy
            omega
        have hdl := ((List.filter_sublist).nodup (List.nodup_finRange n) : E.Nodup).length_le_of_subset hsingle
        let R := fun z => S z && !A G S x z
        have hrec : ∀ y ∈ F, ∀ z, A G S y z = true → R z = true := by
          intro y hy z h
          have hSy := hsub y hy z h
          have hxy : x ≠ y := by
            intro he
            have hh := hF y hy
            rw [he] at hx2
            omega
          have hd := disjoint_small_five hg hxy (by omega) (by rw [hF y hy]; decide) z
          cases hz : A G S x z <;> simp_all [R]
        have hp := packing F (A G S) R hdF hrec hpair hF
        have hsplit := count_split (List.finRange n) S (A G S x)
        change size (fun z => S z && A G S x z) + size R = size S at hsplit
        have he : (fun z => S z && A G S x z) = A G S x := by
          funext z; simp [A]
        rw [he, hx2] at hsplit
        have hdl' : E.length ≤ 1 := hdl
        omega
    refine ⟨liftSet (augmented S L), ?_, ?_⟩
    · apply join_of_repair (generator_mono hg (aug_mono S L))
      intro x
      by_cases hx : x ∈ D
      · have hlt := (hD x).mp hx
        have hge : 2 ≤ size (A G S x) := by
          by_cases he : size (A G S x) < 2
          · exact False.elim (hsmall ⟨x, hx, he⟩)
          · omega
        by_cases htwo : size (A G S x) = 2
        · have hxE := (hE x).mpr htwo
          have h := repaired G S L x (hB x) (fun z hz => by
            apply List.mem_append.mpr
            exact Or.inr (List.mem_flatMap.mpr ⟨x, hxE, hz⟩))
          omega
        · have h3 : size (A G S x) = 3 := by omega
          cases hs : S x with
          | false =>
            have hxO := (hO x).mpr ⟨h3, hs⟩
            have hxL : x ∈ L := by simp [L, hxO]
            have h := repaired_one G S L x x hxL hs (by simp [B, G.loopless]) h3
            omega
          | true =>
            cases ha : O.any (B G x) with
            | false =>
              have hxI := (hI x).mpr ⟨h3, hs, ha⟩
              have h := repaired G S L x (hB x) (fun z hz => by
                apply List.mem_append.mpr
                exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x, hxI, hz⟩))))
              omega
            | true =>
              obtain ⟨z, hzO, hzB⟩ := List.any_eq_true.mp ha
              have hzL : z ∈ L := by simp [L, hzO]
              have h := repaired_one G S L x z hzL ((hO z).mp hzO).2 hzB h3
              omega
      · have h := aug_A_mono G S L x
        have he : ¬size (A G S x) < 4 := fun h => hx ((hD x).mpr h)
        omega
    · rw [size_lift]
      have h := aug_size S L
      omega

private theorem size_le_order {n : Nat} (S : Fin n → Bool) : size S ≤ n := by
  simpa [size] using (List.countP_le_length (l := List.finRange n) (p := S))

private theorem generator_size_ge {n k : Nat} {G : Graph n} {S : Fin n → Bool}
    (hn : 2 ≤ n) (hg : Generator G k S) : k ≤ size S := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have he : x ≠ y := by intro h; have := congrArg Fin.val h; contradiction
  apply Nat.le_trans (hg x y he)
  apply size_mono
  intro z hz
  simp [Bool.and_eq_true] at hz
  exact hz.1

private theorem dist_le_two {n : Nat} (G : Graph n) (x z : Fin n) : dist G x z ≤ 2 := by
  by_cases he : x = z
  · simp [dist, he]
  · cases h : G.adj x z <;> simp [dist, he, h]

private theorem generator_size_strict {n k : Nat} {G : Graph n} {S : Fin n → Bool}
    (hn : 4 ≤ n) (hk : 0 < k) (hg : Generator G k S) : k < size S := by
  have hs := generator_size_ge (by omega) hg
  by_cases he : k = size S
  · exfalso
    have hpos : 0 < size S := by omega
    obtain ⟨z, hz, hzS⟩ := List.countP_pos_iff.mp hpos
    let L := (List.finRange n).filter S
    have hL : L.length = k := by
      rw [he, size, List.countP_eq_length_filter]
    have hdist (x y : Fin n) (hxy : x ≠ y) : dist G x z ≠ dist G y z := by
      have hh := hg x y hxy
      have hcount : L.countP (sep G x y) = hits G S x y := by
        simp [L, List.countP_filter, hits, size, Bool.and_comm]
      have hc := List.countP_le_length (p := sep G x y) (l := L)
      have heq : L.countP (sep G x y) = L.length := by omega
      have hsep := List.countP_eq_length.mp heq z (List.mem_filter.mpr ⟨hz, hzS⟩)
      simpa [sep] using hsep
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    let d : Fin n := ⟨3, by omega⟩
    have hab : a ≠ b := by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega
    have hac : a ≠ c := by intro h; have h' := congrArg Fin.val h; change 0 = 2 at h'; omega
    have had : a ≠ d := by intro h; have h' := congrArg Fin.val h; change 0 = 3 at h'; omega
    have hbc : b ≠ c := by intro h; have h' := congrArg Fin.val h; change 1 = 2 at h'; omega
    have hbd : b ≠ d := by intro h; have h' := congrArg Fin.val h; change 1 = 3 at h'; omega
    have hcd : c ≠ d := by intro h; have h' := congrArg Fin.val h; change 2 = 3 at h'; omega
    have h1 := hdist a b hab
    have h2 := hdist a c hac
    have h3 := hdist a d had
    have h4 := hdist b c hbc
    have h5 := hdist b d hbd
    have h6 := hdist c d hcd
    have ha := dist_le_two G a z
    have hb := dist_le_two G b z
    have hc := dist_le_two G c z
    have hd := dist_le_two G d z
    omega
  · omega

/-- Sharp natural-number bound for the two dimensions at k=4. -/
theorem dimension_four {n d e : Nat} {G : Graph n}
    (hG : IsDimension G 4 d) (hJ : IsDimension G.joinVertex 4 e) :
    e ≤ d + max 4 (1 + d / 2) := by
  obtain ⟨S, hg, hs⟩ := hG.1
  obtain ⟨D, hd, _⟩ := hJ.1
  obtain ⟨C, hc, he⟩ := repair_four hg ⟨D, hd⟩
  exact Nat.le_trans (hJ.2 C hc) (by rw [hs] at he; exact he)

/-- Sharp natural-number bound for the two dimensions at k=5. -/
theorem dimension_five {n d e : Nat} {G : Graph n}
    (hG : IsDimension G 5 d) (hJ : IsDimension G.joinVertex 5 e) :
    e ≤ d + max 5 (3 + (d-2) / 3) := by
  obtain ⟨S, hg, hs⟩ := hG.1
  obtain ⟨D, hd, _⟩ := hJ.1
  obtain ⟨C, hc, he⟩ := repair_five hg ⟨D, hd⟩
  exact Nat.le_trans (hJ.2 C hc) (by rw [hs] at he; exact he)

private theorem order_ge_of_join {n k : Nat} {G : Graph n}
    (hn : 0 < n) (hj : ∃ C, Generator G.joinVertex k C) :
    k ≤ n+1 := by
  let x : Fin n := ⟨0, hn⟩
  have h := B_large hj x
  have h' := size_le_order (B G x)
  omega

/-- Remark 7.4, k=4: the constant d₄=2 works. Multiplying by two
avoids rational arithmetic in the endpoint. -/
theorem remark_7_4_linear_four {n d e : Nat} {G : Graph n}
    (hn : 0 < n) (hG : IsDimension G 4 d) (hJ : IsDimension G.joinVertex 4 e) :
    2 * e ≤ 3 * d + 4 := by
  obtain ⟨S, hg, hs⟩ := hG.1
  obtain ⟨D, hd, _⟩ := hJ.1
  have horder := order_ge_of_join hn ⟨D, hd⟩
  have hbase := generator_size_ge (by omega) hg
  have h := dimension_four hG hJ
  omega

/-- Remark 7.4, k=5: the constant d₅=3 works. Multiplying by three
avoids rational arithmetic in the endpoint. -/
theorem remark_7_4_linear_five {n d e : Nat} {G : Graph n}
    (hn : 0 < n) (hG : IsDimension G 5 d) (hJ : IsDimension G.joinVertex 5 e) :
    3 * e ≤ 4 * d + 9 := by
  obtain ⟨S, hg, hs⟩ := hG.1
  obtain ⟨D, hd, _⟩ := hJ.1
  have horder := order_ge_of_join hn ⟨D, hd⟩
  have hbase := generator_size_strict (by omega) (by decide) hg
  have h := dimension_five hG hJ
  omega

#print axioms repair_four
#print axioms repair_five
#print axioms remark_7_4_linear_four
#print axioms remark_7_4_linear_five

end SingleVertexJoin
