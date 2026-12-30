import SmallExcess

/-! An analytic six-landmark order bound, replacing graph enumeration. -/
namespace SingleVertexJoin
namespace Six

def remove {n : Nat} (P : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun z => P z && decide (z ≠ i)

private theorem single_size {n : Nat} (i : Fin n) :
    size (fun z => decide (z = i)) = 1 := by
  have he : (fun z : Fin n => decide (z = i)) = fun z => ([i] : List (Fin n)).contains z := by
    funext z
    simp
  rw [he]
  exact size_contains [i] (by simp)

private theorem remove_count {n : Nat} (P : Fin n → Bool) (i : Fin n) :
    size (remove P i) + (if P i then 1 else 0) = size P := by
  have h := count_split (List.finRange n) P (fun z => decide (z = i))
  have h1 : (fun z => P z && !decide (z = i)) = remove P i := by
    funext z; simp [remove]
  rw [h1] at h
  change size (fun z => P z && decide (z = i)) + size (remove P i) = size P at h
  cases hi : P i with
  | false =>
    have he : (fun z => P z && decide (z = i)) = (fun _ => false) := by
      funext z
      by_cases hz : z = i
      · subst z; simp [hi]
      · simp [hz]
    rw [he] at h
    have hzero : size (fun _ : Fin n => false) = 0 := by simp [size]
    rw [hzero] at h
    simp at ⊢
    omega
  | true =>
    have he : (fun z => P z && decide (z = i)) = fun z => decide (z = i) := by
      funext z
      by_cases hz : z = i
      · subst z; simp [hi]
      · simp [hz]
    rw [he, single_size] at h
    simp at ⊢
    omega

private theorem subset_eq_all {n : Nat} (P Q : Fin n → Bool)
    (hsub : ∀ z, P z = true → Q z = true) (he : size P = size Q)
    (i : Fin n) (hi : Q i = true) : P i = true := by
  cases h : P i with
  | true => rfl
  | false =>
    have hle : size P ≤ size (remove Q i) := by
      apply size_mono
      intro z hz
      have hz' : z ≠ i := fun e => by subst z; simp_all
      simp [remove,hsub z hz,hz']
    have hr := remove_count Q i
    simp [hi] at hr
    omega

private theorem exists_member {n : Nat} (P : Fin n → Bool) (h : 0 < size P) :
    ∃ i, P i = true := by
  obtain ⟨i,_,hi⟩ := List.countP_pos_iff.mp h
  exact ⟨i,hi⟩

private theorem sep_diff {n : Nat} (G : Graph n) (x y z : Fin n)
    (hx : x ≠ z) (hy : y ≠ z) :
    sep G x y z = decide (B G x z ≠ B G y z) := by
  cases ha : G.adj x z <;> cases hb : G.adj y z <;> simp [sep,dist,B,hx,hy,ha,hb]

def mismatch {n : Nat} (G : Graph n) (S : Fin n → Bool) (x y : Fin n) : Fin n → Bool :=
  fun z => S z && decide (B G x z ≠ B G y z)

private theorem outside_mismatch {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (x y : Fin n) (hxy : x ≠ y)
    (hx : S x = false) (hy : S y = false) : 4 ≤ size (mismatch G S x y) := by
  have he : (fun z => S z && sep G x y z) = mismatch G S x y := by
    funext z
    cases h : S z
    · simp [mismatch,h]
    · have hx' : x ≠ z := fun e => by subst z; simp_all
      have hy' : y ≠ z := fun e => by subst z; simp_all
      simp [mismatch,h,sep_diff G x y z hx' hy']
  have hh := hg x y hxy
  unfold hits at hh
  rw [he] at hh
  exact hh

private theorem mixed_mismatch {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (i x : Fin n) (hi : S i = true) (hx : S x = false) :
    3 ≤ size (remove (mismatch G S i x) i) := by
  have hix : i ≠ x := fun e => by subst x; simp_all
  let P := remove (mismatch G S i x) i
  let Q : Fin n → Bool := fun z => decide (z = i)
  have hle : hits G S i x ≤ size (fun z => P z || Q z) := by
    apply size_mono
    intro z hz
    simp only [Bool.and_eq_true] at hz
    by_cases he : z = i
    · simp [Q,he]
    · have hx' : x ≠ z := fun e => by subst z; simp_all
      have hd := sep_diff G i x z (Ne.symm he) hx'
      have hdiff : B G i z ≠ B G x z := by rw [hd] at hz; exact of_decide_eq_true hz.2
      simp [P,mismatch,remove,Q,hz.1,he,hdiff]
  have hc := count_union (List.finRange n) P Q
  change size (fun z => P z || Q z) + size (fun z => P z && Q z) = size P + size Q at hc
  have hQ : size Q = 1 := single_size i
  have hh := hg i x hix
  change 3 ≤ size P
  omega

private theorem mismatch_sum {α : Type} (l : List α) (S U V W : α → Bool) :
    l.countP (fun z => S z && decide (W z ≠ U z)) +
      l.countP (fun z => S z && decide (W z ≠ V z)) =
      l.countP (fun z => S z && decide (U z ≠ V z)) +
      2 * l.countP (fun z => (S z && decide (U z = V z)) && decide (W z ≠ U z)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hs : S a <;> cases hu : U a <;> cases hv : V a <;> cases hw : W a <;>
      simp_all <;> omega

def agree {n : Nat} (G : Graph n) (S : Fin n → Bool) (x y : Fin n) : Fin n → Bool :=
  fun z => S z && decide (B G x z = B G y z)

def opposite {n : Nat} (G : Graph n) (S : Fin n → Bool) (x y i : Fin n) : Fin n → Bool :=
  fun z => agree G S x y z && decide (B G i z ≠ B G x z)

private theorem agree_diff_count {n : Nat} (G : Graph n) (S : Fin n → Bool) (x y : Fin n) :
    size (agree G S x y) + size (mismatch G S x y) = size S := by
  have h := count_split (List.finRange n) S (fun z => decide (B G x z = B G y z))
  have he : (fun z => S z && !decide (B G x z = B G y z)) = mismatch G S x y := by
    funext z; simp [mismatch]
  rw [he] at h
  exact h

private theorem local_distance {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (x y i : Fin n) (hx : S x = false) (hy : S y = false)
    (hi : S i = true) :
    6 ≤ size (remove (mismatch G S x y) i) + 2*size (remove (opposite G S x y i) i) := by
  have h1 := mixed_mismatch hg i x hi hx
  have h2 := mixed_mismatch hg i y hi hy
  have h := mismatch_sum (List.finRange n) (remove S i) (B G x) (B G y) (B G i)
  have he (a b : Fin n) :
      (fun z => remove S i z && decide (B G a z ≠ B G b z)) =
        remove (mismatch G S a b) i := by
    funext z
    simp only [remove,mismatch]; ac_rfl
  rw [he,he,he] at h
  have hop : (fun z => (remove S i z && decide (B G x z = B G y z)) && decide (B G i z ≠ B G x z)) =
      remove (opposite G S x y i) i := by
    funext z
    simp only [remove,opposite,agree]; ac_rfl
  rw [hop] at h
  change size (remove (mismatch G S i x) i) + size (remove (mismatch G S i y) i) =
    size (remove (mismatch G S x y) i) + 2*size (remove (opposite G S x y i) i) at h
  omega

/-- Two exterior vertices are impossible when the generator has six vertices. -/
theorem outside_unique {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (hs : size S = 6) (x y : Fin n)
    (hx : S x = false) (hy : S y = false) : x = y := by
  classical
  by_cases hxy : x = y
  · exact hxy
  exfalso
  let D := mismatch G S x y
  let E := agree G S x y
  let O := fun i => opposite G S x y i
  have hd : 4 ≤ size D := outside_mismatch hg x y hxy hx hy
  have hp : size E + size D = 6 := by rw [← hs]; exact agree_diff_count G S x y
  have hES (z : Fin n) (h : E z = true) : S z = true := by simp [E,agree] at h; exact h.1
  have hDS (z : Fin n) (h : D z = true) : S z = true := by simp [D,mismatch] at h; exact h.1
  have hED (z : Fin n) (h : E z = true) : D z = false := by
    simp [E,agree] at h
    simp [D,mismatch,h.2]
  have hDE (z : Fin n) (h : D z = true) : E z = false := by
    simp [D,mismatch] at h
    simp [E,agree,h.2]
  have hOsub (i z : Fin n) (h : remove (O i) i z = true) : remove E i z = true := by
    simp [remove,O,opposite] at h ⊢
    exact ⟨h.1.1,h.2⟩
  have hOsize (i : Fin n) : size (remove (O i) i) ≤ size (remove E i) := size_mono (hOsub i)
  have hlocal (i : Fin n) (hi : S i = true) :
      6 ≤ size (remove D i) + 2*size (remove (O i) i) := local_distance hg x y i hx hy hi
  have hep : 0 < size E := by
    by_cases he : 0 < size E
    · exact he
    · obtain ⟨i,hi⟩ := exists_member D (by omega)
      have h1 := remove_count D i
      have h2 := remove_count E i
      simp [hi,hDE i hi] at h1 h2
      have h3 := hlocal i (hDS i hi)
      have h4 := hOsize i
      omega
  have hde : size D = 4 ∧ size E = 2 := by
    obtain ⟨i,hi⟩ := exists_member E hep
    have h1 := remove_count D i
    have h2 := remove_count E i
    simp [hi,hED i hi] at h1 h2
    have h3 := hlocal i (hES i hi)
    have h4 := hOsize i
    omega
  obtain ⟨e,he⟩ := exists_member E hep
  have her := remove_count E e
  simp [he,hde.2] at her
  obtain ⟨f,hf⟩ := exists_member (remove E e) (by omega)
  have hf' : E f = true ∧ f ≠ e := by simpa [remove] using hf
  have hef : e ≠ f := Ne.symm hf'.2
  have hsingle : ∀ z, E z = true → z = e ∨ z = f := by
    intro z hz
    by_cases hze : z = e
    · exact Or.inl hze
    · have hqr : remove E e z = true := by simp [remove,hz,hze]
      have hsub : ∀ z, decide (z = f) = true → remove E e z = true := by
        intro a ha
        have h : a = f := of_decide_eq_true ha
        subst a
        exact hf
      have hcard : size (fun z => decide (z = f)) = size (remove E e) := by
        rw [single_size]; omega
      exact Or.inr (of_decide_eq_true (subset_eq_all _ _ hsub hcard z hqr))
  have hop_pair (i j : Fin n) (hi : E i = true) (hj : E j = true) (hij : i ≠ j) :
      B G i j ≠ B G x j := by
    have h1 := remove_count D i
    have h2 := remove_count E i
    simp [hi,hED i hi,hde.1,hde.2] at h1 h2
    have h3 := hlocal i (hES i hi)
    have h4 := hOsize i
    have hcard : size (remove (O i) i) = size (remove E i) := by omega
    have hj' : remove E i j = true := by simp [remove,hj,Ne.symm hij]
    have hh := subset_eq_all _ _ (hOsub i) hcard j hj'
    simp [remove,O,opposite] at hh
    exact hh.1.2
  have hef1 := hop_pair e f he hf'.1 hef
  have hef2 := hop_pair f e hf'.1 he (Ne.symm hef)
  have hsym (a b : Fin n) : B G a b = B G b a := by simp [B,G.symm a b]
  have hxeq : B G x e = B G x f := by
    rw [hsym f e] at hef2
    cases h1 : B G e f <;> cases h2 : B G x e <;> cases h3 : B G x f <;> simp_all
  have hop_all (i j : Fin n) (hi : D i = true) (hj : E j = true) :
      B G i j ≠ B G x j := by
    have h1 := remove_count D i
    have h2 := remove_count E i
    simp [hi,hDE i hi,hde.1,hde.2] at h1 h2
    have h3 := hlocal i (hDS i hi)
    have h4 := hOsize i
    have hcard : size (remove (O i) i) = size (remove E i) := by omega
    have hji : j ≠ i := fun h => by subst j; simp_all [hDE i hi]
    have hj' : remove E i j = true := by simp [remove,hj,hji]
    have hh := subset_eq_all _ _ (hOsub i) hcard j hj'
    simp [remove,O,opposite] at hh
    exact hh.1.2
  let P : Fin n → Bool := fun z => decide (z = e) || decide (z = f)
  have hle : hits G S e f ≤ size P := by
    apply size_mono
    intro z hz
    simp only [Bool.and_eq_true] at hz
    by_cases hze : z = e
    · simp [P,hze]
    · by_cases hzf : z = f
      · simp [P,hzf]
      · have hD : D z = true := by
          cases hb : E z
          · simp [E,agree,hz.1] at hb
            simp [D,mismatch,hz.1,hb]
          · exact False.elim ((hsingle z hb).elim hze hzf)
        have h1 := hop_all z e hD he
        have h2 := hop_all z f hD hf'.1
        rw [hsym z e] at h1
        rw [hsym z f] at h2
        have hB : B G e z = B G f z := by
          rw [hxeq] at h1
          cases b : B G x f <;> cases c : B G e z <;> cases d : B G f z <;> simp_all
        have hsep := sep_diff G e f z (Ne.symm hze) (Ne.symm hzf)
        rw [hB] at hsep
        simp at hsep
        simp_all
  have hc := count_union (List.finRange n) (fun z => decide (z = e)) (fun z => decide (z = f))
  change size P + size (fun z => decide (z = e) && decide (z = f)) =
    size (fun z => decide (z = e)) + size (fun z => decide (z = f)) at hc
  rw [single_size,single_size] at hc
  have hh := hg e f hef
  omega

theorem order_le_seven {n : Nat} {G : Graph n} {S : Fin n → Bool}
    (hg : Generator G 4 S) (hs : size S = 6) : n ≤ 7 := by
  have h := count_split (List.finRange n) (fun _ => true) S
  change size S + size (fun z => !S z) = size (fun _ : Fin n => true) at h
  have ht : size (fun _ : Fin n => true) = n := by simp [size]
  rw [hs,ht] at h
  by_cases hn : n ≤ 7
  · exact hn
  obtain ⟨x,hx⟩ := exists_member (fun z => !S z) (by omega)
  have hremove := remove_count (fun z => !S z) x
  simp [hx] at hremove
  obtain ⟨y,hy⟩ := exists_member (remove (fun z => !S z) x) (by omega)
  have hy' : S y = false ∧ y ≠ x := by simpa [remove] using hy
  have hx' : S x = false := by simpa using hx
  exact False.elim (hy'.2 (outside_unique hg hs x y hx' hy'.1).symm)

theorem exact_excess_six : ExactExcess 6 2 := by
  constructor
  · intro n d e G hn hG hJ hd
    have hmin : 5 ≤ d := by
      by_cases he : d < 5
      · exact False.elim (no_small_basis d he ⟨n,d,e,G,hn,hG,hJ,Nat.le_refl _⟩)
      · omega
    by_cases he : d = 5
    · have hh := Small.exact_excess_five.1 n d e G hn hG hJ (by omega)
      omega
    · obtain ⟨S,hS,hs⟩ := hG.1
      have hn7 := order_le_seven hS (by omega)
      obtain ⟨C,_,hc⟩ := hJ.1
      have hsize := size_le_order C
      omega
  · exact ⟨7,6,8,Small.H6,by decide,Small.lower_six.1,Small.lower_six.2,by decide,by decide⟩

#print axioms outside_unique
#print axioms order_le_seven
#print axioms exact_excess_six

end Six
end SingleVertexJoin
