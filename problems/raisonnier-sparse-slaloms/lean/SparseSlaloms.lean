import SlalomFirstDifferences
set_option autoImplicit false
namespace Raisonnier
open Set

noncomputable def blockRestr (d : Partition) (n : ℕ) (x : Cantor) : Cantor := by
  classical
  exact fun i => if i ∈ Block d n then x i else false

def Supported (d : Partition) (n : ℕ) (x : Cantor) : Prop :=
  ∀ i ∉ Block d n, x i = false

theorem blockRestr_supported (d : Partition) (n : ℕ) (x : Cantor) :
    Supported d n (blockRestr d n x) := by
  classical
  intro i hi
  simp [blockRestr,hi]

/-- A block word is represented by its unique zero extension outside the finite interval. -/
noncomputable def blockRestr_restrict (d : Partition) (n : ℕ) :
    (Block d n → Bool) ≃ {x : Cantor // Supported d n x} := by
  classical
  refine ⟨fun f => ⟨fun i => if hi : i ∈ Block d n then f ⟨i,hi⟩ else false, ?_⟩,
    fun x i => x.val i, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro f
    funext i
    simp [i.property]
  · intro x
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Block d n
    · simp [hi]
    · simpa [hi] using (x.property i hi).symm

def SparseCapture (X : Set Cantor) (b : ℕ → ℕ) : Prop :=
  ∀ d : Partition, ∃ A : Set ℕ, A.Infinite ∧ ∃ S : ℕ → Finset Cantor,
    (∀ n, (S n).card ≤ b n ∧ ∀ w ∈ S n, Supported d n w) ∧
    ∀ x ∈ X, ∃ N, ∀ n ∈ A, N ≤ n → blockRestr d n x ∈ S n

def WidthUnbounded (b : ℕ → ℕ) : Prop :=
  ∀ N M : ℕ, ∃ n ≥ N, M ≤ b n

theorem width_iff (b : ℕ → ℕ) :
    WidthUnbounded b ↔ ∀ M : ℕ, ∃ n, M ≤ b n := by
  constructor
  · intro h M
    obtain ⟨n,_,hn⟩ := h 0 M
    exact ⟨n,hn⟩
  · intro h N M
    classical
    obtain ⟨n,hn⟩ := h (max M ((Finset.range N).sup b + 1))
    refine ⟨n,?_,le_trans (le_max_left _ _) hn⟩
    by_contra! hh
    have hle : b n ≤ (Finset.range N).sup b :=
      Finset.le_sup (f := b) (Finset.mem_range.2 hh)
    have := le_trans (le_max_right M _) hn
    omega

theorem block_contain {d : Partition} {a n b : ℕ} (h₁ : a ≤ n) (h₂ : n < b) :
    Block d n ⊆ Ico (d.d a) (d.d b) := fun _ h =>
  ⟨le_trans (d.strict.monotone h₁) h.1,
    h.2.trans_le (d.strict.monotone (by omega))⟩

theorem restrictions_equal {X : Set Cantor} {a : Set ℕ} {c : Cantor → ℕ}
    (hc : ∀ x ∈ X, ∀ y ∈ X, c x = c y → ∀ i, FirstAt x y i → i ∈ a)
    {d D : Partition} {n m : ℕ} (hsub : Block d n ⊆ Block D m)
    (hdis : Disjoint a (Block D m))
    {x y : Cantor} (hx : x ∈ X) (hy : y ∈ X) (heq : c x = c y)
    (hp : pref (D.d m) x = pref (D.d m) y) :
    blockRestr d n x = blockRestr d n y := by
  classical
  funext t
  by_cases ht : t ∈ Block d n
  · simp only [blockRestr, ht, ite_true]
    by_contra hne
    obtain ⟨i,hi⟩ := exists_firstAt (fun e => hne (congrFun e t))
    have hit : i ≤ t := by
      by_contra! hlt
      exact hne (hi.2 t hlt)
    have hiD : D.d m ≤ i := by
      by_contra! hlt
      exact hi.1 (prefix_eq_iff.mp hp i hlt)
    exact Set.disjoint_left.mp hdis (hc x hx y hy heq i hi)
      ⟨hiD, hit.trans_lt (hsub ht).2⟩
  · simp [blockRestr, ht]

theorem omit_to_sparse {X : Set Cantor} {b : ℕ → ℕ}
    (hb : WidthUnbounded b) (h : Omission X) : SparseCapture X b := by
  classical
  intro d
  choose pick hp using fun m k : ℕ => hb k ((m+1)*2^(d.d k))
  let k : ℕ → ℕ := Nat.rec 0 (fun m k => pick m k + 1)
  let n (m : ℕ) := pick m (k m)
  have hkn (m : ℕ) : k m ≤ n m := (hp m (k m)).1
  have hnk (m : ℕ) : k (m+1) = n m + 1 := rfl
  have hk : StrictMono k := strictMono_nat_of_lt_succ (fun m => by
    rw [hnk]; have := hkn m; omega)
  have hn : StrictMono n := strictMono_nat_of_lt_succ (fun m => by
    have := hkn (m+1); rw [hnk] at this; omega)
  let D : Partition := ⟨d.d ∘ k, d.strict.comp hk, by simp [k,d.zero]⟩
  have hsub (m : ℕ) : Block d (n m) ⊆ Block D m :=
    block_contain (hkn m) (by rw [hnk]; omega)
  obtain ⟨a,⟨c,hc⟩,hJ⟩ := h D
  let J : Set ℕ := {m | Disjoint a (Block D m)}
  let A : Set ℕ := n '' J
  have hA : A.Infinite := hJ.image hn.injective.injOn
  let T (m : ℕ) (z : Fin (m+1) × (Fin (D.d m) → Bool)) : Cantor :=
    if H : ∃ x ∈ X, c x = z.1.val ∧ pref (D.d m) x = z.2
    then blockRestr d (n m) H.choose else fun _ => false
  let W (m : ℕ) : Finset Cantor := Finset.univ.image (T m)
  have hcard (m : ℕ) : (W m).card ≤ b (n m) := by
    have hle : (W m).card ≤ (Finset.univ : Finset (Fin (m+1) × (Fin (D.d m) → Bool))).card :=
      Finset.card_image_le
    apply hle.trans
    simpa [D,Fintype.card_pi] using (hp m (k m)).2
  have hsup (m : ℕ) : ∀ w ∈ W m, Supported d (n m) w := by
    intro w hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
    unfold T
    split
    · exact blockRestr_supported _ _ _
    · intro _ _
      rfl
  have hhit (m : ℕ) (hm : m ∈ J) (x : Cantor) (hx : x ∈ X) (hxj : c x ≤ m) :
      blockRestr d (n m) x ∈ W m := by
    let z : Fin (m+1) × (Fin (D.d m) → Bool) := (⟨c x,by omega⟩, pref (D.d m) x)
    have hEx : ∃ y ∈ X, c y = z.1.val ∧ pref (D.d m) y = z.2 := ⟨x,hx,rfl,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨z,Finset.mem_univ _,?_⟩
    have hspec := hEx.choose_spec
    rw [show T m z = blockRestr d (n m) hEx.choose from by simp only [T,hEx,dite_true]]
    exact restrictions_equal hc (hsub m) hm hspec.1 hx hspec.2.1 hspec.2.2
  let S (i : ℕ) : Finset Cantor := if H : ∃ m, n m = i then W H.choose else ∅
  have hS (m : ℕ) : S (n m) = W m := by
    have H : ∃ j, n j = n m := ⟨m,rfl⟩
    simp only [S,H,dite_true]
    rw [hn.injective H.choose_spec]
  refine ⟨A,hA,S,?_,?_⟩
  · intro i
    by_cases H : ∃ m, n m = i
    · obtain ⟨m,rfl⟩ := H
      rw [hS]
      exact ⟨hcard m,hsup m⟩
    · simp [S,H]
  · intro x hx
    refine ⟨n (c x),?_⟩
    rintro i ⟨m,hm,rfl⟩ hi
    rw [hS]
    exact hhit m hm x hx (hn.le_iff_le.mp hi)

theorem sparse_to_omit {X : Set Cantor} {b : ℕ → ℕ}
    (h : SparseCapture X b) : Omission X := by
  classical
  intro f
  let k : ℕ → ℕ := Nat.rec 0 (fun m k => k + b m + 1)
  have hkstep (m : ℕ) : k (m+1) = k m + b m + 1 := rfl
  have hk : StrictMono k := strictMono_nat_of_lt_succ (fun m => by rw [hkstep]; omega)
  let D : Partition := ⟨f.d ∘ k, f.strict.comp hk, by simp [k,f.zero]⟩
  obtain ⟨J,hJ,S,hS,hcap⟩ := h D
  have hEx (m : ℕ) : ∃ l, k m ≤ l ∧ l < k (m+1) ∧
      ∀ i ∈ Block f l, ∀ x ∈ S m, ∀ y ∈ S m, ¬ FirstAt x y i := by
    apply exists_avoiding_block
    rw [hkstep]
    have := (hS m).1
    omega
  choose l hl using hEx
  have hlmono : StrictMono l := strictMono_nat_of_lt_succ (fun m =>
    (hl m).2.1.trans_le (hl (m+1)).1)
  have hsub (m : ℕ) : Block f (l m) ⊆ Block D m :=
    block_contain (hl m).1 (hl m).2.1
  let a : Set ℕ := {i | ∀ m ∈ J, i ∉ Block f (l m)}
  refine ⟨a,?_,?_⟩
  · choose N hN using hcap
    let q (x : Cantor) : ℕ := if hx : x ∈ X then N x hx else 0
    have hq (x : Cantor) (hx : x ∈ X) : ∀ m ∈ J, q x ≤ m →
        blockRestr D m x ∈ S m := by simpa [q,hx] using hN x hx
    let c (x : Cantor) : Σ n : ℕ, Fin (D.d n) → Bool :=
      ⟨q x, pref (D.d (q x)) x⟩
    refine member_of_countableColor c ?_
    intro x hx y hy heq i hi m hm hil
    have hqq : q x = q y := congrArg Sigma.fst heq
    have hp : pref (D.d (q x)) x = pref (D.d (q x)) y := by
      have he := congrArg (fun z : Σ n : ℕ, Fin (D.d n) → Bool =>
        fun j : Fin (D.d (q x)) => if H : z.1 = q x then z.2 (Fin.cast (congrArg D.d H.symm) j) else false) heq
      funext j
      simpa [c,hqq,pref] using congrFun he j
    by_cases hlt : m < q x
    · have hit := (hsub m hil).2
      exact hi.1 (prefix_eq_iff.mp hp i (hit.trans_le (D.strict.monotone (by omega))))
    · have hle : q x ≤ m := by omega
      have hxS := hq x hx m hm hle
      have hyS := hq y hy m hm (hqq ▸ hle)
      apply (hl m).2.2 i hil _ hxS _ hyS
      have hiD := hsub m hil
      constructor
      · simpa [blockRestr,hiD] using hi.1
      · intro j hj
        by_cases hjD : j ∈ Block D m
        · simpa [blockRestr,hjD] using hi.2 j hj
        · simp [blockRestr,hjD]
  · have hinf := hJ.image hlmono.injective.injOn
    apply hinf.mono
    rintro j ⟨m,hm,rfl⟩
    refine Set.disjoint_left.mpr ?_
    intro i hi hii
    exact hi m hm hii

/-- Full Dialiatsis–Khomskii Question 8.1(a), for every unbounded width. -/
theorem question81a (X : Set Cantor) (b : ℕ → ℕ) (hb : ∀ M, ∃ n, M ≤ b n) :
    RUnbounded X ↔ SparseCapture X b :=
  (unbounded_iff_omission X).trans
    ⟨omit_to_sparse ((width_iff b).mpr hb),sparse_to_omit⟩

theorem question81a_linear (X : Set Cantor) :
    RUnbounded X ↔ SparseCapture X (fun n => n+1) :=
  question81a X _ (fun M => ⟨M,by omega⟩)

end Raisonnier

#print axioms Raisonnier.question81a
#print axioms Raisonnier.question81a_linear
