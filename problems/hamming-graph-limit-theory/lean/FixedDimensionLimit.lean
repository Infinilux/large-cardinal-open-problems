import FixedAlphabetLimit

/-!
# Fixed-dimension, growing-alphabet Hamming graph limit

The alphabets in different coordinates are allowed to have different
infinite cardinalities.  The EF invariant here records equality of all
marked symbols separately in each of the fixed directions.
-/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {d : ℕ} {A : Fin d → Type u} {B : Fin d → Type v}

abbrev Product (A : Fin d→Type u) := ∀ i, A i

def unequal {A : Fin d→Type u} (x y : Product A) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i≠y i)

@[simp] theorem mem_unequal {x y : Product A} {i : Fin d} :
    i∈unequal x y ↔ x i≠y i := by simp [unequal]

def ProductGraph (A : Fin d→Type u) : SimpleGraph (Product A) where
  Adj x y := (unequal x y).card=1
  symm := ⟨fun x y h => by
    have he : unequal y x=unequal x y := by ext i; simp [ne_comm]
    rw [he]; exact h⟩
  loopless := ⟨fun x h => by
    have he : unequal x x=∅ := by ext i; simp
    rw [he] at h; contradiction⟩

theorem product_adj_iff (x y : Product A) :
    (ProductGraph A).Adj x y ↔ ∃ i : Fin d, x i≠y i ∧ ∀ j≠i, x j=y j := by
  change (unequal x y).card=1 ↔ _
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    have hm : i∈unequal x y := by rw [hi]; simp
    refine ⟨i,mem_unequal.mp hm,fun j hj => ?_⟩
    by_contra hn
    have hm' := mem_unequal.mpr hn
    rw [hi,Finset.mem_singleton] at hm'
    exact hj hm'
  · rintro ⟨i,hi,hj⟩
    have he : unequal x y={i} := by
      ext j
      rw [mem_unequal,Finset.mem_singleton]
      exact ⟨fun h => by_contra (fun hn => h (hj _ hn)),fun h => h.symm ▸ hi⟩
    simp [he]

/-- Equalities of marked values in each individual coordinate. -/
def ProductPattern {n : ℕ} (a : Fin n→Product A) (b : Fin n→Product B) : Prop :=
  ∀ i : Fin d, ∀ j k : Fin n, a j i=a k i ↔ b j i=b k i

theorem ProductPattern.symm {n : ℕ} {a : Fin n→Product A} {b : Fin n→Product B}
    (h : ProductPattern a b) : ProductPattern b a :=
  fun i j k => (h i j k).symm

theorem ProductPattern.eq_iff {n : ℕ} {a : Fin n→Product A} {b : Fin n→Product B}
    (h : ProductPattern a b) (j k : Fin n) : a j=a k ↔ b j=b k := by
  constructor
  · intro he
    funext i
    exact (h i j k).mp (congrFun he i)
  · intro he
    funext i
    exact (h i j k).mpr (congrFun he i)

theorem ProductPattern.adj_iff {n : ℕ} {a : Fin n→Product A} {b : Fin n→Product B}
    (h : ProductPattern a b) (j k : Fin n) :
    (ProductGraph A).Adj (a j) (a k) ↔ (ProductGraph B).Adj (b j) (b k) := by
  rw [product_adj_iff,product_adj_iff]
  exact ⟨fun ⟨i,hi,hj⟩ => ⟨i,fun he => hi ((h i j k).mpr he),fun l hl => (h l j k).mp (hj l hl)⟩,
    fun ⟨i,hi,hj⟩ => ⟨i,fun he => hi ((h i j k).mp he),fun l hl => (h l j k).mpr (hj l hl)⟩⟩

def AlphabetEnough (A : Fin d→Type u) (N : ℕ) : Prop :=
  ∀ i, ∀ S : Finset (A i), S.card<N → ∃ x : A i, x∉S

theorem AlphabetEnough.mono {N M : ℕ} (h : AlphabetEnough A N) (hm : M≤N) :
    AlphabetEnough A M := fun i s hs => h i s (hs.trans_le hm)

theorem alphabetEnough_infinite (h : ∀ i, Infinite (A i)) (N : ℕ) :
    AlphabetEnough A N := by
  intro i S _
  let _ : Infinite (A i) := h i
  exact Infinite.exists_notMem_finset S

theorem alphabetEnough_finite {K : Type w} [Fintype K] {N : ℕ}
    (h : N≤Fintype.card K) : AlphabetEnough (fun _ : Fin d => K) N := by
  intro i S hs
  by_contra! hn
  have he : S=Finset.univ := Finset.eq_univ_of_forall hn
  rw [he,Finset.card_univ] at hs
  change Fintype.card K<N at hs
  omega

/-- One further tuple can be matched whenever each target alphabet
has more available values than the number of already marked tuples. -/
theorem ProductPattern.extend {n N : ℕ} {a : Fin n→Product A} {b : Fin n→Product B}
    (h : ProductPattern a b) (hB : AlphabetEnough B N) (hn : n<N) (x : Product A) :
    ∃ y : Product B, ProductPattern (Fin.snoc a x) (Fin.snoc b y) := by
  have hnew (i : Fin d) : ∃ z : B i, ∀ j, x i=a j i ↔ z=b j i := by
    by_cases he : ∃ j, x i=a j i
    · obtain ⟨j,hj⟩ := he
      exact ⟨b j i,fun k => hj ▸ h i j k⟩
    · let S := Finset.univ.image (fun j : Fin n => b j i)
      have hs : S.card<N := (Finset.card_image_le.trans_eq (Finset.card_univ : (Finset.univ : Finset (Fin n)).card=Fintype.card (Fin n))).trans_lt (by simpa using hn)
      obtain ⟨z,hz⟩ := hB i S hs
      exact ⟨z,fun j => ⟨fun hj => False.elim (he ⟨j,hj⟩),
        fun hj => False.elim (hz (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩))⟩⟩
  choose y hy using hnew
  refine ⟨y,fun i j k => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simp
    · simpa using hy i k
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [eq_comm] using hy i j
    · simpa using h i j k

def ProductRealizes (A : Fin d→Type u) {n : ℕ} (φ : GFormula n) (a : Fin n→Product A) : Prop :=
  @BoundedFormula.Realize Language.graph _ (ProductGraph A).structure Empty n φ Empty.elim a

/-- Finite-rank preservation in the actual first-order language:
n+k+1 values per alphabet suffice at n marked tuples and rank k. -/
theorem product_realize_pattern {n : ℕ} (φ : GFormula n)
    {a : Fin n→Product A} {b : Fin n→Product B} (h : ProductPattern a b)
    (hA : AlphabetEnough A (n+qRank φ+1)) (hB : AlphabetEnough B (n+qRank φ+1)) :
    ProductRealizes A φ a ↔ ProductRealizes B φ b := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    obtain ⟨i,rfl⟩ := graph_term_variable t₁
    obtain ⟨j,rfl⟩ := graph_term_variable t₂
    exact h.eq_iff i j
  | rel R ts =>
    cases R
    obtain ⟨i,hi⟩ := graph_term_variable (ts 0)
    obtain ⟨j,hj⟩ := graph_term_variable (ts 1)
    let _ : Language.graph.Structure (Product A) := (ProductGraph A).structure
    let _ : Language.graph.Structure (Product B) := (ProductGraph B).structure
    change (ProductGraph A).Adj ((ts 0).realize (Sum.elim Empty.elim a)) ((ts 1).realize (Sum.elim Empty.elim a)) ↔
      (ProductGraph B).Adj ((ts 0).realize (Sum.elim Empty.elim b)) ((ts 1).realize (Sum.elim Empty.elim b))
    rw [hi,hj]
    exact h.adj_iff i j
  | @imp n' φ ψ ih₁ ih₂ =>
    have h₁ : n'+qRank φ+1≤n'+qRank (.imp φ ψ)+1 := by simp only [qRank]; omega
    have h₂ : n'+qRank ψ+1≤n'+qRank (.imp φ ψ)+1 := by simp only [qRank]; omega
    exact (ih₁ h (hA.mono h₁) (hB.mono h₁)).imp
      (ih₂ h (hA.mono h₂) (hB.mono h₂))
  | @all n' φ ih =>
    change (∀ x : Product A, ProductRealizes A φ (Fin.snoc a x)) ↔
      (∀ y : Product B, ProductRealizes B φ (Fin.snoc b y))
    have hcap : n' < n' + qRank (.all φ)+1 := by simp only [qRank]; omega
    have hcap' : n'+1+qRank φ+1≤n'+qRank (.all φ)+1 := by simp only [qRank]; omega
    constructor
    · intro ha y
      obtain ⟨x,hxy⟩ := h.symm.extend hA hcap y
      exact (ih hxy.symm (hA.mono hcap') (hB.mono hcap')).mp (ha x)
    · intro hb x
      obtain ⟨y,hxy⟩ := h.extend hB hcap x
      exact (ih hxy (hA.mono hcap') (hB.mono hcap')).mpr (hb y)

theorem product_sentence_equiv (φ : Language.graph.Sentence)
    (hA : AlphabetEnough A (qRank φ+1)) (hB : AlphabetEnough B (qRank φ+1)) :
    @Sentence.Realize Language.graph _ (ProductGraph A).structure φ ↔
      @Sentence.Realize Language.graph _ (ProductGraph B).structure φ := by
  have h := product_realize_pattern (A:=A) (B:=B) φ (a:=Fin.elim0) (b:=Fin.elim0)
    (fun _ j _ => Fin.elim0 j) (by simpa using hA) (by simpa using hB)
  unfold Sentence.Realize Formula.Realize ProductRealizes at *
  rwa [show (default : Empty→Product A)=Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0→Product A)=Fin.elim0 from Subsingleton.elim _ _,
    show (default : Empty→Product B)=Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0→Product B)=Fin.elim0 from Subsingleton.elim _ _]

theorem product_graph_finiteHamming (K : Type w) [AddCommGroup K] :
    ProductGraph (fun _ : Fin d => K)=finiteHamming K d := by
  apply SimpleGraph.ext
  rfl

def dimensionLimitTheory (d : ℕ) : Language.graph.Theory :=
  @completeTheory Language.graph _ (ProductGraph (fun _ : Fin d => ℤ)).structure

theorem dimensionLimit_complete (d : ℕ) : (dimensionLimitTheory d).IsComplete := by
  let _ : Language.graph.Structure (Fin d→ℤ) := (ProductGraph (fun _ : Fin d => ℤ)).structure
  exact completeTheory.isComplete _ _

/-- For each fixed dimension and each sentence, the truth value is
eventually constant as the alphabet size tends to infinity. -/
theorem fixed_d_limit (d : ℕ) (φ : Language.graph.Sentence) :
    ∃ N : ℕ, ∀ q ≥ N,
      @Sentence.Realize Language.graph _ (finiteHamming (ZMod q) d).structure φ ↔
        @Sentence.Realize Language.graph _ (ProductGraph (fun _ : Fin d => ℤ)).structure φ := by
  refine ⟨qRank φ+2,fun q hq => ?_⟩
  have : NeZero q := ⟨by omega⟩
  rw [← product_graph_finiteHamming]
  apply product_sentence_equiv
  · apply alphabetEnough_finite
    rw [ZMod.card q]
    omega
  · exact alphabetEnough_infinite (fun _ => inferInstance) _

/-- Every product of d infinite alphabets is a model of the limit
theory, regardless of their relative cardinalities. -/
theorem dimension_product_theory (hA : ∀ i, Infinite (A i)) :
    @completeTheory Language.graph _ (ProductGraph A).structure=dimensionLimitTheory d := by
  ext φ
  exact product_sentence_equiv φ (alphabetEnough_infinite hA _) (alphabetEnough_infinite (fun _ => inferInstance) _)

#print axioms product_realize_pattern
#print axioms fixed_d_limit
#print axioms dimension_product_theory
end
end HammingLimit
