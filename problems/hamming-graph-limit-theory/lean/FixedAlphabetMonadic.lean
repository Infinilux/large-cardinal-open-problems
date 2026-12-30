import FixedAlphabetLimit

/-!
# Fixed-q infinite-direction Hamming graph: monadic independence

This file proves the failure of monadic dependence in the fixed-alphabet
regime of the paper. It explicitly supplies a single unary predicate in
a first-order expansion of the canonical model and an actual formula
with the independence property. It does not assert a Morley-rank or
stability classification.
-/
namespace HammingLimit
open Set Finsupp FirstOrder FirstOrder.Language Function
open scoped Classical
noncomputable section
universe w
variable {K : Type w} [AddCommGroup K]

abbrev StandardVertex (K : Type w) [AddCommGroup K] := Vertex K standardInfiniteFrame

def zeroVertex : StandardVertex K := ⟨(),0,by simp⟩

def basisVertex (d : ℕ) (k : K) : StandardVertex K := ⟨(),Finsupp.single d k,by simp⟩

def cornerVertex (k : K) (i j : ℕ) : StandardVertex K :=
  ⟨(),Finsupp.single (2*i) k + Finsupp.single (2*j+1) k,by simp⟩

def rowVertex (k : K) (i : ℕ) : StandardVertex K := basisVertex (2*i) k
def colVertex (k : K) (j : ℕ) : StandardVertex K := basisVertex (2*j+1) k

theorem basisVertex_coord (d : ℕ) (k : K) :
    (basisVertex d k).coord=Finsupp.single d k := rfl

theorem row_col_dist (k : K) (hk : k≠0) (i j : ℕ) :
    ((rowVertex k i).coord-(colVertex k j).coord).support = {2*i,2*j+1} := by
  ext d
  change d∈(Finsupp.single (2*i) k-Finsupp.single (2*j+1) k).support ↔ d∈({2*i,2*j+1}:Finset ℕ)
  rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finset.mem_insert,Finset.mem_singleton]
  by_cases h₁ : d=2*i
  · subst d
    rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by omega : 2*i ≠ 2*j+1),sub_zero]
    exact ⟨fun _ => Or.inl rfl,fun _ => hk⟩
  · by_cases h₂ : d=2*j+1
    · subst d
      rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne h₁,zero_sub]
      exact ⟨fun _ => Or.inr rfl,fun _ => neg_ne_zero.mpr hk⟩
    · simp [Finsupp.single_eq_of_ne h₁,Finsupp.single_eq_of_ne h₂,h₁,h₂]

theorem rowVertex_injective (k : K) (hk : k≠0) : Function.Injective (rowVertex k) := by
  intro i j h
  have h' := congrArg (fun x : StandardVertex K => x.coord (2*i)) h
  change Finsupp.single (2*i) k (2*i) = Finsupp.single (2*j) k (2*i) at h'
  by_contra! hn
  rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by omega : 2*i ≠ 2*j)] at h'
  exact hk h'

theorem corner_injective (k : K) (hk : k≠0) :
    Function.Injective (fun p : ℕ×ℕ => cornerVertex k p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have hi : i=i' := by
    by_contra! hne
    have he := congrArg (fun x : StandardVertex K => x.coord (2*i)) h
    change (Finsupp.single (2*i) k + Finsupp.single (2*j+1) k) (2*i) =
      (Finsupp.single (2*i') k + Finsupp.single (2*j'+1) k) (2*i) at he
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega : 2*i≠2*j+1),
      Finsupp.single_eq_of_ne (by omega : 2*i≠2*i'),
      Finsupp.single_eq_of_ne (by omega : 2*i≠2*j'+1),add_zero] at he
    exact hk he
  have hj : j=j' := by
    by_contra! hne
    have he := congrArg (fun x : StandardVertex K => x.coord (2*j+1)) h
    change (Finsupp.single (2*i) k + Finsupp.single (2*j+1) k) (2*j+1) =
      (Finsupp.single (2*i') k + Finsupp.single (2*j'+1) k) (2*j+1) at he
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega : 2*j+1≠2*i),
      Finsupp.single_eq_of_ne (by omega : 2*j+1≠2*i'),
      Finsupp.single_eq_of_ne (by omega : 2*j+1≠2*j'+1),add_zero,zero_add] at he
    exact hk he
  exact Prod.ext hi hj

theorem corner_ne_zero (k : K) (hk : k≠0) (i j : ℕ) :
    cornerVertex k i j ≠ zeroVertex := by
  intro h
  have he := congrArg (fun x : StandardVertex K => x.coord (2*i)) h
  change (Finsupp.single (2*i) k + Finsupp.single (2*j+1) k) (2*i) = 0 at he
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by omega : 2*i≠2*j+1),add_zero] at he
  exact hk he

theorem corner_adj_rows_cols (k : K) (hk : k≠0) (i j : ℕ) :
    (hammingGraph K standardInfiniteFrame).Adj (rowVertex k i) (cornerVertex k i j) ∧
    (hammingGraph K standardInfiniteFrame).Adj (colVertex k j) (cornerVertex k i j) := by
  constructor
  · refine ⟨rfl,?_⟩
    change (Finsupp.single (2*i) k -(Finsupp.single (2*i) k+Finsupp.single (2*j+1) k)).support.card=1
    have he : Finsupp.single (2*i) k -(Finsupp.single (2*i) k+Finsupp.single (2*j+1) k) =
      -Finsupp.single (2*j+1) k := by abel
    rw [he,Finsupp.support_neg,Finsupp.support_single _ hk]
    simp
  · refine ⟨rfl,?_⟩
    change (Finsupp.single (2*j+1) k -(Finsupp.single (2*i) k+Finsupp.single (2*j+1) k)).support.card=1
    have he : Finsupp.single (2*j+1) k -(Finsupp.single (2*i) k+Finsupp.single (2*j+1) k) =
      -Finsupp.single (2*i) k := by abel
    rw [he,Finsupp.support_neg,Finsupp.support_single _ hk]
    simp

/-- The row and column neighbours have no further common neighbour
other than the root and their unique corner. -/
theorem common_neighbor_zero_or_corner (k : K) (hk : k≠0) (i j : ℕ) (x : StandardVertex K)
    (ha : (hammingGraph K standardInfiniteFrame).Adj (rowVertex k i) x)
    (hb : (hammingGraph K standardInfiniteFrame).Adj (colVertex k j) x) :
    x=zeroVertex ∨ x=cornerVertex k i j := by
  let A := (rowVertex k i).coord
  let B := (colVertex k j).coord
  have ha' : (A-x.coord).support.card = 1 := ha.2
  have hb' : (B-x.coord).support.card = 1 := hb.2
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp ha'
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hb'
  have hsub : (A-B).support ⊆ (A-x.coord).support ∪ (B-x.coord).support := by
    have heq : A-B=(A-x.coord)-(B-x.coord) := by abel
    rw [heq]
    exact Finsupp.support_sub
  have hAB : (A-B).support = {2*i,2*j+1} := row_col_dist k hk i j
  rw [hAB,hd,he] at hsub
  have hrow : 2*i=d ∨ 2*i=e := by
    simpa using hsub (show 2*i∈({2*i,2*j+1}:Finset ℕ) from by simp)
  have hcol : 2*j+1=d ∨ 2*j+1=e := by
    simpa using hsub (show 2*j+1∈({2*i,2*j+1}:Finset ℕ) from by simp)
  have hA (t : ℕ) (ht : t≠d) : x.coord t=A t := by
    have hzero : (A-x.coord) t = 0 := Finsupp.notMem_support_iff.mp (by rw [hd]; simpa using ht)
    exact (sub_eq_zero.mp hzero).symm
  have hB (t : ℕ) (ht : t≠e) : x.coord t=B t := by
    have hzero : (B-x.coord) t = 0 := Finsupp.notMem_support_iff.mp (by rw [he]; simpa using ht)
    exact (sub_eq_zero.mp hzero).symm
  rcases hrow with hrow|hrow
  · have hcol' : 2*j+1=e := hcol.resolve_left (by omega)
    left
    refine Vertex.ext' (Subsingleton.elim _ _) ?_
    apply Finsupp.ext
    intro t
    change x.coord t=0
    by_cases ht : t=2*i
    · subst t
      rw [hB _ (by omega)]
      exact Finsupp.single_eq_of_ne (by omega : 2*i ≠ 2*j+1)
    · rw [hA _ (fun he => ht (he.trans hrow.symm))]
      exact Finsupp.single_eq_of_ne ht
  · have hcol' : 2*j+1=d := hcol.resolve_right (by omega)
    right
    refine Vertex.ext' (Subsingleton.elim _ _) ?_
    apply Finsupp.ext
    intro t
    change x.coord t=(Finsupp.single (2*i) k+Finsupp.single (2*j+1) k) t
    by_cases ht : t=2*j+1
    · subst t
      rw [hB _ (by omega),Finsupp.add_apply,Finsupp.single_eq_of_ne (by omega : 2*j+1≠2*i),zero_add]
      rfl
    · rw [hA _ (fun he => ht (he.trans hcol'.symm)),Finsupp.add_apply,Finsupp.single_eq_of_ne ht,add_zero]
      rfl

/-- One unary set encodes an arbitrary binary relation on the selected
rows and columns. The root is never included. -/
def cornerPredicate (k : K) (R : ℕ → ℕ → Prop) : Set (StandardVertex K) :=
  {x | ∃ i j, R i j ∧ x=cornerVertex k i j}

theorem cornerPredicate_defines (k : K) (hk : k≠0) (R : ℕ → ℕ → Prop) (i j : ℕ) :
    (∃ z∈cornerPredicate k R, (hammingGraph K standardInfiniteFrame).Adj (rowVertex k i) z ∧
      (hammingGraph K standardInfiniteFrame).Adj (colVertex k j) z) ↔ R i j := by
  constructor
  · rintro ⟨z,⟨i',j',hR,he⟩,ha,hb⟩
    rcases common_neighbor_zero_or_corner k hk i j z ha hb with hz|hz
    · exact False.elim (corner_ne_zero k hk i' j' (he.symm.trans hz))
    · have hp : (i',j')=(i,j) := corner_injective k hk (he.symm.trans hz)
      have hi : i'=i := congrArg Prod.fst hp
      have hj : j'=j := congrArg Prod.snd hp
      exact hi ▸ hj ▸ hR
  · intro hR
    exact ⟨cornerVertex k i j,⟨i,j,hR,rfl⟩,corner_adj_rows_cols k hk i j⟩

/-- A graph language expanded by the single unary predicate P. -/
inductive UnaryGraphRel : ℕ → Type
  | adj : UnaryGraphRel 2
  | pred : UnaryGraphRel 1

def unaryGraphLanguage : Language := ⟨fun _ => Empty,UnaryGraphRel⟩

@[instance_reducible] def unaryGraphStructure (P : Set (StandardVertex K)) :
    unaryGraphLanguage.Structure (StandardVertex K) where
  funMap f := Empty.elim f
  RelMap
    | .adj, a => (hammingGraph K standardInfiniteFrame).Adj (a 0) (a 1)
    | .pred, a => a 0∈P

/-- The exact FO formula ∃z (P(z) and E(a,z) and E(b,z)). -/
def monadicIPFormula : unaryGraphLanguage.BoundedFormula Empty 2 :=
  ((BoundedFormula.rel (L := unaryGraphLanguage) UnaryGraphRel.pred ![.var (.inr (2:Fin 3))]) ⊓
    ((BoundedFormula.rel (L := unaryGraphLanguage) UnaryGraphRel.adj ![.var (.inr (0:Fin 3)),.var (.inr (2:Fin 3))]) ⊓
      (BoundedFormula.rel (L := unaryGraphLanguage) UnaryGraphRel.adj ![.var (.inr (1:Fin 3)),.var (.inr (2:Fin 3))]))).ex

theorem monadicIPFormula_realize (P : Set (StandardVertex K)) (a b : StandardVertex K) :
    @BoundedFormula.Realize unaryGraphLanguage _ (unaryGraphStructure P) Empty 2
      monadicIPFormula Empty.elim ![a,b] ↔
      ∃ z∈P, (hammingGraph K standardInfiniteFrame).Adj a z ∧
        (hammingGraph K standardInfiniteFrame).Adj b z := by
  let _ : unaryGraphLanguage.Structure (StandardVertex K) := unaryGraphStructure P
  rw [monadicIPFormula,BoundedFormula.realize_ex]
  simp only [BoundedFormula.realize_inf,BoundedFormula.Realize]
  rfl

/-- A single unary expansion with a single FO formula shatters every
finite collection of row vertices. In fact it realizes the trace of
every finite subset on the whole infinite row sequence. -/
theorem monadic_independence [Nontrivial K] :
    ∃ P : Set (StandardVertex K), ∃ a : ℕ → StandardVertex K, Function.Injective a ∧
      ∀ s : Finset ℕ, ∃ b : StandardVertex K, ∀ i : ℕ,
        (@BoundedFormula.Realize unaryGraphLanguage _ (unaryGraphStructure P) Empty 2
          monadicIPFormula Empty.elim ![a i,b] ↔ i∈s) := by
  obtain ⟨k,hk⟩ := exists_ne (0:K)
  let R (i j : ℕ) : Prop := ∃ s : Finset ℕ, Encodable.decode (α := Finset ℕ) j = some s ∧ i∈s
  refine ⟨cornerPredicate k R,rowVertex k,rowVertex_injective k hk,?_⟩
  intro s
  refine ⟨colVertex k (Encodable.encode s),fun i => ?_⟩
  rw [monadicIPFormula_realize,cornerPredicate_defines k hk R]
  simp [R]

theorem fixed_q_monadic_not_dependent (q : ℕ) [Fact (1<q)] :
    ∃ P : Set (StandardVertex (ZMod q)), ∃ a : ℕ → StandardVertex (ZMod q), Function.Injective a ∧
      ∀ s : Finset ℕ, ∃ b : StandardVertex (ZMod q), ∀ i : ℕ,
        (@BoundedFormula.Realize unaryGraphLanguage _ (unaryGraphStructure P) Empty 2
          monadicIPFormula Empty.elim ![a i,b] ↔ i∈s) :=
  monadic_independence

#print axioms common_neighbor_zero_or_corner
#print axioms cornerPredicate_defines
#print axioms fixed_q_monadic_not_dependent
end
end HammingLimit
