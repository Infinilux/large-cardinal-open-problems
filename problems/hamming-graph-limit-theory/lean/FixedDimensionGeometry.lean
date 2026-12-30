import FixedDimensionStability
import FixedAlphabetMorleyLower

/-! Actual bounded path distances and coordinate-fiber definability
for dependent-alphabet finite products. -/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u
variable {d : ℕ} {A : Fin d→Type u}

def productDistance (x y : Product A) : ℕ := (unequal x y).card

theorem productDistance_symm (x y : Product A) : productDistance x y=productDistance y x := by
  unfold productDistance
  congr 1
  ext i
  simp [ne_comm]

theorem productDistance_zero (x y : Product A) : productDistance x y=0 ↔ x=y := by
  constructor
  · intro h
    funext i
    by_contra hn
    have hi := mem_unequal.mpr hn
    rw [show unequal x y=∅ from Finset.card_eq_zero.mp h] at hi
    exact Finset.notMem_empty _ hi
  · rintro rfl
    change (unequal x x).card=0
    exact Finset.card_eq_zero.mpr (by ext i; simp)

theorem productDistance_triangle (x y z : Product A) :
    productDistance x z ≤ productDistance x y+productDistance y z := by
  have hs : unequal x z⊆unequal x y∪unequal y z := by
    intro i hi
    rw [Finset.mem_union,mem_unequal,mem_unequal]
    by_contra! h
    exact (mem_unequal.mp hi) (h.1.trans h.2)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem productDistance_le (x y : Product A) : productDistance x y≤d := by
  simpa [productDistance] using Finset.card_le_univ (unequal x y)

theorem update_adj (x : Product A) (i : Fin d) (v : A i) (h : x i≠v) :
    (ProductGraph A).Adj x (Function.update x i v) :=
  (product_adj_iff _ _).mpr ⟨i,by simpa using h,fun j hj => (Function.update_of_ne hj v x).symm⟩

theorem update_unequal (x y : Product A) (i : Fin d) :
    unequal (Function.update x i (y i)) y=(unequal x y).erase i := by
  ext j
  rw [Finset.mem_erase,mem_unequal,mem_unequal]
  by_cases h : j=i
  · subst j
    simp
  · rw [Function.update_of_ne h]
    simp [h]

theorem product_graphClose_iff (r : ℕ) (x y : Product A) :
    graphClose (ProductGraph A) r x y ↔ productDistance x y≤r := by
  induction r generalizing x y with
  | zero =>
    change x=y ↔ productDistance x y≤0
    rw [Nat.le_zero,productDistance_zero]
  | succ r ih =>
    change (graphClose (ProductGraph A) r x y ∨
      ∃ z, (ProductGraph A).Adj x z ∧ graphClose (ProductGraph A) r z y) ↔ _
    constructor
    · rintro (h|⟨z,hz,hzy⟩)
      · exact (ih x y).mp h |>.trans (Nat.le_succ _)
      · have h₁ : productDistance x z=1 := hz
        have h₂ := (ih z y).mp hzy
        have h₃ := productDistance_triangle x z y
        omega
    · intro h
      by_cases hle : productDistance x y≤r
      · exact Or.inl ((ih x y).mpr hle)
      · have hp : 0<productDistance x y := by omega
        obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
        let z := Function.update x i (y i)
        refine Or.inr ⟨z,update_adj x i (y i) (mem_unequal.mp hi),(ih z y).mpr ?_⟩
        change (unequal z y).card≤r
        rw [update_unequal,Finset.card_erase_of_mem hi]
        change (unequal x y).card≤r+1 at h
        omega

theorem product_graphDistEq_iff (r : ℕ) (x y : Product A) :
    graphDistEq (ProductGraph A) r x y ↔ productDistance x y=r := by
  change (graphClose (ProductGraph A) r x y ∧
    ∀ s<r, ¬graphClose (ProductGraph A) s x y) ↔ _
  simp only [product_graphClose_iff]
  constructor
  · rintro ⟨hr,hs⟩
    by_contra hn
    exact hs (productDistance x y) (by omega) le_rfl
  · intro he
    exact ⟨he.le,fun _ hs hle => by omega⟩

/-- Comparing distances to two points that differ only in coordinate i
tests whether x has the first point's value in that coordinate. -/
theorem distance_compare_update (b x : Product A) (i : Fin d) (v w : A i) (hvw : v≠w) :
    productDistance x (Function.update b i v) < productDistance x (Function.update b i w) ↔
      x i=v := by
  let S := (unequal x b).erase i
  have hs (k : A i) :
      unequal x (Function.update b i k) = if x i=k then S else insert i S := by
    ext j
    rw [mem_unequal]
    by_cases hj : j=i
    · subst j
      by_cases hk : x i=k <;> simp [Function.update_self,hk,S]
    · rw [Function.update_of_ne hj]
      by_cases hk : x i=k <;> simp [hk,S,hj,mem_unequal]
  have hiS : i∉S := Finset.notMem_erase _ _
  unfold productDistance
  rw [hs v,hs w]
  by_cases hv : x i=v
  · have hw : x i≠w := fun h => hvw (hv.symm.trans h)
    rw [ite_eq_left hv,ite_eq_right hw,Finset.card_insert_of_notMem hiS]
    exact iff_of_true (by omega) hv
  · rw [ite_eq_right hv,Finset.card_insert_of_notMem hiS]
    by_cases hw : x i=w
    · rw [ite_eq_left hw]
      exact iff_of_false (by omega) hv
    · rw [ite_eq_right hw,Finset.card_insert_of_notMem hiS]
      exact iff_of_false (by omega) hv

def productUnaryDef (X : Set (Product A)) : Prop :=
  @ModelUnaryDef (Product A) (ProductGraph A).structure X

/-- Coordinate fibers are first-order definable using two parameters
and the finite list of possible path distances. -/
theorem coordinateFiber_definable (hA : ∀ i, Infinite (A i)) (i : Fin d) (v : A i) :
    productUnaryDef {x | x i=v} := by
  let _ (j : Fin d) : Infinite (A j) := hA j
  let b : Product A := fun j => Classical.choice (inferInstance : Nonempty (A j))
  obtain ⟨w,hw⟩ := exists_ne v
  let y := Function.update b i v
  let z := Function.update b i w
  let ψ : GFormula 3 := exFin (fun r : Fin (d+1) =>
    distanceForm r.val (2:Fin 3) 0 ⊓ distanceForm (r.val+1) (2:Fin 3) 1)
  let f : Empty ⊕ Fin 3 → Product A ⊕ Unit :=
    Sum.elim Empty.elim ![Sum.inl y,Sum.inl z,Sum.inr ()]
  let _ : Language.graph.Structure (Product A) := (ProductGraph A).structure
  refine ⟨ψ.toFormula.relabel f,fun x => ?_⟩
  rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he₀ : (Sum.elim id (fun _ : Unit => x) ∘ f) ∘ Sum.inl = Empty.elim := Subsingleton.elim _ _
  have he₁ : (Sum.elim id (fun _ : Unit => x) ∘ f) ∘ Sum.inr = ![y,z,x] := by
    funext j; fin_cases j <;> rfl
  rw [he₀,he₁]
  change x i=v ↔ sat (ProductGraph A) ψ ![y,z,x]
  simp only [ψ,sat_exFin,sat_and,sat_distanceForm]
  change x i=v ↔ ∃ r : Fin (d+1), graphDistEq (ProductGraph A) r.val x y ∧
    graphDistEq (ProductGraph A) (r.val+1) x z
  rw [← distance_compare_update b x i v w (Ne.symm hw)]
  change productDistance x y < productDistance x z ↔ _
  simp only [product_graphDistEq_iff]
  constructor
  · intro hl
    obtain hc : x i=v := (distance_compare_update b x i v w (Ne.symm hw)).mp hl
    have hc' : x i≠w := fun he => hw (he.symm.trans hc)
    let r : Fin (d+1) := ⟨productDistance x y,Nat.lt_succ_of_le (productDistance_le x y)⟩
    refine ⟨r,rfl,?_⟩
    have hdiff : unequal x z = insert i (unequal x y) := by
      ext j
      rw [mem_unequal,Finset.mem_insert,mem_unequal]
      by_cases hj : j=i
      · subst j
        simp [y,z,hc,Ne.symm hw]
      · change x j ≠ Function.update b i w j ↔ j=i ∨ x j ≠ Function.update b i v j
        rw [Function.update_of_ne hj,Function.update_of_ne hj]
        simp [hj]
    have hi : i∉unequal x y := by simp [y,hc]
    change (unequal x z).card=(unequal x y).card+1
    rw [hdiff,Finset.card_insert_of_notMem hi]
  · rintro ⟨r,hy,hz⟩
    omega

#print axioms product_graphDistEq_iff
#print axioms coordinateFiber_definable
end
end HammingLimit
