import FixedDimensionClassification
import SimultaneousTypes
import Mathlib.Data.Finsupp.Encodable

/-!
The fixed-dimension theory is omega-stable.  One-type codes record,
in each of the d coordinates, either one of the countably many named
values or the single option of a fresh value.
-/
namespace HammingLimit
open Set Function FirstOrder FirstOrder.Language
open scoped Classical
noncomputable section
universe u v w
variable {d : ℕ} {A : Fin d→Type u}

def productPerm (σ : ∀ i, Equiv.Perm (A i)) : Product A ≃ Product A where
  toFun x i := σ i (x i)
  invFun x i := (σ i).symm (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem productPerm_adj (σ : ∀ i, Equiv.Perm (A i)) (x y : Product A) :
    (ProductGraph A).Adj x y ↔ (ProductGraph A).Adj (productPerm σ x) (productPerm σ y) := by
  rw [product_adj_iff,product_adj_iff]
  constructor
  · rintro ⟨i,hi,hj⟩
    exact ⟨i,fun he => hi ((σ i).injective he),fun j hj' => congrArg (σ j) (hj j hj')⟩
  · rintro ⟨i,hi,hj⟩
    exact ⟨i,fun he => hi (congrArg (σ i) he),fun j hj' => (σ j).injective (hj j hj')⟩

def productPermFOEquiv (σ : ∀ i, Equiv.Perm (A i)) :
    @Language.Equiv Language.graph (Product A) (Product A)
      (ProductGraph A).structure (ProductGraph A).structure :=
  graphFOEquiv _ _ (productPerm σ) (productPerm_adj σ)

def productProfile {ι : Type*} (a : ι→Product A) (x : Product A) :
    Set (Language.graph.Formula (ι ⊕ Unit)) :=
  {φ | @Formula.Realize Language.graph _ (ProductGraph A).structure _
    φ (Sum.elim a (fun _ => x))}

def productTypeCode {ι : Type*} (a : ι→Product A) (x : Product A) :
    ∀ i : Fin d, Option (Set.range (fun j => a j i)) :=
  fun i => if h : x i∈Set.range (fun j => a j i) then some ⟨x i,h⟩ else none

theorem productTypeCode_determines_profile {ι : Type*} (a : ι→Product A)
    {x y : Product A} (h : productTypeCode a x=productTypeCode a y) :
    productProfile a x=productProfile a y := by
  have hval (i : Fin d) (j : ι) : x i=a j i ↔ y i=a j i := by
    have he := congrFun h i
    unfold productTypeCode at he
    constructor
    · intro hx
      have hx' : x i∈Set.range (fun j => a j i) := ⟨j,hx.symm⟩
      by_cases hy : y i∈Set.range (fun j => a j i)
      · rw [dite_eq_left hx',dite_eq_left hy] at he
        exact (congrArg Subtype.val (Option.some.inj he)).symm.trans hx
      · simp [hx',hy] at he
    · intro hy
      have hy' : y i∈Set.range (fun j => a j i) := ⟨j,hy.symm⟩
      by_cases hx : x i∈Set.range (fun j => a j i)
      · rw [dite_eq_left hx,dite_eq_left hy'] at he
        exact (congrArg Subtype.val (Option.some.inj he)).trans hy
      · simp [hx,hy'] at he
  let σ (i : Fin d) := Equiv.swap (x i) (y i)
  let _ : Language.graph.Structure (Product A) := (ProductGraph A).structure
  let E := productPermFOEquiv σ
  have hEx : E x=y := by
    funext i
    exact Equiv.swap_apply_left _ _
  have hEa (j : ι) : E (a j)=a j := by
    funext i
    change Equiv.swap (x i) (y i) (a j i)=a j i
    by_cases hx : x i=a j i
    · rw [hx,(hval i j).mp hx,Equiv.swap_self]
      rfl
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm (fun hy => hx ((hval i j).mpr hy)))
  ext φ
  change φ.Realize (Sum.elim a (fun _ => x)) ↔ φ.Realize (Sum.elim a (fun _ => y))
  have he := StrongHomClass.realize_formula E φ (v:=Sum.elim a (fun _ : Unit => x))
  have hEq : (E : Product A→Product A) ∘ Sum.elim a (fun _ : Unit => x) =
    Sum.elim a (fun _ : Unit => y) := by
    funext i
    cases i with
    | inl j => exact hEa j
    | inr j => exact hEx
  exact he.symm.trans (by rw [hEq])

theorem countable_product_profiles {ι : Type*} [Countable ι] (a : ι→Product A) :
    (Set.range (productProfile a)).Countable := by
  let _ (i : Fin d) : Countable (Set.range (fun j => a j i)) := (Set.countable_range _).to_subtype
  have : Countable (∀ i : Fin d, Option (Set.range (fun j => a j i))) := inferInstance
  let g (p : Set.range (productTypeCode a)) :=
    productProfile a (Classical.choose p.2)
  have hg : Set.range (productProfile a) ⊆ Set.range g := by
    rintro p ⟨x,rfl⟩
    let px : Set.range (productTypeCode a) := ⟨productTypeCode a x,⟨x,rfl⟩⟩
    exact ⟨px,productTypeCode_determines_profile a (Classical.choose_spec px.2)⟩
  exact (Set.countable_range g).mono hg

/-- Actual complete one-types, not just types already realized in a
given model. Simultaneous realization is supplied by compactness. -/
theorem fixed_d_omega_stable (d : ℕ)
    (M : Type u) [Language.graph.Structure M] [M ⊨ dimensionLimitTheory d]
    [Nonempty M] {ι : Type v} [Countable ι] (a : ι→M) :
    let _ : (constantsOn ι).Structure M := constantsOn.structure a
    Countable ((Language.graph[[ι]].completeTheory M).CompleteType Unit) := by
  let _ : (constantsOn ι).Structure M := constantsOn.structure a
  let T := Language.graph[[ι]].completeTheory M
  change Countable (T.CompleteType Unit)
  have hT : T.IsComplete := completeTheory.isComplete _ _
  obtain ⟨N,hsurj⟩ := simultaneous_type_realization hT
  let _ : Language.graph.Structure N := (Language.graph.lhomWithConstants ι).reduct N
  have hN : N ⊨ dimensionLimitTheory d := by
    constructor
    intro φ hφ
    apply (LHom.realize_onSentence N (Language.graph.lhomWithConstants ι) φ).mp
    apply N.is_model.realize_of_mem
    change M ⊨ (Language.graph.lhomWithConstants ι).onSentence φ
    exact (LHom.realize_onSentence M (Language.graph.lhomWithConstants ι) φ).mpr
      (Theory.realize_sentence_of_mem _ hφ)
  obtain ⟨A,_,⟨E⟩⟩ := (fixed_d_model_classification d N).mp hN
  let _ : Language.graph.Structure (Product A) := (ProductGraph A).structure
  let b (i : ι) : Product A := E (Language.graph.con i : N)
  have hcount := countable_product_profiles b
  let _ : Countable (Set.range (productProfile b)) := hcount.to_subtype
  let f (p : T.CompleteType Unit) : Set.range (productProfile b) :=
    ⟨productProfile b (E (Classical.choose (hsurj p))),⟨_,rfl⟩⟩
  refine Function.Injective.countable (f:=f) ?_
  intro p p' he
  have hp : T.typeOf (fun _ : Unit => Classical.choose (hsurj p))=p :=
    Classical.choose_spec (hsurj p)
  have hp' : T.typeOf (fun _ : Unit => Classical.choose (hsurj p'))=p' :=
    Classical.choose_spec (hsurj p')
  have hprof := congrArg Subtype.val he
  apply SetLike.ext
  intro φ
  rw [← hp,← hp',Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
  let ψ : Language.graph.Formula (ι ⊕ Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm φ)
  have hpv (z : N) : ψ.Realize (fun i => Sum.elim (fun i => (Language.graph.con i : N)) (fun _ => z) i) ↔
      (Formula.equivSentence.symm φ).Realize (fun _ : Unit => z) := by
    exact BoundedFormula.realize_constantsVarsEquiv
  have hev (z : N) :
      ψ.Realize (Sum.elim b (fun _ : Unit => E z)) ↔
        (Formula.equivSentence.symm φ).Realize (fun _ : Unit => z) := by
    refine _root_.trans ?_ (hpv z)
    have he := StrongHomClass.realize_formula E ψ
      (v := Sum.elim (fun i => (Language.graph.con i : N)) (fun _ : Unit => z))
    have hEq : (E : N→Product A) ∘
      Sum.elim (fun i => (Language.graph.con i : N)) (fun _ : Unit => z) =
      Sum.elim b (fun _ : Unit => E z) := by funext i; cases i <;> rfl
    rwa [hEq] at he
  rw [← hev,← hev]
  change ψ ∈ productProfile b (E (Classical.choose (hsurj p))) ↔
    ψ ∈ productProfile b (E (Classical.choose (hsurj p')))
  exact Iff.of_eq (congrArg (fun S : Set (Language.graph.Formula (ι ⊕ Unit)) => ψ∈S) hprof)

#print axioms fixed_d_omega_stable
end
end HammingLimit
