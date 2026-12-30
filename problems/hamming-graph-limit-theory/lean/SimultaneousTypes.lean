import Mathlib.ModelTheory.Types

/-! General compactness lemma: every complete theory of a nonempty
structure has a model simultaneously realizing every complete one-type. -/
open Set FirstOrder FirstOrder.Language Function
open scoped Classical
noncomputable section
universe u v w
namespace HammingLimit
variable {L : Language.{u,v}} {T : L.Theory}

theorem finite_type_realized (hT : T.IsComplete) (M : Type w)
    [L.Structure M] [Nonempty M] [M ⊨ T]
    (p : T.CompleteType Unit) (S : Finset L[[Unit]].Sentence)
    (hS : (S : Set L[[Unit]].Sentence) ⊆ p) :
    ∃ z : Unit→M, ∀ φ ∈ S, (Formula.equivSentence.symm φ).Realize z := by
  let θ := S.toList.foldr (· ⊓ ·) ⊤
  have hθ : θ∈p := p.toList_foldr_inf_mem.mpr hS
  obtain ⟨N,z,hz⟩ := Theory.exists_modelType_is_realized_in T p
  have hreal : (Formula.equivSentence.symm θ).Realize z :=
    Theory.CompleteType.mem_typeOf.mp (hz.symm ▸ hθ)
  let χ := (Formula.equivSentence.symm θ).exClosure
  have hχ : N ⊨ χ := by
    refine (Formula.exists_realize_equivSentence_iff_realize_exClosure
      (M:=N) (φ:=Formula.equivSentence.symm θ)).mp ⟨z,?_⟩
    rw [Equiv.apply_symm_apply]
    exact (Formula.realize_equivSentence_symm N θ z).mp hreal
  have hχ' : M ⊨ χ := (hT.realize_sentence_iff χ M).mpr
    ((hT.realize_sentence_iff χ N).mp hχ)
  obtain ⟨z,hz⟩ := (Formula.exists_realize_equivSentence_iff_realize_exClosure
    (M:=M) (φ:=Formula.equivSentence.symm θ)).mpr hχ'
  let _ : (constantsOn Unit).Structure M := constantsOn.structure z
  have hθ' : M ⊨ θ := by simpa only [Equiv.apply_symm_apply] using hz
  have hp : θ∈T.typeOf z := Theory.CompleteType.mem_typeOf.mpr
    ((Formula.realize_equivSentence_symm M θ z).mpr hθ')
  refine ⟨z,fun φ hφ => (Theory.CompleteType.mem_typeOf (T:=T) (v:=z) (φ:=φ)).mp ?_⟩
  exact (T.typeOf z).toList_foldr_inf_mem.mp hp hφ

def liftedTypeSentence (p : T.CompleteType Unit) (φ : L[[Unit]].Sentence) :
    L[[T.CompleteType Unit]].Sentence :=
  Formula.equivSentence ((Formula.equivSentence.symm φ).relabel (fun _ : Unit => p))

def allTypesTheory (T : L.Theory) : L[[T.CompleteType Unit]].Theory :=
  (L.lhomWithConstants (T.CompleteType Unit)).onTheory T ∪
    {ψ | ∃ p : T.CompleteType Unit, ∃ φ ∈ p, liftedTypeSentence p φ=ψ}

/-- Compactness applies to the whole family of types at once,
because every finite conjunction within one type is realized in
each model of the complete base theory. -/
theorem allTypes_satisfiable (hT : T.IsComplete) : (allTypesTheory T).IsSatisfiable := by
  have hM := hT.1
  let M := hM.some
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro S hS
  let chooseFormula (p : T.CompleteType Unit) (ψ : L[[T.CompleteType Unit]].Sentence) :
      L[[Unit]].Sentence :=
    if h : ∃ φ∈p, liftedTypeSentence p φ=ψ then Classical.choose h else ⊤
  have hchoose (p : T.CompleteType Unit) (ψ : L[[T.CompleteType Unit]].Sentence) :
      chooseFormula p ψ∈p := by
    by_cases h : ∃ φ∈p, liftedTypeSentence p φ=ψ
    · simpa [chooseFormula,h] using (Classical.choose_spec h).1
    · simp [chooseFormula,h]
      exact p.isMaximal.mem_of_models (fun _ _ _ a => a)
  let S' (p : T.CompleteType Unit) := S.image (chooseFormula p)
  have hS' (p : T.CompleteType Unit) : (S' p : Set L[[Unit]].Sentence) ⊆ p := by
    intro φ hφ
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hφ
    exact hchoose p ψ
  choose z hz using fun p => finite_type_realized hT M p (S' p) (hS' p)
  let b (p : T.CompleteType Unit) : M := z p ()
  let _ : (constantsOn (T.CompleteType Unit)).Structure M := constantsOn.structure b
  have hmod : M ⊨ (S : L[[T.CompleteType Unit]].Theory) := by
    constructor
    intro ψ hψ
    rcases hS hψ with hbase|⟨p,φ,hφ,he⟩
    · have hmod' : M ⊨ (L.lhomWithConstants (T.CompleteType Unit)).onTheory T :=
        (LHom.onTheory_model _ _).2 inferInstance
      exact hmod'.realize_of_mem _ hbase
    · have h : ∃ θ∈p, liftedTypeSentence p θ=ψ := ⟨φ,hφ,he⟩
      have he' : liftedTypeSentence p (chooseFormula p ψ)=ψ := by
        simpa [chooseFormula,h] using (Classical.choose_spec h).2
      have hz' := hz p (chooseFormula p ψ) (Finset.mem_image.mpr ⟨ψ,hψ,rfl⟩)
      rw [← he']
      apply (Formula.realize_equivSentence_symm M _ b).mp
      rw [liftedTypeSentence,Equiv.symm_apply_apply,Formula.realize_relabel]
      have heb : b ∘ (fun _ : Unit => p)=z p := by funext i; cases i; rfl
      rwa [heb]
  exact Theory.Model.isSatisfiable M

theorem simultaneous_type_realization (hT : T.IsComplete) :
    ∃ M : Theory.ModelType.{u,v,max u v} T,
      Function.Surjective (fun z : M => T.typeOf (fun _ : Unit => z)) := by
  let N := (allTypes_satisfiable hT).some
  let M := (N.subtheoryModel (show (L.lhomWithConstants (T.CompleteType Unit)).onTheory T
    ⊆ allTypesTheory T from Set.subset_union_left)).reduct
      (L.lhomWithConstants (T.CompleteType Unit))
  refine ⟨M,fun p => ?_⟩
  let z : N := (L.con p : N)
  refine ⟨(show M from z),?_⟩
  let p' := T.typeOf (fun _ : Unit => (show M from z))
  have hsub : ∀ φ∈p, φ∈p' := by
    intro φ hφ
    have hmem : liftedTypeSentence p φ ∈ allTypesTheory T :=
      Or.inr ⟨p,φ,hφ,rfl⟩
    have hreal : N ⊨ liftedTypeSentence p φ := N.is_model.realize_of_mem _ hmem
    let _ : L.Structure N := (L.lhomWithConstants (T.CompleteType Unit)).reduct N
    have hφ' := (Formula.realize_equivSentence N
      ((Formula.equivSentence.symm φ).relabel (fun _ : Unit => p))).mp hreal
    rw [Formula.realize_relabel] at hφ'
    exact Theory.CompleteType.mem_typeOf.mpr hφ'
  apply SetLike.ext
  intro φ
  refine ⟨fun hφ => ?_,hsub φ⟩
  by_contra hn
  have hpnot := (p.not_mem_iff φ).mpr hn
  exact (p'.not_mem_iff φ).mp (hsub _ hpnot) hφ

#print axioms simultaneous_type_realization
#print axioms finite_type_realized
#print axioms allTypes_satisfiable
end HammingLimit
