import WAPDiagram

open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Classical Cardinal
namespace HiddenClique
noncomputable section

/-- A relational expansion naming every actual positive-arity visible
formula; it is used solely for the native back-and-forth theorem. -/
abbrev W : Language := ⟨fun _ => Empty,fun n => PLift (0<n) × V.Formula (Fin n)⟩
instance : W.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)
instance : IsEmpty W.Constants := inferInstanceAs (IsEmpty Empty)
instance : IsEmpty (W.Relations 0) := ⟨fun r => (Nat.not_lt_zero _ r.1.down).elim⟩
instance : Countable (Σ n,W.Functions n) := ⟨fun s => (Empty.elim s.2 : ℕ),fun s _ _ => s.2.elim⟩

@[instance_reducible] def allFormulaStructure (M : Type) [V.Structure M] : W.Structure M where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun r v => r.2.Realize v

instance allFormulaInstance (M : Type) [V.Structure M] : W.Structure M := allFormulaStructure M

variable {M N : Type} [V.Structure M] [V.Structure N]
variable [M ⊨ V.completeTheory ℕ] [N ⊨ V.completeTheory ℕ]

omit [M ⊨ V.completeTheory ℕ] [N ⊨ V.completeTheory ℕ] in
/-- Quantifier-free isomorphisms in the formula-naming expansion preserve
every genuine visible formula on the named finite tuple. -/
theorem partial_preserves_formula {n : ℕ} (hn : 0<n) (f : @W.PartialEquiv M N (allFormulaStructure M) (allFormulaStructure N))
    (v : Fin n→f.dom) (φ : V.Formula (Fin n)) :
    φ.Realize (Subtype.val ∘ v) ↔ φ.Realize (Subtype.val ∘ f.toEquiv ∘ v) := by
  let _ : W.Structure M := allFormulaStructure M
  let _ : W.Structure N := allFormulaStructure N
  exact (f.toEquiv.map_rel (⟨⟨hn⟩,φ⟩ : W.Relations n) v).symm

/-- Every partial elementary matching can be extended on the domain,
using the isolated finite pattern of one more point. -/
theorem extension_pair : @W.IsExtensionPair M N (allFormulaStructure M) (allFormulaStructure N) := by
  let _ : W.Structure M := allFormulaStructure M
  let _ : W.Structure N := allFormulaStructure N
  intro f m
  by_cases hm : m∈f.val.dom
  · exact ⟨f,hm,le_rfl⟩
  let _ : Finite f.val.dom := f.property.finite
  let _ : Fintype f.val.dom := Fintype.ofFinite _
  let n := Fintype.card f.val.dom
  let u : Fin n ≃ f.val.dom := (Fintype.equivFin _).symm
  let a : Fin n→M := Subtype.val ∘ u
  let b : Fin n→N := Subtype.val ∘ f.val.toEquiv ∘ u
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let aa : Fin (n+1)→M := Sum.elim a (fun _ => m) ∘ e.symm
  have haa : Function.Injective aa := by
    have hi : Function.Injective (Sum.elim a (fun _ : Fin 1 => m)) := by
      intro x y h
      rcases x with i|i <;> rcases y with j|j
      · exact congrArg Sum.inl (u.injective (Subtype.val_injective h))
      · change (u i).val=m at h
        exact (hm (h ▸ (u i).property)).elim
      · change m=(u j).val at h
        exact (hm (h.symm ▸ (u j).property)).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    exact hi.comp e.symm.injective
  let δ := diagFormula (pattern aa)
  let ψ : V.Formula (Fin n) := Formula.iExs (Fin 1) (δ.relabel e.symm)
  have ha : ψ.Realize a := by
    apply Formula.realize_iExs.mpr
    refine ⟨fun _ => m,?_⟩
    rw [Formula.realize_relabel]
    exact (diag_real _ _).mpr ⟨haa,rfl⟩
  have hb : ψ.Realize b := by
    by_cases hn : 0<n
    · exact (partial_preserves_formula hn f.val u ψ).mp ha
    · have hn' : n=0 := by omega
      have hs : M ⊨ allSentence ψ := by
        rw [allSentence_real]
        intro v
        have he : v=a := funext (fun i => Fin.elim0 (hn' ▸ i))
        rwa [he]
      have hH := (realize_iff_of_model_completeTheory ℕ M (allSentence ψ)).mp hs
      have hN := (realize_iff_of_model_completeTheory ℕ N (allSentence ψ)).mpr hH
      exact (allSentence_real ψ).mp hN b
  obtain ⟨w,hw⟩ := Formula.realize_iExs.mp hb
  let bb : Fin (n+1)→N := Sum.elim b w ∘ e.symm
  have hδ : δ.Realize bb := Formula.realize_relabel.mp hw
  obtain ⟨hbb,hp⟩ := (diag_real _ _).mp hδ
  let ai : Fin (n+1) ↪ M := ⟨aa,haa⟩
  let bi : Fin (n+1) ↪ N := ⟨bb,hbb⟩
  -- Pull back the actual formula-naming structure along the first tuple.
  let _ : W.Structure (Fin (n+1)) := {
    funMap := fun {_} r => Empty.elim r
    RelMap := fun r v => r.2.Realize (aa ∘ v) }
  let ea : Fin (n+1) ↪[W] M := {toEmbedding := ai,map_fun' := fun {_} r => Empty.elim r,map_rel' := fun {_} _ _ => Iff.rfl}
  let eb : Fin (n+1) ↪[W] N := {
    toEmbedding := bi
    map_fun' := fun {_} r => Empty.elim r
    map_rel' := by
      intro k q v
      have h := same_pattern_type ai bi hp.symm (q.2.relabel v)
      change q.2.Realize (bb ∘ v) ↔ q.2.Realize (aa ∘ v)
      rw [Formula.realize_relabel,Formula.realize_relabel] at h
      exact h.symm }
  let g : M ≃ₚ[W] N := ⟨ea.toHom.range,eb.toHom.range,eb.equivRange.comp ea.equivRange.symm⟩
  have hg : g.dom.FG := Substructure.fg_iff_finite.mpr (Finite.of_equiv _ ea.equivRange.toEquiv)
  have hm' : m∈g.dom := Hom.mem_range.mpr ⟨e (.inr 0),by change Sum.elim a (fun _ => m) (e.symm (e (.inr 0)))=m; rw [Equiv.symm_apply_apply];rfl⟩
  have hle : f.val.dom≤g.dom := by
    intro x hx
    refine Hom.mem_range.mpr ⟨e (.inl (u.symm ⟨x,hx⟩)),?_⟩
    change Sum.elim a (fun _ => m) (e.symm (e (.inl (u.symm ⟨x,hx⟩))))=x
    simp [a]
  refine ⟨⟨g,hg⟩,hm',?_⟩
  change f.val≤g
  refine (PartialEquiv.le_def _ _).mpr ⟨hle,?_⟩
  apply Language.Embedding.ext
  intro x
  let i := e (.inl (u.symm x))
  have hei : ea.equivRange i = Substructure.inclusion hle x := by
    apply Subtype.ext
    change Sum.elim a (fun _ => m) (e.symm (e (.inl (u.symm x))))=x.val
    simp [a]
  change (eb.equivRange (ea.equivRange.symm (Substructure.inclusion hle x))).val=(f.val.toEquiv x).val
  rw [←hei,Language.Equiv.symm_apply_apply,Embedding.equivRange_apply]
  change Sum.elim b w (e.symm (e (.inl (u.symm x))))=(f.val.toEquiv x).val
  simp [b]

/-- A native equivalence in the formula expansion gives a native
equivalence in the original four-symbol visible language. -/
def reductEquiv (M N : Type) [V.Structure M] [V.Structure N]
    (f : @W.Equiv M N (allFormulaStructure M) (allFormulaStructure N)) : M ≃[V] N := by
  let _ : W.Structure M := allFormulaStructure M
  let _ : W.Structure N := allFormulaStructure N
  refine {toEquiv := f.toEquiv,map_fun' := fun {_} r => Empty.elim r,map_rel' := ?_}
  intro n r v
  have hn : 0<n := by cases r <;> decide
  let φ : V.Formula (Fin n) := Relations.formula r (fun i => Term.var i)
  have h := f.map_rel (⟨⟨hn⟩,φ⟩ : W.Relations n) v
  change φ.Realize (f.toEquiv ∘ v) ↔ φ.Realize v at h
  simp only [φ,Formula.realize_rel,Term.realize_var] at h
  exact h

/-- Any two countable models of the actual complete visible theory are
isomorphic, by genuine native back-and-forth. -/
theorem countable_models_equiv (M N : Type) [V.Structure M] [V.Structure N]
    [M ⊨ V.completeTheory ℕ] [N ⊨ V.completeTheory ℕ] [Countable M] [Countable N] : Nonempty (M ≃[V] N) := by
  let _ : W.Structure M := allFormulaStructure M
  let _ : W.Structure N := allFormulaStructure N
  have hm : Structure.CG W M := Structure.cg_iff_countable.mpr inferInstance
  have hn : Structure.CG W N := Structure.cg_iff_countable.mpr inferInstance
  let f0 : W.FGEquiv M N := default
  obtain ⟨f,_⟩ := equiv_between_cg hm hn f0 (extension_pair (M:=M) (N:=N)) (extension_pair (M:=N) (N:=M))
  exact ⟨reductEquiv M N f⟩

/-- The native omega-categoricity statement, not merely oligomorphic
behavior in the constructed structure. -/
theorem omega_categorical : (ℵ₀ : Cardinal.{0}).Categorical (V.completeTheory ℕ) := by
  intro M N hM hN
  let _ : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
  let _ : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
  exact countable_models_equiv M N

#print axioms extension_pair
#print axioms omega_categorical
end
end HiddenClique
