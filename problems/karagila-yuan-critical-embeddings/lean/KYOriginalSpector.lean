import InternalLos

/-! Karagila–Yuan, Theorem 2.5: the Spector equivalence for a model-owned
ultrapower. Fiber coding is an explicit ground-model operation. No choice
principle for admitted families is part of the coding hypotheses. -/
namespace KaragilaYuan.InternalLos.Spector

universe u v w

variable {I : Type u} {M : Type v}
variable {W : InternalData I M} {base : M → M → Prop}

def Extensional {A : Type w} (r : A → A → Prop) : Prop :=
  ∀ x y, (∀ z, r z x ↔ r z y) → x = y

private def extSentence : Formula 0 :=
  .not (.ex (.ex (.and (.not (.eq 0 1))
    (.and (.not (.ex (.and (.mem 0 1) (.not (.mem 0 2)))))
          (.not (.ex (.and (.mem 0 2) (.not (.mem 0 1)))))))))

private theorem realize_extSentence {A : Type w} (r : A → A → Prop)
    (env : Fin 0 → A) : realize r extSentence env ↔ Extensional r := by
  change (¬ ∃ y x, x ≠ y ∧
    (¬ ∃ z, r z x ∧ ¬ r z y) ∧ (¬ ∃ z, r z y ∧ ¬ r z x)) ↔ Extensional r
  classical
  constructor
  · intro h x y same
    apply Classical.byContradiction
    intro ne
    exact h ⟨y,x,ne,fun ⟨z,hx,hy⟩ => hy ((same z).mp hx),
      fun ⟨z,hy,hx⟩ => hx ((same z).mpr hy)⟩
  · rintro h ⟨y,x,ne,hxy,hyx⟩
    apply ne (h x y fun z => ⟨?_,?_⟩)
    · intro hx
      apply Classical.byContradiction
      intro hy
      exact hxy ⟨z,hx,hy⟩
    · intro hy
      apply Classical.byContradiction
      intro hx
      exact hyx ⟨z,hy,hx⟩

/-- Coding a relation by its fiber function and restricting an admitted
function to an admitted domain. Both operations are Separation/Replacement
operations in the base, not a choice function for that relation. -/
structure FiberCodec (W : InternalData I M) (base : M → M → Prop) : Prop where
  fiber : ∀ R : I → M → Prop, W.GraphOK R →
    ∃ f : IFun W, ∀ i x, base x (f.val i) ↔ R i x
  restrict : ∀ {A}, W.SetOK A → ∀ f : IFun W,
    W.GraphOK (fun i x => A i ∧ x = f.val i)

variable (C : BaseClosure W base) (U : InternalU W)

def DiagonalElementary : Prop :=
  ∀ n (φ : Formula n) (env : Fin n → M),
    realize (ultraMem C U) φ (fun i => classOf C U (IFun.constant W (env i))) ↔
      realize base φ env

def DetectsEmpty (a₀ : M) : Prop :=
  ∀ a : InternalUltrapower C U,
    (∀ b : InternalUltrapower C U, ¬ ultraMem C U b a) ↔
      a = classOf C U (IFun.constant W a₀)

theorem diagonalElementary_extensional (h : Extensional base)
    (he : DiagonalElementary C U) : Extensional (ultraMem C U) := by
  let env : Fin 0 → M := Fin.elim0
  exact (realize_extSentence _ _).mp ((he 0 extSentence env).mpr
    ((realize_extSentence base env).mpr h))

theorem constant_empty_has_no_members {a₀ : M} (empty : ∀ x, ¬ base x a₀)
    (b : InternalUltrapower C U) : ¬ ultraMem C U b (classOf C U (IFun.constant W a₀)) := by
  induction b using Quotient.ind
  rename_i f
  change ¬ U.Large (related base f (IFun.constant W a₀))
  intro hz
  exact U.proper (U.upwards (C.relatedOK f (IFun.constant W a₀)) W.emptyOK
    (fun i hi => empty (f.val i) hi) hz)

theorem extensional_detectsEmpty {a₀ : M} (empty : ∀ x, ¬ base x a₀)
    (h : Extensional (ultraMem C U)) : DetectsEmpty C U a₀ := by
  intro a
  constructor
  · intro ha
    exact h a _ fun b => ⟨fun hb => (ha b hb).elim,
      fun hb => (constant_empty_has_no_members C U empty b hb).elim⟩
  · intro he b
    rw [he]
    exact constant_empty_has_no_members C U empty b

theorem detectsEmpty_UChoice (F : FiberCodec W base) {a₀ : M}
    (empty : ∀ x, ¬ base x a₀) (h : DetectsEmpty C U a₀) : UChoice U := by
  classical
  intro R hr htotal
  obtain ⟨f,hf⟩ := F.fiber R hr
  let z := IFun.constant W a₀
  have ne : classOf C U f ≠ classOf C U z := by
    intro e
    have L : U.Large (agree f z) := @Quotient.exact _ (internalSetoid C U) _ _ e
    refine U.proper (U.upwards (C.agreeOK f z) W.emptyOK (fun i hi => ?_) L)
    obtain ⟨x,hx⟩ := htotal i
    have hmem : base x (f.val i) := (hf i x).mpr hx
    have hval : f.val i = a₀ := hi
    exact empty x (hval ▸ hmem)
  obtain ⟨b,hb⟩ := Classical.not_forall.mp (fun nh => ne ((h _).mp nh))
  induction b using Quotient.ind
  rename_i g
  have H : U.Large (related base g f) := Classical.not_not.mp hb
  let A := related base g f
  have hA : W.SetOK A := C.relatedOK g f
  refine ⟨A,fun i x => A i ∧ x = g.val i,hA,H,F.restrict hA g,?_,?_⟩
  · intro i hi
    exact ⟨g.val i,⟨hi,rfl⟩,fun y hy => hy.2⟩
  · rintro i x ⟨hi,rfl⟩
    exact ⟨hi,(hf i (g.val i)).mp hi⟩

/-- Includes potentially ill-founded quotients, as in the paper. -/
theorem theorem_2_5 (F : FiberCodec W base) {a₀ : M}
    (empty : ∀ x, ¬ base x a₀) (h : Extensional base) :
    (DiagonalElementary C U ↔ UChoice U) ∧
    (Extensional (ultraMem C U) ↔ UChoice U) ∧
    (DetectsEmpty C U a₀ ↔ UChoice U) := by
  have back (hc : UChoice U) : DiagonalElementary C U :=
    fun _ φ env => diagonal_elementary C U hc a₀ φ env
  have ext (he : DiagonalElementary C U) := diagonalElementary_extensional C U h he
  have det (hx : Extensional (ultraMem C U)) := extensional_detectsEmpty C U empty hx
  have cho (hd : DetectsEmpty C U a₀) := detectsEmpty_UChoice C U F empty hd
  exact ⟨⟨fun he => cho (det (ext he)),back⟩,
    ⟨fun hx => cho (det hx),fun hc => ext (back hc)⟩,
    ⟨cho,fun hc => det (ext (back hc))⟩⟩

#print axioms theorem_2_5
end KaragilaYuan.InternalLos.Spector
