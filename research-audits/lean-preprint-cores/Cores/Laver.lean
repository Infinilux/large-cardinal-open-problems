import Std

/-!
# Hamkins Question 10. A prescribed-domain obstruction

K is the segment of ordinals below κ. X is the class of possible
targets in H_{κ⁺}, F codes the partial functions, and J ranges over
the original guessing embeddings. M ranges over all normal measures.
-/
namespace Laver
universe u v w x y
variable {K : Type u} {F : Type v} {X : Type w} {J : Type x} {M : Type y}
abbrev Subsets (K : Type u) := K → Prop
def Sub (D E : Subsets K) := ∀ i, D i → E i

/-- eval records evaluation in the original target. The constant
factor maps at the derived normal measures preserve membership and
fix ξ < κ. The value of the partial function is used only on-domain. -/
structure Data (K : Type u) (F : Type v) (X : Type w) (J : Type x) (M : Type y) where
  dom : F → Subsets K
  eval : J → F → X → Prop
  asTarget : Subsets K → X
  mem : K → X → Prop
  asSubset : ∀ i a, mem i (asTarget a) ↔ a i
  large : M → Subsets K → Prop
  up : ∀ U D E, large U D → Sub D E → large U E
  ultra : ∀ U D, large U (fun i => ¬D i) ↔ ¬ large U D
  derived : J → M
  onDom : ∀ j f a, eval j f a → large (derived j) (dom f)
  normalValue : M → F → X
  factor : J → X → X
  commute : ∀ j f a, eval j f a → factor j (normalValue (derived j) f) = a
  fixed : ∀ j i a, mem i (factor j a) ↔ mem i a

variable (D : Data K F X J M)
def DiamondOn (S : Subsets K) := ∃ f, Sub (D.dom f) S ∧ ∀ a, ∃ j, D.eval j f a
def Diamond := DiamondOn D (fun _ => True)
def Measures (S : Subsets K) := {U : M // D.large U S}

/-- The subset of κ coded by the ultrapower value is independent of
the chosen factor. Equality on the κ coordinates suffices. -/
theorem decode {j f a} (h : D.eval j f (D.asTarget a)) :
    (fun i => D.mem i (D.normalValue (D.derived j) f)) = a := by
  funext i
  apply propext
  exact (D.fixed j i _).symm.trans (by rw [D.commute j f _ h,D.asSubset])

/-- At least 2^κ normal measures concentrating on any allowed domain. -/
theorem many {S} (h : DiamondOn D S) :
    ∃ e : Subsets K → Measures D S, Function.Injective e := by
  obtain ⟨f,hf,guess⟩ := h
  let J' := fun a => (guess (D.asTarget a)).choose
  have hit (a) : D.eval (J' a) f (D.asTarget a) := (guess _).choose_spec
  let e : Subsets K → Measures D S := fun a => ⟨D.derived (J' a),
    D.up _ _ _ (D.onDom _ _ _ (hit a)) hf⟩
  refine ⟨e,fun a b he => ?_⟩
  have eq : D.derived (J' a) = D.derived (J' b) := congrArg Subtype.val he
  exact (decode D (hit a)).symm.trans
    ((congrArg (fun U i => D.mem i (D.normalValue U f)) eq).trans (decode D (hit b)))

/-- Internal candidates may in principle include nonmeasures.
A test can be an ultrafilter test, a short sequence, or a regressive
map. Sequence closure supplies all tests, and their evaluations are
absolute. This is the only absoluteness required in the rank argument. -/
structure Tests (D : Data K F X J M) where
  B : Subsets K
  Candidate : Type u
  Test : Type u
  passes : Candidate → Test → Prop
  inModel : M → Candidate → Prop
  available : M → Test → Prop
  internal : M → Candidate → Test → Prop
  allTests : ∀ U t, available U t
  absolute : ∀ U W t, inModel U W → available U t → (internal U W t ↔ passes W t)
  normal : M → Candidate
  characterize : ∀ W, (∀ t, passes W t) ↔ ∃ U, normal U = W
  los : ∀ U, D.large U B ↔ ∃ W, inModel U W ∧ ∀ t, available U t → internal U W t

variable {D} (L : Tests D)
def Pred (W U : M) := L.inModel U (L.normal W)
def Zero (U : M) := ¬ ∃ W, Pred L W U
def Nonmeas := fun i => ¬ L.B i

theorem zero_iff (U : M) : D.large U (Nonmeas L) ↔ Zero L U := by
  unfold Nonmeas Zero
  rw [D.ultra,L.los]
  apply not_congr
  constructor
  · rintro ⟨W,hw,test⟩
    obtain ⟨V,rfl⟩ := (L.characterize W).mp (fun t =>
      (L.absolute _ _ _ hw (L.allTests _ _)).mp (test t (L.allTests _ _)))
    exact ⟨V,hw⟩
  · rintro ⟨W,hw⟩
    exact ⟨L.normal W,hw,fun t ht => (L.absolute _ _ _ hw ht).mpr
      ((L.characterize _).mpr ⟨W,rfl⟩ t)⟩

theorem many_zero {S} (h : DiamondOn D S) (sub : Sub S (Nonmeas L)) :
    ∃ e : Subsets K → {U // Zero L U}, Function.Injective e := by
  obtain ⟨e,inj⟩ := many D h
  refine ⟨fun a => ⟨(e a).val,(zero_iff L _).mp (D.up _ _ _ (e a).property sub)⟩,
    fun a b eq => inj (Subtype.ext ?_)⟩
  exact congrArg (fun t : {U // Zero L U} => t.val) eq

/-- Only comparability is needed, without an appeal to well-foundedness. -/
def Comparable := ∀ U W, U = W ∨ Pred L U W ∨ Pred L W U

theorem obstruction (k : K) (linear : Comparable L) {S}
    (sub : Sub S (Nonmeas L)) : ¬ DiamondOn D S := by
  intro h
  obtain ⟨e,he⟩ := many_zero L h sub
  let a : K → Prop := fun _ => False
  let b : K → Prop := fun _ => True
  have diff : a ≠ b := fun eq => (Iff.of_eq (congrFun eq k)).mpr trivial
  rcases linear (e a).val (e b).val with eq|lt|gt
  · exact diff (he (Subtype.ext eq))
  · exact (e b).property ⟨_,lt⟩
  · exact (e a).property ⟨_,gt⟩

/-- Mitchell gives exhaustiveness and coherence. Habič gives the
unrestricted positive statement in the high-rank canonical model. -/
theorem canonical {I : Type u} [LT I] (k : K)
    (trich : ∀ i j : I, i = j ∨ i < j ∨ j < i) (sequence : I → M)
    (exhaust : ∀ U, ∃ i, sequence i = U)
    (coherent : ∀ i j, i < j → Pred L (sequence i) (sequence j))
    (habic : Diamond D) (isCard : K → Prop) :
    Diamond D ∧ ¬ DiamondOn D (Nonmeas L) ∧
      ¬ DiamondOn D (fun i => isCard i ∧ ¬ L.B i) := by
  have h : Comparable L := by
    intro U V
    obtain ⟨i,rfl⟩ := exhaust U
    obtain ⟨j,rfl⟩ := exhaust V
    rcases trich i j with eq|lt|gt
    · exact .inl (congrArg _ eq)
    · exact .inr (.inl (coherent i j lt))
    · exact .inr (.inr (coherent j i gt))
  exact ⟨habic,obstruction L k h (fun _ e => e),obstruction L k h (fun _ e => e.2)⟩

end Laver
