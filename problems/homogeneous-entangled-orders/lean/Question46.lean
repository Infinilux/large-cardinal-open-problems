import EntangledFamily
import HomogeneousTopology
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Order.MonotoneContinuity

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

/-- Core construction in the actual Cantor product (with the actual
lexicographic order carried by LexSubset). -/
theorem cantor_solution (CH : Cardinal.continuum.{0}=Cardinal.aleph (1:Ordinal.{0})) :
    ∃ E : Set K, #E=ℵ₁ ∧ Dense E ∧ (∀ z∈E,NonEndpoint z) ∧ Entangled E ∧
      OrderTopology (LexSubset E) ∧ (∀ u v : E, ∃ h : E ≃ₜ E,h u=v) := by
  obtain ⟨s,hs0,hs⟩ := exists_mixing_parameter
  obtain ⟨enum,he⟩ := exists_enumeration CH
  obtain ⟨visit,hv⟩ := exists_visits
  let B : Set K := {x | ¬NonEndpoint (treeMap s x)}
  have hB : B.Countable := bad_endpoints_countable s
  have hB0 : (0:K)∉B := fun h => h hs0
  let initial : MixCode→DenseReq := fun c => ⟨⟨c.r,c.section s⟩,hs c⟩
  let x := construct initial enum B hB visit
  let E : Set K := treeMap s '' finiteSums x
  have hD : Dense E := (treeHomeo s).surjective.denseRange.dense_image
    (treeHomeo s).continuous (construct_dense initial enum B hB visit hv)
  have hne : ∀ z∈E,NonEndpoint z := by
    rintro z ⟨y,hy,rfl⟩
    by_contra h
    exact Set.disjoint_left.mp (construct_avoid initial enum B hB hB0 visit) hy h
  exact ⟨E,image_card x (construct_injective initial enum B hB visit) s,hD,hne,
    constructed_entangled s hs enum he B hB visit,subset_orderTopology E hD hne,
    image_homogeneous x s⟩

/-- Standard Cantor embedding into the real line, with ternary digits 0 and 2. -/
def ternary (x : K) : ℕ→Fin 3 := fun i => if x i=0 then 0 else 2

def cantorReal (x : K) : ℝ := Real.ofDigits (ternary x)

theorem cantorReal_continuous : Continuous cantorReal :=
  Real.continuous_ofDigits.comp (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bit => if b=0 then (0:Fin 3) else 2)).comp
      (show Continuous (fun x : K => x i) from continuous_apply i))

theorem cantorReal_lex {x y : K} (h : lexLT x y) : cantorReal x<cantorReal y := by
  obtain ⟨k,hpre,hx,hy⟩ := lexLT_iff.mp h
  have hsum : ∑ j∈Finset.range k, Real.ofDigitsTerm (ternary x) j =
      ∑ j∈Finset.range k, Real.ofDigitsTerm (ternary y) j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Real.ofDigitsTerm,ternary,hpre j (Finset.mem_range.mp hj)]
  unfold cantorReal
  rw [Real.ofDigits_eq_sum_add_ofDigits (ternary x) (k+1),Real.ofDigits_eq_sum_add_ofDigits (ternary y) (k+1),
    Finset.sum_range_succ,Finset.sum_range_succ,hsum]
  have hpos : 0 < ((3:ℝ)^(k+1))⁻¹ := by positivity
  have hle := mul_le_mul_of_nonneg_left (Real.ofDigits_le_one (fun i => ternary x (i+(k+1)))) hpos.le
  have hge := mul_nonneg hpos.le (Real.ofDigits_nonneg (fun i => ternary y (i+(k+1))))
  have ht0 : Real.ofDigitsTerm (ternary x) k=0 := by simp [Real.ofDigitsTerm,ternary,hx]
  have ht2 : Real.ofDigitsTerm (ternary y) k=2*((3:ℝ)^(k+1))⁻¹ := by
    have h10 : (1:Bit)≠0 := one_ne_zero
    simp [Real.ofDigitsTerm,ternary,hy,h10]
  rw [ht0,ht2]
  push_cast at *
  linarith

theorem cantorReal_injective : Injective cantorReal := by
  intro x y he
  rcases lt_trichotomy (toLex x) (toLex y) with h|h|h
  · exact False.elim ((ne_of_lt (cantorReal_lex h)) he)
  · exact toLex.injective h
  · exact False.elim ((ne_of_gt (cantorReal_lex h)) he)

theorem cantorReal_embedding : IsEmbedding cantorReal :=
  (cantorReal_continuous.isClosedEmbedding cantorReal_injective).isEmbedding

def EntangledReal (E : Set ℝ) : Prop :=
  ∀ (n : ℕ), 0<n → ∀ (A : Set (Fin n→ℝ)), ¬A.Countable →
    (∀ t∈A, Injective t ∧ ∀ i, t i∈E) →
    A.Pairwise (fun t u => Disjoint (range t) (range u)) →
    ∀ eps : Fin n→Bit, ∃ t∈A, ∃ u∈A, t≠u ∧
      ∀ i, if eps i=0 then t i<u i else u i<t i

/-- The strictly increasing real embedding preserves every finite entanglement
pattern, by pulling back the whole uncountable family. -/
theorem real_entangled {E : Set K} (hE : Entangled E) :
    EntangledReal (cantorReal '' E) := by
  classical
  intro n hn A hA hAm hp eps
  let p : (Fin n→ℝ) → Tup n := fun t i => invFun cantorReal (t i)
  have hinv (t : Fin n→ℝ) (ht : t∈A) (i : Fin n) :
      cantorReal (p t i)=t i :=
    invFun_eq (f := cantorReal) (show t i∈range cantorReal from
      (image_subset_range _ _) ((hAm t ht).2 i))
  have hmem (t : Fin n→ℝ) (ht : t∈A) (i : Fin n) : p t i∈E := by
    obtain ⟨z,hz,he⟩ := (hAm t ht).2 i
    have he' := cantorReal_injective ((hinv t ht i).trans he.symm)
    simpa [he'] using hz
  have hpinj : InjOn p A := by
    intro t ht u hu h
    funext i
    rw [← hinv t ht i,← hinv u hu i,h]
  let A' := p '' A
  have hA' : ¬A'.Countable := fun h => hA (countable_of_injective_of_countable_image hpinj h)
  have hAm' : ∀ t∈A', Injective t ∧ ∀ i, t i∈E := by
    rintro t ⟨u,hu,rfl⟩
    refine ⟨?_,hmem u hu⟩
    intro i j hh
    apply (hAm u hu).1
    rw [← hinv u hu i,← hinv u hu j,hh]
  have hp' : A'.Pairwise (fun t u => Disjoint (range t) (range u)) := by
    rintro t ⟨t',ht',rfl⟩ u ⟨u',hu',rfl⟩ hne
    have hne' : t'≠u' := fun he => hne (congrArg p he)
    rw [Set.disjoint_left]
    rintro z ⟨i,rfl⟩ ⟨j,hj⟩
    apply Set.disjoint_left.mp (hp ht' hu' hne') (mem_range_self i)
    exact ⟨j,by rw [← hinv u' hu' j,← hinv t' ht' i,hj]⟩
  obtain ⟨t,⟨t',ht',rfl⟩,u,⟨u',hu',rfl⟩,hne,hsign⟩ := hE n hn A' hA' hAm' hp' eps
  refine ⟨t',ht',u',hu',fun h => hne (congrArg p h),?_⟩
  intro i
  have hh := hsign i
  by_cases h : eps i=0
  · rw [ite_eq_left h]
    have hh' : lexLT (p t' i) (p u' i) := by simpa [sign,h] using hh
    simpa only [hinv t' ht' i,hinv u' hu' i] using cantorReal_lex hh'
  · rw [ite_eq_right h]
    have hh' : lexLT (p u' i) (p t' i) := by simpa [sign,h] using hh
    simpa only [hinv t' ht' i,hinv u' hu' i] using cantorReal_lex hh'

theorem orderTopology_of_strict_homeomorph {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    [TopologicalSpace X] [TopologicalSpace Y] [OrderTopology X] (f : X ≃ₜ Y)
    (hf : StrictMono f) : OrderTopology Y := by
  let e : X ≃o Y := { toEquiv := f.toEquiv, map_rel_iff' := hf.le_iff_le }
  constructor
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨y,rfl|rfl⟩
    · have heq : Ioi y=f.symm ⁻¹' Ioi (f.symm y) := by
        ext z
        change y<z ↔ e.symm y<e.symm z
        exact e.symm.lt_iff_lt.symm
      rw [heq]
      exact isOpen_Ioi.preimage f.symm.continuous
    · have heq : Iio y=f.symm ⁻¹' Iio (f.symm y) := by
        ext z
        change z<y ↔ e.symm z<e.symm y
        exact e.symm.lt_iff_lt.symm
      rw [heq]
      exact isOpen_Iio.preimage f.symm.continuous
  · rw [TopologicalSpace.le_def]
    intro U hU
    have hpre : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
    have heq : e.symm ⁻¹' (f ⁻¹' U)=U := by
      ext y
      change f (f.symm y)∈U ↔ y∈U
      rw [f.apply_symm_apply]
    let _ : TopologicalSpace Y := Preorder.topology Y
    have : OrderTopology Y := ⟨rfl⟩
    have hh := hpre.preimage e.symm.continuous
    rwa [heq] at hh

/-- Original Question 4.6 of Carroy–Levine–Notaro (JSL; arXiv:2507.17503).
The real set is of cardinality ℵ₁, all finite entanglement patterns occur,
its usual subspace topology agrees with the inherited linear-order topology,
and actual autohomeomorphisms act transitively. -/
theorem question46 (CH : Cardinal.continuum.{0}=Cardinal.aleph (1:Ordinal.{0})) :
    ∃ E : Set ℝ, #E=ℵ₁ ∧ EntangledReal E ∧ OrderTopology E ∧
      ∀ u v : E, ∃ h : E ≃ₜ E,h u=v := by
  obtain ⟨E,hcard,hd,hne,hent,hot,hh⟩ := cantor_solution CH
  let F := cantorReal '' E
  let g : E ≃ₜ F := cantorReal_embedding.homeomorphImage E
  have hg (z : E) : (g z).val=cantorReal z.val := rfl
  have hc : #F=ℵ₁ := (Cardinal.mk_congr g.toEquiv).symm.trans hcard
  let f : LexSubset E ≃ₜ F := (lexSubsetHomeo E).symm.trans g
  have hf : StrictMono f := by
    intro a b h
    change cantorReal (ofLex a.val)<cantorReal (ofLex b.val)
    exact cantorReal_lex h
  have hF : OrderTopology F := orderTopology_of_strict_homeomorph f hf
  refine ⟨F,hc,real_entangled hent,hF,?_⟩
  intro u v
  obtain ⟨k,hk⟩ := hh (g.symm u) (g.symm v)
  exact ⟨g.symm.trans (k.trans g),by simp [hk]⟩

#print axioms cantor_solution
#print axioms cantorReal_lex
#print axioms real_entangled
#print axioms question46

end HomogeneousEntanglement
