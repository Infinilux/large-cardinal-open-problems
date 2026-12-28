import KYSyntacticCollapseDecisionRecursion

/-! The κ⁺-descent step in the portable main construction. A dense
enumeration and prefix closure are about old model codes. No final
lower bound, external well order, or external generic is supplied.
The resulting high filter itself is one object of the source model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.UltrapowerSentence (boundedEx)
open InternalSeed (FunctionCode Edge)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1250000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def CodedDenseSubset (Q D : A) : Prop :=
  sub R D Q ∧ ∀ p, R p Q → ∃ q, R q Q ∧ R q D ∧ sub R p q

def CodedPrefixClosure (Θ Q : A) : Prop :=
  ∀ a F, R a Θ → FunctionCode R M F a Q → CodedDescending R M Q a F →
    ∃ q, R q Q ∧ BelowHistory R M Q F q

structure OwnedForcingFilter (Q H : A) : Prop where
  typed : sub R H Q
  nonempty : ∃ p, R p H
  up : ∀ p q, R p H → R q Q → sub R q p → R q H
  directed : ∀ p q, R p H → R q H → ∃ r, R r H ∧ sub R p r ∧ sub R q r

private def denseRowF : Formula 3 := .ex ((pairMemAt 3 2 0).and (.mem 1 0))

private theorem realize_denseRowF (i E q : A) :
    BinaryDecision R denseRowF (fun _ => E) i q ↔ ∃ d, Edge R M E i d ∧ R q d := by
  simp only [BinaryDecision,denseRowF,realize,Edge,realize_pairMemAt_any R M]
  rfl

private def tailStep (Q anchor W E : A) (i H q : A) : Prop :=
  HistoryStep R (leastDecisionFormula denseRowF) (deciderParams (fun _ => E) Q anchor W) i H q

private theorem read_tailStep (Q anchor W E i H q : A) :
    tailStep R Q anchor W E i H q ↔ LeastDecider R M denseRowF (fun _ => E) Q anchor W i H q :=
  historyStep_leastDecision R M denseRowF (fun _ => E) Q anchor W i H q

theorem exists_owned_dense_descent {Θ Q W E D anchor : A}
    (hΘ : CodedOrdinal R Θ) (hAnchor : R anchor Q)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedPrefixClosure R M Θ Q)
    (enumeration : FunctionCode R M E Θ D)
    (dense : ∀ d, R d D → CodedDenseSubset R Q d) :
    ∃ F, FunctionCode R M F Θ Q ∧ CodedDescending R M Q Θ F ∧
      ∀ i q, R i Θ → R q Q → Edge R M F i q →
        sub R anchor q ∧ ∀ d, Edge R M E i d → R q d := by
  let step := tailStep R Q anchor W E
  have unique (i H p q : A) (hp : step i H p) (hq : step i H q) : p=q :=
    leastDecider_unique R M hW ((read_tailStep R M Q anchor W E i H p).1 hp)
      ((read_tailStep R M Q anchor W E i H q).1 hq)
  have next (i H : A) (hi : R i Θ) (hH : HistoryRun R M step Q i H) :
      ∃ q, R q Q ∧ step i H q := by
    have ci : CodedClosedThrough R M i Q := by
      intro a F ha hF hdesc
      have hΘa := ha.elim (fun h => hΘ.1 a i h hi) (fun e => e.symm ▸ hi)
      exact closed a F hΘa hF hdesc
    obtain ⟨p,hp,hAp,hBelow⟩ := leastHistory_lower R M denseRowF (fun _ => E)
      hAnchor (.inr rfl) ci hH
    obtain ⟨d,hd,he⟩ := enumeration.total i hi
    obtain ⟨q,hq,hqd,hpq⟩ := (dense d hd).2 p hp
    have good : GoodDecider R M denseRowF (fun _ => E) Q anchor i H q :=
      ⟨hq,fun x hx => hpq x (hAp x hx),fun r hr hrH x hx => hpq x (hBelow r hr hrH x hx),
        (realize_denseRowF R M i E q).2 ⟨d,he,hqd⟩⟩
    obtain ⟨w,hw⟩ := leastDecider_exists R M denseRowF (fun _ => E) hW hLin ⟨q,good⟩
    exact ⟨w,hw.1.1,(read_tailStep R M Q anchor W E i H w).2 hw⟩
  obtain ⟨F,hF⟩ := internal_formula_history_recursion R M (leastDecisionFormula denseRowF)
    (deciderParams (fun _ => E) Q anchor W) Θ Q hΘ next unique
  refine ⟨F,hF.fn,?_,?_⟩
  · intro i j p q _ hj hij hp hq hip hjq
    obtain ⟨H,hH,hqS⟩ := hF.steps j q hj hq hjq
    have good := ((read_tailStep R M Q anchor W E j H q).1 hqS).1
    exact good.2.2.1 p hp ⟨i,(restrictOrderGraph_edge R M hH i p).2 ⟨hij,hip⟩⟩
  · intro i q hi hq he
    obtain ⟨H,_,hS⟩ := hF.steps i q hi hq he
    have good := ((read_tailStep R M Q anchor W E i H q).1 hS).1
    refine ⟨good.2.1,?_⟩
    intro d hd
    obtain ⟨d',hd',hqD⟩ := (realize_denseRowF R M i E q).1 good.2.2.2
    exact enumeration.single i d' d hd' hd ▸ hqD

private def upwardTraceF : Formula 3 :=
  boundedEx 1 (.ex ((pairMemAt 4 1 0).and (subAt 2 0)))

private theorem realize_upwardTraceF (p Θ F : A) :
    realize R upwardTraceF (extend p ![Θ,F]) ↔
      ∃ i, R i Θ ∧ ∃ q, Edge R M F i q ∧ sub R p q := by
  simp only [upwardTraceF,realize_model_boundedEx R,realize,realize_pairMemAt_any R M,realize_subAt R,Edge]
  rfl

/-- The forcing filter is literally the source Separation of the
upward closure of a model-owned descending graph. -/
theorem exists_owned_filter_of_descent {Θ Q F : A}
    (hΘ : CodedOrdinal R Θ) (nonempty : ∃ i, R i Θ)
    (hf : FunctionCode R M F Θ Q) (desc : CodedDescending R M Q Θ F) :
    ∃ H, OwnedForcingFilter R Q H ∧
      ∀ p, R p H ↔ R p Q ∧ ∃ i, R i Θ ∧ ∃ q, Edge R M F i q ∧ sub R p q := by
  obtain ⟨H,hH⟩ := sepExists R M Q
    ⟨2,upwardTraceF,![Θ,F],fun p => realize_upwardTraceF R M p Θ F⟩
  have hRange (i q : A) (he : Edge R M F i q) : R q Q := by
    obtain ⟨j,r,_,hr,e⟩ := hf.entries _ he
    exact (pair_inj R M e).2.symm ▸ hr
  have row (i q : A) (hi : R i Θ) (he : Edge R M F i q) : R q H :=
    (hH q).2 ⟨hRange i q he,i,hi,q,he,fun _ h => h⟩
  refine ⟨H,⟨fun p hp => ((hH p).1 hp).1,?_,?_,?_⟩,hH⟩
  · obtain ⟨i,hi⟩ := nonempty
    obtain ⟨q,_,he⟩ := hf.total i hi
    exact ⟨q,row i q hi he⟩
  · intro p q hp hq hle
    obtain ⟨_,i,hi,r,he,hpr⟩ := (hH p).1 hp
    exact (hH q).2 ⟨hq,i,hi,r,he,fun x hx => hpr x (hle x hx)⟩
  · intro p q hp hq
    obtain ⟨_,i,hi,r,hr,hpr⟩ := (hH p).1 hp
    obtain ⟨_,j,hj,s,hs,hqs⟩ := (hH q).1 hq
    rcases hΘ.2 i j hi hj with e|e|e
    · subst j
      have rs := hf.single i r s hr hs
      exact ⟨r,row i r hi hr,hpr,rs.symm ▸ hqs⟩
    · have hrs := desc i j r s hi hj e (hRange i r hr) (hRange j s hs) hr hs
      exact ⟨s,row j s hj hs,fun x hx => hrs x (hpr x hx),hqs⟩
    · have hsr := desc j i s r hj hi e (hRange j s hs) (hRange i r hr) hs hr
      exact ⟨r,row i r hi hr,hpr,fun x hx => hsr x (hqs x hx)⟩

/-- Construct one source-owned high filter meeting every member of the
actual covered dense pool. The source need not be externally transitive
or well founded. No generic over all subsets of the source is claimed. -/
theorem exists_source_owned_high_generic {Θ Q W E D anchor : A}
    (hΘ : CodedOrdinal R Θ) (nonempty : ∃ i, R i Θ) (hAnchor : R anchor Q)
    (hW : SetWF R Q (ordEdge R M W)) (hLin : OrderLinear R M Q W)
    (closed : CodedPrefixClosure R M Θ Q)
    (enumeration : FunctionCode R M E Θ D)
    (cover : ∀ d, R d D → ∃ i, R i Θ ∧ Edge R M E i d)
    (dense : ∀ d, R d D → CodedDenseSubset R Q d) :
    ∃ H, OwnedForcingFilter R Q H ∧ R anchor H ∧
      ∀ d, R d D → ∃ q, R q H ∧ R q d := by
  obtain ⟨F,hF,hDesc,hRow⟩ := exists_owned_dense_descent R M hΘ hAnchor hW hLin closed enumeration dense
  obtain ⟨H,hFilter,hH⟩ := exists_owned_filter_of_descent R M hΘ nonempty hF hDesc
  obtain ⟨i,hi⟩ := nonempty
  obtain ⟨p,hp,he⟩ := hF.total i hi
  have hAnch : R anchor H := (hH anchor).2 ⟨hAnchor,i,hi,p,he,(hRow i p hi hp he).1⟩
  refine ⟨H,hFilter,hAnch,?_⟩
  intro d hd
  obtain ⟨j,hj,ej⟩ := cover d hd
  obtain ⟨q,hq,eq⟩ := hF.total j hj
  exact ⟨q,(hH q).2 ⟨hq,j,hj,q,eq,fun _ h => h⟩,(hRow j q hj hq eq).2 d ej⟩

#print axioms exists_owned_dense_descent
#print axioms exists_owned_filter_of_descent
#print axioms exists_source_owned_high_generic
end KaragilaYuan.SyntacticForcingModel.InternalZF
