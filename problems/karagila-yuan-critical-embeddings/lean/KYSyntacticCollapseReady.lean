import KYSyntacticCollapseClosure
import KYPortableNormalizeMeasure

/-! One entry from the exact source ZFC Choice and measurable formulas
to the actual collapse pool, its internal coded well-order, and its
proved closure. No extra well-order of the model's outer carrier. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open GlobalUltrapowerSentence (uncountableCardinalAt measureAt)
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed realize_namedChoice realize_measure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 950000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- The Choice formula yields an actual strict internal well-order.
The formula only constrains off-diagonal comparisons, so remove
any diagonal entries of its named relation. -/
theorem coded_wellOrder_of_namedChoice (AC : NamedChoice R M) (d : A) :
    ∃ L, SetWF R d (ordEdge R M L) ∧ OrderLinear R M d L := by
  obtain ⟨W,hW⟩ := AC d
  let φ : Formula 2 := .ex (.ex ((pairAt 2 1 0).and
    ((Formula.not (.eq 1 0)).and (pairMemAt 3 1 0))))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ (x≠y ∧ ordEdge R M W x y)) :=
    ⟨1,φ,![W],by
      intro p
      simp only [φ,ordEdge,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
      rfl⟩
  obtain ⟨L,hL,_⟩ := owned_graph_trace R M d d _ hφ
  have pairLeast (x y : A) (hx : R x d) (hy : R y d) :
      ∃! z, LeastNamed R M (upair R M x y) W z :=
    hW _ (fun z hz => ((mem_upair R M _ _ _).1 hz).elim
      (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy))
      ⟨x,(mem_upair R M _ _ _).2 (Or.inl rfl)⟩
  have direction (x y : A) (hx : R x d) (hy : R y d) (ex : ordEdge R M W x y)
      (ey : ordEdge R M W y x) : x=y := by
    obtain ⟨z,_,hOne⟩ := pairLeast x y hx hy
    have hX : LeastNamed R M (upair R M x y) W x :=
      ⟨(mem_upair R M _ _ _).2 (Or.inl rfl),fun u hu =>
        ((mem_upair R M _ _ _).1 hu).elim Or.inl (fun e => Or.inr (e.symm ▸ ex))⟩
    have hY : LeastNamed R M (upair R M x y) W y :=
      ⟨(mem_upair R M _ _ _).2 (Or.inr rfl),fun u hu =>
        ((mem_upair R M _ _ _).1 hu).elim (fun e => Or.inr (e.symm ▸ ey)) Or.inl⟩
    exact (hOne x hX).trans (hOne y hY).symm
  refine ⟨L,?_,?_⟩
  · intro X hX hNon
    obtain ⟨x,hx,_⟩ := hW X hX hNon
    refine ⟨x,hx.1,fun y hy hYX => ?_⟩
    obtain ⟨hyD,hxD,hne,hYX⟩ := (hL y x).1 hYX
    rcases hx.2 y hy with e|hXY
    · exact hne e
    · exact hne (direction y x hyD hxD hYX hXY)
  · intro x y hx hy
    by_cases eq : x=y
    · exact Or.inl eq
    · obtain ⟨z,hz,_⟩ := pairLeast x y hx hy
      rcases (mem_upair R M _ _ _).1 hz.1 with e|e
      · rw [e] at hz
        have hxY := (hz.2 y ((mem_upair R M _ _ _).2 (Or.inr rfl))).resolve_left
          (fun e => eq e.symm)
        exact Or.inr (Or.inl ((hL x y).2 ⟨hx,hy,eq,hxY⟩))
      · rw [e] at hz
        have hyX := (hz.2 x ((mem_upair R M _ _ _).2 (Or.inl rfl))).resolve_left eq
        exact Or.inr (Or.inr ((hL y x).2 ⟨hy,hx,fun e => eq e.symm,hyX⟩))

theorem exists_source_literal_collapse_ready
    (hAC : realize R groundWellOrderingSentence Axioms.emptyEnv)
    (D B : A) {n} (K Ω U : Fin n) (env : Fin n → A)
    (hK : realize R (uncountableCardinalAt K Ω) env)
    (hU : realize R (measureAt K U) env) :
    ∃ Q L, CodedCollapsePool R M (env K) D B Q ∧ SetWF R Q (ordEdge R M L) ∧
      OrderLinear R M Q L ∧ CodedClosedThrough R M (env K) Q := by
  have AC := (realize_namedChoice R M).1 hAC
  have hOrdinal := codedOrdinal_of_internal_uncountableCardinal R M K Ω env hK
  have hMeasure := (realize_measure R M K U env).1 hU
  obtain ⟨Q,hQ,hClosed⟩ := exists_literal_measured_collapse_closed R M AC D B hOrdinal hMeasure
  obtain ⟨L,hL,hLin⟩ := coded_wellOrder_of_namedChoice R M AC Q
  exact ⟨Q,L,hQ,hL,hLin,hClosed⟩

#print axioms coded_wellOrder_of_namedChoice
#print axioms exists_source_literal_collapse_ready
end KaragilaYuan.SyntacticForcingModel.InternalZF
