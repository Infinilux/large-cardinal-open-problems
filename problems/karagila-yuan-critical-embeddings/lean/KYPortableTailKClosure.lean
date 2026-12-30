import KYPortableTailRepMatrix
import KYPortableTailSeedRead

/-! Internal κ-sequence closure of the literal candidate ultrapower
range. First choose an old matrix of representatives (old Choice);
in the target, apply the image of the matrix and then evaluate each
representative at the very same literal seed κ. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (Edge FunctionCode realize_arrowAt_any)
open CriticalSentenceParts (arrowAt)
open PortableCandidate (Certificate Value value_in_range value_owned diagonalMap diagonal_elementary_native)
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1750000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
local notation "Tgt" => ChartTarget (K:=K) (U:=U) R
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
variable (C : Certificate R M K U)
local notation "N" => (chartTarget_ZF R M C)
local notation "j" => (diagonalMap R M C)

theorem diagonal_edge_iff (f a b : A) :
    Edge S N (j f) (j a) (j b) ↔ Edge R M f a b := by
  have h := diagonal_elementary_native R M C (pairMemAt (0 : Fin 3) 1 2) ![f,a,b]
  exact (realize_pairMemAt_any S N 0 1 2 _).symm.trans
    (h.trans (realize_pairMemAt_any R M 0 1 2 _))

theorem diagonal_functionCode {f a b : A} (hf : FunctionCode R M f a b) :
    FunctionCode S N (j f) (j a) (j b) := by
  let φ : Formula 3 := arrowAt 0 1 2
  have h := diagonal_elementary_native R M C φ ![f,a,b]
  have h' := (realize_arrowAt_any R M 0 1 2 ![f,a,b]).2 hf
  exact (realize_arrowAt_any S N 0 1 2 _).1 (h.2 h')

private def evalTwiceAt {n} (T k a y : Fin n) : Formula n :=
  .ex ((pairMemAt T.succ a.succ 0).and (pairMemAt 0 k.succ y.succ))

private theorem realize_evalTwiceAt {n} (T k a y : Fin n) (ρ : Fin n → Tgt) :
    realize S (evalTwiceAt T k a y) ρ ↔ ∃ g,
      Edge S N (ρ T) (ρ a) g ∧ Edge S N g (ρ k) (ρ y) := by
  simp only [evalTwiceAt,realize,Edge,realize_pairMemAt_any S N]
  rfl

/-- Exact internal closure for old K-sequences. The two seed premises
are statements about *this* candidate chart's ordinary identity graph
and diagonal map, not closure axioms. -/
theorem chart_closed_under_old_K_sequences {I F B : A}
    (AC : NamedChoice R M) (seed : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (hFix : ∀ x, R x K → (j x).val=x)
    (hF : FunctionCode R M F K B)
    (hm : ∀ x y, R x K → Edge R M F x y → FiniteRowTransfer.Range R K U y) :
    FiniteRowTransfer.Range R K U F := by
  obtain ⟨D,T,hT,hM⟩ := exists_internal_rep_matrix R M C AC hF hm
  let k := literalK R M seed
  let P (i y : Tgt) := ∃ g, Edge S N (j T) i g ∧ Edge S N g k y
  have hRead (i : Tgt) (hi : S i k) (y : Tgt) : P i y ↔ Edge R M F i.val y.val := by
    obtain ⟨g,_,hg⟩ := hT.total i.val hi
    obtain ⟨z,hz,hv⟩ := hM i.val g hg
    let z' : Tgt := ⟨z,value_in_range R M hv⟩
    have e : j i.val=i := Subtype.ext (hFix i.val hi)
    have hStep : Edge S N (j T) i (j g) := e ▸ (diagonal_edge_iff R M C T i.val g).2 hg
    have hEval : Edge S N (j g) k z' := chart_edge_at_identity_seed R M C seed hv
    have hFunT := diagonal_functionCode R M C hT
    obtain ⟨Y,hY⟩ := value_owned R M hv
    have hFunG := diagonal_functionCode R M C
      (⟨hY.total,hY.entries,hY.single⟩ : FunctionCode R M g K Y)
    constructor
    · rintro ⟨w,hw,hw'⟩
      have ew := hFunT.single _ _ _ hw hStep
      have ez := hFunG.single _ _ _ (ew ▸ hw') hEval
      exact (congrArg Subtype.val ez).symm ▸ hz
    · intro hy
      have ey : z'=y := Subtype.ext (hF.single _ _ _ hz hy)
      exact ⟨j g,hStep,ey ▸ hEval⟩
  have nonemptyRow (i : Tgt) (hi : S i k) : ∃ y, P i y := by
    obtain ⟨y,_,hy⟩ := hF.total i.val hi
    exact ⟨⟨y,hm _ _ hi hy⟩,(hRead i hi _).2 hy⟩
  let φ : Formula 4 := evalTwiceAt 2 3 1 0
  have hφ (i y : Tgt) :
      realize S φ (extend y (extend i ![j T,k])) ↔ P i y :=
    realize_evalTwiceAt R M C 2 3 1 0 _
  obtain ⟨V,hV⟩ := collection_of_rank_bounds S N (actual_internal_rank_bounds S N)
    φ ![j T,k] k
  have hBound (i : Tgt) (hi : S i k) : ∃ y, S y V ∧ P i y := by
    obtain ⟨y,hy⟩ := nonemptyRow i hi
    obtain ⟨w,hw,h⟩ := hV i hi ⟨y,(hφ i y).2 hy⟩
    exact ⟨w,hw,(hφ i w).1 h⟩
  let ψ : Formula 3 := .ex (.ex ((pairAt 2 1 0).and (evalTwiceAt 3 4 1 0)))
  have hψ : Def S (fun p => ∃ i y, p=pair S N i y ∧ P i y) := by
    refine ⟨2,ψ,![j T,k],fun p => ?_⟩
    simp only [ψ,realize,P,realize_pairAt_any S N,realize_evalTwiceAt R M C]
    rfl
  obtain ⟨E,hE,hEnt⟩ := owned_graph_trace S N k V P hψ
  let inc := chartTarget_inclusion R M (K:=K) (U:=U)
  have hEq : inc.map E=F := by
    apply ext R M
    intro p
    constructor
    · intro hp
      obtain ⟨z,hz,hzp⟩ := inc.lift_member E p hp
      obtain ⟨i,y,hi,_,e⟩ := hEnt z hz
      have eEdge : Edge S N E i y := by
        change S (pair S N i y) E
        rw [← e]
        exact hz
      have hR := (hRead i hi y).1 ((hE _ _).1 eEdge).2.2
      have ep := (congrArg inc.map e).trans (inc.pair_map S R N M i y)
      change R (pair R M (inc.map i) (inc.map y)) F at hR
      rw [← ep,hzp] at hR
      exact hR
    · intro hp
      obtain ⟨i,y,hi,_,e⟩ := hF.entries p hp
      have hy : Edge R M F i y := by
        change R (pair R M i y) F
        rw [← e]
        exact hp
      let i' : Tgt := ⟨i,PortableCandidate.range_transitive R M K U hi k.property⟩
      let y' : Tgt := ⟨y,hm i y hi hy⟩
      obtain ⟨w,hw,hr⟩ := hBound i' hi
      have ew : w=y' := Subtype.ext (hF.single _ _ _ ((hRead i' hi w).1 hr) hy)
      have hEY : Edge S N E i' y' := (hE _ _).2
        ⟨hi,ew ▸ hw,(hRead i' hi y').2 hy⟩
      have hBack := (inc.mem_iff (pair S N i' y') E).2 hEY
      rw [inc.pair_map S R N M i' y'] at hBack
      exact e.symm ▸ hBack
  exact hEq ▸ E.property

#print axioms chart_closed_under_old_K_sequences
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
