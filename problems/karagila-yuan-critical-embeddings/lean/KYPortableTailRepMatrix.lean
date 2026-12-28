import KYPortableCandidateLos
import KYSyntacticOwnedInjection
import KYSyntacticSeedMeasure

/-! Internally collect a matrix of representatives for a literal old
sequence of members of the candidate range. Collection bounds the
witnesses by an old set; the source Choice theorem selects an old graph,
not an arbitrary external sequence of representatives. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalSeed (FunctionCode Edge)
open PortableCandidate (Certificate Value range_has_rep)
open KYGroundModel.PortableMeasure (NamedChoice)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1100000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}

def RepMatrixChoice (K U F i g : A) : Prop :=
  ∃ y, Edge R M F i y ∧ Value R M K U g y

private def matrixAt {n} (K U F i g : Fin n) : Formula n :=
  .ex ((pairMemAt F.succ i.succ 0).and
    (GlobalUltrapowerSentence.valueAt K.succ U.succ g.succ 0))

private theorem realize_matrixAt {n} (K U F i g : Fin n) (ρ : Fin n → A) :
    realize R (matrixAt K U F i g) ρ ↔ RepMatrixChoice R M (ρ K) (ρ U) (ρ F) (ρ i) (ρ g) := by
  simp only [matrixAt,realize,RepMatrixChoice,Edge,realize_pairMemAt_any R M,
    PortableCandidate.realize_value R M]
  rfl

theorem exists_internal_rep_matrix (C : Certificate R M K U) (AC : NamedChoice R M)
    {F B : A} (hF : FunctionCode R M F K B)
    (hm : ∀ i y, R i K → Edge R M F i y → FiniteRowTransfer.Range R K U y) :
    ∃ D T, FunctionCode R M T K D ∧
      ∀ i g, Edge R M T i g → RepMatrixChoice R M K U F i g := by
  let φ : Formula 5 := matrixAt 2 3 4 1 0
  have read (i g : A) :
      realize R φ (extend g (extend i ![K,U,F])) ↔ RepMatrixChoice R M K U F i g :=
    realize_matrixAt R M 2 3 4 1 0 _
  obtain ⟨D,hD⟩ := collection_of_rank_bounds R M (actual_internal_rank_bounds R M) φ ![K,U,F] K
  have ht (i : A) (hi : R i K) : ∃ g, R g D ∧ RepMatrixChoice R M K U F i g := by
    obtain ⟨y,_,hy⟩ := hF.total i hi
    obtain ⟨g,hg⟩ := range_has_rep R M C.proper.1.1 (hm i y hi hy)
    obtain ⟨h,hh,hprop⟩ := hD i hi ⟨g,(read i g).2 ⟨y,hy,hg⟩⟩
    exact ⟨h,hh,(read i h).1 hprop⟩
  let ψ : Formula 4 := .ex (.ex ((pairAt 2 1 0).and (matrixAt 3 4 5 1 0)))
  have hψ : Def R (fun p => ∃ i g, p=pair R M i g ∧ RepMatrixChoice R M K U F i g) := by
    refine ⟨3,ψ,![K,U,F],fun p => ?_⟩
    simp only [ψ,realize,realize_pairAt_any R M,realize_matrixAt R M]
    rfl
  obtain ⟨L,hL,hLEntries⟩ := owned_graph_trace R M K D _ hψ
  let X (i : Index R K) (g : A) := R g D ∧ RepMatrixChoice R M K U F i.val g
  have hLC : GraphCode R M K X L := by
    intro p
    constructor
    · intro hp
      obtain ⟨i,g,hi,hg,e⟩ := hLEntries _ hp
      have he : ordEdge R M L i g := by
        change R (pair R M i g) L
        rw [← e]
        exact hp
      exact ⟨⟨i,hi⟩,g,e,hg,((hL _ _).1 he).2.2⟩
    · rintro ⟨i,g,rfl,hg,hr⟩
      exact (hL _ _).2 ⟨i.property,hg,hr⟩
  obtain ⟨W,T,hT,hW⟩ := choiceGraph R M K AC hLC (fun i => ht i.val i.property)
  have hTE (i : Index R K) (g : A) := graphCode_edges R M K hT i g
  have hLD (i : Index R K) (g : A) (h : LeastRow R M L W i.val g) : X i g :=
    (graphCode_edges R M K hLC i g).1 h.1
  refine ⟨D,T,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    let I : Index R K := ⟨i,hi⟩
    obtain ⟨g,hg,_⟩ := hW I
    exact ⟨g,(hLD I g hg).1,(hTE I g).2 hg⟩
  · intro p hp
    obtain ⟨i,g,e,hg⟩ := (hT p).1 hp
    exact ⟨i.val,g,i.property,(hLD i g hg).1,e⟩
  · intro i g g' eg eg'
    obtain ⟨j,z,e,h⟩ := (hT _).1 eg
    obtain ⟨ei,egz⟩ := pair_inj R M e
    subst z
    let I : Index R K := ⟨i,ei.symm ▸ j.property⟩
    obtain ⟨x,_,hx⟩ := hW I
    exact (hx g ((hTE I g).1 eg)).trans (hx g' ((hTE I g').1 eg')).symm
  · intro i g eg
    obtain ⟨j,z,e,h⟩ := (hT _).1 eg
    obtain ⟨ei,egz⟩ := pair_inj R M e
    cases ei
    cases egz
    exact (hLD j g h).2

#print axioms exists_internal_rep_matrix
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
