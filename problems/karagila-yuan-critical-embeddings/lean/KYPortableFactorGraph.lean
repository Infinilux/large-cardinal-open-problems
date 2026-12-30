import KYPortableFactorWellFounded
import KYSyntacticEndExtension

/-! Form a bounded, genuinely owned factor graph by composing the
owned restriction of the lifted embedding with point evaluation
at the transported seed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def evaluateImageAt {n} (L k f y : Fin n) : Formula n :=
  .ex ((pairMemAt L.succ f.succ 0).and (pairMemAt 0 k.succ y.succ))

theorem realize_evaluateImageAt {n} (L k f y : Fin n) (ρ : Fin n → A) :
    realize R (evaluateImageAt L k f y) ρ ↔
      ∃ g, edge R M (ρ L) (ρ f) g ∧ edge R M g (ρ k) (ρ y) := by
  simp only [evaluateImageAt,realize,realize_pairMemAt_any R M,edge]
  rfl

theorem exists_owned_point_evaluation {D L k : A}
    (row : ∀ f, R f D → ∃! y, ∃ g, edge R M L f g ∧ edge R M g k y) :
    ∃ F Y, Graph R M F D Y ∧ ∀ f y, edge R M F f y ↔
      R f D ∧ ∃ g, edge R M L f g ∧ edge R M g k y := by
  let ψ : Formula 4 := evaluateImageAt 2 3 1 0
  have exp (f y : A) : realize R ψ (extend y (extend f ![L,k])) ↔
      ∃ g, edge R M L f g ∧ edge R M g k y :=
    realize_evaluateImageAt R M _ _ _ _ _
  obtain ⟨Y,hY⟩ := replace_range R M D ψ ![L,k] (fun f hf => by
    obtain ⟨y,hy,one⟩ := row f hf
    exact ⟨y,(exp f y).2 hy,fun z hz => one z ((exp f z).1 hz)⟩)
  let test := fun f y => ∃ g, edge R M L f g ∧ edge R M g k y
  let guard : Def R (fun p => ∃ f y, p=pair R M f y ∧ test f y) := by
    refine ⟨2,.ex (.ex ((pairAt 2 1 0).and (evaluateImageAt 3 4 1 0))),![L,k],?_⟩
    intro p
    simp only [test,realize,realize_pairAt_any R M,realize_evaluateImageAt R M]
    rfl
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M D Y test guard
  have hXY (f y : A) (hf : R f D) (hy : test f y) : R y Y :=
    (hY y).2 ⟨f,hf,(exp f y).2 hy⟩
  refine ⟨F,Y,⟨?_,hEnt,?_⟩,fun f y => ?_⟩
  · intro f hf
    obtain ⟨y,hy,_⟩ := row f hf
    exact ⟨y,hXY f y hf hy,(hF f y).2 ⟨hf,hXY f y hf hy,hy⟩⟩
  · intro f y z hy hz
    obtain ⟨hf,_,ey⟩ := (hF f y).1 hy
    obtain ⟨_,_,ez⟩ := (hF f z).1 hz
    obtain ⟨a,_,one⟩ := row f hf
    exact (one y ey).trans (one z ez).symm
  · exact (hF f y).trans ⟨fun ⟨hf,_,h⟩ => ⟨hf,h⟩,
      fun ⟨hf,h⟩ => ⟨hf,hXY f y hf h,h⟩⟩

#print axioms exists_owned_point_evaluation
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
