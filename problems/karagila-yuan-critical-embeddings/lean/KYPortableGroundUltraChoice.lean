import KYPortableGroundUltraData
import KYPortableNormalizeMeasure

/-! Choose a literal source-model function from each bounded coded
fiber. Externally choosing witnesses alone would not prove the graph
is admitted; here it is a specific internal Separation of L. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PriorGroundUltrapower (leastPairF leastRowAt)
open KYGroundModel.PortableMeasure (NamedChoice LeastNamed CompleteMeasure)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1150000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

def LeastRow (L W i y : A) : Prop :=
  ordEdge R M L i y ∧ ∀ z, ordEdge R M L i z → z=y ∨ ordEdge R M W y z

theorem realize_owned_leastRowAt {n} (L W i y : Fin n) (ρ : Fin n → A) :
    realize R (leastRowAt L W i y) ρ ↔ LeastRow R M (ρ L) (ρ W) (ρ i) (ρ y) := by
  simp only [leastRowAt,LeastRow,ordEdge,Axioms.realize_all,Axioms.realize_imp,
    Axioms.realize_disj,realize,realize_pairMemAt_any R M]
  rfl

theorem realize_owned_leastPairF (L W i y : A) :
    realize R leastPairF (extend (pair R M i y) ![L,W]) ↔ LeastRow R M L W i y := by
  simp only [leastPairF,realize,realize_pairAt_any R M,realize_owned_leastRowAt R M]
  change (∃ a b, pair R M i y=pair R M a b ∧ LeastRow R M L W a b) ↔ _
  exact ⟨by rintro ⟨a,b,he,h⟩; obtain ⟨rfl,rfl⟩ := pair_inj R M he; exact h,
    fun h => ⟨i,y,rfl,h⟩⟩

theorem second_mem_doubleUnion {L i y : A} (h : ordEdge R M L i y) :
    R y (sUnion R M (sUnion R M L)) := by
  apply (mem_sUnion R M _ _).2
  refine ⟨upair R M i y,?_ ,(mem_upair R M _ _ _).2 (.inr rfl)⟩
  exact (mem_sUnion R M _ _).2 ⟨pair R M i y,h,(mem_upair R M _ _ _).2 (.inr rfl)⟩

theorem choiceGraph (AC : NamedChoice R M) {L : A} {X : Index R K → A → Prop}
    (hL : GraphCode R M K X L) (total : ∀ i, ∃ y, X i y) :
    ∃ W T,
      GraphCode R M K (fun i y => LeastRow R M L W i.val y) T ∧
      ∀ i : Index R K, ∃! y, LeastRow R M L W i.val y := by
  let B := sUnion R M (sUnion R M L)
  obtain ⟨W,hW⟩ := AC B
  let ψ : Def R (fun z => realize R leastPairF (extend z ![L,W])) :=
    ⟨2,leastPairF,![L,W],fun _ => Iff.rfl⟩
  let T := sep R M L ψ
  have hT (z : A) : R z T ↔ R z L ∧ realize R leastPairF (extend z ![L,W]) :=
    mem_sep R M L ψ z
  refine ⟨W,T,?_,?_⟩
  · intro z
    refine (hT z).trans ⟨?_,?_⟩
    · rintro ⟨hz,hz'⟩
      obtain ⟨i,y,rfl,_⟩ := (hL z).1 hz
      exact ⟨i,y,rfl,(realize_owned_leastPairF R M L W i.val y).1 hz'⟩
    · rintro ⟨i,y,rfl,h⟩
      exact ⟨h.1,(realize_owned_leastPairF R M L W i.val y).2 h⟩
  · intro i
    let θ : Def R (ordEdge R M L i.val) :=
      ⟨2,pairMemAt 1 2 0,![L,i.val],fun y =>
        realize_pairMemAt_any R M 1 2 0 (extend y ![L,i.val])⟩
    let D := sep R M B θ
    have hD (y : A) : R y D ↔ ordEdge R M L i.val y :=
      (mem_sep R M B θ y).trans ⟨And.right,fun h => ⟨second_mem_doubleUnion R M h,h⟩⟩
    have hsub : sub R D B := fun y hy => second_mem_doubleUnion R M ((hD y).1 hy)
    have hne : ∃ y, R y D := by
      obtain ⟨y,hy⟩ := total i
      exact ⟨y,(hD y).2 ((graphCode_edges R M K hL i y).2 hy)⟩
    obtain ⟨y,hy,hOne⟩ := hW D hsub hne
    have same (z : A) : LeastNamed R M D W z ↔ LeastRow R M L W i.val z := by
      simp only [LeastNamed,LeastRow,hD]
      rfl
    exact ⟨y,(same y).1 hy,fun z hz => hOne z ((same z).2 hz)⟩

theorem source_uChoice (AC : NamedChoice R M) {U : A}
    (hU : CompleteMeasure R M K U) : UChoice (measure R M K hU) := by
  rintro X ⟨L,hL⟩ hTotal
  obtain ⟨W,T,hT,hS⟩ := choiceGraph R M K AC hL hTotal
  refine ⟨fun _ => True,fun i y => LeastRow R M L W i.val y,
    (data R M K).wholeOK,(measure R M K hU).whole,⟨T,hT⟩,?_ ,?_⟩
  · intro i _
    exact hS i
  · intro i y h
    exact ⟨trivial,(graphCode_edges R M K hL i y).1 h.1⟩

#print axioms choiceGraph
#print axioms source_uChoice
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

