import KYOriginalSpector
import KYPortableGroundUltraChoice
import KYPortableGroundUltraLos
import KYSyntacticInternalRankBounds

/-! Discharge Spector's fiber-coding requirements with only internal ZF.
The graph of the fiber function is separated from I × P(⋃⋃L). -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

def spectorFiberAt {n} (L i a : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 a.succ) (pairMemAt L.succ i.succ 0))

def IsSpectorFiber (L i a : A) : Prop :=
  ∀ y, R y a ↔ ordEdge R M L i y

theorem realize_spectorFiberAt {n} (L i a : Fin n) (env : Fin n → A) :
    realize R (spectorFiberAt L i a) env ↔ IsSpectorFiber R M (env L) (env i) (env a) := by
  simp only [spectorFiberAt, IsSpectorFiber, ordEdge, Axioms.realize_all,
    Axioms.realize_equiv, realize, realize_pairMemAt_any R M]
  rfl

def spectorRowAt {n} (z K L : Fin n) : Formula n :=
  .ex (.ex (.and (.mem 1 K.succ.succ)
    (.and (spectorFiberAt L.succ.succ 1 0) (pairAt z.succ.succ 1 0))))

theorem realize_spectorRowAt {n} (z K L : Fin n) (env : Fin n → A) :
    realize R (spectorRowAt z K L) env ↔
      ∃ i a, R i (env K) ∧ IsSpectorFiber R M (env L) i a ∧ env z = pair R M i a := by
  simp only [spectorRowAt, realize, realize_spectorFiberAt R M, realize_pairAt_any R M]
  rfl

theorem exists_spector_fiber (L i : A) : ∃ a,
    sub R a (sUnion R M (sUnion R M L)) ∧ IsSpectorFiber R M L i a := by
  let B := sUnion R M (sUnion R M L)
  let θ : Def R (ordEdge R M L i) :=
    ⟨2,pairMemAt 1 2 0,![L,i],fun y => realize_pairMemAt_any R M 1 2 0 (extend y ![L,i])⟩
  refine ⟨sep R M B θ,fun y hy => ((mem_sep R M B θ y).1 hy).1,fun y => ?_⟩
  exact (mem_sep R M B θ y).trans ⟨And.right,
    fun h => ⟨second_mem_doubleUnion R M h,h⟩⟩

theorem spectorFiberCodec : Spector.FiberCodec (data R M K) R := by
  constructor
  · rintro X ⟨L,hL⟩
    let B := sUnion R M (sUnion R M L)
    let f : Index R K → A := fun i => Classical.choose (exists_spector_fiber R M L i.val)
    have hf (i : Index R K) : sub R (f i) B ∧ IsSpectorFiber R M L i.val (f i) :=
      Classical.choose_spec (exists_spector_fiber R M L i.val)
    let ψ : Def R (fun z => realize R (spectorRowAt (0 : Fin 3) 1 2) ![z,K,L]) :=
      ⟨2,spectorRowAt 0 1 2,![K,L],fun _ => Iff.rfl⟩
    let S := sep R M (product R M K (power R M B)) ψ
    have hS (z : A) :
        R z S ↔ ∃ i : Index R K, z = pair R M i.val (f i) := by
      rw [mem_sep R M]
      rw [realize_spectorRowAt R M]
      constructor
      · rintro ⟨_,i,a,hi,ha,e⟩
        let j : Index R K := ⟨i,hi⟩
        have eq : a = f j := ext R M _ _ (fun y => (ha y).trans ((hf j).2 y).symm)
        exact ⟨j,e.trans (congrArg (pair R M i) eq)⟩
      · rintro ⟨i,rfl⟩
        refine ⟨(mem_product R M _ _ _).2 ⟨i.val,f i,i.property,
          (mem_power R M _ _).2 (hf i).1,rfl⟩,i.val,f i,i.property,(hf i).2,rfl⟩
    let g : Representative R M K :=
      ⟨f,S,fun z => (hS z).trans
        ⟨fun ⟨i,hz⟩ => ⟨i,f i,hz,rfl⟩,
          fun ⟨i,y,hz,e⟩ => ⟨i,hz.trans (congrArg (pair R M i.val) e)⟩⟩⟩
    exact ⟨g,fun i y => ((hf i).2 y).trans (graphCode_edges R M K hL i y)⟩
  · rintro X ⟨D,hD,hrD⟩ f
    obtain ⟨L,hL⟩ := f.property
    let φ : Formula 2 := .ex (.ex (.and (.mem 1 3) (pairAt 2 1 0)))
    let ψ : Def R (fun z => realize R φ ![z,D]) :=
      ⟨1,φ,![D],fun _ => Iff.rfl⟩
    let S := sep R M L ψ
    refine ⟨S,fun z => ?_⟩
    have hd : realize R φ ![z,D] ↔ ∃ i y, R i D ∧ z = pair R M i y := by
      simp only [φ, realize, realize_pairAt_any R M]
      rfl
    rw [mem_sep R M]
    change R z L ∧ realize R φ ![z,D] ↔ _
    rw [hd]
    constructor
    · rintro ⟨hz,i,y,hi,ez⟩
      obtain ⟨j,w,ej,ew⟩ := (hL _).1 hz
      obtain ⟨ei,ey⟩ := pair_inj R M (ez.symm.trans ej)
      exact ⟨j,w,ej,(hrD j).1 (ei ▸ hi),ew⟩
    · rintro ⟨i,y,hz,hi,he⟩
      exact ⟨(hL _).2 ⟨i,y,hz,he⟩,i.val,y,(hrD i).2 hi,hz⟩

/-- This model-level endpoint needs no external well-foundedness of the
ZF model or of its ultrapower, and takes any internal ultrafilter. -/
theorem spector_theorem_2_5 (U : InternalU (data R M K)) :
    let C := sourceClosure R M K (actual_internal_rank_bounds R M)
    (Spector.DiagonalElementary C U ↔ UChoice U) ∧
    (Spector.Extensional (ultraMem C U) ↔ UChoice U) ∧
    (Spector.DetectsEmpty C U (InternalOmega.zero R M) ↔ UChoice U) :=
  Spector.theorem_2_5 (sourceClosure R M K (actual_internal_rank_bounds R M)) U
    (spectorFiberCodec R M K) (InternalOmega.not_mem_zero R M) (fun a b h => ext R M a b h)

#print axioms spectorFiberCodec
#print axioms spector_theorem_2_5
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
