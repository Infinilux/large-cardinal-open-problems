import KYPortableMeasurePush

set_option Elab.async false
set_option maxHeartbeats 165000

/-! Normalize the same measured ordinal in any model of the exact
repository source theory, including externally ill-founded or
ω-nonstandard models. No GCH or genericity is asserted here. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel
open InternalZF InternalOmega
open ZFSyntax GroundDischarge GroundHS CriticalSentenceParts UltrapowerSentence
open GlobalUltrapowerSentence Q42Theory
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def composePairF : Formula 3 :=
  .ex (.ex (.ex ((pairAt 3 2 1).and ((pairMemAt 4 2 0).and (pairMemAt 5 0 1)))))

private theorem realize_composePair (p x y F G : A) (he : p=pair R M x y) :
    realize R composePairF (vec3 p F G) ↔ ∃ z, edge R M F x z ∧ edge R M G z y := by
  simp only [composePairF,realize,realize_pairAt_any R M,realize_pairMemAt_any R M]
  change (∃ a b c, p=pair R M a b ∧ edge R M F a c ∧ edge R M G c b) ↔ _
  constructor
  · rintro ⟨a,b,c,eq,ea,eb⟩
    obtain ⟨rfl,rfl⟩ := pair_inj R M (he.symm.trans eq)
    exact ⟨c,ea,eb⟩
  · rintro ⟨c,ea,eb⟩
    exact ⟨x,y,c,he,ea,eb⟩

theorem graph_compose {K F G : A} (hF : Graph R M F K K) (hG : Graph R M G K K) :
    ∃ H, Graph R M H K K ∧ ∀ x y, R x K → R y K →
      (edge R M H x y ↔ ∃ z, edge R M F x z ∧ edge R M G z y) := by
  let H := sep R M (product R M K K)
    (show Def R (fun p => realize R composePairF (vec3 p F G)) from
      ⟨2,composePairF,vec2 F G,fun _ => Iff.rfl⟩)
  have row (x y : A) : edge R M H x y ↔ (R x K ∧ R y K) ∧
      ∃ z, edge R M F x z ∧ edge R M G z y :=
    (mem_sep R M _ _ _).trans ((pair_mem_product R M _ _ _ _).and (realize_composePair R M _ x y F G rfl))
  refine ⟨H,⟨?_,?_,?_⟩,fun x y hx hy => (row x y).trans (and_iff_right ⟨hx,hy⟩)⟩
  · intro x hx
    obtain ⟨z,hz,he⟩ := hF.total x hx
    obtain ⟨y,hy,hy'⟩ := hG.total z hz
    exact ⟨y,hy,(row x y).2 ⟨⟨hx,hy⟩,z,he,hy'⟩⟩
  · intro p hp
    exact (mem_product R M _ _ _).1 ((mem_sep R M _ _ _).1 hp).1
  · intro x y z hy hz
    obtain ⟨_,u,hu,huy⟩ := (row x y).1 hy
    obtain ⟨_,v,hv,hvz⟩ := (row x z).1 hz
    exact hG.single u y z huy ((hF.single x u v hu hv).symm ▸ hvz)

theorem push_pressesDown {K U F V : A}
    (hK : CodedOrdinal R K) (hU : CompleteMeasure R M K U) (hF : Graph R M F K K)
    (hLeast : ∀ G, Graph R M G K K → LargeMem R M K U G F → ¬ Unbounded R M K U G)
    (hV : IsPush R M K U F V) : PressesDown R M K V := by
  intro G hG S hS hReg
  obtain ⟨H,hH,hCompose⟩ := graph_compose R M hF hG
  have hCmp : LargeMem R M K U H F := by
    obtain ⟨A₀,hA⟩ := exists_trace R M K (pointAt true 0 1 2) (vec2 H F)
    have hA' : IsTrace R K A₀ (fun i => PointMem R M i H F) := fun i =>
      (hA i).trans (Iff.rfl.and (realize_point_mem R M 0 1 2 (vec3 i H F)))
    apply large_mono R M hU ((hV S).1 hS).2 hA'
    intro i hi hs
    obtain ⟨y,hy,hiy⟩ := hF.total i hi
    obtain ⟨x,hx,hyx⟩ := hG.total y hy
    have hyS := (preimage_read R M hF hiy).1 hs
    exact ⟨x,y,(hCompose i x hi hx).2 ⟨y,hiy,hyx⟩,hiy,hReg y hyS x hyx⟩
  obtain ⟨b,hb,hConst⟩ := bounded_constant R M hK hU hH (hLeast H hH hCmp)
  obtain ⟨B,hB⟩ := exists_trace R M K (pairMemAt 1 0 2) (vec2 G b)
  have hB' : IsTrace R K B (fun y => edge R M G y b) := fun y =>
    (hB y).trans (Iff.rfl.and (realize_pairMemAt_any R M 1 0 2 (vec3 y G b)))
  refine ⟨b,hb,B,(hV B).2 ⟨trace_sub R hB',?_⟩,hB'⟩
  refine large_congr R hConst (fun i hi => ?_)
  obtain ⟨y,hy,hiy⟩ := hF.total i hi
  rw [preimage_read R M hF hiy,hB' y]
  constructor
  · intro h
    obtain ⟨z,hz,hzb⟩ := (hCompose i b hi hb).1 h
    exact ⟨hy,hF.single i z y hz hiy ▸ hzb⟩
  · rintro ⟨_,hyb⟩
    exact (hCompose i b hi hb).2 ⟨y,hiy,hyb⟩

/-- Same-κ normality over arbitrary models, not only transitive ZFSet. -/
theorem normalize_internal (AC : NamedChoice R M) {K U : A}
    (hωK : R (omega R M) K) (hK : CodedOrdinal R K) (hU : CompleteMeasure R M K U) :
    ∃ F V, Graph R M F K K ∧ IsPush R M K U F V ∧ CompleteMeasure R M K V ∧ PressesDown R M K V := by
  obtain ⟨F,hF,hUnbounded,hLeast⟩ := least_unbounded R M AC hωK hK hU
  obtain ⟨V,hV⟩ := actual_push R M K U F
  exact ⟨F,V,hF,hV,push_measure R M hU hF hUnbounded hV,push_pressesDown R M hK hU hF hLeast hV⟩

#print axioms normalize_internal
end KYGroundModel.PortableMeasure

