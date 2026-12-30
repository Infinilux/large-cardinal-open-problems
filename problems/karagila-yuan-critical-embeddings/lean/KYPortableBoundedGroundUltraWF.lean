import KYPortableBoundedGroundUltraBase
import KYPortableMeasureWF

/-! Internal well-foundedness of reduced membership on bounded
functions into an arbitrary object B. The earlier ordinal case
KYPortableMeasureWF is reused for the coded predecessor choice,
the internal omega iteration, and κ-complete trace intersections. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax UltrapowerSentence
open InternalOmega
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def boundedStepF : Formula 3 :=
  .ex (.ex (.ex ((successorAt 4 2).and
    ((pairMemAt 5 4 1).and ((pairMemAt 5 2 0).and (pointAt true 3 0 1))))))

private theorem realize_boundedStepF (i n T : A) :
    realize R boundedStepF (vec3 i n T) ↔
      ∃ j f g, j=succ R M n ∧ edge R M T n f ∧ edge R M T j g ∧ PointMem R M i g f := by
  simp only [boundedStepF,realize,realize_successorAt R M,realize_pairMemAt_any R M,realize_point_mem R M]
  rfl

private def boundedRangeF : Formula 4 :=
  boundedEx 3 (.ex ((pairMemAt 4 1 0).and (pairMemAt 0 3 2)))

private theorem realize_boundedRangeF (y i T Ω : A) :
    realize R boundedRangeF (vec4 y i T Ω) ↔ ∃ n, R n Ω ∧
      ∃ f, edge R M T n f ∧ edge R M f i y := by
  simp only [boundedRangeF,realize_bEx,realize,realize_pairMemAt_any R M]
  rfl

/-- Inside the original ZFC model, no actual internal ω-sequence of
bounded representatives strictly descends by reduced membership. The
pointwise range is separated from B, not from the measure index K. -/
theorem no_bounded_descending_seq {K U B D T : A}
    (hωK : R (omega R M) K) (hU : CompleteMeasure R M K U)
    (hT : Graph R M T (omega R M) D) (hPool : ∀ f, R f D → Graph R M f K B)
    (desc : ∀ n, R n (omega R M) → ∀ f g, edge R M T n f → edge R M T (succ R M n) g →
      largeComparison R M true K U g f) : False := by
  let Ω := omega R M
  have hΩ := omega_inductive R M
  have each (n : A) (hn : R n Ω) : Large R K U (fun i => realize R boundedStepF (vec3 i n T)) := by
    obtain ⟨f,_,hf⟩ := hT.total n hn
    obtain ⟨g,_,hg⟩ := hT.total (succ R M n) (hΩ.2 n hn)
    refine large_congr R (desc n hn f g hf hg) (fun i _ => ?_)
    refine ⟨fun h => (realize_boundedStepF R M i n T).2 ⟨_,f,g,rfl,hf,hg,h⟩,?_⟩
    intro h
    obtain ⟨j,f',g',rfl,hf',hg',hPt⟩ := (realize_boundedStepF R M i n T).1 h
    have ef : f'=f := hT.single _ _ _ hf' hf
    have eg : g'=g := hT.single _ _ _ hg' hg
    exact ef ▸ eg ▸ hPt
  obtain ⟨S,hs,hS⟩ := large_bounded_all R M hU hωK boundedStepF (extend T emptyEnv) each
  obtain ⟨i,hi⟩ := (hU.proper.2 S hs).2
  obtain ⟨hiK,hiAll⟩ := (hS i).1 hi
  let ψ : Def R (fun y => ∃ n, R n Ω ∧ ∃ f, edge R M T n f ∧ edge R M f i y) :=
    ⟨3,boundedRangeF,vec3 i T Ω,fun y => realize_boundedRangeF R M y i T Ω⟩
  let V := sep R M B ψ
  have read (y : A) : R y V ↔ R y B ∧ ∃ n, R n Ω ∧ ∃ f, edge R M T n f ∧ edge R M f i y :=
    mem_sep R M _ _ _
  obtain ⟨f,hf,hf'⟩ := hT.total (zero R M) hΩ.1
  obtain ⟨y,hy,hy'⟩ := (hPool f hf).total i hiK
  obtain ⟨v,hv,hmin⟩ := membership_setWF R M B V (fun w hw => ((read w).1 hw).1)
    ⟨y,(read y).2 ⟨hy,_,hΩ.1,_,hf',hy'⟩⟩
  obtain ⟨_,n,hn,f₀,hf₀,hv₀⟩ := (read v).1 hv
  obtain ⟨j,g₀,g₁,rfl,hg₀,hg₁,x,y,hx,hy,hxy⟩ :=
    (realize_boundedStepF R M i n T).1 (hiAll n hn)
  have e₀ : g₀=f₀ := hT.single _ _ _ hg₀ hf₀
  have ev : y=v := (hPool f₀ (edge_read R M hT hf₀).2).single _ _ _ (e₀ ▸ hy) hv₀
  have hxB := (edge_read R M (hPool g₁ (edge_read R M hT hg₁).2) hx).2
  exact hmin x ((read x).2 ⟨hxB,_,hΩ.2 n hn,_,hg₁,hx⟩) (ev ▸ hxy)

theorem bounded_raw_setWF (AC : NamedChoice R M) {K U B D L : A}
    (hωK : R (omega R M) K) (hU : CompleteMeasure R M K U)
    (pool : BoundPool R M K B D) (ordCode : RawCmpCode R M true K U D L) :
    SetWF R D (ordEdge R M L) := by
  intro d subd hne
  by_contra! hn
  obtain ⟨x,hx⟩ := hne
  obtain ⟨G,hG,hChoose⟩ := choose_named_predecessor R M AC d L hn
  obtain ⟨T,hT,_,desc⟩ := internal_omega_iteration R M hx hG
  refine no_bounded_descending_seq R M hωK hU hT (fun f hf => (pool f).1 (subd f hf)) ?_
  intro n hn f g hf hg
  exact ((ordCode g f).1 (hChoose f g (desc n hn f g hf hg))).2

#print axioms no_bounded_descending_seq
#print axioms bounded_raw_setWF
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

