import KYPortableFactorGraph
import KYSyntacticSeedFactor

/-! In the same symmetric model, the owned map restriction supplied
by amenability and the literal seed trace supply actual well-founded
bounded ultrapower relations. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure (CompleteMeasure Graph edge)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R) (j : A → B)

theorem point_evaluation_of_end_image {D L : A} (σ : B)
    (image : ∀ f g, edge R M L f g ↔ R f D ∧ g=e.map (j f))
    (eval : ∀ f, R f D → ∃! y, edge S N (j f) σ y) :
    ∃ F Y, Graph R M F D Y ∧ ∀ f y, edge R M F f y ↔
      R f D ∧ ∃ z, edge S N (j f) σ z ∧ e.map z=y := by
  have point (f y : A) (hf : R f D) :
      (∃ g, edge R M L f g ∧ edge R M g (e.map σ) y) ↔
      ∃ z, edge S N (j f) σ z ∧ e.map z=y := by
    constructor
    · rintro ⟨g,hg,hey⟩
      have eg := ((image f g).1 hg).2
      change R (pair R M (e.map σ) y) g at hey
      obtain ⟨p,hp,ep⟩ := e.lift_member (j f) (pair R M (e.map σ) y) (eg ▸ hey)
      obtain ⟨q,_,eq⟩ := e.lift_member p (upair R M (e.map σ) y)
        (ep.symm ▸ (mem_upair R M _ _ _).2 (.inr rfl))
      obtain ⟨z,_,ez⟩ := e.lift_member q y
        (eq.symm ▸ (mem_upair R M _ _ _).2 (.inr rfl))
      have hPair : pair S N σ z=p :=
        e.map.injective ((e.pair_map S R N M σ z).trans (ez.symm ▸ ep.symm))
      refine ⟨z,?_,ez⟩
      change S (pair S N σ z) (j f)
      rw [hPair]
      exact hp
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.map (j f),(image f _).2 ⟨hf,rfl⟩,?_⟩
      change R (pair R M (e.map σ) (e.map z)) (e.map (j f))
      rw [← e.pair_map S R N M σ z]
      exact (e.mem_iff _ _).2 hz
  obtain ⟨F,Y,hF,hF'⟩ := exists_owned_point_evaluation R M (D:=D) (L:=L) (k:=e.map σ)
    (fun f hf => by
      obtain ⟨y,hy,one⟩ := eval f hf
      refine ⟨e.map y,(point f _ hf).2 ⟨y,hy,rfl⟩,?_⟩
      intro z hz
      obtain ⟨w,hw,ew⟩ := (point f z hf).1 hz
      exact ew.symm.trans (congrArg e.map (one w hw)))
  exact ⟨F,Y,hF,fun f y => (hF' f y).trans (and_congr_right (fun hf => point f y hf))⟩

include N in
theorem derived_seed_bounded_wf {K U T : A} (hU : CompleteMeasure R M K U)
    (C : QuotientChart R M K U T) (elem : Elementary R S j)
    (σ : B) (inside : S σ (j K))
    (seed : ∀ a, R a U ↔ sub R a K ∧ S σ (j a))
    (images : ∃ L, ∀ f g, edge R M L f g ↔ R f C.raw ∧ g=e.map (j f)) :
    SetWF R C.classes (ordEdge R M C.membership) := by
  obtain ⟨L,hL⟩ := images
  let castFun (f : A) (hf : R f C.raw) : FunctionCode R M f K T :=
    let cf := (C.pool f).1 hf
    ⟨cf.total,cf.entries,cf.single⟩
  have eval (f : A) (hf : R f C.raw) : ∃! y, edge S N (j f) σ y := by
    have h := (function_map R M S N j elem f K T).2 (castFun f hf)
    obtain ⟨y,_,he⟩ := h.total σ inside
    exact ⟨y,he,fun z hz => h.single σ z y hz he⟩
  obtain ⟨F,Y,graph,read⟩ := point_evaluation_of_end_image R M S N e j σ hL eval
  apply C.wellFounded_of_owned_raw_factor R M hU graph
  · intro a b x y ha hb ex ey hEq
    obtain ⟨_,x',hx,ex'⟩ := (read a x).1 ex
    obtain ⟨_,y',hy,ey'⟩ := (read b y).1 ey
    obtain ⟨E,hEU,hr⟩ := ((C.eqv_spec a b).1 hEq).2
    have hr' (i : A) : R i E ↔ R i K ∧ ∃ v, Edge R M a i v ∧ Edge R M b i v := by
      refine (hr i).trans (and_congr_right' ?_)
      exact ⟨fun ⟨v,w,ev,ew,h⟩ => ⟨v,ev,h.symm ▸ ew⟩,fun ⟨v,ev,ew⟩ => ⟨v,v,ev,ew,rfl⟩⟩
    have eq := (factor_eq_iff_seedLarge R M S N j elem K U a b T T E σ x' y'
      inside seed (castFun a ha) (castFun b hb) hx hy hr').2 hEU
    exact ex'.symm.trans ((congrArg e.map eq).trans ey')
  · intro a b x y ha hb ex ey hMem
    obtain ⟨_,x',hx,ex'⟩ := (read a x).1 ex
    obtain ⟨_,y',hy,ey'⟩ := (read b y).1 ey
    obtain ⟨E,hEU,hr⟩ := ((C.lower_spec a b).1 hMem).2
    have hr' (i : A) : R i E ↔ R i K ∧ ∃ v w, Edge R M a i v ∧ Edge R M b i w ∧ R v w := hr i
    have hm := (factor_mem_iff_seedLarge R M S N j elem K U a b T T E σ x' y'
      inside seed (castFun a ha) (castFun b hb) hx hy hr').2 hEU
    exact ex' ▸ ey' ▸ (e.mem_iff _ _).2 hm

#print axioms point_evaluation_of_end_image
#print axioms derived_seed_bounded_wf
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
