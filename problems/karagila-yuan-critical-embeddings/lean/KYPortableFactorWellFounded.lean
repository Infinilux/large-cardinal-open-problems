import KYSyntacticOwnedInjection
import KYPortableBoundedGroundUltraQuotient

/-! For positive Q4.2 in the choiceless symmetric model: an actual
owned bounded factor graph gives internal well-foundedness. No use of
ground Choice, absolute well-foundedness, or dependent choice. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem setWF_of_owned_factor {D L F Y : A} (g : Graph R M F D Y)
    (pres : ∀ a b x y, edge R M F a x → edge R M F b y →
      ordEdge R M L a b → R x y) :
    SetWF R D (ordEdge R M L) := by
  intro X hX hNE
  let rel : Def R (fun y => ∃ x, R x X ∧ edge R M F x y) :=
    ⟨2,.ex ((Formula.mem 0 2).and (pairMemAt 3 0 1)),![X,F],fun _ => by
      simp only [realize,realize_pairMemAt_any R M,edge]; rfl⟩
  let I := sep R M Y rel
  have hI : ∀ y, R y I ↔ R y Y ∧ ∃ x, R x X ∧ edge R M F x y :=
    mem_sep R M Y rel
  have nonempty : ∃ y, R y I := by
    obtain ⟨a,ha⟩ := hNE
    obtain ⟨y,hy,he⟩ := g.total a (hX a ha)
    exact ⟨y,(hI y).2 ⟨hy,a,ha,he⟩⟩
  obtain ⟨y,hy,hmin⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) I nonempty
  obtain ⟨_,a,ha,haF⟩ := (hI y).1 hy
  refine ⟨a,ha,?_⟩
  intro b hb hab
  obtain ⟨x,hx,hbF⟩ := g.total b (hX b hb)
  exact hmin x (pres b a x y hbF haF hab) ((hI x).2 ⟨hx,b,hb,hbF⟩)

theorem QuotientChart.wellFounded_of_owned_raw_factor {K U B F Y : A}
    (hU : CompleteMeasure R M K U) (C : QuotientChart R M K U B)
    (g : Graph R M F (C.raw) Y)
    (factorEq : ∀ a b x y, R a C.raw → R b C.raw → edge R M F a x → edge R M F b y →
      ordEdge R M C.eqv a b → x=y)
    (factorMem : ∀ a b x y, R a C.raw → R b C.raw → edge R M F a x → edge R M F b y →
      ordEdge R M C.lower a b → R x y) :
    SetWF R C.classes (ordEdge R M C.membership) := by
  let hit := fun c y => ∃ a, R a c ∧ edge R M F a y
  let guard : Def R (fun p => ∃ c y, p=pair R M c y ∧ hit c y) := by
    refine ⟨1,.ex (.ex ((pairAt 2 1 0).and (.ex ((Formula.mem 0 2).and (pairMemAt 4 0 1))))),
      fun _ => F,?_⟩
    intro p
    simp only [hit,realize,realize_pairAt_any R M,realize_pairMemAt_any R M,edge]
    rfl
  obtain ⟨Q,hQ,hEnt⟩ := owned_graph_trace R M C.classes Y hit guard
  have rel (c : A) (hc : R c C.classes) (a b : A) (ha : R a c) (hb : R b c) :
      ordEdge R M C.eqv a b := by
    have pa := C.class_member_raw R M hc ha
    have pb := C.class_member_raw R M hc hb
    let c' : {c : A // R c C.classes} := ⟨c,hc⟩
    have eq := (C.evaluate_of_mem R M hU c' ha).symm.trans (C.evaluate_of_mem R M hU c' hb)
    exact (C.rawValue_eq R M hU pa pb).1 eq
  have graph : Graph R M Q C.classes Y := by
    refine ⟨?_,hEnt,?_⟩
    · intro c hc
      obtain ⟨a,ha,_,hac⟩ := C.raw_of_class R M hU hc
      obtain ⟨y,hy,hF⟩ := g.total a ha
      exact ⟨y,hy,(hQ c y).2 ⟨hc,hy,a,hac,hF⟩⟩
    · intro c x y hx hy
      obtain ⟨hc,_,a,ha,haF⟩ := (hQ c x).1 hx
      obtain ⟨_,_,b,hb,hbF⟩ := (hQ c y).1 hy
      exact factorEq a b x y (C.class_member_raw R M hc ha)
        (C.class_member_raw R M hc hb) haF hbF (rel c hc a b ha hb)
  apply setWF_of_owned_factor R M graph
  intro c d x y hx hy hcd
  obtain ⟨hc,_,a,ha,haF⟩ := (hQ c x).1 hx
  obtain ⟨hd,_,b,hb,hbF⟩ := (hQ d y).1 hy
  let c' : {c : A // R c C.classes} := ⟨c,hc⟩
  let d' : {c : A // R c C.classes} := ⟨d,hd⟩
  have pa := C.class_member_raw R M hc ha
  have pb := C.class_member_raw R M hd hb
  have tm := (C.evaluate_mem R M hU c' d').2 hcd
  have rawm : actualMem R M K hU (C.rawValue R M hU a pa) (C.rawValue R M hU b pb) := by
    rw [← C.evaluate_of_mem R M hU c' ha,← C.evaluate_of_mem R M hU d' hb]
    exact tm
  exact factorMem a b x y pa pb haF hbF ((C.rawValue_mem R M hU pa pb).1 rawm)

#print axioms setWF_of_owned_factor
#print axioms QuotientChart.wellFounded_of_owned_raw_factor
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
