import KYCor26GeneratedMeasure
import KYCor26BinaryDecisions
import KYOriginalHighClosure
import KYPortableNativeGeneric
import KYOriginal33PreserveCard
import KYCor26SmallRequestCover

/-! A literal small symmetric forcing preserves the old ultrafilter
by generation. Both sides of the definition use the same generic W. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open PortableMeasure
open PortableEaston (CodedStrongLimit)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "Laws" => native_code_laws R M Q G I Inc Act
local notation "B₀" => codeFrame R nativeLanguage d Laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d Laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨Laws⟩
variable (ht : R top Q) (j₀ : A) (hj₀ : R j₀ I)
variable (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
variable (htop : ∀ p, R p Q → le R p top)
local notation "ck" => literalCheck R M Q G I Inc Act top ht j₀ hj₀ fixedTop

def refinesValueAt : Formula 3 :=
  Axioms.all (Axioms.imp (pairMemAt 1 2 0) (subAt 3 0))

theorem realize_refinesValueAt {X : Type u} (S : X → X → Prop) (N : WModelOfZF S) (ρ : Fin 3 → X) :
    realize S refinesValueAt ρ ↔ ∀ z, PortableMeasure.edge S N (ρ 0) (ρ 1) z → sub S (ρ 2) z := by
  simp only [refinesValueAt,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any S N,
    realize_subAt S,PortableMeasure.edge]
  rfl

include htop in
theorem small_native_generated_measure {K U b J : A}
    (hU : CompleteMeasure R M K U) (hK : CodedOrdinal R K) (strong : CodedStrongLimit R M K)
    (hb : R b K) (num : CodedInjection R M Q b J)
    (AC : NamedChoice R M)
    (F : Set P₀) (f : GenericOver (obligations B₀) F)
    (meet : GroundDenseMeeting R M Q G I Inc Act F)
    (W : WModelOfZF (genericMem B₀ F f)) :
    let V := genericMem B₀ F f
    let val := classOf B₀ F f
    ∃ D, CompleteMeasure V W (val (ck K)) D ∧
      (∀ a, V a D ↔ sub V a (val (ck K)) ∧ ∃ b, R b U ∧ sub V (val (ck b)) a) ∧
      (∀ b, V (val (ck b)) D ↔ R b U) := by
  dsimp only
  let V := genericMem B₀ F f
  let val := classOf B₀ F f
  let E := literalCheck_endExtension R M Q G I Inc Act top ht htop j₀ hj₀ fixedTop F f meet
  apply generated_measure_complete R M V W E hU
  · intro a _
    obtain ⟨name,hname⟩ := Quotient.exists_rep a
    change val name=a at hname
    subst a
    obtain ⟨S,hS,h⟩ := small_native_decides_on_old_large R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      hU hb num (.mem 1 0) name F f meet
    refine ⟨S,hS,h.elim (fun h => .inl ?_) (fun h => .inr ?_)⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := E.lift_member S x hx
      exact h i hi
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := E.lift_member S x hx
      exact h i hi
  · intro a L ha _total single large
    obtain ⟨α,hα,rfl⟩ := E.lift_member K a ha
    obtain ⟨name,hname⟩ := Quotient.exists_rep L
    change val name=L at hname
    subst L
    obtain ⟨δ,H,hδ,hH⟩ := PortableEaston.Original.product_below_strong_limit R M hK hb hα strong
    obtain ⟨id,hid⟩ := coded_inclusion R M (show sub R α α from fun _ h => h)
    obtain ⟨T,hT⟩ := coded_product R M num hid
    obtain ⟨J',num'⟩ := coded_compose R M hT hH
    let p₀ : P₀ := ⟨top,ht⟩
    obtain ⟨requests,hReq,_,reqBound⟩ := owned_binary_decisions R M Q G I Inc Act top ht j₀ hj₀ fixedTop
      refinesValueAt α U p₀ name
    obtain ⟨B,hB,all⟩ := PortableGroundUltrapower.small_request_cover R M AC hU hδ num' reqBound
    refine ⟨B,hB,?_⟩
    intro i z hi he
    obtain ⟨j,hj,rfl⟩ := E.lift_member α i hi
    obtain ⟨u,hu,cover⟩ := large _ _ he hi
    have holds : realize V refinesValueAt (val ∘ ![name,ck j,ck u]) :=
      (realize_refinesValueAt V W _).2 (fun x hx => (single _ _ _ he hx) ▸ cover)
    obtain ⟨p,hp,hpRef⟩ := (truth B₀ F f refinesValueAt ![name,ck j,ck u]).2 holds
    have hp₀ : p≤p₀ := (realize_subAt R 1 0 _).2 (htop p.val p.property)
    have c : R (pair R M p.val j) (product R M Q α) :=
      (pair_mem_product R M _ _ _ _).2 ⟨p.property,hj⟩
    obtain ⟨v,_,hv,hBv⟩ := all _ c ⟨u,(hReq p j u).2 ⟨hj,hu,hp₀,hpRef⟩⟩
    have hForce := ((hReq p j v).1 hv).2.2.2
    have zCover := (realize_refinesValueAt V W _).1
      ((truth B₀ F f refinesValueAt ![name,ck j,ck v]).1 ⟨p,hp,hForce⟩) z he
    exact fun x hx => zCover x ((E.sub_iff R V B v).2 hBv x hx)

#print axioms small_native_generated_measure
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
