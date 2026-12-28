import KYOriginalKeyAction
import KYOriginalEastonAction

/-! Conjugacy for the actual finite row-key stabilizers of §3. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableMove
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "entry" => PortableCohen.tuple R M
variable {D Cuts : A} (X : OriginalAction R M D Cuts)

theorem OriginalAction.conjugates {B I Inc g : A} (keys : RowKeyPool R M D B)
    (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G Inc)
    (merge : PortableCohen.CompatibleMerge R M X.Q)
    (hg : R g X.G) :
    ConjugatesSupports R M X.Q X.G I Inc X.Act g := by
  let P := X.pool R M
  let S := X.groups
  let T := X.actions
  let cut := X.widths
  have hn₀ : R z₀ (single R M z₀) := (mem_single R M _ _).2 rfl
  have gRows := ((S g).1 hg).2
  have gPerm (a : A) (ha : R a D) : RowPerm R M g z₀ a z₀ a :=
    gRows.permutes a ha z₀ hn₀ a ((X.width a a).2 ⟨ha,rfl⟩)
  obtain ⟨F,hF,hRead⟩ := exists_owned_key_action R M keys gPerm
  intro i hi
  obtain ⟨j,hJ⟩ := exists_admitted_image R M (X:=i) hF
  have hj := (hI j).2 (finite_support_image R M hF ((hI i).1 hi) hJ)
  refine ⟨j,hj,fun h hh hInc => ?_⟩
  obtain ⟨u,hu,flip,inv⟩ := literal_exists_action_inverse_exact R M P S T cut g hg
  obtain ⟨k,hk,K⟩ := actual_composite R M P S cut merge hg hh
  obtain ⟨f,hf,H⟩ := actual_composite R M P S cut merge hk hu
  have c₁ := literal_condition_compose R M P S T cut hg hh hk K
  have c₂ := literal_condition_compose R M P S T cut hk hu hf H
  have gV := ((P g).1 ((S g).1 hg).1).valid
  have hV := ((P h).1 ((S h).1 hh).1).valid
  have kV := ((P k).1 ((S k).1 hk).1).valid
  have uV := ((P u).1 ((S u).1 hu).1).valid
  have fV := ((P f).1 ((S f).1 hf).1).valid
  have support : FixKeys R M i f := by
    intro a x y hxKey hxy
    obtain ⟨ha,hn,_,L,hL,hx,hy⟩ := entry_key R M fV hxy
    have eqL := ((X.width a L).1 hL).2
    subst L
    let gR := ((S g).1 hg).2.permutes a ha z₀ hn a hL
    let hR := ((S h).1 hh).2.permutes a ha z₀ hn a hL
    let kR := ((S k).1 hk).2.permutes a ha z₀ hn a hL
    let uR := ((S u).1 hu).2.permutes a ha z₀ hn a hL
    obtain ⟨a',n',x',y',eq,hNe⟩ := ((S f).1 hf).2.moved _ hxy
    obtain ⟨ea,en,ex,ey,_⟩ := PortableCohen.tuple_inj R M eq
    subst a'; subst n'; subst x'; subst y'
    obtain ⟨w,hw,hK,hU⟩ := (compose_rowValue R M H cut kV uV kR uR hL hx hy).1 (.inl hxy)
    obtain ⟨v,hv,hG,hH⟩ := (compose_rowValue R M K cut gV hV gR hR hL hx hw).1 hK
    have hvKey : R (pair R M a v) j := (hJ _).2
      ⟨pair R M a x,hxKey,(hRead a x v ha hx hv).2 hG⟩
    have e : v=w := hH.elim
      (fun moved => (((inc j h).1 hInc).2.2 a v w hvKey moved).elim) And.left
    have e₂ := (flipped_rowValue R M cut gV gR hL hw hy flip).1 hU
    exact hNe (gR.one w hw x hx y hy ⟨e ▸ hG,e₂⟩)
  refine ⟨f,k,hf,(inc i f).2 ⟨hi,hf,support⟩,?_,?_⟩
  · intro p q r hp hq hr hF' hG
    obtain ⟨s,hs,hK⟩ := literal_action_total R M P S T cut hk p hp
    obtain ⟨t,ht,hU⟩ := literal_action_total R M P S T cut hu s hs
    have hFt := c₂ p s t hp hs ht hK hU
    have et := literal_action_unique R M T p t q hp ht hq hFt hF'
    have hG' := (inv t s ht hs).2 hU
    have es := literal_action_unique R M T q s r hq hs hr (et ▸ hG') hG
    exact es ▸ hK
  · intro p q r hp hq hr hgP hkP
    obtain ⟨s,hs,hhP⟩ := literal_action_total R M P S T cut hh q hq
    have hK := c₁ p q s hp hq hs hgP hhP
    have e := literal_action_unique R M T p s r hp hs hr hK hkP
    exact e ▸ hhP

theorem exists_original_support_tables (merge : PortableCohen.CompatibleMerge R M X.Q) :
    ∃ B I Inc, RowKeyPool R M D B ∧
      (∀ e, R e I ↔ FiniteSupport R M B e) ∧ OriginalIncidence R M I X.G Inc ∧
      PortableCohen.LiteralGroupLaws R M X.Q X.G I Inc X.Act ∧
      PortableSlice.MeetSupports R M X.G I Inc := by
  obtain ⟨B,keys⟩ := exists_rowKeyPool R M D
  obtain ⟨I,hI⟩ := exists_finiteSupportPool R M B
  obtain ⟨Inc,inc⟩ := exists_original_incidence R M I X.G
  exact ⟨B,I,Inc,keys,hI,inc,X.literalLaws R M I Inc (fun _ hg =>
    X.conjugates R M keys hI inc merge hg),original_meet_supports R M hI inc⟩

#print axioms OriginalAction.conjugates
#print axioms exists_original_support_tables
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

