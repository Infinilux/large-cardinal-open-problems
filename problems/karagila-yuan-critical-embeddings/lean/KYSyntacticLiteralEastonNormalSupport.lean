import KYSyntacticLiteralEastonGroup

set_option Elab.async false
set_option maxHeartbeats 4100000

/-! Expose normality of each original H_n, with the very same
internal support index, for the §3 support-bucket construction. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableMove
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
theorem literal_same_index_conjugates {Q D Ω C Bit Cuts G Act Inc z₀ g : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (IncRead : Incidence R M Inc G Ω) (cut : GraphOn R D C)
    (merge : PortableCohen.CompatibleMerge R M Q) (hg : R g G) :
    ∀ i, R i Ω → ∀ h, R h G → R (pair R M i h) Inc →
      ∃ f k, R f G ∧ R k G ∧ R (pair R M i f) Inc ∧
        CondCompose R M Q Act f g k ∧ CondTriangle R M Q Act g h k := by
  intro i hi h hh hInc
  obtain ⟨u,hu,flip,inv⟩ := literal_exists_action_inverse_exact R M P S T cut g hg
  obtain ⟨k,hk,K⟩ := actual_composite R M P S cut merge hg hh
  obtain ⟨f,hf,F⟩ := actual_composite R M P S cut merge hk hu
  have c₁ := literal_condition_compose R M P S T cut hg hh hk K
  have c₂ := literal_condition_compose R M P S T cut hk hu hf F
  have gV := ((P g).mp ((S g).mp hg).1).valid
  have hV := ((P h).mp ((S h).mp hh).1).valid
  have kV := ((P k).mp ((S k).mp hk).1).valid
  have uV := ((P u).mp ((S u).mp hu).1).valid
  have fV := ((P f).mp ((S f).mp hf).1).valid
  have support : FixesBelow R M f i := by
    rintro ⟨a,n,x,y,b,hn,hxy⟩
    obtain ⟨ha,hnΩ,_,L,hL,hx,hy⟩ := entry_key R M fV hxy
    let gR := ((S g).mp hg).2.permutes a ha n hnΩ L hL
    let hR := ((S h).mp hh).2.permutes a ha n hnΩ L hL
    let kR := ((S k).mp hk).2.permutes a ha n hnΩ L hL
    let uR := ((S u).mp hu).2.permutes a ha n hnΩ L hL
    obtain ⟨a',n',i',j',ee,hNe⟩ := ((S f).mp hf).2.moved _ hxy
    obtain ⟨ea,en,ex,ey,eb⟩ := PortableCohen.tuple_inj R M ee
    subst a'; subst n'; subst i'; subst j'; subst b
    obtain ⟨w,hw,hK,hU⟩ := (compose_rowValue R M F cut kV uV kR uR hL hx hy).mp (.inl hxy)
    obtain ⟨v,hv,hG,hH⟩ := (compose_rowValue R M K cut gV hV gR hR hL hx hw).mp hK
    have e : v=w := (rowValue_of_fixesBelow R M ((IncRead i h).mp hInc).2.2 hn).mp hH
    have e₂ := (flipped_rowValue R M cut gV gR hL hw hy flip).mp hU
    exact hNe (gR.one w hw x hx y hy ⟨e ▸ hG,e₂⟩)
  refine ⟨f,k,hf,hk,(IncRead i f).mpr ⟨hi,hf,support⟩,?_,?_⟩
  · intro p q r hp hq hr hF hG
    obtain ⟨s,hs,hK⟩ := literal_action_total R M P S T cut hk p hp
    obtain ⟨t,ht,hU⟩ := literal_action_total R M P S T cut hu s hs
    have hFt := c₂ p s t hp hs ht hK hU
    have et := literal_action_unique R M T p t q hp ht hq hFt hF
    have hG' := (inv t s ht hs).mpr hU
    have es := literal_action_unique R M T q s r hq hs hr (et ▸ hG') hG
    exact es ▸ hK
  · intro p q r hp hq hr hgP hkP
    obtain ⟨s,hs,hhP⟩ := literal_action_total R M P S T cut hh q hq
    have hK := c₁ p q s hp hq hs hgP hhP
    have e := literal_action_unique R M T p s r hp hs hr hK hkP
    exact e ▸ hhP

#print axioms literal_same_index_conjugates
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
