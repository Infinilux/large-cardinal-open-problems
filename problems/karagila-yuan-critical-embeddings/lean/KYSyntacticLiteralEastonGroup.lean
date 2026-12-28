import KYSyntacticLiteralEastonComposePool

set_option Elab.async false
set_option maxHeartbeats 5100000

/-! Native literal group, inverse condition action, and normal support
chain for the fixed arbitrary-model Easton construction. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableMove
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M

theorem image_composite {D Ω C Bit g h z₀ k p q r : A} (cut : GraphOn R D C)
    (gV : Valid R M g D Ω C Bit) (hV : Valid R M h D Ω C Bit) (kV : Valid R M k D Ω C Bit)
    (gR : Rows R M g D Ω C z₀) (hR : Rows R M h D Ω C z₀)
    (hP : Valid R M p D Ω C Bit) (K : ComposeSet R M g h z₀ k)
    (I : ConditionImage R M g z₀ p q) (J : ConditionImage R M h z₀ q r) :
    ConditionImage R M k z₀ p r := by
  intro z
  constructor
  · intro hz
    obtain ⟨y,hy,em₂⟩ := (J z).mp hz
    obtain ⟨x,hx,em₁⟩ := (I y).mp hy
    obtain ⟨a,n,i,δ,b,rfl,ha,hn,_,L,hL,hi,_⟩ := hP x hx
    obtain ⟨j,rfl,hij⟩ := (move_entry R M).mp em₁
    obtain ⟨l,rfl,hjl⟩ := (move_entry R M).mp em₂
    have hj := value_in_cutoff R M gV cut hL hi hij
    have hl := value_in_cutoff R M hV cut hL hj hjl
    have e := (compose_rowValue R M K cut gV hV (gR.permutes a ha n hn L hL)
      (hR.permutes a ha n hn L hL) hL hi hl).mpr ⟨j,hj,hij,hjl⟩
    exact ⟨_,hx,(move_entry R M).mpr ⟨l,rfl,e⟩⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨a,n,i,δ,b,rfl,ha,hn,_,L,hL,hi,_⟩ := hP x hx
    obtain ⟨l,rfl,hil⟩ := (move_entry R M).mp e
    have hl := value_in_cutoff R M kV cut hL hi hil
    obtain ⟨j,hj,hij,hjl⟩ := (compose_rowValue R M K cut gV hV (gR.permutes a ha n hn L hL)
      (hR.permutes a ha n hn L hL) hL hi hl).mp hil
    exact (J _).mpr ⟨_,(I _).mpr ⟨_,hx,(move_entry R M).mpr ⟨j,rfl,hij⟩⟩,
      (move_entry R M).mpr ⟨l,rfl,hjl⟩⟩

theorem literal_condition_compose {Q D Ω C Bit Cuts G Act z₀ g h k : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (cut : GraphOn R D C)
    (hg : R g G) (hh : R h G) (hk : R k G) (K : ComposeSet R M g h z₀ k) :
    CondCompose R M Q Act g h k := by
  intro p q r hp hq hr hgC hhC
  obtain ⟨hgQ,hgR⟩ := (S g).mp hg
  obtain ⟨hhQ,hhR⟩ := (S h).mp hh
  obtain ⟨hkQ,_⟩ := (S k).mp hk
  exact (T k p r).mpr ⟨hk,hp,hr,
    image_composite R M cut ((P g).mp hgQ).valid ((P h).mp hhQ).valid ((P k).mp hkQ).valid
      hgR hhR ((P p).mp hp).valid K ((T g p q).mp hgC).2.2.2 ((T h q r).mp hhC).2.2.2⟩

theorem literal_forward {Q D Ω C Bit Cuts G Act z₀ g h : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (cut : GraphOn R D C)
    (merge : PortableCohen.CompatibleMerge R M Q) (hg : R g G) (hh : R h G) :
    ∃ k, R k G ∧ CondTriangle R M Q Act g h k := by
  obtain ⟨k,hk,K⟩ := actual_composite R M P S cut merge hg hh
  have hComp := literal_condition_compose R M P S T cut hg hh hk K
  refine ⟨k,hk,fun p q r hp hq hr e e' => ?_⟩
  obtain ⟨s,hs,es⟩ := literal_action_total R M P S T cut hh q hq
  have es' := hComp p q s hp hq hs e es
  have eq := literal_action_unique R M T p s r hp hs hr es' e'
  exact eq ▸ es

theorem literal_backward {Q D Ω C Bit Cuts G Act z₀ h k : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (cut : GraphOn R D C)
    (merge : PortableCohen.CompatibleMerge R M Q) (hh : R h G) (hk : R k G) :
    ∃ g, R g G ∧ CondTriangle R M Q Act g h k := by
  obtain ⟨u,hu,inv⟩ := literal_exists_action_inverse R M P S T cut h hh
  obtain ⟨g,hg,K⟩ := actual_composite R M P S cut merge hk hu
  have comp := literal_condition_compose R M P S T cut hk hu hg K
  refine ⟨g,hg,fun p q r hp hq hr hG hK => ?_⟩
  obtain ⟨s,hs,hU⟩ := literal_action_total R M P S T cut hu r hr
  have hs' := comp p r s hp hr hs hK hU
  have eq := literal_action_unique R M T p s q hp hs hq hs' hG
  exact (inv q r hq hr).mpr (eq ▸ hU)

theorem literal_conjugates {Q D Ω C Bit Cuts G Act Inc z₀ g : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (IncRead : Incidence R M Inc G Ω) (cut : GraphOn R D C)
    (merge : PortableCohen.CompatibleMerge R M Q) (hg : R g G) :
    ConjugatesSupports R M Q G Ω Inc Act g := by
  intro i hi
  refine ⟨i,hi,fun h hh hInc => ?_⟩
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
  refine ⟨f,k,hf,(IncRead i f).mpr ⟨hi,hf,support⟩,?_,?_⟩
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

theorem literal_group_laws {Q D Ω C Bit Cuts G Act Inc z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (I : Incidence R M Inc G Ω) (cut : GraphOn R D C)
    (merge : PortableCohen.CompatibleMerge R M Q) :
    PortableCohen.LiteralGroupLaws R M Q G Ω Inc Act := by
  refine ⟨?_,fun g hg => literal_exists_action_inverse R M P S T cut g hg,
    fun _ _ => literal_action_unique R M T,fun g hg => literal_conjugates R M P S T I cut merge hg⟩
  intro g hg
  obtain ⟨h,hh,inv⟩ := literal_exists_action_inverse R M P S T cut g hg
  exact ⟨literal_action_total R M P S T cut hg,
    fun p hp => by
      obtain ⟨q,hq,e⟩ := literal_action_total R M P S T cut hh p hp
      exact ⟨q,hq,(inv q p hq hp).mpr e⟩,
    fun p p' q q' _ _ _ _ hP hQ => literal_action_order R M P S T cut hP hQ⟩

theorem literal_orbit_action {Q D Ω C Bit Cuts G Act Inc z₀ : A}
    (P : Pool R M Q D Ω C Bit Cuts) (S : GroupPool R M G Q D Ω C z₀)
    (T : ActionTable R M Act G Q z₀) (I : Incidence R M Inc G Ω) (cut : GraphOn R D C)
    (merge : PortableCohen.CompatibleMerge R M Q)
    (hcut : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ)
    (hC : ∀ a, R a D → ∃ L, Edge R C a L ∧ R (InternalOmega.zero R M) L)
    (hΩ : Ω=InternalOmega.omega R M) :
    OrbitAction R M Q G Ω Inc Act (InternalOmega.zero R M) := by
  have top := pool_top R M P hcut hC
  have hLaws := literal_group_laws R M P S T I cut merge
  exact ⟨top.1,top.2,⟨InternalOmega.zero R M,hΩ.symm ▸ (InternalOmega.omega_inductive R M).1⟩,
    fun g hg => literal_action_topFixed R M T top.1 hg,
    fun g hg => literal_action_total R M P S T cut hg,hLaws.unique,hLaws.conjugates,
    fun h hh g hg => literal_forward R M P S T cut merge hg hh,
    fun h hh k hk => literal_backward R M P S T cut merge hh hk⟩

#print axioms literal_group_laws
#print axioms literal_orbit_action
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
