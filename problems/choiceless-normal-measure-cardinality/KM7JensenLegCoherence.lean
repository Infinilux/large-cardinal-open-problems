import KM7JensenCommonIterate
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySize

set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (k₀ : M.Models KP) in
set_predicate KmTimedLeg_d / kmTimedLeg_m (κ X U i δ Y V j) in M using k₀, k₀.1 :=
  ⟪∃ α L Q G K P o c R d S, KP.succ0_sat_l(α,i) ∧
    Dj_history0_d(κ,X,U,α,L,Q,G,K,P) ∧
    Formula.satisfies_isEmpty_iff(o) ∧ Dj_at_d(Q,K,P,o,κ,X,U,c,R) ∧
    Dj_at_d(Q,K,P,i,δ,Y,V,d,S) ∧ It_map_d(G,o,i,j)⟫

theorem kmTimedLeg_isLeg {κ X U i δ Y V j : M.Domain} (leg : KmTimedLeg_d k κ X U i δ Y V j) :
    Dj_leg_d k κ X U δ Y V j := by
  obtain ⟨α,L,Q,G,K',P,o,c,R,d,S,_,hist,z,src,dst,arrow⟩ := leg
  exact ⟨α,L,Q,G,K',P,o,i,c,R,d,S,hist,z,src,dst,arrow⟩

theorem kmTimedLeg_exists {κ X U i δ Y V : M.Domain} (p : Dj_iterate_d k κ X U i δ Y V) :
    ∃ j, KmTimedLeg_d k κ X U i δ Y V j := by
  obtain ⟨α,L,Q,G,K',P,d,S,si,hist,last⟩ := p
  have h := (dj_history0_iff_l k).mp hist
  obtainₛ o,zero := ⟪∅[M]⟫
  have hi := si.predecessor_mem
  have ord := h.diagram.order.ordinal
  have ho := ord.empty_mem_of_nonempty k ⟨i,hi⟩ zero
  obtain ⟨c,R,first⟩ := h.root_at_l ⟨i,hi⟩ zero
  obtain ⟨f,fi⟩ := h.map_l ho hi ((ord.compare_eq_l Z.1 ho hi).imp_right fun t => t.resolve_right (zero i))
  exact ⟨f,α,L,Q,G,K',P,o,c,R,d,S,si,hist,zero,first,last,fi⟩

theorem kmTimedLeg_unique {κ X U i δ Y V j δ' Y' V' j' : M.Domain}
    (p : KmTimedLeg_d k κ X U i δ Y V j)
    (q : KmTimedLeg_d k κ X U i δ' Y' V' j') : j = j' := by
  obtain ⟨α,L,Q,G,K',P,o,c,R,d,S,si,hist,z,src,dst,arrow⟩ := p
  obtain ⟨β,l,q',g,b,p',o',c',r',d',s',si',hist',z',src',dst',arrow'⟩ := q
  obtain rfl := si.eq Z.1 si'
  have h := (dj_history0_iff_l k).mp hist
  have h' := (dj_history0_iff_l k).mp hist'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.unique_l Z h'
  have eq := Z.1.eq_of_same_members o o' (fun x => iff_of_false (z x) (z' x))
  subst o'
  exact h.map_unique_l arrow arrow'

/-- The actual root maps in the low-closed copying theorem agree on
every element of the smaller source; not merely on the critical point. -/
theorem coherentRootLegs {D Y X U i a T N b H W : M.Domain}
    (init : Dj_initial_d Y U X U) (yx : M.mem Y X)
    (closed : Dj_low_closed_d D Y X)
    (left : Dj_iterate_d k D Y U i a T N)
    (right : Dj_iterate_d k D X U i b H W) :
    ∃ g f, KmTimedLeg_d k D Y U i a T N g ∧ KmTimedLeg_d k D X U i b H W f ∧
      ∀ x y, M.mem x Y → (Rd_entry_d x y g ↔ Rd_entry_d x y f) := by
  obtain ⟨α,L₀,Q₀,G₀,K₀,V₀,c,R,ia,rec₀,si⟩ := left
  obtain ⟨β,L,Q,G,K',V,d,S,ib,rec',ti⟩ := right
  obtain rfl := ia.eq Z.1 ib
  have s := (dj_history0_iff_l k).mp rec₀
  have h := (dj_history0_iff_l k).mp rec'
  obtain rfl := dj_copy_order_l k (s.elementary_l Z) (h.elementary_l Z)
  obtainₛ z,zero := ⟪∅[M]⟫
  have hi := ia.predecessor_mem
  have hz := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨i,hi⟩ zero
  obtain ⟨c₀,R₀,s₀⟩ := s.root_at_l ⟨i,hi⟩ zero
  obtain ⟨d₀,S₀,t₀⟩ := h.root_at_l ⟨i,hi⟩ zero
  obtain ⟨sy,_,src⟩ := s.stages z D Y U c₀ R₀ s₀
  obtain ⟨sx,_,dst⟩ := h.stages z D X U d₀ S₀ t₀
  obtain ⟨p,m,inc,dd⟩ := dj_initial_embedding_l Z init sy.index src dst
  obtain ⟨J,rec⟩ := dj_copy_record_exists_l Z s h sy sx src dst m dd
  obtain ⟨_,_,_,_,_,ly,lx,cut⟩ := init
  have ty := ja_value_trans_l K ly
  have copy := (dj_copy_check_iff_l Z s h).mp rec.1
  obtain ⟨q,iq⟩ := (copy.domain i).mp hi
  obtain ⟨r,zr⟩ := (copy.domain z).mp hz
  have rootEq := rec.2.1 z r zr zero
  subst r
  have zi := (h.diagram.order.ordinal.compare_eq_l Z.1 hz hi).elim Or.inl (fun r => r.elim Or.inr (fun iz => (zero i iz).elim))
  obtain ⟨f,map⟩ := h.map_l hz hi zi
  obtain ⟨g,map'⟩ := s.map_l hz hi zi
  obtain ⟨A,ah,ya⟩ := (h.arrow_function_l map t₀ ti).2.2 Y yx
  obtain ⟨eq,ab,fixed⟩ := rec.identify_l Z s h hz zero yx ty inc si ti map ya iq
    (rec.covers_l Z s h hz zero yx ty inc closed i f A q map ya iq)
  subst A
  have legL : KmTimedLeg_d k D Y U i a T N g :=
    ⟨α,L₀,Q₀,G₀,K₀,V₀,z,c₀,R₀,c,R,ia,rec₀,zero,s₀,si,map'⟩
  have legR : KmTimedLeg_d k D X U i b H W f :=
    ⟨α,L₀,Q,G,K',V,z,d₀,S₀,d,S,ib,rec',zero,t₀,ti,map⟩
  refine ⟨g,f,legL,legR,fun x y xy => ?_⟩
  have same {y w} (xg : Rd_entry_d x y g) (xf : Rd_entry_d x w f) : y = w := by
    have yT := (s.arrow_function_l map' s₀ si).output_mem_of_pairMember xg
    have yw := copy.square z i p q g f zr iq map' map x x y w ((inc x x).mpr ⟨xy,rfl⟩) xg xf
    obtain ⟨_,P,st⟩ := s.stages i a T N c R si
    obtain ⟨_,Q',en⟩ := h.stages i b H W d S ti
    have emb := copy.stages i q c T P R d H Q' S iq si.2.2.1 ti.2.2.1 st.2 en.2
    exact emb.inject.1.1.2 y y w (fixed y yT) yw
  constructor
  · intro xg
    obtain ⟨w,_,xf⟩ := (h.arrow_function_l map t₀ ti).2.2 x (ja_value_trans_l K lx Y yx x xy)
    exact (same xg xf).symm ▸ xf
  · intro xf
    obtain ⟨w,_,xg⟩ := (s.arrow_function_l map' s₀ si).2.2 x xy
    exact (same xg xf) ▸ xg

#print axioms kmTimedLeg_exists
#print axioms kmTimedLeg_unique
#print axioms coherentRootLegs
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem actualHereditaryContainer {ω κ F x : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ) :
    ∃ θ H, M.IsRegularCardinal I θ ∧ M.mem κ θ ∧ H_d I θ H ∧ M.mem F H ∧ M.mem x H := by
  obtainₛ A,hA := ⟪{κ,F}⟫
  obtainₛ B,hB := ⟪A ∪ {x}⟫
  obtain ⟨T,tc⟩ := ZF.tc_exists_l I Z B
  have seed u (ub : M.mem u B) := tc.1 B tc.2.1 u ub
  have kt := seed κ ((hB κ).mpr (.inl ((hA κ).mpr (.inl rfl))))
  have ft := seed F ((hB F).mpr (.inl ((hA F).mpr (.inr rfl))))
  have xt := seed x ((hB x).mpr (.inr rfl))
  have wt := tc.1 κ kt ω wk
  obtain ⟨μ,card,_,bij⟩ := ZFC.cardinal_rep_l I C T
  obtainₛ g,hg := ⟪ω ↪ T⟫ using I via (tc.1 ω wt)
  obtain ⟨f,bf⟩ := ZF.exists_inverseBijection Z I bij
  have inf : M.IsInfiniteCardinal I ω μ := ⟨card,ZF.exists_compositionInjection Z I hg bf.1⟩
  obtain ⟨θ,next⟩ := ZF.exists_hartogsNumber Z I μ
  have mθ := (next.2 μ card.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have kθ : M.mem κ θ := by
    obtainₛ g,hg := ⟪κ ↪ T⟫ using I via (tc.1 κ kt)
    exact (next.2 κ ok).mpr (ZF.exists_compositionInjection Z I hg bf.1)
  obtain ⟨H,hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  exact ⟨θ,H,reg,kθ,hh,
    (hh F).mpr (ZF.hmem_of_transitive_l I Z tc.1 ft mθ ⟨f,bf.1⟩),
    (hh x).mpr (ZF.hmem_of_transitive_l I Z tc.1 xt mθ ⟨f,bf.1⟩)⟩

variable (k₀ : M.Models KP) in
set_predicate KmClassArrow_d / kmClassArrow_m (κ U i x y) in M using k₀, k₀.1, (kp_pair_l k₀) :=
  ⟪∃ θ H X V δ Y W j, Formula.satisfies_isRegularCardinal_iff(θ) ∧
    κ ∈ θ ∧ H_d(θ,H) ∧ U ∈ H ∧ InnerModel.Ja_value_d(U,θ,X) ∧
    Ra_cut_d(U,X,V) ∧ x ∈ X ∧ KmTimedLeg_d(κ,X,V,i,δ,Y,W,j) ∧ Rd_entry_d(x,y,j)⟫

theorem measuredClassArrowExists {ω κ U i x : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U) (oi : M.IsOrdinal i) (mem : Ja_member_d U x) :
    ∃ y, KmClassArrow_d k κ U i x y := by
  obtain ⟨θ,H,reg,kθ,hh,uh,xh⟩ := actualHereditaryContainer C hw wk ok (F := U) (x := x)
  have wθ := reg.isCardinal.1.transitive κ kθ ω wk
  obtain ⟨X,lx⟩ := ja_value_exists_l K U θ
  have xX := (jensenHereditaryCut C hw reg wθ ok kθ (fun a h => nu.ultra.1.1 a h) hh uh lx x).mpr ⟨mem,xh⟩
  have kX := ja_value_ordinals_l K reg.isCardinal.1 lx κ kθ
  obtain ⟨V,cut,it⟩ := measuredJensenStage C hw wk ok nu reg.isCardinal.1 lx kX
  obtain ⟨α,L,Q,G,K',P,s,h⟩ := it.at_l oi
  obtain ⟨δ,Y,W,d,R,st⟩ := h.at_l s.predecessor_mem
  have run : Dj_iterate_d k κ X V i δ Y W :=
    ⟨α,L,Q,G,K',P,d,R,s,(dj_history0_iff_l k).mpr h,st⟩
  obtain ⟨j,leg⟩ := kmTimedLeg_exists Z run
  obtain ⟨base,_,_,_⟩ := (kmTimedLeg_isLeg Z leg).base_l Z (fun a av => (cut.1 a av).1)
  obtain ⟨_,_,_,_,_,_,g⟩ := base.graph
  obtain ⟨y,_,xy⟩ := g.inject.1.2.2 x xX
  exact ⟨y,θ,H,X,V,δ,Y,W,j,reg,kθ,hh,uh,lx,cut,xX,leg,xy⟩

theorem kmTimedLeg_asIterate {κ X V i δ Y W j : M.Domain} (leg : KmTimedLeg_d k κ X V i δ Y W j) :
    Dj_iterate_d k κ X V i δ Y W := by
  obtain ⟨α,L,Q,G,K',P,o,c,R,d,S,si,hist,z,src,dst,arrow⟩ := leg
  exact ⟨α,L,Q,G,K',P,d,S,si,hist,dst⟩

theorem measuredClassArrowUnique {ω κ U i x y z : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U)
    (p : KmClassArrow_d k κ U i x y) (q : KmClassArrow_d k κ U i x z) :
    y = z := by
  obtain ⟨θ,H,X,V,δ,Y,W,f,reg,kθ,hh,uh,lx,cut,xX,leg,xf⟩ := p
  obtain ⟨τ,H',X',V',ε,Y',W',g,reg',kτ,hh',uh',lx',cut',xX',leg',xg⟩ := q
  have symmCase {θ τ H X V δ Y W f X' V' ε Y' W' g y z : M.Domain}
      (reg : M.IsRegularCardinal I θ) (reg' : M.IsRegularCardinal I τ)
      (lt : M.mem θ τ) (kθ : M.mem κ θ) (hh : H_d I θ H) (uh : M.mem U H)
      (lx : Ja_value_d U θ X) (lx' : Ja_value_d U τ X') (cut : Ra_cut_d U X V) (cut' : Ra_cut_d U X' V')
      (leg : KmTimedLeg_d k κ X V i δ Y W f) (leg' : KmTimedLeg_d k κ X' V' i ε Y' W' g)
      (xX : M.mem x X) (xf : Rd_entry_d x y f) (xg : Rd_entry_d x z g) : y = z := by
    obtain ⟨low,eq⟩ := jensenHereditaryLowClosed C hw reg (reg.isCardinal.1.transitive κ kθ ω wk) ok kθ
      (fun a ha => nu.ultra.1.1 a ha) hh uh lx reg'.isCardinal.1 lt lx'
    have e := eq V V' cut cut'
    subst V'
    have init := dj_initial_of_cut_l Z reg.isCardinal.1 reg'.isCardinal.1 (reg'.isCardinal.1.transitive θ lt) lx lx' cut cut'
    obtain ⟨f',g',lf,lg,agree⟩ := coherentRootLegs Z init (ja_value_mem_l K lt lx lx') low
      (kmTimedLeg_asIterate C leg) (kmTimedLeg_asIterate C leg')
    have ef := kmTimedLeg_unique Z leg lf
    have eg := kmTimedLeg_unique Z leg' lg
    subst f' g'
    have yf := (agree x y xX).mp xf
    obtain ⟨base,_,_,_⟩ := (kmTimedLeg_isLeg Z leg').base_l Z (fun a ha => (cut'.1 a ha).1)
    obtain ⟨_,_,_,_,_,_,m⟩ := base.graph
    exact m.inject.1.1.2 x y z yf xg
  rcases KP.ordinal_trichotomy_l k reg.isCardinal.1 reg'.isCardinal.1 with eq | lt | gt
  · subst τ
    have xx := ja_value_unique_l K lx lx'
    subst X'
    have vv := Z.1.eq_of_same_members V V' (fun a => (ra_cut_iff_l.mp cut a).trans (ra_cut_iff_l.mp cut' a).symm)
    subst V'
    have fg := kmTimedLeg_unique Z leg leg'
    subst g
    obtain ⟨base,_,_,_⟩ := (kmTimedLeg_isLeg Z leg).base_l Z (fun a ha => (cut.1 a ha).1)
    obtain ⟨_,_,_,_,_,_,m⟩ := base.graph
    exact m.inject.1.1.2 x y z xf xg
  · exact symmCase reg reg' lt kθ hh uh lx lx' cut cut' leg leg' xX xf xg
  · exact (symmCase reg' reg gt kτ hh' uh' lx' lx cut' cut leg' leg xX' xg xf).symm

#print axioms actualHereditaryContainer
#print axioms measuredClassArrowExists
#print axioms measuredClassArrowUnique
end KM7
