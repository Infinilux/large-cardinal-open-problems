import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureClosedIteration
import KM7NormalIterableStage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinal
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.SetTheory.HereditaryFunction

/-! The low closed stages for a set predicate are constructed by
condensation of a genuine small elementary hull in the ambient model.
The predicate and the selected object are fixed, not just their ordinal
codes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem jensenSmallHullCapture {ω μ θ F x T Y : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (card : M.IsCardinal I θ) (mθ : M.mem μ θ)
    (tr : M.TransitiveSet T) (sm : M.CardinalLessOrEqual I T μ)
    (wt : M.mem ω T) (ft : M.mem F T) (xt : M.mem x T)
    (mem : Ja_member_d F x) (level : Ja_value_d F θ Y) :
    M.mem x Y := by
  let φ : Formula 1 2 := ja_member_m (.bound 0) (.bound 1)
  have hc : φ.FreeClosed := ja_member_m_freeClosed _ _ rfl rfl
  let Φ : List Lr_formula := [⟨2,φ,hc⟩]
  obtain ⟨B,j,h,bμ,_,hit⟩ := ZFC.lr_small_model_l C hw inf Φ sm
    (tr ω wt) wt
  obtain ⟨_,fixed⟩ := h.fixed_l Z hw tr (fun t ht => (hit t ht).imp fun _ r => r.2)
  have ff := fixed F ft
  have xxx := fixed x xt
  let N := rt_model_l B h.ne_l
  let Fn : N.Domain := ⟨F,h.src_l ff⟩
  let xn : N.Domain := ⟨x,h.src_l xxx⟩
  let ρ : Env N 2 := ⟨Fin.cases Fn (fun _ => xn),fun _ => Fn⟩
  let η : Env M 2 := ⟨Fin.cases F (fun _ => x),fun _ => F⟩
  have moves : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i) j :=
    Fin.cases ff (fun _ => xxx)
  have sat : Formula.satisfies η φ := by
    simp only [φ,ja_member_sat_l k]
    exact mem
  have sat' := (h.sat_l Z hw (show (⟨2,φ,hc⟩ : Lr_formula) ∈ Φ by simp [Φ]) ρ η moves).mpr sat
  have hm : Ja_member_d Fn xn := by
    simp only [φ,ja_member_sat_l (KPi.models_iff_l.mp h.native).1] at sat'
    exact sat'
  obtain ⟨a',X',oa,lev,xx⟩ := hm
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have ef : ∀ (a : N.Domain) (y : M.Domain), M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y := rt_model_full_l h.trans h.ne_l
  have lv' := InnerModel.Ja_value_d.image_l e ei ef lev
  have oa' := (KP.kp_ord_image_l (KPi.models_iff_l.mp h.native).1 k e ei ef).mp oa
  have ab := a'.property
  have in' : M.mem x X'.val := xx
  have a'θ : M.mem a'.val θ := by
    rcases KP.ordinal_trichotomy_l k oa' card.1 with eq | lt | gt
    · obtainₛ f,hf := ⟪θ ↪ B⟫ using I via (h.trans θ (eq ▸ ab))
      obtain ⟨g,hg⟩ := bμ
      exact (ZF.cardinal_not_le_member_l I Z card mθ (ZF.exists_compositionInjection Z I hf hg)).elim
    · exact lt
    · obtainₛ f,hf := ⟪θ ↪ B⟫ using I via (fun t ht => h.trans a'.val ab t (oa'.transitive θ gt t ht))
      obtain ⟨g,hg⟩ := bμ
      exact (ZF.cardinal_not_le_member_l I Z card mθ (ZF.exists_compositionInjection Z I hf hg)).elim
  exact ja_value_mono_l K (card.1.transitive a'.val a'θ) lv' level x in'

#print axioms jensenSmallHullCapture
end KM7
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
set_option autoImplicit false

theorem jensenHereditaryCut {ω κ θ F Y H : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I θ)
    (wθ : M.mem ω θ) (ok : M.IsOrdinal κ) (kθ : M.mem κ θ)
    (pred : ∀ x, M.mem x F → M.MemberSubset x κ)
    (hh : H_d I θ H) (fH : M.mem F H)
    (level : Ja_value_d F θ Y) :
    ∀ x, M.mem x Y ↔ Ja_member_d F x ∧ M.mem x H := by
  have lim := reg.isLimitOrdinal
  intro x
  constructor
  · intro xy
    refine ⟨⟨θ,Y,reg.isCardinal.1,level,xy⟩,?_⟩
    obtain ⟨b,bθ,X,jb,W,jw,xw⟩ := (ja_value_equation_l K level x).mp xy
    obtain ⟨c,cθ,bc⟩ := lim.2.2 b bθ
    obtain ⟨V,jv⟩ := ja_value_exists_l K F c
    have xv := (ja_value_equation_l K jv x).mpr ⟨b,bc,X,jb,W,jw,xw⟩
    obtain ⟨μ,mθ,inf,km,cm⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wθ kθ cθ
    have small := ja_cardinal_bound_l C hw inf ok km pred (reg.isCardinal.1.mem cθ) jv cm
    exact (hh x).mpr (ZF.hmem_of_transitive_l I Z (ja_value_trans_l K jv) xv mθ small)
  · rintro ⟨jx,xH⟩
    obtain ⟨P,a,pt,ha,pa⟩ := (hh F).mp fH
    obtain ⟨Q,b,qt,hb,qb⟩ := (hh x).mp xH
    obtain ⟨μ,mθ,inf,am,bm⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wθ ha hb
    obtain ⟨p,hp⟩ := pa
    obtain ⟨ia,hia⟩ := am
    obtain ⟨q,hq⟩ := qb
    obtain ⟨ib,hib⟩ := bm
    have pm := ZF.exists_compositionInjection Z I hp hia
    have qm := ZF.exists_compositionInjection Z I hq hib
    obtainₛ S,hS := ⟪P ∪ Q⟫
    have sm := ZF.infinite_union_two_l I Z hw inf pm qm hS
    obtainₛ w,sw := ⟪ω ∪ {ω}⟫
    have wm := ZF.infinite_insert_l I Z hw inf inf.2 sw
    obtainₛ T,hT := ⟪S ∪ w⟫
    have tm := ZF.infinite_union_two_l I Z hw inf sm wm hT
    have tr : M.TransitiveSet T := by
      intro u hu v vu
      apply (hT v).mpr
      rcases (hT u).mp hu with us | uw
      · exact .inl ((hS v).mpr (((hS u).mp us).imp (fun up => pt.1 u up v vu) (fun uq => qt.1 u uq v vu)))
      · exact .inr ((sw v).mpr (.inl (((sw u).mp uw).elim (fun uw => (hw.isOrdinal k).transitive u uw v vu) (fun eq => eq ▸ vu))))
    exact jensenSmallHullCapture C hw inf reg.isCardinal mθ tr tm
      ((hT ω).mpr (.inr ((sw ω).mpr (.inr rfl))))
      ((hT F).mpr (.inl ((hS F).mpr (.inl pt.2.1))))
      ((hT x).mpr (.inl ((hS x).mpr (.inr qt.2.1)))) jx level

#print axioms jensenHereditaryCut
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- Every sufficiently high level of the actual measured hierarchy
contains precisely its hereditarily small objects. It is closed under
all short functions from any larger level; its measure trace is the
entire class trace. -/
theorem jensenHereditaryLowClosed {ω κ θ F Y H a X : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I θ)
    (wθ : M.mem ω θ) (ok : M.IsOrdinal κ) (kθ : M.mem κ θ)
    (pred : ∀ x, M.mem x F → M.MemberSubset x κ)
    (hh : H_d I θ H) (fH : M.mem F H)
    (level : Ja_value_d F θ Y)
    (oa : M.IsOrdinal a) (large : M.mem θ a) (lx : Ja_value_d F a X) :
    Dj_low_closed_d κ Y X ∧
      ∀ V W, Ra_cut_d F Y V → Ra_cut_d F X W → V = W := by
  have eq := jensenHereditaryCut C hw reg wθ ok kθ pred hh fH level
  have kh := ZF.h_ordinal_l I Z reg.isLimitOrdinal hh kθ
  have yh : M.MemberSubset Y H := fun x hx => ((eq x).mp hx).2
  have sub := ja_value_mono_l K (oa.transitive θ large) level lx
  have enter x (hx : M.mem x X) : Ja_member_d F x := ⟨a,X,oa,lx,hx⟩
  have all x (hx : M.mem x X) (xk : M.MemberSubset x κ) : M.mem x Y :=
    (eq x).mpr ⟨enter x hx,ZF.h_subsets_l I Z reg.isLimitOrdinal hh kh x xk⟩
  refine ⟨?_,?_⟩
  · intro x hx type
    rcases type with xk | fn
    · exact all x hx xk
    · exact (eq x).mpr ⟨enter x hx,ZFC.h_function_l C hw reg wθ hh kh
        ((fn0_function_l k fn).mono_target_l I yh)⟩
  · intro V W v w
    exact Z.1.eq_of_same_members V W fun x => by
      rw [ra_cut_iff_l.mp v x,ra_cut_iff_l.mp w x]
      exact ⟨fun ⟨xy,xf⟩ => ⟨sub x xy,xf⟩,fun ⟨xx,xf⟩ => ⟨all x xx (pred x xf),xf⟩⟩

#print axioms jensenHereditaryLowClosed
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- Actual common hereditary cutoff above the parameters of the
measured model, no special inaccessible-cardinal assumption. -/
theorem measuredJensenClosedStage {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U) :
    ∃ θ Y H V, M.IsRegularCardinal I θ ∧ M.mem κ θ ∧
      Ja_value_d U θ Y ∧ H_d I θ H ∧ M.mem U H ∧ Ra_cut_d U Y V ∧
      Dj_iterable_d k κ Y V ∧
      (∀ a X, M.IsOrdinal a → M.mem θ a → Ja_value_d U a X →
        Ra_cut_d U X V ∧ Dj_low_closed_d κ Y X ∧ Dj_iterable_d k κ X V) := by
  obtainₛ A,hA := ⟪{κ,U}⟫
  obtain ⟨T,tc⟩ := ZF.tc_exists_l I Z A
  have kt := tc.1 A tc.2.1 κ ((hA κ).mpr (.inl rfl))
  have ut := tc.1 A tc.2.1 U ((hA U).mpr (.inr rfl))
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
  have wθ := reg.isCardinal.1.transitive κ kθ ω wk
  obtain ⟨H,hh⟩ := ZF.h_exists_l I Z reg.isCardinal
  have uh : M.mem U H := (hh U).mpr (ZF.hmem_of_transitive_l I Z tc.1 ut mθ ⟨f,bf.1⟩)
  obtain ⟨Y,lev⟩ := ja_value_exists_l K U θ
  have ky := ja_value_ordinals_l K reg.isCardinal.1 lev κ kθ
  obtain ⟨V,cut,it⟩ := measuredJensenStage C hw wk ok nu reg.isCardinal.1 lev ky
  refine ⟨θ,Y,H,V,reg,kθ,lev,hh,uh,cut,it,?_⟩
  intro a X oa la lx
  have kx := ja_value_ordinals_l K oa lx κ (oa.transitive θ la κ kθ)
  obtain ⟨W,cut',it'⟩ := measuredJensenStage C hw wk ok nu oa lx kx
  obtain ⟨closed,same⟩ := jensenHereditaryLowClosed C hw reg wθ ok kθ
    (fun s hs => nu.ultra.1.1 s hs) hh uh lev oa la lx
  have eq := same V W cut cut'
  exact ⟨eq.symm ▸ cut',closed,eq.symm ▸ it'⟩

#print axioms measuredJensenClosedStage
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- A single actual low closed seed governs the critical point and
active measure of every larger Jensen level at every ordinal iterate. -/
theorem measuredJensenCoherentStages {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U) :
    ∃ θ Y V, M.IsOrdinal θ ∧ Ja_value_d U θ Y ∧ Dj_iterable_d k κ Y V ∧
      ∀ i δ T N, M.IsOrdinal i → Dj_iterate_d k κ Y V i δ T N →
      ∀ a X, M.IsOrdinal a → M.mem θ a → Ja_value_d U a X →
        ∃ B, Dj_iterate_d k κ X V i δ B N ∧ M.mem T B ∧ Dj_low_closed_d δ T B := by
  obtain ⟨θ,Y,H,V,reg,kθ,lev,hh,uh,cut,it,closed⟩ := measuredJensenClosedStage C hw wk ok nu
  refine ⟨θ,Y,V,reg.isCardinal.1,lev,it,?_⟩
  intro i δ T N oi small a X oa la lx
  obtain ⟨trace,low,large⟩ := closed a X oa la lx
  have yx := ja_value_mem_l K la lev lx
  have init := dj_initial_of_cut_l Z reg.isCardinal.1 oa (oa.transitive θ la) lev lx cut trace
  obtain ⟨α,L,Q,G,K',V',s,h⟩ := large.at_l oi
  obtain ⟨d,B,W,c,R,st⟩ := h.at_l s.predecessor_mem
  have big : Dj_iterate_d k κ X V i d B W :=
    ⟨α,L,Q,G,K',V',c,R,s,(dj_history0_iff_l k).mpr h,st⟩
  obtain ⟨rfl,rfl,hit,closed'⟩ := small.closed_l Z init yx low big
  exact ⟨B,big,hit,closed'⟩

#print axioms measuredJensenCoherentStages
end KM7
