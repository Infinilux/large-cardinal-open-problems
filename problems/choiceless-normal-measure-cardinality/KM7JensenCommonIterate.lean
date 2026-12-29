import KM7JensenSmallHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPresentation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStrictComparison

set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theorem jensenComparableFromAgreement {X U Y V : M.Domain}
    (hx : Ra_level_d U X) (hy : Ra_level_d V Y) (ux : M.MemberSubset U X) (vy : M.MemberSubset V Y)
    (agree : ∀ t, M.mem t X → M.mem t Y → (M.mem t U ↔ M.mem t V)) :
    M.MemberSubset X Y ∨ M.MemberSubset Y X := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain ⟨a,oa,ha⟩ := hx
  obtain ⟨b,ob,hb⟩ := hy
  obtainₛ P,hp := ⟪U ∪ V⟫
  have xP := ja_value_congr_l K oa ha fun t ht =>
    ⟨fun hu => (hp t).mpr (.inl hu),fun hP =>
      ((hp t).mp hP).elim id (fun hv => (agree t ht (vy t hv)).mpr hv)⟩
  have yP := ja_value_congr_l K ob hb fun t ht =>
    ⟨fun hv => (hp t).mpr (.inr hv),fun hP =>
      ((hp t).mp hP).elim (fun hu => (agree t (ux t hu) ht).mp hu) id⟩
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | lt | gt
  · exact .inl (ja_value_mono_l K (fun _ h => h) xP yP)
  · exact .inl (ja_value_mono_l K (ob.transitive a lt) xP yP)
  · exact .inr (ja_value_mono_l K (oa.transitive b gt) yP xP)

theorem iterateNondecreasesOrdinals {κ X U i δ T N a : M.Domain}
    (run : Dj_iterate_d k κ X U i δ T N) (ux : M.MemberSubset U X)
    (oa : M.IsOrdinal a) (ax : M.mem a X) :
    M.mem a T := by
  obtain ⟨j,leg⟩ := run.leg_l Z
  obtain ⟨base,_,_,_⟩ := leg.base_l Z ux
  obtain ⟨c,R,d,S,src,dst,g⟩ := base.graph
  obtain ⟨_,_,lx⟩ := base.level
  have tx := ja_value_trans_l K lx
  obtain ⟨b,bt,ab⟩ := g.inject.1.2.2 a ax
  have ob := (g.ordinal_l k src dst tx base.trans ab).mp oa
  rcases g.ordinal_progress_l Z src dst tx base.trans oa ab with eq | lt
  · exact eq.symm ▸ bt
  · exact base.trans b bt a lt

#print axioms jensenComparableFromAgreement
#print axioms iterateNondecreasesOrdinals
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theorem jensenLargeLevel {F A θ : M.Domain} (oa : M.IsOrdinal θ) (mem : Ja_member_d F A) :
    ∃ a X, M.IsOrdinal a ∧ M.mem θ a ∧ Ja_value_d F a X ∧ M.mem A X := by
  obtain ⟨α,Y,oα,ly,ay⟩ := mem
  have bound : ∃ a, M.IsOrdinal a ∧ M.mem θ a ∧ M.MemberSubset α a := by
    rcases KP.ordinal_trichotomy_l k oa oα with eq | lt | gt
    · obtain ⟨b,ob,s⟩ := KP.ordinal_successor_l k oα
      exact ⟨b,ob,eq.symm ▸ s.predecessor_mem,ob.transitive α s.predecessor_mem⟩
    · obtain ⟨b,ob,s⟩ := KP.ordinal_successor_l k oα
      exact ⟨b,ob,ob.transitive α s.predecessor_mem θ lt,ob.transitive α s.predecessor_mem⟩
    · obtain ⟨b,ob,s⟩ := KP.ordinal_successor_l k oa
      exact ⟨b,ob,s.predecessor_mem,fun x hx => ob.transitive θ s.predecessor_mem x (oa.transitive α gt x hx)⟩
  obtain ⟨a,o,ta,sub⟩ := bound
  obtain ⟨X,lx⟩ := ja_value_exists_l K F a
  exact ⟨a,X,o,ta,lx,ja_value_mono_l K sub ly lx A ay⟩

theorem jensenSeedTraceAgree {X U Y V : M.Domain}
    (initial : Dj_initial_d X U Y V ∨ Dj_initial_d Y V X U) :
    ∀ A, M.mem A X → M.mem A Y → (M.mem A U ↔ M.mem A V) := by
  intro A ax ay
  rcases initial with h | h
  · obtain ⟨_,_,_,_,_,_,_,cut⟩ := h
    exact (ra_cut_iff_l.mp cut A).trans (and_iff_right ax)
  · obtain ⟨_,_,_,_,_,_,_,cut⟩ := h
    exact ((ra_cut_iff_l.mp cut A).trans (and_iff_right ay)).symm

include Z in
/-- A common pair of iterated seeds determines the same comparison
on larger levels at the *same* iteration index. -/
theorem largerTargetComparable {δ T N S P B D : M.Domain}
    (agree : ∀ x, M.mem x T → M.mem x S → (M.mem x N ↔ M.mem x P))
    (st : Dj_stage_d δ B N) (su : Dj_stage_d δ D P)
    (nc : M.MemberSubset N B) (pc : M.MemberSubset P D)
    (low : Dj_low_closed_d δ T B) (low' : Dj_low_closed_d δ S D) :
    M.MemberSubset B D ∨ M.MemberSubset D B := by
  apply jensenComparableFromAgreement Z st.level su.level nc pc
  intro x xb xd
  constructor
  · intro xn
    have sub := st.ultra.base.bounds x xn
    exact (agree x (low x xb (.inl sub)) (low' x xd (.inl sub))).mp xn
  · intro xp
    have sub := su.ultra.base.bounds x xp
    exact (agree x (low x xb (.inl sub)) (low' x xd (.inl sub))).mpr xp

#print axioms jensenLargeLevel
#print axioms jensenSeedTraceAgree
#print axioms largerTargetComparable
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- By extending the actual source past a Hartogs bound of a specified
target, the same iteration has a target not contained in that set. -/
theorem enlargeCoherentTarget {κ F θ Y V i δ T N B : M.Domain}
    (oθ : M.IsOrdinal θ) (oi : M.IsOrdinal i)
    (root : Dj_iterate_d k κ Y V i δ T N)
    (coh : ∀ i δ T N, M.IsOrdinal i → Dj_iterate_d k κ Y V i δ T N →
      ∀ a X, M.IsOrdinal a → M.mem θ a → Ja_value_d F a X →
        ∃ D, Dj_iterate_d k κ X V i δ D N ∧ M.mem T D ∧ Dj_low_closed_d δ T D)
    (vx : M.MemberSubset V Y) (trB : M.TransitiveSet B)
    (lev : Ja_value_d F θ Y) :
    ∃ a X D, M.IsOrdinal a ∧ Ja_value_d F a X ∧ Dj_iterate_d k κ X V i δ D N ∧ M.mem T D ∧ Dj_low_closed_d δ T D ∧
      ¬ M.MemberSubset D B := by
  obtain ⟨ξ,next⟩ := ZF.exists_hartogsNumber Z I B
  have ξB : ¬ M.mem ξ B := by
    intro h
    exact KP.mem_irrefl_d k ξ ((next.2 ξ next.1).mpr (ZF.exists_inclusionInjection Z I (trB ξ h)))
  obtain ⟨a,X,oa,ta,lx,ξX⟩ := jensenLargeLevel Z oθ (ja_member_ordinal_l Z F next.1)
  obtain ⟨D,run,td,lo⟩ := coh i δ T N oi root a X oa ta lx
  have sub := ja_value_mono_l K (oa.transitive θ ta) lev lx
  have ξD := iterateNondecreasesOrdinals Z run (fun x hx => sub x (vx x hx)) next.1 ξX
  exact ⟨a,X,D,oa,lx,run,td,lo,fun h => ξB (h ξ ξD)⟩

#print axioms enlargeCoherentTarget
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
theorem measuredJensenCoherentStagesWithCut {ω κ U : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U) :
    ∃ θ Y V, M.IsOrdinal θ ∧ Ja_value_d U θ Y ∧ Ra_cut_d U Y V ∧ Dj_iterable_d k κ Y V ∧
      ∀ i δ T N, M.IsOrdinal i → Dj_iterate_d k κ Y V i δ T N →
      ∀ a X, M.IsOrdinal a → M.mem θ a → Ja_value_d U a X →
        ∃ B, Dj_iterate_d k κ X V i δ B N ∧ M.mem T B ∧ Dj_low_closed_d δ T B := by
  obtain ⟨θ,Y,H,V,reg,kθ,lev,hh,uh,cut,it,closed⟩ := measuredJensenClosedStage C hw wk ok nu
  refine ⟨θ,Y,V,reg.isCardinal.1,lev,cut,it,?_⟩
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

#print axioms measuredJensenCoherentStagesWithCut
end KM7

namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- The synchronized iterate of two actual normal-measure classes
has the very same active measure. Moreover the two original classes
have identical subsets of their common measurable. -/
theorem measuredJensenCommonMeasureAndPower {ω κ U W : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
    (nu : Nm_measure_d κ U) (nw : Nm_measure_d κ W) :
    ∃ δ Y V X R T S N, M.IsLimitOrdinal δ ∧
      Dj_iterate_d k κ Y V δ δ T N ∧ Dj_iterate_d k κ X R δ δ S N ∧
      (∀ A, M.MemberSubset A κ → (Ja_member_d U A ↔ Ja_member_d W A)) := by
  obtain ⟨θ,Y,V,oθ,ly,cv,iv,coh⟩ := measuredJensenCoherentStagesWithCut C hw wk ok nu
  obtain ⟨τ,X,R,oτ,lx,cr,ir,coh'⟩ := measuredJensenCoherentStagesWithCut C hw wk ok nw
  obtain ⟨δ,T,N,S,P,kd,lim,p,q,initial⟩ := dj_compare_l Z ok iv ir
  have vy : M.MemberSubset V Y := fun x hx => (cv.1 x hx).1
  have rx : M.MemberSubset R X := fun x hx => (cr.1 x hx).1
  obtain ⟨j,jp⟩ := p.leg_l Z
  obtain ⟨_,nt,lt,_⟩ := jp.base_l Z vy
  obtain ⟨f,fq⟩ := q.leg_l Z
  obtain ⟨_,ps,ls,_⟩ := fq.base_l Z rx
  obtain ⟨_,_,lT⟩ := lt
  obtain ⟨_,_,lS⟩ := ls
  have trT := ja_value_trans_l K lT
  have trS := ja_value_trans_l K lS
  have agree := jensenSeedTraceAgree initial
  have lowT : Dj_low_closed_d δ T T := fun _ hx _ => hx
  have lowS : Dj_low_closed_d δ S S := fun _ hx _ => hx
  obtain ⟨_,A,B,_,_,big,sB,lowB,notBT⟩ := enlargeCoherentTarget Z oτ lim.1 q coh' rx trT lx
  obtain ⟨_,_,lB⟩ := big.stage_l.level
  have pB : M.MemberSubset P B := fun x hx =>
    ja_value_trans_l K lB S sB x (ps x hx)
  have tb : M.MemberSubset T B :=
    (largerTargetComparable Z agree p.stage_l big.stage_l nt pB lowT lowB).resolve_right notBT
  obtain ⟨_,A',D,_,_,big',tD,lowD,notDS⟩ := enlargeCoherentTarget Z oθ lim.1 p coh vy trS ly
  obtain ⟨_,_,lD⟩ := big'.stage_l.level
  have nD : M.MemberSubset N D := fun x hx =>
    ja_value_trans_l K lD T tD x (nt x hx)
  have sd : M.MemberSubset S D :=
    (largerTargetComparable Z agree big'.stage_l q.stage_l nD ps lowD lowS).resolve_left notDS
  have NP : N = P := Z.1.eq_of_same_members N P fun x =>
    ⟨fun xn => (agree x (nt x xn) (lowB x (tb x (nt x xn)) (.inl (p.stage_l.ultra.base.bounds x xn)))).mp xn,
      fun xp => (agree x (lowD x (sd x (ps x xp)) (.inl (q.stage_l.ultra.base.bounds x xp))) (ps x xp)).mpr xp⟩
  have direct {F G θ τ Y X V R T S : M.Domain}
      (oθ : M.IsOrdinal θ) (oτ : M.IsOrdinal τ)
      (ly : Ja_value_d F θ Y) (lx : Ja_value_d G τ X)
      (vy : M.MemberSubset V Y) (rx : M.MemberSubset R X)
      (p : Dj_iterate_d k κ Y V δ δ T N) (q : Dj_iterate_d k κ X R δ δ S N)
      (nt : M.MemberSubset N T) (ns : M.MemberSubset N S)
      (coh : ∀ i d L H, M.IsOrdinal i → Dj_iterate_d k κ Y V i d L H →
        ∀ a A, M.IsOrdinal a → M.mem θ a → Ja_value_d F a A →
          ∃ B, Dj_iterate_d k κ A V i d B H ∧ M.mem L B ∧ Dj_low_closed_d d L B)
      (coh' : ∀ i d L H, M.IsOrdinal i → Dj_iterate_d k κ X R i d L H →
        ∀ a A, M.IsOrdinal a → M.mem τ a → Ja_value_d G a A →
          ∃ B, Dj_iterate_d k κ A R i d B H ∧ M.mem L B ∧ Dj_low_closed_d d L B) :
      ∀ A, M.MemberSubset A κ → Ja_member_d F A → Ja_member_d G A := by
    intro A sub jm
    obtain ⟨a,Y',oa,ta,lev,ay⟩ := jensenLargeLevel Z oθ jm
    obtain ⟨B,run,tB,low⟩ := coh δ δ T N lim.1 p a Y' oa ta lev
    have memB := (run.subsets_l Z sub).mp ay
    obtain ⟨_,_,lB⟩ := run.stage_l.level
    have trB := ja_value_trans_l K lB
    have nB : M.MemberSubset N B := fun x hx => trB T tB x (nt x hx)
    obtain ⟨b,X',D,ob,lev',run',sD,low',notDB⟩ := enlargeCoherentTarget Z oτ lim.1 q coh' rx trB lx
    obtain ⟨_,_,lD⟩ := run'.stage_l.level
    have trD := ja_value_trans_l K lD
    have nD : M.MemberSubset N D := fun x hx => trD S sD x (ns x hx)
    have bd := (largerTargetComparable Z (fun _ _ _ => Iff.rfl)
      run.stage_l run'.stage_l nB nD low low').resolve_right notDB
    have hit := (run'.subsets_l Z sub).mpr (bd A memB)
    exact ⟨b,X',ob,lev',hit⟩
  subst P
  exact ⟨δ,Y,V,X,R,T,S,N,lim,p,q,fun A sub =>
    ⟨direct oθ oτ ly lx vy rx p q nt ps coh coh' A sub,
      direct oτ oθ lx ly rx vy q p ps nt coh' coh A sub⟩⟩

#print axioms measuredJensenCommonMeasureAndPower
end KM7
