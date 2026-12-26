import Goldberg.AscCover
import Goldberg.MahloReduction
import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! Choice-free Erdős–Rado on an ordinal domain. The path for each
endpoint is chosen by internal ordinal recursion and least ordinal
choices. No ordering of a non-wellorderable function space is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

def ERColoring (K L c : M.Domain) : Prop :=
  (∀ a b, M.mem a K → M.mem b K → M.mem a b →
    ∃ y, M.mem y L ∧ ProductValue J a b y c) ∧
  ∀ a b x y, ProductValue J a b x c → ProductValue J a b y c → x = y

section PathCode
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate ERCandidate / erCandidate_m[𝒞] (c a h b) in M using I :=
  ⟪(b ∈ a ∨ b = a) ∧ ∀ j x, rd_entry0_sat_l(j,x,h) →
    ((x = a ∧ b = a) ∨ (x ∈ b ∧ ∃ y, ProductValue(x,b,y,c) ∧ ProductValue(x,a,y,c)))⟫

set_predicate ERStep / erStep_m[𝒞] (c a h b) in M using I :=
  ⟪(ERCandidate(c,a,h,b) ∧ ∀ v ∈ b, ¬ ERCandidate(c,a,h,v)) ∨
    (b = a ∧ ¬ ∃ v, ERCandidate(c,a,h,v))⟫

set_predicate ERAt / erAt_m[𝒞] (c a h i b) in M using I :=
  ⟪(b ∈ a ∨ b = a) ∧ ∀ j ∈ i, ∀ x, rd_entry0_sat_l(j,x,h) →
    ((x = a ∧ b = a) ∨ (x ∈ b ∧ ∃ y, ProductValue(x,b,y,c) ∧ ProductValue(x,a,y,c)))⟫

set_predicate ERPath / erPath_m[𝒞] (c a K d h) in M using I :=
  ⟪fn0_sat_l(d,K,h) ∧ ∀ i ∈ d, ∀ b, rd_entry0_sat_l(i,b,h) →
    ERAt(c,a,h,i,b) ∧ ∀ v ∈ b, ¬ ERAt(c,a,h,i,v)⟫

set_predicate ERPathBad / erPathBad_m (h h' i) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,h) ∧ rd_entry0_sat_l(i,y,h') ∧ x ≠ y⟫
end PathCode

private theorem candidate_bound {c a h b : M.Domain}
    (cand : ERCandidate J c a h b) : M.mem b a ∨ b = a :=
  cand.1.elim Or.inl (fun e => .inr (z.1.eq_of_same_members b a e))

private theorem step_bound {c a h b : M.Domain}
    (step : ERStep J c a h b) : M.mem b a ∨ b = a :=
  step.elim (fun s => candidate_bound z s.1) (fun s => .inr (z.1.eq_of_same_members b a s.1))

private theorem er_step_existsUnique {K c a h : M.Domain}
    (oK : M.IsOrdinal K) (aK : M.mem a K) :
    ∃ b, ERStep J c a h b ∧ ∀ b', ERStep J c a h b' → b'=b := by
  have inK {b} (bc : ERCandidate J c a h b) : M.mem b K :=
    (candidate_bound z bc).elim (oK.transitive a aK b) (fun e => e.symm ▸ aK)
  by_cases hExists : ∃ b, ERCandidate J c a h b
  · obtainₛ S,hS := ⟪b ∈ K | ERCandidate(c,a,h,b)⟫ using J
    obtain ⟨b,bc⟩ := hExists
    obtain ⟨v,vS,least⟩ := oK.least_eq_l z.1 (fun x hx => ((hS x).mp hx).1)
      ⟨b,(hS b).mpr ⟨inK bc,bc⟩⟩
    have vK := ((hS v).mp vS).1
    refine ⟨v,.inl ⟨((hS v).mp vS).2,?_⟩,?_⟩
    · intro t tv tc
      rcases least t ((hS t).mpr ⟨inK tc,tc⟩) with eq | vt
      · exact KP.mem_irrefl_d (ZF.modelsKP z) v (eq ▸ tv)
      · exact KP.mem_irrefl_d (ZF.modelsKP z) v ((oK.mem vK).transitive t tv v vt)
    · intro t ts
      rcases ts with ⟨tc,tn⟩ | ⟨_,no⟩
      · rcases least t ((hS t).mpr ⟨inK tc,tc⟩) with eq | vt
        · exact eq.symm
        · exact (tn v vt ((hS v).mp vS).2).elim
      · exact (no ⟨v,((hS v).mp vS).2⟩).elim
  · refine ⟨a,.inr ⟨fun _ => Iff.rfl,hExists⟩,?_⟩
    intro b hb
    exact hb.elim (fun h => (hExists ⟨b,h.1⟩).elim) (fun h => z.1.eq_of_same_members b a h.1)

private theorem er_candidate_restriction {c a h i b r : M.Domain}
    (rr : M.IsRestrictionOf J r h i) :
    ERCandidate J c a r b ↔ ERAt J c a h i b := by
  constructor
  · rintro ⟨le,h⟩
    exact ⟨le,fun j ji x jx => h j x ((rr.2 j x).mpr ⟨ji,jx⟩)⟩
  · rintro ⟨le,h⟩
    exact ⟨le,fun j x jx => h j ((rr.2 j x).mp jx).1 x ((rr.2 j x).mp jx).2⟩

/-- The path through the canonical predecessor tree is an actual model
function. The least-step recursion is totalized by its endpoint, and the
fallback is proved never necessary on the genuine path. -/
theorem erPath_exists {K L c a d : M.Domain}
    (oK : M.IsOrdinal K) (od : M.IsOrdinal d)
    (color : ERColoring z K L c) (aK : M.mem a K) :
    ∃ h, ERPath J c a K d h := by
  let op : BinarySchema 2 :=
    ⟨closedₛ erStep_m kpair_convention_l (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env : Env M 2 := ((⟨Fin.elim0,fun _ => c⟩ : Env M 0).push c).push a
  have sat h b : op.denote env h b ↔ ERStep J c a h b := readₛ erStep_sat_l J z.1 ..
  have opfun : M.IsClassFunctionOnSequencesInBelow J (op.denote env) d K := by
    intro h _
    obtain ⟨b,s,u⟩ := er_step_existsUnique z oK aK (c := c) (h := h)
    exact ⟨b,(sat h b).mpr s,fun b' s' => u b' ((sat h b').mp s')⟩
  have maps : M.MapsSequencesInBelowInto J (op.denote env) d K := by
    intro h b _ s
    rcases step_bound z ((sat h b).mp s) with ba | e
    · exact oK.transitive a aK b ba
    · exact e.symm ▸ aK
  obtain ⟨h,rec,_⟩ := ZF.recursiveSequenceIn_existsUnique z J env op od opfun maps
  have fn := rec.1.2
  have read {i b} (ib : M.PairMember J i b h) : ∃ r, M.IsRestrictionOf J r h i ∧ ERStep J c a r b := by
    have id' := fn.input_mem_of_pairMember ib
    obtain ⟨p,rp,step,_⟩ := rec.recursionValue_of_pairMember id' ib
    obtain ⟨r,rr⟩ := ZF.exists_restriction z J h i
    have eq := ZF.recursiveSequenceIn_unique z J env op od (.inr id')
      (fun t ht x y tx ty => (opfun t ht).elim fun v hv => (hv.2 x tx).trans (hv.2 y ty).symm)
      rp (rec.restriction id' rr)
    exact ⟨r,rr,(sat r b).mp (eq ▸ step)⟩
  have below {i b} (ib : M.PairMember J i b h) : M.mem b a ∨ b=a := by
    obtain ⟨_,_,s⟩ := read ib
    exact step_bound z s
  have cand {i r} (rr : M.IsRestrictionOf J r h i) : ERCandidate J c a r a := by
    refine ⟨.inr (fun _ => Iff.rfl),?_⟩
    intro j x jx
    have jxh := ((rr.2 j x).mp jx).2
    rcases below jxh with xa | e
    · obtain ⟨y,_,xy⟩ := color.1 x a (fn.output_mem_of_pairMember jxh) aK xa
      exact .inr ⟨xa,y,xy,xy⟩
    · subst x
      exact .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  refine ⟨h,fn0_of_function_l (ZF.modelsKP z) fn,?_⟩
  intro i _ b ib
  obtain ⟨r,rr,s⟩ := read ib
  rcases s with ⟨bc,least⟩ | ⟨_,no⟩
  · exact ⟨(er_candidate_restriction z rr).mp bc,fun v vb vc =>
      least v vb ((er_candidate_restriction z rr).mpr vc)⟩
  · exact (no ⟨a,cand rr⟩).elim

#print axioms erPath_exists

private theorem er_graph_eq {A B f g : M.Domain}
    (ff : M.IsSetFunctionFromTo J f A B) (gf : M.IsSetFunctionFromTo J g A B)
    (same : ∀ i x y, M.PairMember J i x f → M.PairMember J i y g → x=y) : f=g := by
  apply z.1.eq_of_same_members
  intro p
  constructor
  · intro hp
    obtain ⟨i,x,ip⟩ := ff.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,ip,hp⟩
    obtain ⟨y,_,q,iq,qg⟩ := gf.2.2 i (ff.input_mem_of_pairMember ix)
    obtain rfl := same i x y ix ⟨q,iq,qg⟩
    exact (kpair_unique_l M z.1 ip iq).symm ▸ qg
  · intro hp
    obtain ⟨i,y,ip⟩ := gf.1.1 p hp
    have iy : M.PairMember J i y g := ⟨p,ip,hp⟩
    obtain ⟨x,_,q,iq,qf⟩ := ff.2.2 i (gf.input_mem_of_pairMember iy)
    obtain rfl := same i x y ⟨q,iq,qf⟩ iy
    exact (kpair_unique_l M z.1 ip iq).symm ▸ qf

private theorem erPath_agrees {K c a d h h' : M.Domain}
    (oK : M.IsOrdinal K) (od : M.IsOrdinal d)
    (p : ERPath J c a K d h) (p' : ERPath J c a K d h') :
    ∀ i x y, M.PairMember J i x h → M.PairMember J i y h' → x=y := by
  let kp := ZF.modelsKP z
  have fn := fn0_function_l kp p.1
  have fn' := fn0_function_l kp p'.1
  obtainₛ B,hB := ⟪i ∈ d | ERPathBad(h,h',i)⟫
  have none : ¬ ∃ i, M.mem i B := by
    rintro ⟨i,hi⟩
    obtain ⟨j,jB,min⟩ := od.least_eq_l z.1 (fun i h => ((hB i).mp h).1) ⟨i,hi⟩
    obtain ⟨jd,x,y,jx,jy,ne⟩ := (hB j).mp jB
    have past {i x y} (ij : M.mem i j) (ix : M.PairMember J i x h) (iy : M.PairMember J i y h') : x=y := by
      apply Classical.byContradiction
      intro neq
      have Bmem := (hB i).mpr ⟨od.transitive j jd i ij,x,y,ix,iy,fun eq => neq (z.1.eq_of_same_members x y eq)⟩
      exact (min i Bmem).elim (fun eq => KP.mem_irrefl_d kp j (eq.symm ▸ ij))
        (fun ji => KP.mem_irrefl_d kp j ((od.mem jd).transitive i ij j ji))
    have toRight {v} (cand : ERAt J c a h j v) : ERAt J c a h' j v := by
      refine ⟨cand.1,?_⟩
      intro i ij b ib
      obtain ⟨w,_,iw⟩ := fn.2.2 i (od.transitive j jd i ij)
      exact (past ij iw ib) ▸ cand.2 i ij w iw
    have toLeft {v} (cand : ERAt J c a h' j v) : ERAt J c a h j v := by
      refine ⟨cand.1,?_⟩
      intro i ij b ib
      obtain ⟨w,_,iw⟩ := fn'.2.2 i (od.transitive j jd i ij)
      exact (past ij ib iw).symm ▸ cand.2 i ij w iw
    rcases oK.compare_eq_l z.1 (fn.output_mem_of_pairMember jx) (fn'.output_mem_of_pairMember jy) with eq | xy | yx
    · exact ne (eq ▸ fun _ => Iff.rfl)
    · exact (p'.2 j jd y jy).2 x xy (toRight (p.2 j jd x jx).1)
    · exact (p.2 j jd x jx).2 y yx (toLeft (p'.2 j jd y jy).1)
  intro i x y ix iy
  apply Classical.byContradiction
  intro ne
  exact none ⟨i,(hB i).mpr ⟨fn.input_mem_of_pairMember ix,x,y,ix,iy,fun eq => ne (z.1.eq_of_same_members x y eq)⟩⟩

private theorem erPath_pair {K c a d h i j x y : M.Domain}
    (p : ERPath J c a K d h) (ij : M.mem i j)
    (ix : M.PairMember J i x h) (jy : M.PairMember J j y h)
    (xa : x ≠ a) :
    M.mem x y ∧ ∃ v, ProductValue J x y v c ∧ ProductValue J x a v c := by
  have fn := fn0_function_l (ZF.modelsKP z) p.1
  rcases ((p.2 j (fn.input_mem_of_pairMember jy) y jy).1).2 i ij x ix with eq | h'
  · exact (xa (z.1.eq_of_same_members x a eq.1)).elim
  · exact h'

section Codes
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate ERStop / erStop_m (h a t) in M :=
  ⟪rd_entry0_sat_l(t,a,h) ∧ ∀ i ∈ t, ¬ rd_entry0_sat_l(i,a,h)⟫
set_predicate ERColorValue / erColorValue_m[𝒞] (c a h i y) in M using I :=
  ⟪∃ x, rd_entry0_sat_l(i,x,h) ∧ ProductValue(x,a,y,c)⟫
set_predicate ERShortSequence / erShortSequence_m (d L p) in M :=
  ⟪∃ t ∈ d, fn0_sat_l(t,L,p)⟫
set_predicate ERCodeFor / erCodeFor_m[𝒞] (K L c a d p) in M using I :=
  ⟪∃ h t, ERPath(c,a,K,d,h) ∧ t ∈ d ∧ ERStop(h,a,t) ∧
    fn0_sat_l(t,L,p) ∧ ∀ i ∈ t, ∀ y, rd_entry0_sat_l(i,y,p) → ERColorValue(c,a,h,i,y)⟫
end Codes

private theorem er_code_exists {K L c a d h t : M.Domain}
    (od : M.IsOrdinal d)
    (color : ERColoring z K L c) (p : ERPath J c a K d h)
    (aK : M.mem a K) (td : M.mem t d) (stop : ERStop h a t) :
    ∃ q, ERCodeFor J K L c a d q := by
  let kp := ZF.modelsKP z
  have fn := fn0_function_l kp p.1
  obtainₛ q,qf,hq := ⟪i ∈ t ↦ y ∈ L | ERColorValue(c,a,h,i,y)⟫ using J
  · intro i it
    obtain ⟨x,xK,ix⟩ := fn.2.2 i (od.transitive t td i it)
    have xa : x ≠ a := fun eq => stop.2 i it (eq ▸ ix)
    have le := ((p.2 i (od.transitive t td i it) x ix).1).1
    have xlt := le.elim id (fun e => (xa (z.1.eq_of_same_members x a e)).elim)
    obtain ⟨y,_,cy⟩ := color.1 x a xK aK xlt
    exact ⟨y,x,ix,cy⟩
  · intro i _ y v hy hv
    obtain ⟨x,ix,cx⟩ := hy
    obtain ⟨w,iw,cw⟩ := hv
    obtain rfl := fn.1.2 i x w ix iw
    exact color.2 x a y v cx cw
  · intro i y it hy
    obtain ⟨x,ix,cx⟩ := hy
    have xa : x ≠ a := fun eq => stop.2 i it (eq ▸ ix)
    have le := ((p.2 i (od.transitive t td i it) x ix).1).1
    have xlt := le.elim id (fun e => (xa (z.1.eq_of_same_members x a e)).elim)
    obtain ⟨v,vL,cv⟩ := color.1 x a (fn.output_mem_of_pairMember ix) aK xlt
    exact (color.2 x a y v cx cv).symm ▸ vL
  · exact ⟨q,h,t,p,td,stop,fn0_of_function_l kp qf,fun i _ y iy => ((hq i y).mp iy).2⟩

/-- The actual endpoint code is unique. -/
theorem er_code_unique {K L c a d p q : M.Domain}
    (oK : M.IsOrdinal K) (od : M.IsOrdinal d) (color : ERColoring z K L c)
    (hp : ERCodeFor J K L c a d p) (hq : ERCodeFor J K L c a d q) : p=q := by
  let kp := ZF.modelsKP z
  obtain ⟨h,t,ph,td,st,fp,cp⟩ := hp
  obtain ⟨h',t',ph',t'd,st',fq,cq⟩ := hq
  have agree := erPath_agrees z oK od ph ph'
  have fn := fn0_function_l kp ph.1
  have fn' := fn0_function_l kp ph'.1
  have eq : t=t' := by
    rcases od.compare_eq_l z.1 td t'd with e | lt | gt
    · exact e
    · obtain ⟨v,_,tv⟩ := fn'.2.2 t td
      exact (st'.2 t lt ((agree t a v st.1 tv).symm ▸ tv)).elim
    · obtain ⟨v,_,tv⟩ := fn.2.2 t' t'd
      exact (st.2 t' gt ((agree t' v a tv st'.1) ▸ tv)).elim
  subst t'
  refine er_graph_eq z (fn0_function_l kp fp) (fn0_function_l kp fq) (fun i y v iy iv => ?_)
  obtain ⟨x,ix,cx⟩ := cp i ((fn0_function_l kp fp).input_mem_of_pairMember iy) y iy
  obtain ⟨w,iw,cw⟩ := cq i ((fn0_function_l kp fq).input_mem_of_pairMember iv) v iv
  obtain rfl := agree i x w ix iw
  exact color.2 x a y v cx cw

#print axioms er_code_exists
#print axioms er_code_unique

/-- Distinct endpoints cannot have the same short color-sequence code.
The code's domain already includes its length; no additional terminal
coordinate or color is used. -/
theorem er_code_injective {K L c a b d p : M.Domain}
    (oK : M.IsOrdinal K) (od : M.IsOrdinal d) (color : ERColoring z K L c)
    (ha : ERCodeFor J K L c a d p) (hb : ERCodeFor J K L c b d p) : a=b := by
  let kp := ZF.modelsKP z
  obtain ⟨h,t,ph,td,st,fp,cp⟩ := ha
  obtain ⟨g,s,pg,sd,sg,fq,cq⟩ := hb
  have hf := fn0_function_l kp ph.1
  have gf := fn0_function_l kp pg.1
  have ef := fn0_function_l kp fp
  have eg := fn0_function_l kp fq
  have eq : t=s := by
    rcases od.compare_eq_l z.1 td sd with e | lt | gt
    · exact e
    · obtain ⟨y,_,ty⟩ := eg.2.2 t lt
      exact (KP.mem_irrefl_d kp t (ef.input_mem_of_pairMember ty)).elim
    · obtain ⟨y,_,sy⟩ := ef.2.2 s gt
      exact (KP.mem_irrefl_d kp s (eg.input_mem_of_pairMember sy)).elim
  subst s
  obtainₛ D,hD := ⟪succₛ(t)⟫
  have Dd : M.MemberSubset D d := fun i hi => ((hD i).mp hi).elim
    (od.transitive t td i) (fun e => (z.1.eq_of_same_members i t e).symm ▸ td)
  have oD := KP.successor_isOrdinal kp (od.mem td) hD
  obtainₛ B,hB := ⟪i ∈ D | ERPathBad(h,g,i)⟫
  have none : ¬ ∃ i, M.mem i B := by
    rintro ⟨i,hi⟩
    obtain ⟨j,jB,min⟩ := oD.least_eq_l z.1 (fun i h => ((hB i).mp h).1) ⟨i,hi⟩
    obtain ⟨jD,x,y,jx,jy,ne⟩ := (hB j).mp jB
    have jd := Dd j jD
    have past {i u v} (ij : M.mem i j) (iu : M.PairMember J i u h) (iv : M.PairMember J i v g) : u=v := by
      apply Classical.byContradiction
      intro neq
      have Bmem := (hB i).mpr ⟨oD.transitive j jD i ij,u,v,iu,iv,fun eq => neq (z.1.eq_of_same_members u v eq)⟩
      exact (min i Bmem).elim (fun eq => KP.mem_irrefl_d kp j (eq.symm ▸ ij))
        (fun ji => KP.mem_irrefl_d kp j ((oD.mem jD).transitive i ij j ji))
    have jt {i} (ij : M.mem i j) : M.mem i t := by
      rcases (hD j).mp jD with h | e
      · exact (od.mem td).transitive j h i ij
      · exact (z.1.eq_of_same_members j t e) ▸ ij
    have sameColor {i w} (ij : M.mem i j)
        (iw : M.PairMember J i w h) (iw' : M.PairMember J i w g) :
        ∃ v, ProductValue J w a v c ∧ ProductValue J w b v c := by
      obtain ⟨v,_,iv⟩ := ef.2.2 i (jt ij)
      obtain ⟨w₀,iw₀,cv⟩ := cp i (jt ij) v iv
      obtain ⟨w₁,iw₁,cv'⟩ := cq i (jt ij) v iv
      obtain rfl := hf.1.2 i w w₀ iw iw₀
      obtain rfl := gf.1.2 i w w₁ iw' iw₁
      exact ⟨v,cv,cv'⟩
    have shiftRight {v} (vb : M.mem v b) (cand : ERAt J c a h j v) : ERAt J c b g j v := by
      refine ⟨.inl vb,?_⟩
      intro i ij w iw'
      obtain ⟨u,_,iu⟩ := hf.2.2 i (od.transitive j jd i ij)
      obtain rfl := past ij iu iw'
      rcases cand.2 i ij u iu with e | ⟨uv,zz,cz,za⟩
      · exact (st.2 i (jt ij) ((z.1.eq_of_same_members u a e.1) ▸ iu)).elim
      · obtain ⟨tt,ta,tb⟩ := sameColor ij iu iw'
        obtain rfl := color.2 u a zz tt za ta
        exact .inr ⟨uv,zz,cz,tb⟩
    have shiftLeft {v} (va : M.mem v a) (cand : ERAt J c b g j v) : ERAt J c a h j v := by
      refine ⟨.inl va,?_⟩
      intro i ij w iw
      obtain ⟨u,_,iu⟩ := gf.2.2 i (od.transitive j jd i ij)
      obtain rfl := past ij iw iu
      rcases cand.2 i ij w iu with e | ⟨wv,zz,cz,zb⟩
      · exact (sg.2 i (jt ij) ((z.1.eq_of_same_members w b e.1) ▸ iu)).elim
      · obtain ⟨tt,ta,tb⟩ := sameColor ij iw iu
        obtain rfl := color.2 w b zz tt zb tb
        exact .inr ⟨wv,zz,cz,ta⟩
    rcases oK.compare_eq_l z.1 (hf.output_mem_of_pairMember jx) (gf.output_mem_of_pairMember jy) with e | xy | yx
    · exact ne (e ▸ fun _ => Iff.rfl)
    · have yb := ((pg.2 j jd y jy).1).1
      have vb : M.mem x b := yb.elim (fun h =>
        (oK.mem (gf.output_mem_of_pairMember sg.1)).transitive y h x xy)
        (fun e => (z.1.eq_of_same_members y b e) ▸ xy)
      exact (pg.2 j jd y jy).2 x xy (shiftRight vb (ph.2 j jd x jx).1)
    · have xa := ((ph.2 j jd x jx).1).1
      have va : M.mem y a := xa.elim (fun h =>
        (oK.mem (hf.output_mem_of_pairMember st.1)).transitive x h y yx)
        (fun e => (z.1.eq_of_same_members x a e) ▸ yx)
      exact (ph.2 j jd x jx).2 y yx (shiftLeft va (pg.2 j jd y jy).1)
  apply Classical.byContradiction
  intro ne
  exact none ⟨t,(hB t).mpr ⟨hD.predecessor_mem,a,b,st.1,sg.1,
    fun eq => ne (z.1.eq_of_same_members a b eq)⟩⟩

#print axioms er_code_injective

/-- If there are too many endpoints to inject into the short-sequence
space, at least one path is strictly below its endpoint for all d steps. -/
theorem er_long_path {K L c d C : M.Domain}
    (oK : M.IsOrdinal K) (od : M.IsOrdinal d) (color : ERColoring z K L c)
    (codes : ∀ p, M.mem p C ↔ ERShortSequence d L p)
    (big : ¬ M.CardinalLessOrEqual J K C) :
    ∃ a h, M.mem a K ∧ ERPath J c a K d h ∧
      ∀ i, M.mem i d → ¬ M.PairMember J i a h := by
  let kp := ZF.modelsKP z
  apply Classical.byContradiction
  intro no
  have code a (aK : M.mem a K) : ∃ p, ERCodeFor J K L c a d p := by
    obtain ⟨h,ph⟩ := erPath_exists z oK od color aK
    have hit : ∃ i, M.mem i d ∧ M.PairMember J i a h := by
      apply Classical.byContradiction
      intro miss
      exact no ⟨a,h,aK,ph,fun i id' ia => miss ⟨i,id',ia⟩⟩
    obtainₛ B,hB := ⟪i ∈ d | rd_entry0_sat_l(i,a,h)⟫
    obtain ⟨i,id',ia⟩ := hit
    obtain ⟨t,tB,min⟩ := od.least_eq_l z.1 (fun i h => ((hB i).mp h).1)
      ⟨i,(hB i).mpr ⟨id',ia⟩⟩
    obtain ⟨td,ta⟩ := (hB t).mp tB
    have stop : ERStop h a t := ⟨ta,fun j jt ja => by
      rcases min j ((hB j).mpr ⟨od.transitive t td j jt,ja⟩) with e | tj
      · exact KP.mem_irrefl_d kp t (e.symm ▸ jt)
      · exact KP.mem_irrefl_d kp t ((od.mem td).transitive j jt t tj)⟩
    exact er_code_exists z od color ph aK td stop
  obtainₛ f,ff,hf := ⟪a ∈ K ↦ p ∈ C | ERCodeFor(K,L,c,a,d,p)⟫ using J
  · intro a _ p q hp hq
    exact er_code_unique z oK od color hp hq
  · intro _ p _ hp
    obtain ⟨_,t,_,td,_,pf,_⟩ := hp
    exact (codes p).mpr ⟨t,td,pf⟩
  apply big
  exact ⟨f,ff,fun a b p ap bp =>
      er_code_injective z oK od color ((hf a p).mp ap).2 ((hf b p).mp bp).2⟩

include z in
/-- An actual set of ALL short color-sequences, separated inside the
powerset of the internal product d×L. -/
theorem er_short_sequences_exists {d L : M.Domain} (od : M.IsOrdinal d) :
    ∃ C, ∀ p, M.mem p C ↔ ERShortSequence d L p := by
  obtainₛ D,prod := ⟪d × L⟫ using J
  obtainₛ C,hC := ⟪p ∈ 𝒫(D) | ERShortSequence(d,L,p)⟫
  refine ⟨C,fun p => (hC p).trans ⟨And.right,?_⟩⟩
  intro h
  obtain ⟨t,td,ff⟩ := h
  have fn := fn0_function_l (ZF.modelsKP z) ff
  refine ⟨?_,t,td,ff⟩
  intro u up
  obtain ⟨i,y,pair⟩ := fn.1.1 u up
  have iy : M.PairMember J i y p := ⟨u,pair,up⟩
  exact (prod u).mpr ⟨i,od.transitive t td i (fn.input_mem_of_pairMember iy),
    y,fn.output_mem_of_pairMember iy,pair⟩

private set_predicate ERColorBound / erColorBound_m (d f y b) in M :=
  ⟪∀ i ∈ d, rd_entry0_sat_l(i,y,f) → i ∈ b⟫

/-- One color has an unbounded fiber in any actual coloring of the
regular ordinal d by the shorter ordinal L. -/
theorem er_unbounded_color_fiber {d L f : M.Domain}
    (reg : M.IsRegularCardinal J d) (Ld : M.mem L d)
    (fn : M.IsSetFunctionFromTo J f d L) :
    ∃ y, M.mem y L ∧ ∀ b, M.mem b d →
      ∃ i, M.mem i d ∧ M.mem b i ∧ M.PairMember J i y f := by
  let kp := ZF.modelsKP z
  have ord := reg.1.1
  apply Classical.byContradiction
  intro no
  have bounds y (yL : M.mem y L) : ∃ b, M.mem b d ∧ ERColorBound d f y b := by
    have some : ∃ a, M.mem a d ∧ ¬ ∃ i, M.mem i d ∧ M.mem a i ∧ M.PairMember J i y f := by
      apply Classical.byContradiction
      intro h
      exact no ⟨y,yL,fun a ad => Classical.byContradiction (fun nh => h ⟨a,ad,nh⟩)⟩
    obtain ⟨a,ad,ba⟩ := some
    obtain ⟨b,bd,ab⟩ := reg.isLimitOrdinal.2.2 a ad
    refine ⟨b,bd,fun i id' iy => ?_⟩
    rcases ord.compare_eq_l z.1 id' ad with eq | ia | ai
    · exact eq.symm ▸ ab
    · exact (ord.mem bd).transitive a ab i ia
    · exact (ba ⟨i,id',ai,iy⟩).elim
  let φ : BinarySchema 2 := ⟨closedₛ erColorBound_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ((⟨Fin.elim0,fun _ => d⟩ : Env M 0).push d).push f
  have sat y b : φ.denote ρ y b ↔ ERColorBound d f y b := readₛ erColorBound_sat_l (hE := z.1) ..
  obtain ⟨G,gg,gr⟩ := zf_least_in_ordinal_l z φ ρ ord (fun y yL =>
    (bounds y yL).imp fun b h => ⟨h.1,(sat y b).mpr h.2⟩)
  obtain ⟨g,gf,gh⟩ := fn0_to_interp_l J z gg
  obtain ⟨b,bd,up⟩ := ZF.ord_range_bound_l J z reg Ld
    (ZF.exists_inclusionInjection z J (fun _ h => h)) gf
  obtain ⟨v,vL,bv⟩ := fn.2.2 b bd
  obtain ⟨u,_,vu⟩ := gf.2.2 v vL
  have bu := (sat v u).mp (gr v u ((gh v u).mp vu)).2.2 b bd bv
  exact KP.mem_irrefl_d kp b ((ord.mem bd).transitive u (up.output_mem_of_pairMember vu) b bu)

/-- The choice-free Erdős–Rado statement with the exact short-code bound.
We return one color and an internal increasing injective function d→K
whose range is a homogeneous subset of order type d. -/
theorem er_homogeneous_of_short_sequence_bound
    {K L c d C : M.Domain}
    (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d) (Ld : M.mem L d)
    (color : ERColoring z K L c)
    (codes : ∀ p, M.mem p C ↔ ERShortSequence d L p)
    (big : ¬ M.CardinalLessOrEqual J K C) :
    ∃ y f, M.mem y L ∧ M.IsSetInjectionFromTo J f d K ∧
      (∀ i j x w, M.mem i j → M.PairMember J i x f → M.PairMember J j w f →
        M.mem x w ∧ ProductValue J x w y c) := by
  let kp := ZF.modelsKP z
  obtain ⟨a,h,aK,ph,miss⟩ := er_long_path z oK reg.1.1 color codes big
  have hf := fn0_function_l kp ph.1
  obtainₛ g,gf,hg := ⟪i ∈ d ↦ y ∈ L | ERColorValue(c,a,h,i,y)⟫ using J
  · intro i id'
    obtain ⟨x,xK,ix⟩ := hf.2.2 i id'
    have xa : M.mem x a := ((ph.2 i id' x ix).1).1.elim id
      (fun eq => (miss i id' ((z.1.eq_of_same_members x a eq) ▸ ix)).elim)
    obtain ⟨y,_,cy⟩ := color.1 x a xK aK xa
    exact ⟨y,x,ix,cy⟩
  · intro i _ y v hy hv
    obtain ⟨x,ix,cx⟩ := hy
    obtain ⟨w,iw,cw⟩ := hv
    obtain rfl := hf.1.2 i x w ix iw
    exact color.2 x a y v cx cw
  · intro i y id' hy
    obtain ⟨x,ix,cx⟩ := hy
    have xa : M.mem x a := ((ph.2 i id' x ix).1).1.elim id
      (fun eq => (miss i id' ((z.1.eq_of_same_members x a eq) ▸ ix)).elim)
    obtain ⟨v,vL,cv⟩ := color.1 x a (hf.output_mem_of_pairMember ix) aK xa
    exact (color.2 x a y v cx cv).symm ▸ vL
  obtain ⟨y,yL,unbd⟩ := er_unbounded_color_fiber z reg Ld gf
  obtainₛ R,hR := ⟪i ∈ d | rd_entry0_sat_l(i,y,g)⟫
  have sub : M.MemberSubset R d := fun i h => ((hR i).mp h).1
  have cof : M.IsCofinalSubset R d :=
    ⟨reg.isLimitOrdinal,sub,fun b => ⟨fun bd => by
      obtain ⟨i,id',bi,iy⟩ := unbd b bd
      exact ⟨i,(hR i).mpr ⟨id',iy⟩,bi⟩,
        fun ⟨i,iR,bi⟩ => reg.1.1.transitive i (sub i iR) b bi⟩⟩
  obtain ⟨q,cq,rq⟩ := ZF.cofinal_subset_sequence_l J z reg cof
  have qi := cq.isSetInjectionFromTo z J
  have qd : M.IsSetFunctionFromTo J q d d := qi.1
  obtain ⟨f,ff,read⟩ := ZF.exists_compositionFunction z J qd hf
  have order {i j x w} (ij : M.mem i j) (ix : M.PairMember J i x f) (jw : M.PairMember J j w f) :
      M.mem x w ∧ ProductValue J x w y c := by
    obtain ⟨_,u,iu,ux⟩ := (read i x).mp ix
    obtain ⟨jd,v,jv,vw⟩ := (read j w).mp jw
    have uv := cq.isIncreasing.2 i (qd.input_mem_of_pairMember iu) j jd ij u v iu jv
    have xa : x ≠ a := fun eq => miss u (hf.input_mem_of_pairMember ux) (eq ▸ ux)
    obtain ⟨xw,k,xwk,xak⟩ := erPath_pair z ph uv ux vw xa
    have uy := ((hR u).mp (rq i u iu)).2
    obtain ⟨x',ux',xay⟩ := ((hg u y).mp uy).2
    obtain rfl := hf.1.2 u x x' ux ux'
    exact ⟨xw,(color.2 x a k y xak xay) ▸ xwk⟩
  refine ⟨y,f,yL,⟨ff,?_⟩,fun i j x w ij ix jw => order ij ix jw⟩
  intro i j x ix jx
  rcases reg.1.1.compare_eq_l z.1 (ff.input_mem_of_pairMember ix) (ff.input_mem_of_pairMember jx) with e | ij | ji
  · exact e
  · exact (KP.mem_irrefl_d kp x (order ij ix jx).1).elim
  · exact (KP.mem_irrefl_d kp x (order ji jx ix).1).elim

#print axioms er_long_path
#print axioms er_short_sequences_exists
#print axioms er_unbounded_color_fiber
#print axioms er_homogeneous_of_short_sequence_bound

/-- Hartogs form of the exact bound. We need no extra marker coordinate:
the domain of the color sequence already names its length. -/
theorem er_homogeneous_of_hartogs
    {K L c d C H : M.Domain}
    (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d) (Ld : M.mem L d)
    (color : ERColoring z K L c)
    (codes : ∀ p, M.mem p C ↔ ERShortSequence d L p)
    (hart : M.IsHartogsNumber J H C) (HK : M.mem H K) :
    ∃ y f, M.mem y L ∧ M.IsSetInjectionFromTo J f d K ∧
      (∀ i j x w, M.mem i j → M.PairMember J i x f → M.PairMember J j w f →
        M.mem x w ∧ ProductValue J x w y c) := by
  apply er_homogeneous_of_short_sequence_bound z oK reg Ld color codes
  intro inj
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection z J (oK.transitive H HK)
  obtain ⟨g,gf⟩ := inj
  exact hart.not_cardinalLessOrEqual (ZF.modelsKP z)
    (ZF.exists_compositionInjection z J ff gf)

/-- A uniform ordinal threshold is obtained in the same ZF model before
the colored ordinal and the coloring are introduced. -/
theorem er_homogeneous_threshold_exists {L d : M.Domain}
    (reg : M.IsRegularCardinal J d) (Ld : M.mem L d) :
    ∃ H, M.IsOrdinal H ∧ ∀ K c, M.IsOrdinal K → M.mem H K →
      ERColoring z K L c → ∃ y f, M.mem y L ∧ M.IsSetInjectionFromTo J f d K ∧
        (∀ i j x w, M.mem i j → M.PairMember J i x f → M.PairMember J j w f →
          M.mem x w ∧ ProductValue J x w y c) := by
  obtain ⟨C,codes⟩ := er_short_sequences_exists z (L := L) reg.1.1
  obtain ⟨H,hart⟩ := ZF.exists_hartogsNumber z J C
  exact ⟨H,hart.1,fun K c oK HK color => er_homogeneous_of_hartogs z oK reg Ld color codes hart HK⟩

#print axioms er_homogeneous_of_hartogs
#print axioms er_homogeneous_threshold_exists

/-- An actual coloring function on the internal set of increasing
ordered pairs supplies the exact interface used above. -/
theorem erColoring_of_pair_function {K L P c : M.Domain}
    (pairs : ∀ p, M.mem p P ↔ ∃ a b,
      M.mem a K ∧ M.mem b K ∧ M.mem a b ∧ KPair_d M p a b)
    (fn : M.IsSetFunctionFromTo J c P L) : ERColoring z K L c := by
  refine ⟨?_,fun a b x y h h' => productValue_unique z fn h h'⟩
  intro a b aK bK ab
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP z)).total a b
  obtain ⟨y,yL,py⟩ := fn.2.2 p ((pairs p).mpr ⟨a,b,aK,bK,ab,hp⟩)
  exact ⟨y,yL,p,hp,py⟩

/-- Recover an actual homogeneous set and its increasing bijection,
rather than merely the injection used by the combinatorial argument. -/
theorem er_homogeneous_subset_of_hartogs
    {K L c d C H : M.Domain}
    (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d) (Ld : M.mem L d)
    (color : ERColoring z K L c)
    (codes : ∀ p, M.mem p C ↔ ERShortSequence d L p)
    (hart : M.IsHartogsNumber J H C) (HK : M.mem H K) :
    ∃ A y f, M.MemberSubset A K ∧ M.mem y L ∧ M.IsSetBijectionFromTo J f d A ∧
      (∀ i j a b, M.mem i j → M.PairMember J i a f → M.PairMember J j b f → M.mem a b) ∧
      (∀ a b, M.mem a A → M.mem b A → M.mem a b → ProductValue J a b y c) := by
  obtain ⟨y,f,yL,inj,hom⟩ := er_homogeneous_of_hartogs z oK reg Ld color codes hart HK
  obtainₛ A,ra := ⟪ranₛ(f)⟫ using J
  have fn := inj.1
  have sub : M.MemberSubset A K := fun a aA => ((ra a).mp aA).elim fun _ ia => fn.output_mem_of_pairMember ia
  have fA : M.IsSetFunctionFromTo J f d A := ⟨fn.1,fn.2.1,fun i id' => by
    obtain ⟨a,_,ia⟩ := fn.2.2 i id'
    exact ⟨a,(ra a).mpr ⟨i,ia⟩,ia⟩⟩
  refine ⟨A,y,f,sub,yL,⟨⟨fA,inj.2⟩,fun a aA =>
    ((ra a).mp aA).imp fun i ia => ⟨fn.input_mem_of_pairMember ia,ia⟩⟩,
    fun i j a b ij ia jb => (hom i j a b ij ia jb).1,?_⟩
  intro a b aA bA ab
  obtain ⟨i,ia⟩ := (ra a).mp aA
  obtain ⟨j,jb⟩ := (ra b).mp bA
  rcases reg.1.1.compare_eq_l z.1 (fn.input_mem_of_pairMember ia) (fn.input_mem_of_pairMember jb) with eq | ij | ji
  · subst j
    exact (KP.mem_irrefl_d (ZF.modelsKP z) a ((fn.1.2 i a b ia jb).symm ▸ ab)).elim
  · exact (hom i j a b ij ia jb).2
  · exact (KP.mem_irrefl_d (ZF.modelsKP z) b
      ((oK.mem (sub b bA)).transitive a ab b (hom j i b a ji jb ia).1)).elim

#print axioms erColoring_of_pair_function
#print axioms er_homogeneous_subset_of_hartogs

section Canonical
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate ERLongPath / erLongPath_m[𝒞] (K c d a h) in M using I :=
  ⟪a ∈ K ∧ ERPath(c,a,K,d,h) ∧ ∀ i ∈ d, ¬ rd_entry0_sat_l(i,a,h)⟫
set_predicate ERColorTable / erColorTable_m[𝒞] (c a h d L g) in M using I :=
  ⟪fn0_sat_l(d,L,g) ∧ ∀ i ∈ d, ∀ y, rd_entry0_sat_l(i,y,g) → ERColorValue(c,a,h,i,y)⟫
set_predicate ERUnboundedFiber / erUnboundedFiber_m (d g y) in M :=
  ⟪∀ i ∈ d, ∃ j ∈ d, i ∈ j ∧ rd_entry0_sat_l(j,y,g)⟫
set_predicate ERWholeImage / erWholeImage_m (K d h g y H) in M :=
  ⟪∀ x, x ∈ H ↔ x ∈ K ∧ ∃ i ∈ d, rd_entry0_sat_l(i,x,h) ∧ rd_entry0_sat_l(i,y,g)⟫

/-- The endpoint and the unbounded color are least ordinals, the path
and color table are uniquely recursive, and the output set is the
entire image of that color fiber (not a chosen cofinal subsequence). -/
set_predicate ERCanonicalHomogeneous / erCanonicalHomogeneous_m[𝒞] (K L c d y H) in M using I :=
  ⟪∃ a h g, ERLongPath(K,c,d,a,h) ∧ (∀ b ∈ a, ¬ ∃ p, ERLongPath(K,c,d,b,p)) ∧
    ERColorTable(c,a,h,d,L,g) ∧ y ∈ L ∧ ERUnboundedFiber(d,g,y) ∧
    (∀ v ∈ y, ¬ ERUnboundedFiber(d,g,v)) ∧ ERWholeImage(K,d,h,g,y,H)⟫
end Canonical

private theorem er_color_table_exists {K L c d a h : M.Domain}
    (color : ERColoring z K L c) (long : ERLongPath J K c d a h) :
    ∃ g, ERColorTable J c a h d L g := by
  let kp := ZF.modelsKP z
  obtain ⟨aK,ph,miss⟩ := long
  have hf := fn0_function_l kp ph.1
  obtainₛ g,gf,hg := ⟪i ∈ d ↦ y ∈ L | ERColorValue(c,a,h,i,y)⟫ using J
  · intro i id'
    obtain ⟨x,xK,ix⟩ := hf.2.2 i id'
    have xa : M.mem x a := ((ph.2 i id' x ix).1).1.elim id
      (fun eq => (miss i id' ((z.1.eq_of_same_members x a eq) ▸ ix)).elim)
    obtain ⟨y,_,cy⟩ := color.1 x a xK aK xa
    exact ⟨y,x,ix,cy⟩
  · intro i _ y v hy hv
    obtain ⟨x,ix,cx⟩ := hy
    obtain ⟨w,iw,cw⟩ := hv
    obtain rfl := hf.1.2 i x w ix iw
    exact color.2 x a y v cx cw
  · intro i y id' hy
    obtain ⟨x,ix,cx⟩ := hy
    have xa : M.mem x a := ((ph.2 i id' x ix).1).1.elim id
      (fun eq => (miss i id' ((z.1.eq_of_same_members x a eq) ▸ ix)).elim)
    obtain ⟨v,vL,cv⟩ := color.1 x a (hf.output_mem_of_pairMember ix) aK xa
    exact (color.2 x a y v cx cv).symm ▸ vL
  · exact ⟨g,fn0_of_function_l kp gf,fun i _ y iy => ((hg i y).mp iy).2⟩

theorem er_canonical_exists_of_short_sequence_bound
    {K L c d C : M.Domain}
    (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d) (Ld : M.mem L d)
    (color : ERColoring z K L c)
    (codes : ∀ p, M.mem p C ↔ ERShortSequence d L p)
    (big : ¬ M.CardinalLessOrEqual J K C) :
    ∃ y H, ERCanonicalHomogeneous J K L c d y H := by
  let kp := ZF.modelsKP z
  obtain ⟨a,h,aK,ph,miss⟩ := er_long_path z oK reg.1.1 color codes big
  obtainₛ A,hA := ⟪a ∈ K | ∃ h, ERLongPath(K,c,d,a,h)⟫ using J
  obtain ⟨b,bA,min⟩ := oK.least_eq_l z.1 (fun x hx => ((hA x).mp hx).1)
    ⟨a,(hA a).mpr ⟨aK,h,aK,ph,miss⟩⟩
  obtain ⟨bK,p,plong⟩ := (hA b).mp bA
  have least : ∀ x, M.mem x b → ¬ ∃ p, ERLongPath J K c d x p := by
    intro x xb e
    have xA := (hA x).mpr ⟨oK.transitive b bK x xb,e⟩
    rcases min x xA with eq | bx
    · exact KP.mem_irrefl_d kp b (eq ▸ xb)
    · exact KP.mem_irrefl_d kp b ((oK.mem bK).transitive x xb b bx)
  obtain ⟨g,tab⟩ := er_color_table_exists z color plong
  obtain ⟨v,vL,cof⟩ := er_unbounded_color_fiber z reg Ld (fn0_function_l kp tab.1)
  obtainₛ R,hR := ⟪y ∈ L | ERUnboundedFiber(d,g,y)⟫
  have oL := reg.1.1.mem Ld
  have vR := (hR v).mpr ⟨vL,cof⟩
  obtain ⟨y,yR,ymin⟩ := oL.least_eq_l z.1 (fun w wR => ((hR w).mp wR).1) ⟨v,vR⟩
  obtain ⟨yL,ycof⟩ := (hR y).mp yR
  have leastY : ∀ w, M.mem w y → ¬ ERUnboundedFiber d g w := by
    intro w wy wc
    rcases ymin w ((hR w).mpr ⟨oL.transitive y yL w wy,wc⟩) with eq | yw
    · exact KP.mem_irrefl_d kp y (eq ▸ wy)
    · exact KP.mem_irrefl_d kp y ((oL.mem yL).transitive w wy y yw)
  obtainₛ H,hH := ⟪x ∈ K | ∃ i ∈ d, rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(i,y,g)⟫
  exact ⟨y,H,b,p,g,plong,least,tab,yL,ycof,leastY,hH⟩

theorem er_canonical_exists_of_hartogs
    {K L c d C H : M.Domain}
    (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d) (Ld : M.mem L d)
    (color : ERColoring z K L c)
    (codes : ∀ p, M.mem p C ↔ ERShortSequence d L p)
    (hart : M.IsHartogsNumber J H C) (HK : M.mem H K) :
    ∃ y B, ERCanonicalHomogeneous J K L c d y B := by
  apply er_canonical_exists_of_short_sequence_bound z oK reg Ld color codes
  rintro ⟨g,gf⟩
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection z J (oK.transitive H HK)
  exact hart.not_cardinalLessOrEqual (ZF.modelsKP z)
    (ZF.exists_compositionInjection z J ff gf)

theorem er_canonical_unique
    {K L c d y y' H H' : M.Domain}
    (oK : M.IsOrdinal K) (od : M.IsOrdinal d) (oL : M.IsOrdinal L)
    (color : ERColoring z K L c)
    (h : ERCanonicalHomogeneous J K L c d y H)
    (h' : ERCanonicalHomogeneous J K L c d y' H') : y=y' ∧ H=H' := by
  let kp := ZF.modelsKP z
  obtain ⟨a,p,g,⟨aK,ph,amiss⟩,least,tab,yL,uy,ly,hH⟩ := h
  obtain ⟨b,q,g',⟨bK,qh,bmiss⟩,least',tab',y'L,uy',ly',hH'⟩ := h'
  have ab : a=b := by
    rcases oK.compare_eq_l z.1 aK bK with eq | lt | gt
    · exact eq
    · exact (least' a lt ⟨p,aK,ph,amiss⟩).elim
    · exact (least b gt ⟨q,bK,qh,bmiss⟩).elim
  subst b
  have same := erPath_agrees z oK od ph qh
  obtain rfl := er_graph_eq z (fn0_function_l kp ph.1) (fn0_function_l kp qh.1) (fun i x y ix iy => same i x y ix iy)
  have gf := fn0_function_l kp tab.1
  have g'f := fn0_function_l kp tab'.1
  have f := fn0_function_l kp ph.1
  have eqg := er_graph_eq z gf g'f (fun i v w iv iw => by
    obtain ⟨x,ix,xv⟩ := tab.2 i (gf.input_mem_of_pairMember iv) v iv
    obtain ⟨x',ix',x'w⟩ := tab'.2 i (g'f.input_mem_of_pairMember iw) w iw
    obtain rfl := f.1.2 i x x' ix ix'
    exact color.2 x a v w xv x'w)
  subst g'
  have yy : y=y' := by
    rcases oL.compare_eq_l z.1 yL y'L with e | lt | gt
    · exact e
    · exact (ly' y lt uy).elim
    · exact (ly y' gt uy').elim
  subst y'
  exact ⟨rfl,z.1.eq_of_same_members H H' (fun x => (hH x).trans (hH' x).symm)⟩

/-- The unique canonical output is homogeneous and contains a genuine
increasing image of the full regular ordinal d. -/
theorem er_canonical_is_homogeneous
    {K L c d y H : M.Domain}
    (oK : M.IsOrdinal K) (reg : M.IsRegularCardinal J d)
    (color : ERColoring z K L c)
    (h : ERCanonicalHomogeneous J K L c d y H) :
    M.mem y L ∧ M.MemberSubset H K ∧
    (∀ x w, M.mem x H → M.mem w H → M.mem x w → ProductValue J x w y c) ∧
    ∃ f, M.IsSetInjectionFromTo J f d H ∧
      ∀ i j x w, M.mem i j → M.PairMember J i x f → M.PairMember J j w f → M.mem x w := by
  let kp := ZF.modelsKP z
  obtain ⟨a,p,g,⟨aK,ph,miss⟩,_,tab,yL,cof,_,hH⟩ := h
  have pf := fn0_function_l kp ph.1
  have gf := fn0_function_l kp tab.1
  have sub : M.MemberSubset H K := fun x hx => ((hH x).mp hx).1
  have pair {i j x w} (ij : M.mem i j) (ix : M.PairMember J i x p) (jw : M.PairMember J j w p)
      (iy : M.PairMember J i y g) : M.mem x w ∧ ProductValue J x w y c := by
    obtain ⟨lt,v,xwv,xav⟩ := erPath_pair z ph ij ix jw
      (fun eq => miss i (pf.input_mem_of_pairMember ix) (eq ▸ ix))
    obtain ⟨x',ix',xay⟩ := tab.2 i (gf.input_mem_of_pairMember iy) y iy
    obtain rfl := pf.1.2 i x x' ix ix'
    exact ⟨lt,(color.2 x a v y xav xay) ▸ xwv⟩
  refine ⟨yL,sub,?_ ,?_⟩
  · intro x w xH wH xw
    obtain ⟨_,i,id',ix,iy⟩ := (hH x).mp xH
    obtain ⟨_,j,jd,jw,jy⟩ := (hH w).mp wH
    rcases reg.1.1.compare_eq_l z.1 id' jd with eq | ij | ji
    · subst j
      exact (KP.mem_irrefl_d kp x ((pf.1.2 i x w ix jw).symm ▸ xw)).elim
    · exact (pair ij ix jw iy).2
    · exact (KP.mem_irrefl_d kp w ((oK.mem (sub w wH)).transitive x xw w (pair ji jw ix jy).1)).elim
  · obtainₛ R,hR := ⟪i ∈ d | rd_entry0_sat_l(i,y,g)⟫
    have Rsub : M.MemberSubset R d := fun i ri => ((hR i).mp ri).1
    have cf : M.IsCofinalSubset R d :=
      ⟨reg.isLimitOrdinal,Rsub,fun b => ⟨fun bd => by
        obtain ⟨i,id',bi,iy⟩ := cof b bd
        exact ⟨i,(hR i).mpr ⟨id',iy⟩,bi⟩,
          fun ⟨i,iR,bi⟩ => reg.1.1.transitive i (Rsub i iR) b bi⟩⟩
    obtain ⟨q,cq,rq⟩ := ZF.cofinal_subset_sequence_l J z reg cf
    obtain ⟨f,ff,read⟩ := ZF.exists_compositionFunction z J cq.isSetFunctionFromTo pf
    have fH : M.IsSetFunctionFromTo J f d H := ⟨ff.1,ff.2.1,fun i id' => by
      obtain ⟨x,xK,ix⟩ := ff.2.2 i id'
      obtain ⟨_,u,iu,ux⟩ := (read i x).mp ix
      have ur := (hR u).mp (rq i u iu)
      exact ⟨x,(hH x).mpr ⟨xK,u,ur.1,ux,ur.2⟩,ix⟩⟩
    have inc {i j x w} (ij : M.mem i j) (ix : M.PairMember J i x f) (jw : M.PairMember J j w f) :
        M.mem x w := by
      obtain ⟨id',u,iu,ux⟩ := (read i x).mp ix
      obtain ⟨jd,v,jv,vw⟩ := (read j w).mp jw
      have uv := cq.isIncreasing.2 i id' j jd ij u v iu jv
      exact (pair uv ux vw ((hR u).mp (rq i u iu)).2).1
    refine ⟨f,⟨fH,?_⟩,fun i j x w ij ix jw => inc ij ix jw⟩
    intro i j x ix jx
    rcases reg.1.1.compare_eq_l z.1 (ff.input_mem_of_pairMember ix) (ff.input_mem_of_pairMember jx) with eq | ij | ji
    · exact eq
    · exact (KP.mem_irrefl_d kp x (inc ij ix jx)).elim
    · exact (KP.mem_irrefl_d kp x (inc ji jx ix)).elim

/-- The threshold is canonical (an actual Hartogs number), and the
long homogeneous output is specified by a unique uniform predicate. -/
theorem er_canonical_threshold_exists {L d : M.Domain}
    (reg : M.IsRegularCardinal J d) (Ld : M.mem L d) :
    ∃ H, M.IsOrdinal H ∧ ∀ K c, M.IsOrdinal K → M.mem H K →
      ERColoring z K L c → ∃ y B, ERCanonicalHomogeneous J K L c d y B := by
  obtain ⟨C,codes⟩ := er_short_sequences_exists z (L := L) reg.1.1
  obtain ⟨H,hart⟩ := ZF.exists_hartogsNumber z J C
  exact ⟨H,hart.1,fun K c oK HK color => er_canonical_exists_of_hartogs z oK reg Ld color codes hart HK⟩

#print axioms er_canonical_exists_of_hartogs
#print axioms er_canonical_unique
#print axioms er_canonical_is_homogeneous
#print axioms er_canonical_threshold_exists
end Goldberg.Internal
