import Goldberg.RankIndexBound

/-! # A conditional Q5.1 endpoint with explicit remaining inputs

Only a height-crossing map which is full on a low representative of the
actual quotient is used.  With a uniform height θ one can take the
threshold Hartogs(P(V_θ)); no almost-supercompact above θ is needed
for this final step.  We explicitly keep the existence of sufficiently
large regular cardinals as a hypothesis: successor regularity is not a
ZF theorem.  Neither of the two hypotheses of the final reduction is
being asserted to follow formally from rank Berkeley in this file. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The part of B-closed almost extendibility needed here. There is no
requirement to fix an extra ordinal, to have a prescribed critical point,
or to achieve fullness on every equinumerous representative. -/
def ClosedCrossing (ω θ B : M.Domain) : Prop :=
  ∀ ν L, M.mem θ ν → M.IsLimitOrdinal ν → V_d J ν L → M.mem B L →
    ∃ ρ H c d R T h θ' B', V_d J ρ H ∧
      Smem_d J c L R ∧ Smem_d J d H T ∧ Smap_d J ω c d L H h ∧
      Rd_entry_d θ θ' h ∧ M.mem ν θ' ∧ Rd_entry_d B B' h ∧ GraphFull (M := M) B B' h

/-- At the fixed δ, a low representative with its own closed maps suffices.
Having a bijection is stronger than the surjection required here. -/
def ClosedRepresentativeAt (ω θ δ : M.Domain) : Prop :=
  ∀ X S F P Q, Presentation J ω δ X S F → M.IsPowerSetOf P X →
    FilterQuotient (M := M) P F Q →
    ∃ B Z, V_d J θ Z ∧ M.mem B Z ∧ ModelOnto z B Q ∧ ClosedCrossing z ω θ B

/-- The threshold θ is independent of δ. -/
def UniformClosedRepresentatives (ω θ : M.Domain) : Prop :=
  ∀ δ, M.mem ω δ → M.mem θ δ → M.IsRegularCardinal J δ → ClosedRepresentativeAt z ω θ δ

/-- The unbounded-regulars conclusion in Goldberg, Theorem 2.20.
This is kept separate from the uniform-closure input. -/
def UnboundedRegulars : Prop :=
  ∀ a, M.IsOrdinal a → ∃ δ, M.mem a δ ∧ M.IsRegularCardinal J δ

/-- The codomain height is automatically limit. The formula transferred
inside the two segments is just ∀ x, ∃ y, x ∈ y. -/
theorem limit_height_of_smap
    {ω ν ρ L H c d R T h : M.Domain}
    (hw : M.IsOmega ω) (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (rankH : V_d J ρ H) (src : Smem_d J c L R) (dst : Smem_d J d H T)
    (map : Smap_d J ω c d L H h) : M.IsLimitOrdinal ρ := by
  obtain ⟨a,al⟩ := src.1.2.1
  obtain ⟨b,bh⟩ := dst.1.2.1
  let nl : Nonempty {x : M.Domain // M.mem x L} := ⟨⟨a,al⟩⟩
  let nh : Nonempty {x : M.Domain // M.mem x H} := ⟨⟨b,bh⟩⟩
  let σ : Env (rt_model_l L nl) 0 := ⟨Fin.elim0,fun _ => ⟨a,al⟩⟩
  let ξ : Env (rt_model_l H nh) 0 := ⟨Fin.elim0,fun _ => ⟨b,bh⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have move := spred_source_l J z hw ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩
    nl nh (.forallE (.existsE (.mem (.bound 1) (.bound 0)))) (by decide) σ ξ
    (fun i => Fin.elim0 i)
  simp only [Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,Formula.satisfies_mem_iff] at move
  have high : ∀ x, M.mem x H → ∃ y, M.mem y H ∧ M.mem x y := by
    have all := move.mp (fun x => by
      obtain ⟨β,V,bν,hv,xv⟩ := (ZF.v_limit_mem_l J z rankL limL.2.2 x.val).mp x.property
      exact ⟨⟨V,ZF.v_mem_l J z hv rankL bν⟩,xv⟩)
    intro x xh
    obtain ⟨y,xy⟩ := all ⟨x,xh⟩
    exact ⟨y.val,y.property,xy⟩
  obtain ⟨t,_,tr,_,_⟩ := (ZF.v_unfold_l J z rankH b).mp bh
  have ro := v_ordinal_l J rankH
  refine ⟨ro,⟨t,tr⟩,?_⟩
  intro i ir
  obtain ⟨y,yh,iy⟩ := high i (ZF.v_ordinal_mem_l J z rankH ir)
  obtain ⟨s,V,sr,hv,yv⟩ := (ZF.v_unfold_l J z rankH y).mp yh
  exact ⟨s,sr,ZF.v_ordinal_height_l z hv (ro.mem ir) (yv i iy)⟩

/-- A surjection from V_β would extend to V_θ; a single default and the
inclusion suffice since β is a nonzero limit. -/
theorem boundedIndex_below_hartogs (em : ∀ P : Prop, P ∨ ¬P)
    {β V θ Z P κ δ : M.Domain}
    (hZ : V_d J θ Z) (pow : M.IsPowerSetOf P Z)
    (hart : M.IsHartogsNumber J κ P) (kd : M.mem κ δ)
    (reg : M.IsRegularCardinal J δ)
    (bt : M.mem β θ) (lim : M.IsLimitOrdinal β) (hV : V_d J β V) :
    BoundedIndex J V δ := by
  apply boundedIndex_of_no_onto z em reg
  intro onto
  have sub := ZF.v_mono_l J z hV hZ ((v_ordinal_l J hZ).transitive β bt)
  obtain ⟨i,inj⟩ := ZF.exists_inclusionInjection z J sub
  obtain ⟨x,xb⟩ := lim.2.1
  have zv : ModelOnto z Z V := surjection_of_injection J z em inj
    ⟨x,ZF.v_ordinal_mem_l J z hV xb⟩
  exact no_onto_above_hartogs z pow hart reg.isCardinal.1 kd (modelOnto_comp z zv onto)

/-- Allocate all the ranks, obtain one closed map at the required height
and finish the proof, including properness. -/
theorem answer_of_closedRepresentative (em : ∀ P : Prop, P ∨ ¬P)
    {ω θ δ : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ) (td : M.mem θ δ)
    (reg : M.IsRegularCardinal J δ) (rep : ClosedRepresentativeAt z ω θ δ)
    (small : ∀ β V, M.mem β θ → M.IsLimitOrdinal β → V_d J β V → BoundedIndex J V δ) :
    AnswerAt J ω δ := by
  obtain ⟨X,S,F,pres⟩ := present J z ω δ
  obtainₛ P,pow := ⟪𝒫(X)⟫
  obtain ⟨Q,hq⟩ := filterQuotient_exists z P F
  obtain ⟨B,Z,rz,bz,⟨t,surj,onto⟩,cross⟩ := rep X S F P Q pres pow hq
  obtain ⟨α,la,da⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw reg.isCardinal.1
  obtain ⟨ν,ln,an⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw la.1
  obtain ⟨W,rw⟩ := ZF.v_exists_l J z la.1
  obtain ⟨L,rl⟩ := ZF.v_exists_l J z ln.1
  have tn := ln.1.transitive α an θ (la.1.transitive δ da θ td)
  have bl := v_transitive_l J rl Z (ZF.v_mem_l J z rz rl tn) B bz
  obtain ⟨ρ,H,c,d,R,T,h,θ',B',rh,src,dst,map,eθ,nt,b,full⟩ := cross ν L tn ln rl bl
  have lh := limit_height_of_smap z hw rl ln rh src dst map
  have ot := map.ordinal_l z hw (v_transitive_l J rl) (v_transitive_l J rh) src dst
    eθ (v_ordinal_l J rz)
  have above := ot.transitive ν nt α an
  exact ⟨X,S,F,pres,atomic_of_closed_smap z em hw wd reg pres pow hq surj onto small
    rl ln rh lh src dst map rw la (ZF.v_ordinal_mem_l J z rw da)
    (ZF.v_mem_l J z rw rl an) above eθ b full⟩

/-- Optional route at a specified δ, for a supplied almost-supercompact
between θ and δ.  The unbounded-regulars route below does not use this. -/
theorem answer_of_closedRepresentative_asc (em : ∀ P : Prop, P ∨ ¬P)
    {ω θ η δ : M.Domain} (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (te : M.mem θ η) (ed : M.mem η δ)
    (reg : M.IsRegularCardinal J δ) (rep : ClosedRepresentativeAt z ω θ δ)
    (asc : AlmostSupercompactLimit z ω η) : AnswerAt J ω δ := by
  have ord := reg.isCardinal.1
  have oe := ord.mem ed
  exact answer_of_closedRepresentative z em hw wd (ord.transitive η ed θ te) reg rep
    (fun β _ bt _ hv => boundedIndex_of_almostSupercompactLimit z em hw oe asc
      (oe.transitive θ te β bt) hv (ord.transitive η ed) reg)

/-- For a fixed θ the direct Hartogs cut works for *all* regular δ above
the cut. The conclusion is an eventual assertion, not by itself existence. -/
theorem eventual_of_uniform_closed (em : ∀ P : Prop, P ∨ ¬P)
    {ω θ : M.Domain} (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (uniform : UniformClosedRepresentatives z ω θ) :
    ∃ a, M.IsOrdinal a ∧ ∀ δ, M.mem a δ → M.IsRegularCardinal J δ →
      M.mem ω δ ∧ AnswerAt J ω δ := by
  obtain ⟨Z,rz⟩ := ZF.v_exists_l J z ot
  obtainₛ P,pow := ⟪𝒫(Z)⟫
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber z J P
  have upper (x y : M.Domain) (ox : M.IsOrdinal x) (oy : M.IsOrdinal y) :
      ∃ a, M.IsOrdinal a ∧ M.mem x a ∧ M.mem y a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ox oy with eq | xy | yx
    · obtain ⟨a,la,ya⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw oy
      exact ⟨a,la.1,eq.symm ▸ ya,ya⟩
    · obtain ⟨a,la,ya⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw oy
      exact ⟨a,la.1,la.1.transitive y ya x xy,ya⟩
    · obtain ⟨a,la,xa⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw ox
      exact ⟨a,la.1,xa,la.1.transitive x xa y yx⟩
  obtain ⟨s,os,ts,ks⟩ := upper θ κ ot hart.1
  obtain ⟨a,oa,wa,sa⟩ := upper ω s (hw.isOrdinal (ZF.modelsKP z)) os
  refine ⟨a,oa,?_⟩
  intro δ ad reg
  have od := reg.isCardinal.1
  have sd := od.transitive a ad s sa
  have td := od.transitive s sd θ ts
  have kd := od.transitive s sd κ ks
  have wd := od.transitive a ad ω wa
  exact ⟨wd,answer_of_closedRepresentative z em hw wd td reg (uniform δ wd td reg)
    (fun _ _ bt lim hv => boundedIndex_below_hartogs z em rz pow hart kd reg bt lim hv)⟩

/-- The original existential quantifiers, with precisely the unbounded
regulars and uniform representative inputs left visible. -/
theorem question_of_uniform_closed (em : ∀ P : Prop, P ∨ ¬P)
    {ω θ : M.Domain} (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (uniform : UniformClosedRepresentatives z ω θ)
    (regulars : UnboundedRegulars z) :
    ∃ ω δ, M.IsOmega ω ∧ M.mem ω δ ∧ M.IsRegularCardinal J δ ∧ AnswerAt J ω δ := by
  obtain ⟨a,oa,all⟩ := eventual_of_uniform_closed z em hw ot uniform
  obtain ⟨δ,ad,reg⟩ := regulars a oa
  exact ⟨ω,δ,hw,(all δ ad reg).1,reg,(all δ ad reg).2⟩

end Goldberg.Internal

