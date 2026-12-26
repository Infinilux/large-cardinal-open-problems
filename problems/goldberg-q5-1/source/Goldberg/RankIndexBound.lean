import Goldberg.DirectAtomic
import Goldberg.ScottLemma211
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence
import YesMetaZFC.SetTheory.Card.Aleph.Hartogs
import YesMetaZFC.SetTheory.KP.OrdinalLimit

/-! # Index bounds from almost supercompactness, in the model

Reflect the single ordinal τ above Hartogs(P(V_β)), keeping β fixed.
A surjection V_β ↠ δ would give a surjection onto the small preimage of
τ. Its graph belongs to the small rank, so moving that graph contradicts
Hartogs. We do not need absoluteness of arbitrary prewellorder collapses.
-/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

def ModelOnto (A B : M.Domain) : Prop :=
  ∃ f, M.IsSetFunctionFromTo J f A B ∧ M.IsSetSurjectiveOnto J f A B

theorem modelOnto_comp {A B C : M.Domain} (ab : ModelOnto z A B) (bc : ModelOnto z B C) :
    ModelOnto z A C := by
  obtain ⟨f,ff,fo⟩ := ab
  obtain ⟨g,gf,go⟩ := bc
  obtain ⟨h,hf,read⟩ := ZF.exists_compositionFunction z J ff gf
  refine ⟨h,hf,?_⟩
  intro c hc
  obtain ⟨b,hb,bc⟩ := go c hc
  obtain ⟨a,ha,ab⟩ := fo b hb
  exact ⟨a,ha,(read a c).mpr ⟨ha,b,ab,bc⟩⟩

/-- For a regular cardinal the absence of an internal surjection suffices
for an internal strict range bound, even for a non-wellorderable domain. -/
theorem boundedIndex_of_no_onto (em : ∀ P : Prop, P ∨ ¬P)
    {A δ : M.Domain} (reg : M.IsRegularCardinal J δ)
    (no : ¬ModelOnto z A δ) : BoundedIndex J A δ := by
  intro f fn
  obtainₛ R,rr := ⟪ranₛ(f)⟫ using J
  have rs : M.MemberSubset R δ :=
    fun x hx => ((rr x).mp hx).elim fun _ e => fn.output_mem_of_pairMember e
  rcases Structure.bounded_or_cofinalSubset z reg.isLimitOrdinal rs with bound | cof
  · obtain ⟨a,ad,upper⟩ := bound.exists_bound
    obtain ⟨b,bd,ab⟩ := reg.isLimitOrdinal.2.2 a ad
    exact ⟨b,bd,fun i y iy => (upper y ((rr y).mpr ⟨i,iy⟩)).elim
      (fun eq => eq.symm ▸ ab) (fun ya => (reg.isCardinal.1.mem bd).transitive a ab y ya)⟩
  · obtain ⟨g,cg,rg⟩ := ZF.cofinal_subset_sequence_l J z reg cof
    have inj := cg.isSetInjectionFromTo z J
    have into : M.IsSetInjectionFromTo J g δ R :=
      ⟨⟨inj.1.1,inj.1.2.1,fun i hi =>
        (inj.1.2.2 i hi).imp fun x hx => ⟨rg i x hx.2,hx.2⟩⟩,inj.2⟩
    have ar : ModelOnto z A R := ⟨f,
      ⟨fn.1,fn.2.1,fun i hi => (fn.2.2 i hi).imp fun x hx => ⟨(rr x).mpr ⟨i,hx.2⟩,hx.2⟩⟩,
      fun x hx => ((rr x).mp hx).imp fun i e => ⟨fn.input_mem_of_pairMember e,e⟩⟩
    exact (no (modelOnto_comp z ar
      (surjection_of_injection J z em into reg.isLimitOrdinal.2.1))).elim

/-- The fibres of a surjection are pairwise distinct internal subsets;
no right inverse of that surjection is required. -/
theorem no_onto_above_hartogs {A P κ₀ τ : M.Domain}
    (pow : M.IsPowerSetOf P A) (hart : M.IsHartogsNumber J κ₀ P)
    (ord : M.IsOrdinal τ) (lt : M.mem κ₀ τ) : ¬ModelOnto z A τ := by
  rintro ⟨f,fn,onto⟩
  obtainₛ g,gf,read := ⟪u ∈ κ₀ ↦ B ∈ P | ∀ x, x ∈ B ↔ x ∈ A ∧ rd_entry0_sat_l(x,u,f)⟫ using J
  · intro u _
    obtainₛ B,hB := ⟪x ∈ A | rd_entry0_sat_l(x,u,f)⟫
    exact ⟨B,hB⟩
  · intro _ _ B C hB hC
    exact z.1.eq_of_same_members B C (fun x => (hB x).trans (hC x).symm)
  · intro _ B _ hB
    exact (pow B).mpr (fun x hx => ((hB x).mp hx).1)
  · apply hart.not_cardinalLessOrEqual (ZF.modelsKP z)
    refine ⟨g,gf,?_⟩
    intro u v B ub vb
    obtain ⟨x,xa,xu⟩ := onto u (ord.transitive κ₀ lt u (gf.input_mem_of_pairMember ub))
    have xb := (((read u B).mp ub).2 x).mpr ⟨xa,xu⟩
    exact fn.1.2 x u v xu ((((read v B).mp vb).2 x).mp xb).2

/-- An elementary map between actual limit ranks which fixes the level
ordinal fixes that level as a set.  No pointwise fixation is asserted. -/
theorem smap_fixes_level
    {ω c d R T g ν ρ L H β V : M.Domain}
    (hw : M.IsOmega ω) (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (rankH : V_d J ρ H)
    (src : Smem_d J c L R) (dst : Smem_d J d H T) (map : Smap_d J ω c d L H g)
    (rankV : V_d J β V) (fix : Rd_entry_d β β g) :
    Rd_entry_d V V g := by
  have tl := v_transitive_l J rankL
  have th := v_transitive_l J rankH
  have bl := map.1.1.input_mem_of_pairMember fix
  have bh := map.1.1.output_mem_of_pairMember fix
  have below := ZF.v_ordinal_height_l z rankL (v_ordinal_l J rankV) bl
  have vl := ZF.v_mem_l J z rankV rankL below
  obtain ⟨V',vh,edge⟩ := map.1.1.2.2 V vl
  let nl : Nonempty {x : M.Domain // M.mem x L} := ⟨⟨β,bl⟩⟩
  let nh : Nonempty {x : M.Domain // M.mem x H} := ⟨⟨β,bh⟩⟩
  let σ : Env (rt_model_l L nl) 2 := ⟨Fin.cases ⟨β,bl⟩ (fun _ => ⟨V,vl⟩),fun _ => ⟨β,bl⟩⟩
  let ξ : Env (rt_model_l H nh) 2 := ⟨Fin.cases ⟨β,bh⟩ (fun _ => ⟨V',vh⟩),fun _ => ⟨β,bh⟩⟩
  obtainₛ e,he := ⟪∅[M]⟫
  have move := spred_source_l J z hw ⟨c,R,d,T,src.empty_pred_l J he,dst.empty_pred_l J he,map⟩
    nl nh (v_sigma_m (.bound 0) (.bound 1)) (by decide) σ ξ (Fin.cases fix (fun _ => edge))
  rw [vr_sat_l (ZF.modelsKP z) tl nl,vr_sat_l (ZF.modelsKP z) th nh] at move
  obtain ⟨B,f,hB,hf,cert,_⟩ := vr_source_l z rankL limL below rankV
  have rel : Vr_d H β V' := move.mp ⟨B,f,hB,hf,fun t _ => cert t⟩
  have trueRank := rel.absolute_l (ZF.modelsKP z) th vh
    (fun A B ha sub => v_subset_mem_l J rankH ha sub)
  have eq := ZF.v_unique_l J z trueRank rankV
  exact eq ▸ edge

/-- Surjections between members of the source rank move along the
elementary graph: the preimage function graph lies in the source. -/
theorem modelOnto_map
    {ω c d R T g ν L H A B A' B' : M.Domain}
    (hw : M.IsOmega ω) (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (th : M.TransitiveSet H)
    (src : Smem_d J c L R) (dst : Smem_d J d H T) (map : Smap_d J ω c d L H g)
    (a : Rd_entry_d A A' g) (b : Rd_entry_d B B' g) (surj : ModelOnto z A B) :
    ModelOnto z A' B' := by
  obtain ⟨f,ff,fo⟩ := surj
  obtain ⟨Z,zl,az,bz⟩ := v_joint_bound_l J rankL
    (map.1.1.input_mem_of_pairMember a) (map.1.1.input_mem_of_pairMember b)
  have fl := v_relation_mem_l J rankL limL zl (F := f) (fun p pf => by
    obtain ⟨x,y,pair⟩ := ff.1.1 p pf
    have xy : M.PairMember J x y f := ⟨p,pair,pf⟩
    exact ⟨x,az x (ff.input_mem_of_pairMember xy),y,bz y (ff.output_mem_of_pairMember xy),pair⟩)
  obtain ⟨f',_,fe⟩ := map.1.1.2.2 f fl
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw (v_transitive_l J rankL) th src dst map
  have fn := bd (fn0_m (.bound 0) (.bound 1) (.bound 2)) (fn0_delta_l ..)
    (by decide) (triple M A B f) (triple M A' B' f')
    (Fin.cases a (Fin.cases b (Fin.cases fe (fun i => Fin.elim0 i))))
  have on := bd (onto0_m (.bound 0) (.bound 1) (.bound 2)) (onto0_bdd ..)
    (by decide) (triple M A B f) (triple M A' B' f')
    (Fin.cases a (Fin.cases b (Fin.cases fe (fun i => Fin.elim0 i))))
  rw [fn0_sat_l z.1,fn0_sat_l z.1] at fn
  rw [onto0_sat z.1,onto0_sat z.1] at on
  exact ⟨f',fn0_function_l (ZF.modelsKP z) (fn.mp (fn0_of_function_l (ZF.modelsKP z) ff)),on.mp fo⟩

/-- The almost-supercompact limit-reflection interface alone rules out
surjections from earlier levels onto any ordinal at least η. -/
theorem no_onto_of_almostSupercompactLimit (em : ∀ P : Prop, P ∨ ¬P)
    {ω β V η δ : M.Domain} (hw : M.IsOmega ω) (oη : M.IsOrdinal η)
    (asc : AlmostSupercompactLimit z ω η) (bη : M.mem β η) (hv : V_d J β V)
    (ηδ : M.MemberSubset η δ) : ¬ModelOnto z V δ := by
  intro onto
  obtainₛ P,pow := ⟪𝒫(V)⟫
  obtain ⟨κ₀,hart⟩ := ZF.exists_hartogsNumber z J P
  obtain ⟨τ,lτ,hτ⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw hart.1
  have high : ∃ α, M.IsLimitOrdinal α ∧ M.mem η α ∧ M.mem τ α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oη lτ.1 with eq | et | te
    · obtain ⟨α,la,ta⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw lτ.1
      exact ⟨α,la,eq.symm ▸ ta,ta⟩
    · obtain ⟨α,la,ta⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw lτ.1
      exact ⟨α,la,la.1.transitive τ ta η et,ta⟩
    · obtain ⟨α,la,ea⟩ := kp_ordinal_limit_above_l (ZF.modelsKP z) (ZF.separates_l z) hw oη
      exact ⟨α,la,ea,la.1.transitive η ea τ te⟩
  obtain ⟨α,la,ea,ta⟩ := high
  obtain ⟨H,rH⟩ := ZF.v_exists_l J z la.1
  obtain ⟨ν,L,c,d,R,T,g,b,ne,rL,ll,src,dst,map,fix,bt⟩ :=
    asc β α H τ bη ea rH la (ZF.v_ordinal_mem_l J z rH ta)
  have tv := v_transitive_l J rH
  have lb := (map.limit_l z hw (v_transitive_l J rL) tv src dst bt).mpr lτ
  have bn := ZF.v_ordinal_height_l z rL lb.1 (map.1.1.input_mem_of_pairMember bt)
  have bs : M.MemberSubset b δ := fun x xb => ηδ x
    ((oη.mem ne).transitive b bn x xb |> oη.transitive ν ne x)
  obtain ⟨i,inj⟩ := ZF.exists_inclusionInjection z J bs
  have db : ModelOnto z δ b := surjection_of_injection J z em inj lb.2.1
  have vv := smap_fixes_level z hw rL ll rH src dst map hv fix
  exact no_onto_above_hartogs z pow hart lτ.1 hτ
    (modelOnto_map z hw rL ll tv src dst map vv bt (modelOnto_comp z onto db))

theorem boundedIndex_of_almostSupercompactLimit (em : ∀ P : Prop, P ∨ ¬P)
    {ω β V η δ : M.Domain} (hw : M.IsOmega ω) (oη : M.IsOrdinal η)
    (asc : AlmostSupercompactLimit z ω η) (bη : M.mem β η) (hv : V_d J β V)
    (ηδ : M.MemberSubset η δ) (reg : M.IsRegularCardinal J δ) : BoundedIndex J V δ :=
  boundedIndex_of_no_onto z em reg (no_onto_of_almostSupercompactLimit z em hw oη asc bη hv ηδ)

end Goldberg.Internal

