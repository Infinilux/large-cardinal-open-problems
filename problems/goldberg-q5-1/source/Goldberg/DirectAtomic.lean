import Goldberg.DirectReflection

/-! # Atomicity from one closed, height-moving rank embedding

The image family and both of its index graphs are sets of the same
arbitrary ZF model.  We never choose one club from each nonempty fibre.
The final theorem separates the two large-cardinal inputs (a single
closed map and the small-source index bound) from the rest of Q5.1. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Each member of the least internal filter contains the samples of a
single club.  This is a pointwise existential statement, not a selector. -/
theorem presentation_underClub {ω δ X S F : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) :
    ∀ e, M.mem e F → ∃ C, OmegaClub J ω δ C ∧ UnderClub (M := M) X C e := by
  obtainₛ H,hH := ⟪e ∈ 𝒫(X) | ∃ C, OmegaClub(ω,δ,C) ∧ UnderClub(X,C,e)⟫ using J
  have clubδ : OmegaClub J ω δ δ := ⟨fun _ h => h,reg.isLimitOrdinal.2.2,
    fun _ h _ _ => h⟩
  have hf : IsFilter_d (ℳ := M) X H := by
    refine ⟨fun B hb => ((hH B).mp hb).1,
      (hH X).mpr ⟨fun _ h => h,δ,clubδ,fun _ h _ => h⟩,?_,?_⟩
    · intro B T hb bt tx
      obtain ⟨C,hc,u⟩ := ((hH B).mp hb).2
      exact (hH T).mpr ⟨tx,C,hc,fun x hx sub => bt x (u x hx sub)⟩
    · intro B T hb ht
      obtain ⟨C,hc,u⟩ := ((hH B).mp hb).2
      obtain ⟨D,hd,v⟩ := ((hH T).mp ht).2
      obtain ⟨E,he,ec,ed⟩ := omegaClub_pair J z hw wd reg hc hd
      obtainₛ K,k := ⟪x ∈ X | x ⊆ E⟫
      refine ⟨K,(hH K).mpr ⟨fun x hx => ((k x).mp hx).1,E,he,
        fun x hx sub => (k x).mpr ⟨hx,sub⟩⟩,?_,?_⟩
      · intro x hx
        exact u x ((k x).mp hx).1 (fun y hy => ec y (((k x).mp hx).2 y hy))
      · intro x hx
        exact v x ((k x).mp hx).1 (fun y hy => ed y (((k x).mp hx).2 y hy))
  have sh : M.MemberSubset S H := by
    intro B bs
    obtain ⟨C,hc,k⟩ := (p.base B).mp bs
    exact (hH B).mpr ⟨p.filter.1 B (p.contains B bs),C,hc,
      fun x hx sub => (k x).mpr ⟨hx,sub⟩⟩
  exact fun e ef => ((hH e).mp (p.least H hf sh e ef)).2

/-- Boundedness passes to every subset of the image of a set graph.
Pull back an actual function, using a single default outside that subset.
No inverse, injectivity or choice of inverse images is needed. -/
theorem boundedIndex_of_graph_image (em : ∀ P : Prop, P ∨ ¬P)
    {V W g A δ d : M.Domain} (dd : M.mem d δ)
    (small : BoundedIndex J V δ) (fn : Fn0_d V W g)
    (covers : ∀ C, M.mem C A → ∃ b, M.mem b V ∧ Rd_entry_d b C g) :
    BoundedIndex J A δ := by
  intro f ff
  have gf := fn0_function_l (ZF.modelsKP z) fn
  obtainₛ h,hf,spec := ⟪b ∈ V ↦ y ∈ δ |
    (∃ C ∈ A, rd_entry0_sat_l(b,C,g) ∧ rd_entry0_sat_l(C,y,f)) ∨
    (y = d ∧ ¬ ∃ C ∈ A, rd_entry0_sat_l(b,C,g))⟫ using J
  · intro b _
    rcases em (∃ C, M.mem C A ∧ Rd_entry_d b C g) with yes | no
    · obtain ⟨C,ca,bc⟩ := yes
      obtain ⟨y,_,cy⟩ := ff.2.2 C ca
      exact ⟨y,.inl ⟨C,ca,bc,cy⟩⟩
    · exact ⟨d,.inr ⟨rfl,no⟩⟩
  · intro b _ y y' h₁ h₂
    rcases h₁ with ⟨C,ca,bc,cy⟩ | ⟨rfl,no⟩ <;>
      rcases h₂ with ⟨T,ta,bt,ty⟩ | ⟨rfl,no'⟩
    · have eq := gf.1.2 b C T bc bt
      subst T
      exact ff.1.2 C y y' cy ty
    · exact (no' ⟨C,ca,bc⟩).elim
    · exact (no ⟨T,ta,bt⟩).elim
    · rfl
  · intro b y _ cond
    rcases cond with ⟨_,_,_,cy⟩ | ⟨rfl,_⟩
    · exact ff.output_mem_of_pairMember cy
    · exact dd
  · obtain ⟨a,ad,bound⟩ := small h hf
    refine ⟨a,ad,?_⟩
    intro C y cy
    have ca := ff.input_mem_of_pairMember cy
    obtain ⟨b,bv,bc⟩ := covers C ca
    exact bound b y ((spec b y).mpr ⟨bv,.inl ⟨C,ca,bc,cy⟩⟩)

/-- The family used here consists of *all* clubs in D hit by the graph.
Every lifted witness is automatically in it. -/
theorem common_of_graphClubLifts (em : ∀ P : Prop, P ∨ ¬P)
    {ω δ V W X E F D g : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (small : BoundedIndex J V δ) (fn : Fn0_d V W g)
    (clubs : ∀ C, M.mem C D → OmegaClub J ω δ C)
    (lifts : GraphClubLifts (M := M) V E X F D g) :
    ∃ C K, OmegaClub J ω δ C ∧ Samples M X C K ∧
      ∀ e u, M.mem e E → Rd_entry_d e u g → M.MemberSubset K u := by
  obtainₛ A,ha := ⟪C ∈ D | ∃ b ∈ V, rd_entry0_sat_l(b,C,g)⟫
  have sm := boundedIndex_of_graph_image z em wd small fn (A := A)
    (fun C ca => ((ha C).mp ca).2)
  obtain ⟨C,hc,inter⟩ := omegaClub_intersection J z hw wd reg sm
    (fun C ca => clubs C ((ha C).mp ca).1)
  obtainₛ K,k := ⟪x ∈ X | x ⊆ C⟫
  refine ⟨C,K,hc,k,?_⟩
  intro e u he edge x hx
  obtain ⟨v,_,ev,b,bv,T,td,bt,under⟩ := lifts e he
  have eq := (fn0_function_l (ZF.modelsKP z) fn).1.2 e v u ev edge
  subst v
  exact under x ((k x).mp hx).1 (fun t ht =>
    ((inter t).mp (((k x).mp hx).2 t ht)).2 T ((ha T).mpr ⟨td,b,bv,bt⟩))

/-- Realize the unique values of the given model set in Lean. This
does not introduce a selector in the object model. -/
theorem realizes_of_fn0 {V W g : M.Domain} (fn : Fn0_d V W g) :
    ∃ j, RealizesGraph z j V g := by
  have pick (a : M.Domain) : ∃ b, M.mem a V → Rd_entry_d a b g := by
    by_cases ha : M.mem a V
    · obtain ⟨b,_,ab⟩ := fn.2.1 a ha
      exact ⟨b,fun _ => ab⟩
    · exact ⟨a,fun h => (ha h).elim⟩
  let j := fun a => Classical.choose (pick a)
  refine ⟨j,?_⟩
  intro a ha b
  have edge : Rd_entry_d a (j a) g := Classical.choose_spec (pick a) ha
  exact ⟨fun ab => (fn0_function_l (ZF.modelsKP z) fn).1.2 a (j a) b edge ab,
    fun eq => eq ▸ edge⟩

/-- The actual small rank, finite tests and bounded extra matrix suffice
for the common-club finite frame, not just a formal witness formula. -/
theorem finiteFrame_of_direct (em : ∀ P : Prop, P ∨ ¬P)
    {ω δ β V W X F P U D g : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (hv : V_d J β V) (small : BoundedIndex J V δ)
    (hp : M.IsPowerSetOf P X) (hu : M.IsPowerSetOf U P)
    (clubs : ∀ C, M.mem C D → OmegaClub J ω δ C)
    (fn : Fn0_d V W g) (tests : GraphFrameTests (M := M) V W g)
    (data : DirectFrame (M := M) g V X F P U D) :
    ∃ Y E C K, OmegaClub J ω δ C ∧ Samples M X C K ∧
      Nonempty (FiniteFrame M Y E X F K) := by
  obtain ⟨Y,yv,E,ev,A,av,R,rv,pa,pr,_,e,a,r,cover,lifts⟩ := data
  have tr := v_transitive_l J hv
  have power := rankPower_absolute z hv yv av pa
  have twice := rankPower_absolute z hv av rv pr
  obtain ⟨C,K,hc,k,common⟩ := common_of_graphClubLifts z em hw wd reg small fn clubs lifts
  obtain ⟨j,read⟩ := realizes_of_fn0 z fn
  have ja := (read A av P).mp a
  have jr := (read R rv U).mp r
  refine ⟨Y,E,C,K,hc,k,⟨{
    j := j
    P := A
    U := R
    power := power
    twice := twice
    power' := ja.symm ▸ hp
    twice' := by rw [jr,ja]; exact hu
    onFilter := (read E ev F).mp e
    graph := g
    graph_spec := ?_
    bounded := finiteFrame_tests_of_graph z j tr ev av rv fn read tests
    cover := ?_
    common := fun t ht => common t (j t) ht ((read t (tr E ev t ht) _).mpr rfl)
  }⟩⟩
  · intro B sub T
    have bv := tr A av B ((power B).mpr sub)
    exact (show (∃ t, M.mem t g ∧ KPair_d M t B T) ↔ Rd_entry_d B T g from
      ⟨fun ⟨t,tg,pair⟩ => ⟨t,pair,tg⟩,fun ⟨t,pair,tg⟩ => ⟨t,tg,pair⟩⟩).trans (read B bv T)
  · intro B sub
    obtain ⟨b,ba,d,_,bd,same⟩ := cover B ((hp B).mpr sub)
    have eq := (read b (tr A av b ba) d).mp bd
    exact ⟨b,(power b).mp ba,eq.symm ▸ same⟩

/-- The large map is required only at one height above the chosen δ.
The surjection to the actual quotient is automatically in its source.
This is conditional on closed embedding data and on the low-rank
index bound, not a derivation of those inputs from rank Berkeley. -/
theorem atomic_of_closed_smap (em : ∀ P : Prop, P ∨ ¬P)
    {ω δ X S F P Q B t θ c d R T h ν ρ L H α W θ' B' : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (pres : Presentation J ω δ X S F)
    (hp : M.IsPowerSetOf P X) (hq : FilterQuotient (M := M) P F Q)
    (surj : M.IsSetFunctionFromTo J t B Q) (onto : M.IsSetSurjectiveOnto J t B Q)
    (small : ∀ β V, M.mem β θ → M.IsLimitOrdinal β → V_d J β V → BoundedIndex J V δ)
    (rankL : V_d J ν L) (limL : M.IsLimitOrdinal ν)
    (rankH : V_d J ρ H) (limH : M.IsLimitOrdinal ρ)
    (src : Smem_d J c L R) (dst : Smem_d J d H T) (map : Smap_d J ω c d L H h)
    (rankW : V_d J α W) (limW : M.IsLimitOrdinal α)
    (dw : M.mem δ W) (wl : M.mem W L)
    (above : M.mem α θ') (eθ : Rd_entry_d θ θ' h)
    (b : Rd_entry_d B B' h) (full : GraphFull (M := M) B B' h) :
    Proper_d (ℳ := M) F ∧ Atomic M X F := by
  obtainₛ Z,hz := ⟪𝒫(δ)⟫
  obtainₛ U,hu := ⟪𝒫(P)⟫
  obtainₛ D,hd := ⟪C ∈ Z | OmegaClub(ω,δ,C)⟫ using J
  have zw := v_power_mem_l J rankW limW dw hz
  have xw := v_subset_mem_l J rankW zw (B := X)
    (fun x hx => (hz x).mpr ((pres.space x).mp hx).1)
  have pw := v_power_mem_l J rankW limW xw hp
  have fw := v_subset_mem_l J rankW pw (B := F)
    (fun e he => (hp e).mpr (pres.filter.1 e he))
  have dw' := v_subset_mem_l J rankW zw (B := D) (fun C cd => ((hd C).mp cd).1)
  have uw := v_power_mem_l J rankW limW pw hu
  have qw := v_subset_mem_l J rankW uw ((boundedQuotient_iff hu).mpr hq).1
  have ql := v_transitive_l J rankL W wl Q qw
  have bl := map.1.1.input_mem_of_pairMember b
  obtain ⟨A,aL,ba,qa⟩ := v_joint_bound_l J rankL bl ql
  have tL := v_relation_mem_l J rankL limL aL (F := t) (fun p pt => by
    obtain ⟨x,y,pair⟩ := surj.1.1 p pt
    have xy : M.PairMember J x y t := ⟨p,pair,pt⟩
    exact ⟨x,ba x (surj.input_mem_of_pairMember xy),y,qa y (surj.output_mem_of_pairMember xy),pair⟩)
  have basis (e : M.Domain) (ef : M.mem e F) :
      ∃ C, M.mem C D ∧ UnderClub (M := M) X C e := by
    obtain ⟨C,hc,under⟩ := presentation_underClub z hw wd reg pres e ef
    exact ⟨C,(hd C).mpr ⟨(hz C).mpr hc.1,hc⟩,under⟩
  obtain ⟨W',_,eW⟩ := map.1.1.2.2 W wl
  obtain ⟨β,V,g,bθ,limV,hv,_,_,fn,tests,data⟩ := direct_frame_from_smap z hw rankL limL
    rankH limH src dst map rankW limW above eθ eW xw fw dw' hp hu pres.filter hq
    basis tL surj onto b full
  obtain ⟨_,_,C,K,hc,k,⟨fr⟩⟩ := finiteFrame_of_direct z em hw wd reg hv (small β V bθ limV hv)
    hp hu (fun C cd => ((hd C).mp cd).2) fn tests data
  exact ⟨presentation_proper J z hw wd reg pres,
    fr.atomic z em pres.filter (pres.contains K ((pres.base K).mpr ⟨C,hc,k⟩))⟩

end Goldberg.Internal

