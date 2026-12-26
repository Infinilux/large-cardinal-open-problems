import Goldberg.Question
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.Tactic.Witness.Let

set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Every actual function graph indexed by A and valued in δ has a strict bound. -/
def BoundedIndex (A δ : M.Domain) : Prop :=
  ∀ f, M.IsSetFunctionFromTo I f A δ →
    ∃ b, M.mem b δ ∧ ∀ i x, M.PairMember I i x f → M.mem x b

private theorem above_two (z : M.Models ZF) {δ a b : M.Domain}
    (lim : M.IsLimitOrdinal δ) (ha : M.mem a δ) (hb : M.mem b δ) :
    ∃ c, M.mem c δ ∧ M.mem a c ∧ M.mem b c := by
  rcases lim.1.compare_eq_l z.1 ha hb with rfl | ab | ba
  · obtain ⟨c,hc,ac⟩ := lim.2.2 a ha
    exact ⟨c,hc,ac,ac⟩
  · obtain ⟨c,hc,bc⟩ := lim.2.2 b hb
    exact ⟨c,hc,(lim.1.mem hc).transitive b bc a ab,bc⟩
  · obtain ⟨c,hc,ac⟩ := lim.2.2 a ha
    exact ⟨c,hc,ac,(lim.1.mem hc).transitive a ac b ba⟩

private set_predicate NextClub / nextClub_m (a C b) in M :=
  ⟪a ∈ b ∧ b ∈ C⟫

private set_predicate StepClub / stepClub_m (A a b) in M :=
  ⟪a ∈ b ∧ ∀ C ∈ A, ∃ t ∈ C, a ∈ t ∧ t ∈ b⟫

private theorem common_step (z : M.Models ZF) {ω δ A a : M.Domain}
    (lim : M.IsLimitOrdinal δ) (small : BoundedIndex I A δ)
    (clubs : ∀ C, M.mem C A → OmegaClub I ω δ C) (ha : M.mem a δ) :
    ∃ b, M.mem b δ ∧ StepClub A a b := by
  let φ : BinarySchema 1 := {code := closedₛ nextClub_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => a⟩ : Env M 0).push a
  have sat C b : φ.denote ρ C b ↔ NextClub a C b := readₛ nextClub_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ lim.1 (fun C hc => by
    obtain ⟨b,bc,ab⟩ := (clubs C hc).2.1 a ha
    exact ⟨b,(clubs C hc).1 b bc,(sat C b).mpr ⟨ab,bc⟩⟩)
  obtain ⟨g,gf,gr⟩ := fn0_to_interp_l I z ff
  obtain ⟨c,hc,upper⟩ := small g gf
  obtain ⟨b,hb,ab,cb⟩ := above_two z lim ha hc
  refine ⟨b,hb,ab,?_⟩
  intro C hC
  obtain ⟨t,_,edge⟩ := gf.2.2 C hC
  obtain ⟨atc,tc⟩ := (sat C t).mp (fr C t ((gr C t).mp edge)).2.2
  exact ⟨t,tc,atc,(lim.1.mem hb).transitive c cb t (upper C t edge)⟩

/-- Internal induction, not Lean's external natural numbers. -/
private theorem increasing_iteration (z : M.Models ZF) {ω δ f : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal δ)
    (fn : M.IsSetFunctionFromTo I f ω δ)
    (step : ∀ i j x y, M.SuccessorOf j i → M.PairMember I i x f →
      M.PairMember I j y f → M.mem x y) :
    M.IsIncreasingOrdinalSequence I f ω := by
  let kp := ZF.modelsKP z
  have wo := hw.isOrdinal kp
  have inc : ∀ j, M.mem j ω → ∀ i, M.mem i j → ∀ x y,
      M.PairMember I i x f → M.PairMember I j y f → M.mem x y := by
    apply hw.induction
    · obtainₛ D,hD := ⟪j ∈ ω | ∀ i ∈ j, ∀ x y,
        Formula.satisfies_orderedPairMem_iff(i,x,f) →
        Formula.satisfies_orderedPairMem_iff(j,y,f) → x ∈ y⟫ using I
      exact ⟨D,hD⟩
    · intro e empty i hi
      exact (empty i hi).elim
    · intro j hj ih k suc i hi x y ix ky
      obtain ⟨t,ht,jt⟩ := fn.2.2 j hj
      have ty := step j k t y suc jt ky
      rcases (suc i).mp hi with ij | same
      · exact (ord.mem (fn.output_mem_of_pairMember ky)).transitive t ty x (ih i ij x t ix jt)
      · have eq := z.1.eq_of_same_members i j same
        subst i
        exact fn.1.2 j x t ix jt ▸ ty
  exact ⟨⟨⟨wo,fn.1,fn.2.1⟩,fun _ _ _ e => ord.mem (fn.output_mem_of_pairMember e)⟩,
    fun i _ j hj ij x y ix jy => inc j hj i ij x y ix jy⟩

/-- The exact intersection of a small internal family of ω-clubs is an ω-club. -/
theorem omegaClub_intersection (z : M.Models ZF) {ω δ A : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (small : BoundedIndex I A δ) (clubs : ∀ C, M.mem C A → OmegaClub I ω δ C) :
    ∃ D, OmegaClub I ω δ D ∧ ∀ x, M.mem x D ↔ M.mem x δ ∧ ∀ C, M.mem C A → M.mem x C := by
  let kp := ZF.modelsKP z
  have lim := reg.isLimitOrdinal
  have ord := reg.isCardinal.1
  obtainₛ D,hd := ⟪x ∈ δ | ∀ C ∈ A, x ∈ C⟫
  let φ : BinarySchema 1 := {code := closedₛ stepClub_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => A⟩ : Env M 0).push A
  have sat a b : φ.denote ρ a b ↔ StepClub A a b := readₛ stepClub_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ ord
    (fun a ha => (common_step I z lim small clubs ha).imp fun b h => ⟨h.1,(sat a b).mpr h.2⟩)
  obtain ⟨G,gf,gr⟩ := fn0_to_interp_l I z ff
  refine ⟨D,⟨fun x hx => ((hd x).mp hx).1,?_,?_⟩,hd⟩
  · intro a ha
    obtain ⟨a₀,ha₀,aa₀⟩ := lim.2.2 a ha
    obtain ⟨f,fn,start,next⟩ := ZFC.iterate_l I z hw gf ha₀
    obtainₛ R,rr := ⟪ranₛ(f)⟫ using I
    obtainₛ b,bu := ⟪⋃R⟫
    obtain ⟨c,hc,upper⟩ := (reg.range_bounded_of_domain_mem z I wd fn rr).exists_bound
    have ro t (tr : M.mem t R) : M.mem t δ :=
      ((rr t).mp tr).elim fun _ ft => fn.output_mem_of_pairMember ft
    have bo := Structure.IsOrdinal.of_union kp bu (fun t tr => ord.mem (ro t tr))
    have bd := ordinal_down_l kp bo ord (fun t ht => by
      obtain ⟨v,vr,tv⟩ := (bu t).mp ht
      exact (upper v vr).elim (fun eq => eq ▸ tv) (fun vc => (ord.mem hc).transitive v vc t tv)) hc
    obtain ⟨e,ee,ew⟩ := hw.1.1
    have ab : M.mem a b := (bu a).mpr ⟨a₀,(rr a₀).mpr ⟨e,start e ee⟩,aa₀⟩
    have step i j x y (s : M.SuccessorOf j i) (ix : M.PairMember I i x f)
        (jy : M.PairMember I j y f) : StepClub A x y :=
      (sat x y).mp (fr x y ((gr x y).mp (next i j x y s ix jy))).2.2
    have advance {t} (tr : M.mem t R) : ∃ w, M.mem w R ∧ StepClub A t w := by
      obtain ⟨n,nt⟩ := (rr t).mp tr
      obtain ⟨m,mn,mw⟩ := hw.1.2 n (fn.input_mem_of_pairMember nt)
      obtain ⟨w,_,mv⟩ := fn.2.2 m mw
      exact ⟨w,(rr w).mpr ⟨m,mv⟩,step n m t w mn nt mv⟩
    have inside {t} (tr : M.mem t R) : M.mem t b := by
      obtain ⟨w,wr,tw⟩ := advance tr
      exact (bu t).mpr ⟨w,wr,tw.1⟩
    have bl : M.IsLimitOrdinal b := ⟨bo,⟨a,ab⟩,fun t tb => by
      obtain ⟨w,wr,tw⟩ := (bu t).mp tb
      exact ⟨w,inside wr,tw⟩⟩
    have inc := increasing_iteration I z hw ord fn (fun i j x y s ix jy => (step i j x y s ix jy).1)
    have cof : M.HasCofinalOrdinalSequence I ω b :=
      ⟨f,bl,inc,⟨bo,inc.1,R,rr,bu⟩,fun i _ x ix => inside ((rr x).mpr ⟨i,ix⟩)⟩
    refine ⟨b,(hd b).mpr ⟨bd,fun C ca => (clubs C ca).2.2 b bd cof ?_⟩,ab⟩
    intro t tb
    obtain ⟨v,vr,tv⟩ := (bu t).mp tb
    obtain ⟨w,wr,vs⟩ := advance vr
    obtain ⟨η,ηC,vη,ηw⟩ := vs.2 C ca
    have wb := inside wr
    have ηb := bo.transitive w wb η ηw
    exact ⟨η,ηb,(bo.mem ηb).transitive v vη t tv,ηC⟩
  · intro b hb cof acc
    refine (hd b).mpr ⟨hb,fun C ca => (clubs C ca).2.2 b hb cof ?_⟩
    intro t ht
    obtain ⟨v,vb,tv,vd⟩ := acc t ht
    exact ⟨v,vb,tv,((hd v).mp vd).2 C ca⟩

/-- An actual countably infinite subset of an internal ω-club. -/
theorem omegaClub_sample (z : M.Models ZF) {ω δ C : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (ord : M.IsOrdinal δ)
    (club : OmegaClub I ω δ C) :
    ∃ R, M.MemberSubset R C ∧ M.Equinumerous I R ω := by
  let φ : BinarySchema 1 := {code := closedₛ nextClub_m (.bound 1) (.bound 2) .newest}
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => C⟩ : Env M 0).push C
  have sat a b : φ.denote ρ a b ↔ NextClub a C b := readₛ nextClub_sat_l ..
  obtain ⟨F,ff,fr⟩ := zf_least_in_ordinal_l z φ ρ ord (X := C) (fun a ha => by
    obtain ⟨b,bc,ab⟩ := club.2.1 a (club.1 a ha)
    exact ⟨b,club.1 b bc,(sat a b).mpr ⟨ab,bc⟩⟩)
  obtain ⟨G,gf,gr⟩ := fn0_to_interp_l I z ff
  have self : M.IsSetFunctionFromTo I G C C := ⟨gf.1,gf.2.1,fun x hx => by
    obtain ⟨y,_,xy⟩ := gf.2.2 x hx
    exact ⟨y,((sat x y).mp (fr x y ((gr x y).mp xy)).2.2).2,xy⟩⟩
  obtain ⟨a,ac,_⟩ := club.2.1 ω wd
  obtain ⟨f,fn,_,next⟩ := ZFC.iterate_l I z hw self ac
  have fd : M.IsSetFunctionFromTo I f ω δ := ⟨fn.1,fn.2.1,fun i hi => by
    obtain ⟨x,xc,ix⟩ := fn.2.2 i hi
    exact ⟨x,club.1 x xc,ix⟩⟩
  have inc := increasing_iteration I z hw ord fd (fun i j x y s ix jy =>
    ((sat x y).mp (fr x y ((gr x y).mp (next i j x y s ix jy))).2.2).1)
  obtainₛ R,rr := ⟪ranₛ(f)⟫ using I
  have into : M.IsSetFunctionFromTo I f ω R := ⟨fn.1,fn.2.1,fun i hi => by
    obtain ⟨x,_,ix⟩ := fn.2.2 i hi
    exact ⟨x,(rr x).mpr ⟨i,ix⟩,ix⟩⟩
  have inject : ∀ i j x, M.PairMember I i x f → M.PairMember I j x f → i = j := by
    intro i j x ix jx
    have iw := fn.input_mem_of_pairMember ix
    have jw := fn.input_mem_of_pairMember jx
    rcases (hw.isOrdinal (ZF.modelsKP z)).compare_eq_l z.1 iw jw with e | ij | ji
    · exact e
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) x (inc.2 i iw j jw ij x x ix jx)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP z) x (inc.2 j jw i iw ji x x jx ix)).elim
  refine ⟨R,fun x hx => ((rr x).mp hx).elim fun _ e => fn.output_mem_of_pairMember e,
    Structure.Equinumerous.symm z I ?_⟩
  exact ⟨f,⟨⟨into,inject⟩,fun x hx => ((rr x).mp hx).imp fun i e => ⟨fn.input_mem_of_pairMember e,e⟩⟩⟩

/-- Pair intersection is covered by the small-family result, with no size assumption on the whole family. -/
theorem omegaClub_pair (z : M.Models ZF) {ω δ C D : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (hc : OmegaClub I ω δ C) (hd : OmegaClub I ω δ D) :
    ∃ E, OmegaClub I ω δ E ∧ M.MemberSubset E C ∧ M.MemberSubset E D := by
  obtain ⟨A,pair⟩ := KP.exists_pair (ZF.modelsKP z) C D
  have cA := (pair C).mpr (.inl rfl)
  have dA := (pair D).mpr (.inr rfl)
  have sm : BoundedIndex I A δ := by
    intro f fn
    obtain ⟨x,xd,cx⟩ := fn.2.2 C cA
    obtain ⟨y,yd,dy⟩ := fn.2.2 D dA
    obtain ⟨b,bd,xb,yb⟩ := above_two z reg.isLimitOrdinal xd yd
    refine ⟨b,bd,fun i t it => ?_⟩
    rcases (pair i).mp (fn.input_mem_of_pairMember it) with e | e
    · subst i
      exact fn.1.2 C t x it cx ▸ xb
    · subst i
      exact fn.1.2 D t y it dy ▸ yb
  obtain ⟨E,he,e⟩ := omegaClub_intersection I z hw wd reg sm (fun K hk =>
    ((pair K).mp hk).elim (fun eq => eq.symm ▸ hc) (fun eq => eq.symm ▸ hd))
  exact ⟨E,he,fun x hx => ((e x).mp hx).2 C cA,fun x hx => ((e x).mp hx).2 D dA⟩

/-- The club basis generates a proper filter in the very same arbitrary ZF model. -/
theorem presentation_proper (z : M.Models ZF) {ω δ X S F : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (p : Presentation I ω δ X S F) : Proper_d (ℳ := M) F := by
  obtainₛ H,hH := ⟪B ∈ 𝒫(X) | ∃ K ∈ S, K ⊆ B⟫
  have clubδ : OmegaClub I ω δ δ := ⟨fun _ h => h,reg.isLimitOrdinal.2.2,
    fun _ h _ _ => h⟩
  have xs : M.mem X S := (p.base X).mpr ⟨δ,clubδ,fun x => ⟨fun hx => ⟨hx,((p.space x).mp hx).1⟩,And.left⟩⟩
  have hf : IsFilter_d (ℳ := M) X H := by
    refine ⟨fun B hb => ((hH B).mp hb).1,(hH X).mpr ⟨fun _ h => h,X,xs,fun _ h => h⟩,?_,?_⟩
    · intro B T hb bt tx
      obtain ⟨K,ks,kb⟩ := ((hH B).mp hb).2
      exact (hH T).mpr ⟨tx,K,ks,fun x hx => bt x (kb x hx)⟩
    · intro B T hb ht
      obtain ⟨K,ks,kb⟩ := ((hH B).mp hb).2
      obtain ⟨L,ls,lt⟩ := ((hH T).mp ht).2
      obtain ⟨C,hc,k⟩ := (p.base K).mp ks
      obtain ⟨D,hd,l⟩ := (p.base L).mp ls
      obtain ⟨E,he,ec,ed⟩ := omegaClub_pair I z hw wd reg hc hd
      obtainₛ U,u := ⟪x ∈ X | x ⊆ E⟫
      have us := (p.base U).mpr ⟨E,he,u⟩
      refine ⟨U,(hH U).mpr ⟨fun x hx => ((u x).mp hx).1,U,us,fun _ hx => hx⟩,?_,?_⟩
      · intro x hx
        exact kb x ((k x).mpr ⟨((u x).mp hx).1,fun y hy => ec y (((u x).mp hx).2 y hy)⟩)
      · intro x hx
        exact lt x ((l x).mpr ⟨((u x).mp hx).1,fun y hy => ed y (((u x).mp hx).2 y hy)⟩)
  have sh : M.MemberSubset S H := fun B bs =>
    (hH B).mpr ⟨fun x hx => (p.filter.1 B (p.contains B bs) x hx),B,bs,fun _ hx => hx⟩
  intro B bf
  obtain ⟨K,ks,kb⟩ := ((hH B).mp (p.least H hf sh B bf)).2
  obtain ⟨C,hc,k⟩ := (p.base K).mp ks
  obtain ⟨R,rc,eq⟩ := omegaClub_sample I z hw wd reg.isCardinal.1 hc
  exact ⟨R,kb R ((k R).mpr ⟨(p.space R).mpr ⟨fun x hx => hc.1 x (rc x hx),eq⟩,rc⟩)⟩

#print axioms omegaClub_intersection
#print axioms omegaClub_sample
#print axioms omegaClub_pair
#print axioms presentation_proper
end Goldberg.Internal
