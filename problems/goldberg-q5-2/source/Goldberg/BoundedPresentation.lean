import Goldberg.FixedSamples

/-! # Bounded definitions of the countable space and the club basis

Three iterated powers of δ contain every Kuratowski-coded function
between subsets of δ.  This gives uniform bounds for both bijections
witnessing countability and sequences witnessing ω-cofinality. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.FilterZF

universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- H can be taken to be the third iterated power of δ. -/
def GraphPool (δ H : M.Domain) : Prop :=
  ∀ A B f, M.MemberSubset A δ → M.MemberSubset B δ →
    M.IsSetFunctionFromTo J f A B → M.mem f H

theorem graphPool_of_power {δ P T H : M.Domain}
    (pp : M.IsPowerSetOf P δ) (pt : M.IsPowerSetOf T P) (ph : M.IsPowerSetOf H T) :
    GraphPool z δ H := by
  intro A B f ad bd ff
  apply (ph f).mpr
  intro p pf
  obtain ⟨x,y,pair⟩ := ff.1.1 p pf
  have xy : M.PairMember J x y f := ⟨p,pair,pf⟩
  have xd := ad x (ff.input_mem_of_pairMember xy)
  have yd := bd y (ff.output_mem_of_pairMember xy)
  obtain ⟨s,t,sx,txy,pst⟩ := pair
  have sp := (pp s).mpr (fun a ha => ((sx a).mp ha).symm ▸ xd)
  have tp := (pp t).mpr (fun a ha =>
    ((txy a).mp ha).elim (fun e => e.symm ▸ xd) (fun e => e.symm ▸ yd))
  exact (pt p).mpr (fun a ha =>
    ((pst a).mp ha).elim (fun e => e.symm ▸ sp) (fun e => e.symm ▸ tp))

set_predicate SpaceCode / spaceCode_m (ω P H X) in M satisfies spaceCode_sat :=
  ⟪X ⊆ P ∧ ∀ x ∈ P, x ∈ X ↔ ∃ f ∈ H, co_inj0_sat_l(x,ω,f) ∧ Onto0(x,ω,f)⟫

theorem spaceCode_bdd {n : Nat} (ω P H X : Term n) : Formula.IsDelta0 (spaceCode_m ω P H X) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _
    (.conj (co_inj0_delta_l ..) (onto0_bdd ..)))))

theorem spaceCode_iff {ω δ P H X : M.Domain}
    (wd : M.MemberSubset ω δ) (pp : M.IsPowerSetOf P δ) (pool : GraphPool z δ H) :
    SpaceCode (M := M) ω P H X ↔
      ∀ x, M.mem x X ↔ M.MemberSubset x δ ∧ M.Equinumerous J x ω := by
  constructor
  · rintro ⟨sub,code⟩ x
    constructor
    · intro xx
      have xp := sub x xx
      obtain ⟨f,_,inj,on⟩ := (code x xp).mp xx
      exact ⟨(pp x).mp xp,f,(co_inj0_iff_l (ZF.modelsKP z)).mp inj,on⟩
    · rintro ⟨xd,f,inj,on⟩
      exact (code x ((pp x).mpr xd)).mpr ⟨f,pool x ω f xd wd inj.1,
        (co_inj0_iff_l (ZF.modelsKP z)).mpr inj,on⟩
  · intro space
    refine ⟨fun x xx => (pp x).mpr ((space x).mp xx).1,?_⟩
    intro x xp
    constructor
    · intro xx
      obtain ⟨xd,f,inj,on⟩ := (space x).mp xx
      exact ⟨f,pool x ω f xd wd inj.1,(co_inj0_iff_l (ZF.modelsKP z)).mpr inj,on⟩
    · rintro ⟨f,_,inj,on⟩
      exact (space x).mpr ⟨(pp x).mp xp,f,(co_inj0_iff_l (ZF.modelsKP z)).mp inj,on⟩

set_predicate AscendingCover / ascendingCover_m (ω a f) in M satisfies ascendingCover_sat :=
  ⟪fn0_sat_l(ω,a,f) ∧ UnionCover(ω,a,a,f) ∧
    ∀ i ∈ ω, ∀ j ∈ ω, ∀ x ∈ a, ∀ y ∈ a,
      i ∈ j → rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(j,y,f) → x ∈ y⟫

theorem ascendingCover_bdd {n : Nat} (ω a f : Term n) :
    Formula.IsDelta0 (ascendingCover_m ω a f) :=
  .conj (fn0_delta_l ..) (.conj (unionCover_bdd ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))))))

theorem ascendingCover_iff {ω a f : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal a) :
    AscendingCover (M := M) ω a f ↔ M.IsCofinalOrdinalSequence J f ω a := by
  let kp := ZF.modelsKP z
  constructor
  · rintro ⟨ff,cov,inc⟩
    have fn := fn0_function_l kp ff
    obtain ⟨e,_,ew⟩ := hw.1.1
    obtain ⟨x,xa,_⟩ := fn.2.2 e ew
    have lim : M.IsLimitOrdinal a := ⟨oa,⟨x,xa⟩,fun t ta => by
      obtain ⟨_,_,y,ya,_,ty⟩ := cov t ta
      exact ⟨y,ya,ty⟩⟩
    have seq : M.IsIncreasingOrdinalSequence J f ω :=
      ⟨⟨⟨hw.isOrdinal kp,fn.1,fn.2.1⟩,fun _ _ _ p => oa.mem (fn.output_mem_of_pairMember p)⟩,
        fun i iw j jw ij u v iu jv => inc i iw j jw u (fn.output_mem_of_pairMember iu)
          v (fn.output_mem_of_pairMember jv) ij iu jv⟩
    obtainₛ A,rr := ⟪ranₛ(f)⟫ using J
    refine ⟨lim,seq,⟨oa,seq.1,A,rr,?_⟩,fun _ _ _ p => fn.output_mem_of_pairMember p⟩
    intro t
    constructor
    · intro ta
      obtain ⟨n,_,y,_,ny,ty⟩ := cov t ta
      exact ⟨y,(rr y).mpr ⟨n,ny⟩,ty⟩
    · rintro ⟨y,ya,ty⟩
      obtain ⟨_,ny⟩ := (rr y).mp ya
      exact oa.transitive y (fn.output_mem_of_pairMember ny) t ty
  · rintro ⟨_,inc,⟨_,_,A,rr,bu⟩,into⟩
    have fn : M.IsSetFunctionFromTo J f ω a := by
      refine ⟨inc.1.1.2.1,inc.1.1.2.2,?_⟩
      intro n nw
      obtain ⟨x,nx⟩ := (inc.1.1.2.2 n).mp nw
      exact ⟨x,into n nw x nx,nx⟩
    refine ⟨fn0_of_function_l kp fn,?_,fun i iw j jw x _ y _ ij => inc.2 i iw j jw ij x y⟩
    intro t ta
    obtain ⟨v,va,tv⟩ := (bu t).mp ta
    obtain ⟨n,nv⟩ := (rr v).mp va
    exact ⟨n,fn.input_mem_of_pairMember nv,v,fn.output_mem_of_pairMember nv,nv,tv⟩

set_predicate CofTable / cofTable_m (ω δ H Y) in M satisfies cofTable_sat :=
  ⟪Y ⊆ δ ∧ ∀ a ∈ δ, a ∈ Y ↔ ∃ f ∈ H, AscendingCover(ω,a,f)⟫

theorem cofTable_bdd {n : Nat} (ω δ H Y : Term n) : Formula.IsDelta0 (cofTable_m ω δ H Y) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (ascendingCover_bdd ..))))

theorem cofTable_iff {ω δ H Y : M.Domain} (hw : M.IsOmega ω)
    (wd : M.MemberSubset ω δ) (ord : M.IsOrdinal δ) (pool : GraphPool z δ H) :
    CofTable (M := M) ω δ H Y ↔
      ∀ a, M.mem a Y ↔ M.mem a δ ∧ M.HasCofinalOrdinalSequence J ω a := by
  have read a (ad : M.mem a δ) : (∃ f, M.mem f H ∧ AscendingCover (M := M) ω a f) ↔
      M.HasCofinalOrdinalSequence J ω a := by
    constructor
    · rintro ⟨f,_,cf⟩
      exact ⟨f,(ascendingCover_iff z hw (ord.mem ad)).mp cf⟩
    · rintro ⟨f,cf⟩
      have cv := (ascendingCover_iff z hw (ord.mem ad)).mpr cf
      exact ⟨f,pool ω a f wd (ord.transitive a ad) (fn0_function_l (ZF.modelsKP z) cv.1),cv⟩
  constructor
  · rintro ⟨sub,tab⟩ a
    exact ⟨fun h => ⟨sub a h,(read a (sub a h)).mp ((tab a (sub a h)).mp h)⟩,
      fun h => (tab a h.1).mpr ((read a h.1).mpr h.2)⟩
  · intro tab
    exact ⟨fun a h => ((tab a).mp h).1,fun a ad => (tab a).trans
      ⟨fun h => (read a ad).mpr h.2,fun h => ⟨ad,(read a ad).mp h⟩⟩⟩

set_predicate ClubCode / clubCode_m (δ P Y D) in M satisfies clubCode_sat :=
  ⟪D ⊆ P ∧ ∀ C ∈ P, C ∈ D ↔ (∀ a ∈ δ, ∃ b ∈ C, a ∈ b) ∧
    ∀ a ∈ Y, (∀ t ∈ a, ∃ v ∈ a, t ∈ v ∧ v ∈ C) → a ∈ C⟫

theorem clubCode_bdd {n : Nat} (δ P Y D : Term n) : Formula.IsDelta0 (clubCode_m δ P Y D) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..)
    (.conj (.forallMem _ (.existsMem _ (.mem ..)))
      (.forallMem _ (.imp (.forallMem _ (.existsMem _ (.conj (.mem ..) (.mem ..)))) (.mem ..))))))

theorem clubCode_iff {ω δ P Y D : M.Domain} (pp : M.IsPowerSetOf P δ)
    (cof : ∀ a, M.mem a Y ↔ M.mem a δ ∧ M.HasCofinalOrdinalSequence J ω a) :
    ClubCode (M := M) δ P Y D ↔ ∀ C, M.mem C D ↔ OmegaClub J ω δ C := by
  constructor
  · rintro ⟨sub,tab⟩ C
    constructor
    · intro cd
      obtain ⟨unb,cls⟩ := (tab C (sub C cd)).mp cd
      exact ⟨(pp C).mp (sub C cd),unb,fun a ad ca => cls a ((cof a).mpr ⟨ad,ca⟩)⟩
    · rintro ⟨cd,unb,cls⟩
      exact (tab C ((pp C).mpr cd)).mpr ⟨unb,fun a ay =>
        cls a ((cof a).mp ay).1 ((cof a).mp ay).2⟩
  · intro read
    refine ⟨fun C cd => (pp C).mpr ((read C).mp cd).1,?_⟩
    intro C cp
    constructor
    · intro cd
      obtain ⟨_,unb,cls⟩ := (read C).mp cd
      exact ⟨unb,fun a ay => cls a ((cof a).mp ay).1 ((cof a).mp ay).2⟩
    · rintro ⟨unb,cls⟩
      exact (read C).mpr ⟨(pp C).mp cp,unb,fun a ad ca => cls a ((cof a).mpr ⟨ad,ca⟩)⟩

set_predicate FilterCode / filterCode_m (X P D F) in M satisfies filterCode_sat :=
  ⟪F ⊆ P ∧ ∀ e ∈ P, e ∈ F ↔ ∃ C ∈ D, UnderClub(X,C,e)⟫

theorem filterCode_bdd {n : Nat} (X P D F : Term n) : Formula.IsDelta0 (filterCode_m X P D F) :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (underClub_bdd ..))))

theorem filterCode_unique (ext : Extensional M) {X P D F G : M.Domain}
    (left : FilterCode (M := M) X P D F) (right : FilterCode (M := M) X P D G) : F = G :=
  ext.eq_of_same_members F G (fun e =>
    ⟨fun ef => (right.2 e (left.1 e ef)).mpr ((left.2 e (left.1 e ef)).mp ef),
     fun eg => (left.2 e (right.1 e eg)).mpr ((right.2 e (right.1 e eg)).mp eg)⟩)

theorem filterCode_of_presentation {ω δ X S F P D : M.Domain}
    (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (p : Presentation J ω δ X S F) (pow : M.IsPowerSetOf P X)
    (clubs : ∀ C, M.mem C D ↔ OmegaClub J ω δ C) :
    FilterCode (M := M) X P D F := by
  refine ⟨fun e ef => (pow e).mpr (p.filter.1 e ef),?_⟩
  intro e ep
  constructor
  · intro ef
    obtain ⟨C,hc,under⟩ := presentation_underClub z hw wd reg p e ef
    exact ⟨C,(clubs C).mpr hc,under⟩
  · rintro ⟨C,cd,under⟩
    obtainₛ K,k := ⟪x ∈ X | x ⊆ C⟫
    have kf := p.contains K ((p.base K).mpr ⟨C,(clubs C).mp cd,k⟩)
    exact p.filter.2.2.1 K e kf
      (fun x xk => under x ((k x).mp xk).1 ((k x).mp xk).2) ((pow e).mp ep)

end Goldberg.Internal
