import Goldberg.MahloReduction
import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.StationaryFilter

/-! Ordinary stationary reflection under ZF.  All clubs, maps, and cofinal
sequences here are sets of the given model.  These lemmas concern the ordinary
club filter on an ordinal, not the Q5.1 filter on its countable subsets.

For a regular θ the full cofinality stratum Eθ reflects at a limit α exactly
when θ < cf(α). Thus the full strata form a *chain*, not an antichain, for
the reflection calculation in Goldberg §4. Atomicity/antichain bounds do not
on their own establish stationarity of the regulars. -/

set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The ZF version of the regular-length cofinal-sequence calculation uses
cofinality invariance for monotone cofinal maps, not an instance of choice. -/
theorem cf_of_regular_increasing_sequence {θ α f : M.Domain}
    (rt : M.IsRegularCardinal J θ) (c : M.IsCofinalOrdinalSequence J f θ α) :
    M.IsCofinality J θ α := by
  have nd : M.IsCofinalNondecreasingOrdinalSequence J f θ α :=
    ⟨c.1, ⟨c.2.1.1, fun a ha b hb ab v w av bw =>
      .inr (c.2.1.2 a ha b hb ab v w av bw)⟩, c.2.2⟩
  obtain ⟨μ, hμ⟩ := ZF.cofinality_exists_l J z c.1
  exact (nd.cofinality_eq_lengthCofinality z J rt hμ).symm ▸ hμ

/-- Every ordinary club in an ordinal of cofinality κ meets Eθ when θ is
regular and θ < κ, even if the ambient ordinal is singular. -/
theorem club_hits_smaller_cofinality {θ κ α C : M.Domain}
    (rt : M.IsRegularCardinal J θ) (cf : M.IsCofinality J κ α)
    (lt : M.mem θ κ) (club : Oc_club_d α C) :
    ∃ b, M.mem b C ∧ M.IsCofinality J θ b := by
  obtain ⟨f,fc,norm,select⟩ := ZF.cf_normal_cofinal_l J z cf club.1.1 club.2
  obtain ⟨b,_,tb⟩ := fc.isSetFunctionFromTo.2.2 θ lt
  obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc norm rt.isLimitOrdinal tb
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  have sub := oc_normal_range_subset_l J z fc norm rr club.1 select
  exact ⟨b, sub b ((rr b).mpr ⟨θ,tb⟩), cf_of_regular_increasing_sequence z rt pc⟩

/-- If cf(α)=κ, above any given bound there is one ordinary club all of whose
limit members admit a cofinal sequence of length strictly below κ. Nonlimit
indices in a normal κ-sequence are deliberately sent to successors. -/
theorem club_of_short_cofinalities_above {κ α b : M.Domain}
    (cf : M.IsCofinality J κ α) (bα : M.mem b α) :
    ∃ C, Oc_club_d α C ∧ ∀ y, M.mem y C → M.mem b y ∧
      (M.IsLimitOrdinal y → ∃ i, M.mem i κ ∧ M.HasCofinalOrdinalSequence J i y) := by
  let kp := ZF.modelsKP z
  obtain ⟨g,gc⟩ := cf.hasCofinalSequence
  have lim := gc.isLimitOrdinal
  obtain ⟨D, dc, dr⟩ := oc_tail_club_l kp lim bα
  obtainₛ S,sr := ⟪y ∈ D | ¬ Formula.satisfies_isLimitOrdinal_iff(y)⟫ using J
  have sx y (ys : M.mem y S) := (sr y).mp ys
  have un (x : M.Domain) (xα : M.mem x α) : ∃ y, M.mem y S ∧ M.mem x y := by
    obtain ⟨q,qd,xq⟩ := dc.2 x xα
    have qα := dc.1.1 q qd
    obtainₛ t,st := ⟪succₛ(q)⟫
    obtain ⟨k,kα,qk⟩ := lim.2.2 q qα
    have tα : M.mem t α := ordinal_down_l kp (KP.successor_isOrdinal kp (lim.1.mem qα) st) lim.1
      (fun a at' => ((st a).mp at').elim ((lim.1.mem kα).transitive q qk a)
        (fun e => (z.1.eq_of_same_members a q e).symm ▸ qk)) kα
    have qt := st.predecessor_mem
    have nonlim : ¬ M.IsLimitOrdinal t := by
      intro tl
      obtain ⟨v, vt, qv⟩ := tl.2.2 q qt
      rcases (st v).mp vt with vq | e
      · exact KP.mem_irrefl_d kp q ((lim.1.mem qα).transitive v vq q qv)
      · exact KP.mem_irrefl_d kp v (z.1.eq_of_same_members v q e ▸ qv)
    have bt := (lim.1.mem tα).transitive q qt b ((dr q).mp qd).2
    exact ⟨t,(sr t).mpr ⟨(dr t).mpr ⟨tα,bt⟩,nonlim⟩,(lim.1.mem tα).transitive q qt x xq⟩
  obtain ⟨f,fc,norm,select⟩ := ZF.cf_normal_cofinal_l J z cf (fun y h => dc.1.1 y (sx y h).1) un
  obtainₛ C,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  have rd := oc_normal_range_subset_l J z fc norm rr dc.1
    (fun i y iy hn => (sx y (select i y iy hn)).1)
  refine ⟨C,oc_normal_range_club_l J z fc norm rr, fun y yc => ⟨((dr y).mp (rd y yc)).2,?_⟩⟩
  intro yl
  obtain ⟨i,iy⟩ := (rr y).mp yc
  by_cases il : M.IsLimitOrdinal i
  · obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc norm il iy
    exact ⟨i,fc.isSetFunctionFromTo.input_mem_of_pairMember iy,F,pc⟩
  · exact ((sx y (select i y iy il)).2 yl).elim

/-- Exact pointwise trace of the full cofinality stratum on ordinary clubs. -/
theorem cofinality_stratum_reflects_iff {θ κ α : M.Domain}
    (rt : M.IsRegularCardinal J θ) (cf : M.IsCofinality J κ α) :
    (∀ C, Oc_club_d α C → ∃ y, M.mem y C ∧ M.IsCofinality J θ y) ↔ M.mem θ κ := by
  refine ⟨fun hit => ?_, fun lt _ => club_hits_smaller_cofinality z rt cf lt⟩
  obtain ⟨g,gc⟩ := cf.hasCofinalSequence
  obtain ⟨b,bα⟩ := gc.isLimitOrdinal.2.1
  obtain ⟨C,hC,short⟩ := club_of_short_cofinalities_above z cf bα
  obtain ⟨y,yC,cy⟩ := hit C hC
  obtain ⟨h,hc⟩ := cy.hasCofinalSequence
  obtain ⟨i,ik,p⟩ := (short y yC).2 hc.1
  exact (cy.minimal p).elim (fun e => e.symm ▸ ik) (cf.1.1.transitive i ik θ)

/-- Reg is nonstationary at *every singular limit ordinal*. The witness club
avoids all regular cardinals at once, without choosing one club per cardinal. -/
theorem singular_club_avoids_regulars {κ α : M.Domain}
    (cf : M.IsCofinality J κ α) (sing : M.mem κ α) :
    ∃ C, Oc_club_d α C ∧ ∀ y, M.mem y C → ¬ M.IsRegularCardinal J y := by
  obtain ⟨C,c,short⟩ := club_of_short_cofinalities_above z cf sing
  refine ⟨C,c,fun y yc reg => ?_⟩
  obtain ⟨ky, below⟩ := short y yc
  obtain ⟨i,ik,p⟩ := below reg.isLimitOrdinal
  have yi := reg.minimal p
  have yk := yi.elim (fun e => e.symm ▸ ik) (cf.1.1.transitive i ik y)
  exact KP.mem_irrefl_d (ZF.modelsKP z) y (reg.1.1.transitive κ ky y yk)

/-- A single reflection point of Reg above ω suffices, without separately
assuming that this point is a cardinal or regular. -/
theorem weaklyMahlo_iff_regular_reflection {ω α : M.Domain}
    (wα : M.mem ω α) (lim : M.IsLimitOrdinal α) :
    WeaklyMahlo z ω α ↔
      (∀ C, Oc_club_d α C → ∃ y, M.mem y C ∧ M.IsRegularCardinal J y) := by
  refine ⟨fun m => m.2.2,fun hit => ⟨wα, ?_, hit⟩⟩
  obtain ⟨κ, cf⟩ := ZF.cofinality_exists_l J z lim
  rcases cf.minimal (lim.hasCofinalOrdinalSequence_self z J) with e | lt
  · exact e ▸ cf.isRegularCardinal z J
  · obtain ⟨C,hC,no⟩ := singular_club_avoids_regulars z cf lt
    obtain ⟨y,yc,yr⟩ := hit C hC
    exact (no y yc yr).elim


/-- Fixed-index closure of the *generated* ordinary club filter; the index
set need not be an ordinal. Goldberg 3.3 supplies such closure at the
appropriate large cofinalities for small ordinal index sets. -/
def AtomicIndexedClubMeet (α I : M.Domain) : Prop :=
  ∀ F g, Oc_club_filter_d α F → M.IsSetFunctionFromTo J g I F →
    ∃ C, Oc_club_d α C ∧ ∀ i B, M.PairMember J i B g → M.MemberSubset C B

section TraceLanguage
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
set_predicate AtomicRow / atomicRow_m[𝒞] (P i x) in M using K :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i,A,P) ∧ x ∈ A⟫
set_predicate AtomicRowTrace / atomicRowTrace_m[𝒞] (P i α) in M using K :=
  ⟪∀ C, Oc_club_d(α,C) → ∃ y ∈ C, AtomicRow(P,i,y)⟫
end TraceLanguage

/-- If an internally indexed union meets every club and the generated club
filter admits intersections indexed by I, a SINGLE row meets every club.
We form the unique sequence of complements by Separation; we never choose
one avoiding club for each i. -/
theorem stationary_row_of_cover {α I P : M.Domain}
    (complete : AtomicIndexedClubMeet z α I)
    (hits : ∀ C, Oc_club_d α C → ∃ y, M.mem y C ∧
      ∃ i, M.mem i I ∧ AtomicRow J P i y) :
    ∃ i, M.mem i I ∧ AtomicRowTrace J P i α := by
  classical
  apply Classical.byContradiction
  intro none
  obtain ⟨F,fil⟩ := oc_club_filter_exists_l z α
  obtainₛ (point) g,fn,graph := ⟪i ∈ I ↦ B ∈ F |
    ∀ y, y ∈ B ↔ y ∈ α ∧ ¬ AtomicRow(P,i,y)⟫ using J
  case value =>
    intro i hi
    obtainₛ B,read := ⟪y ∈ α | ¬ AtomicRow(P,i,y)⟫ using J
    have ex : ∃ C, Oc_club_d α C ∧ ∀ y, M.mem y C → ¬ AtomicRow J P i y := by
      apply Classical.byContradiction
      intro hn
      apply none
      refine ⟨i,hi,fun C hc => ?_⟩
      apply Classical.byContradiction
      intro hs
      exact hn ⟨C,hc,fun y hy h => hs ⟨y,hy,h⟩⟩
    obtain ⟨C,hc,no⟩ := ex
    exact ⟨B,(fil B).mpr ⟨fun y hy => ((read y).mp hy).1,C,hc,
      fun y hy => (read y).mpr ⟨hc.1.1 y hy,no y hy⟩⟩,read,
      fun B' hr => z.1.eq_of_same_members B B' (fun y => (read y).trans (hr y).symm)⟩
  obtain ⟨C,hc,sub⟩ := complete F g fil fn
  obtain ⟨y,yc,i,hi,riy⟩ := hits C hc
  obtain ⟨B,_,ib⟩ := fn.2.2 i hi
  exact ((((graph i B).mp ib).2 y).mp (sub i B ib y yc)).2 riy

/-- Cross-level atomic linkage. Let rows of P cover the θ-cofinality stratum
at δ (in particular they may be its ≤ λ atoms from Goldberg 4.11). Let T be
a single club-atom of cofinality τ>θ. Whenever the ordinary club filters
at δ and below its members have the requisite I-index closure, one *fixed*
lower row reflects fully in T. Disjointness or atomicity of the lower rows
is not needed. The conclusion is uniform on a club at δ, not just a
separately chosen predecessor at each member of T.

This uses the indicated completeness as an explicit input; it does not
postulate a global well-ordering or reflection-incomparability of the atoms.
It says nothing about the existence of a weakly Mahlo above rank Berkeley. -/
theorem lower_row_reflects_fully_in_atom {δ θ τ I P T : M.Domain}
    (rt : M.IsRegularCardinal J θ) (θτ : M.mem θ τ)
    (dOrd : M.IsOrdinal δ)
    (cover : ∀ y, M.mem y δ → M.IsCofinality J θ y →
      ∃ i, M.mem i I ∧ AtomicRow J P i y)
    (stat : Oc_stationary_d δ T)
    (atm : ∀ A, M.MemberSubset A δ → ¬ Oc_splits_d δ T A)
    (upper : ∀ α, M.mem α T → M.IsCofinality J τ α)
    (cδ : AtomicIndexedClubMeet z δ I)
    (ca : ∀ α, M.mem α T → AtomicIndexedClubMeet z α I) :
    ∃ i, M.mem i I ∧ ∃ C, Oc_club_d δ C ∧
      ∀ α, M.mem α T → M.mem α C → AtomicRowTrace J P i α := by
  classical
  obtainₛ pow,hp := ⟪𝒫(δ)⟫
  obtainₛ (point) Q,qf,qr := ⟪i ∈ I ↦ A ∈ pow |
    ∀ α, α ∈ A ↔ α ∈ T ∧ AtomicRowTrace(P,i,α)⟫ using J
  case value =>
    intro i _
    obtainₛ A,read := ⟪α ∈ T | AtomicRowTrace(P,i,α)⟫ using J
    exact ⟨A,(hp A).mpr (fun α h => stat.1 α ((read α).mp h).1),read,
      fun B hb => z.1.eq_of_same_members A B (fun α => (read α).trans (hb α).symm)⟩
  have fields {i α} (h : AtomicRow J Q i α) : M.mem α T ∧ AtomicRowTrace J P i α := by
    obtain ⟨A,iA,hiA⟩ := h
    exact ((((qr i A).mp iA).2 α).mp hiA)
  obtain ⟨i,iI,lift⟩ := stationary_row_of_cover z cδ (P := Q) (by
    intro D d
    obtain ⟨α,hα,hD⟩ := stat.2 D d
    obtain ⟨i,iI,ri⟩ := stationary_row_of_cover z (ca α hα) (P := P) (by
      intro C c
      obtain ⟨y,yC,cy⟩ := club_hits_smaller_cofinality z rt (upper α hα) θτ c
      exact ⟨y,yC,cover y (dOrd.transitive α (stat.1 α hα) y (c.1.1 y yC)) cy⟩)
    obtain ⟨A,_,iA⟩ := qf.2.2 i iI
    exact ⟨α,hD,i,iI,A,iA,(((qr i A).mp iA).2 α).mpr ⟨hα,ri⟩⟩)
  refine ⟨i,iI,?_⟩
  obtain ⟨A,hA,iA⟩ := qf.2.2 i iI
  have edge := ((qr i A).mp iA).2
  apply Classical.byContradiction
  intro none
  apply atm A ((hp A).mp hA)
  refine ⟨(hp A).mp hA,fun D d => ⟨?_,?_⟩⟩
  · obtain ⟨α,hd,hrow⟩ := lift D d
    exact ⟨α,(fields hrow).1,hd,(edge α).mpr (fields hrow)⟩
  · apply Classical.byContradiction
    intro nh
    apply none
    exact ⟨D,d,fun α ht hd => (edge α).mp (Classical.byContradiction
      (fun h => nh ⟨α,ht,hd,h⟩)) |>.2⟩


/-- The U-positive ordinary reflection levels, written without choosing sets
or cofinal sequences. -/
def StratumTracePositive (U θ : M.Domain) : Prop :=
  ∀ X, M.mem X U → ∃ a, M.mem a X ∧
    ∀ C, Oc_club_d a C → ∃ y, M.mem y C ∧ M.IsCofinality J θ y

/-- Under a bad club, the FULL positive trace spectrum of each proper
Fodor-normal filter extending the clubs is a single, bounded initial segment
of the regular cardinals. The cutoff is the actual cofinality on a large set.
There is no Łoś argument and no choice of any singular cofinal sequence. -/
theorem normal_filter_trace_cutoff_of_bad_club {ω δ U C : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : FilterZF.IsFilter_d (ℳ := M) δ U) (proper : FilterZF.Proper_d U)
    (normal : OrdNormal z δ U) (contains : ∀ L, Oc_club_d δ L → M.mem L U)
    (c : Oc_club_d δ C) (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a) :
    ∃ γ, M.mem γ δ ∧ M.IsRegularCardinal J γ ∧
      ∀ θ, M.IsRegularCardinal J θ → (StratumTracePositive z U θ ↔ M.mem θ γ) := by
  obtain ⟨γ,S,γδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal contains c bad
  obtain ⟨b,bs⟩ := proper S SU
  refine ⟨γ,γδ,((cf b bs).2.isRegularCardinal z J),fun θ rt => ⟨?_,?_⟩⟩
  · intro pos
    obtain ⟨a,aS,reflect⟩ := pos S SU
    exact (cofinality_stratum_reflects_iff z rt (cf a aS).2).mp reflect
  · intro lt X xU
    obtain ⟨Y,yU,subX,subS⟩ := fil.2.2.2 X S xU SU
    obtain ⟨a,ay⟩ := proper Y yU
    exact ⟨a,subX a ay,(cofinality_stratum_reflects_iff z rt (cf a (subS a ay)).2).mpr lt⟩

/-- A single Fodor-normal club extension seeing the trace of EVERY regular
stratum below δ is sufficient. A narrow partial order of atoms does not
supply such a common upper witness. -/
theorem weaklyMahlo_of_all_regular_traces_positive {ω δ U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (fil : FilterZF.IsFilter_d (ℳ := M) δ U) (proper : FilterZF.Proper_d U)
    (normal : OrdNormal z δ U) (contains : ∀ L, Oc_club_d δ L → M.mem L U)
    (allTraces : ∀ θ, M.mem θ δ → M.IsRegularCardinal J θ → StratumTracePositive z U θ) :
    WeaklyMahlo z ω δ := by
  refine ⟨wδ,reg,fun C hc => Classical.byContradiction fun no => ?_⟩
  obtain ⟨γ,γδ,rg,cut⟩ := normal_filter_trace_cutoff_of_bad_club z hw wδ reg fil proper
    normal contains hc (fun a ac ra => no ⟨a,ac,ra⟩)
  exact KP.mem_irrefl_d (ZF.modelsKP z) γ ((cut γ rg).mp (allTraces γ γδ rg))


section SingularMeeting
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)
/-- Intersect the initial segment indexed by the value at i of a given
actual cofinal graph. The resulting set is unique, even though a club
inside it need not have a canonical witness. -/
set_predicate InitialMeeting / initialMeeting_m[𝒞] (δ i f g B) in M using K :=
  ⟪∃ γ, Formula.satisfies_orderedPairMem_iff(i,γ,f) ∧
    ∀ a, a ∈ B ↔ a ∈ δ ∧
      ∀ ξ ∈ γ, ∀ X, Formula.satisfies_orderedPairMem_iff(ξ,X,g) → a ∈ X⟫
end SingularMeeting

/-- At singular κ, closure of the generated ordinary club filter under all
ordinal-indexed intersections of length <κ already yields κ-index closure.
Use a cofinal graph and the unique intersections themselves, not chosen
club witnesses for those intersections. -/
theorem atomic_club_meet_at_singular {δ κ μ : M.Domain}
    (cf : M.IsCofinality J μ κ) (short : M.mem μ κ)
    (small : ∀ γ, M.mem γ κ → AtomicIndexedClubMeet z δ γ) :
    AtomicIndexedClubMeet z δ κ := by
  intro F g fil gf
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have ff := fc.isSetFunctionFromTo
  obtainₛ (point) h,hf,hr := ⟪i ∈ μ ↦ B ∈ F | InitialMeeting(δ,i,f,g,B)⟫ using J
  case value =>
    intro i hi
    obtain ⟨γ,γκ,ig⟩ := ff.2.2 i hi
    obtainₛ B,br := ⟪a ∈ δ | ∀ ξ ∈ γ, ∀ X, Formula.satisfies_orderedPairMem_iff(ξ,X,g) → a ∈ X⟫ using J
    obtainₛ g',res := ⟪g ↾ γ⟫ using J
    have g'f : M.IsSetFunctionFromTo J g' γ F := by
      refine ⟨⟨res.1,fun a b c ab ac => gf.1.2 a b c ((res.2 a b).mp ab).2 ((res.2 a c).mp ac).2⟩,
        fun a => ⟨fun aγ => ?_,fun ⟨b,ab⟩ => ((res.2 a b).mp ab).1⟩,fun a aγ => ?_⟩
      · obtain ⟨b,_,ab⟩ := gf.2.2 a (fc.isLimitOrdinal.1.transitive γ γκ a aγ)
        exact ⟨b,(res.2 a b).mpr ⟨aγ,ab⟩⟩
      · obtain ⟨b,bF,ab⟩ := gf.2.2 a (fc.isLimitOrdinal.1.transitive γ γκ a aγ)
        exact ⟨b,bF,(res.2 a b).mpr ⟨aγ,ab⟩⟩
    obtain ⟨C,c,sub⟩ := small γ γκ F g' fil g'f
    have bF : M.mem B F := (fil B).mpr ⟨fun a ha => ((br a).mp ha).1,C,c,
      fun a aC => (br a).mpr ⟨c.1.1 a aC,fun ξ ξγ X ξX => sub ξ X ((res.2 ξ X).mpr ⟨ξγ,ξX⟩) a aC⟩⟩
    refine ⟨B,bF,⟨γ,ig,br⟩,?_⟩
    intro D hd
    obtain ⟨γ',ig',dr⟩ := hd
    obtain rfl := ff.1.2 i γ γ' ig ig'
    exact z.1.eq_of_same_members B D (fun a => (br a).trans (dr a).symm)
  obtain ⟨C,c,sub⟩ := small μ short F h fil hf
  refine ⟨C,c,fun ξ X ξX a aC => ?_⟩
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via ff
  obtain ⟨γ,γR,ξγ⟩ := ((fc.range_isCofinalSubset z.1 rr).2.2 ξ).mp (gf.input_mem_of_pairMember ξX)
  obtain ⟨i,ig⟩ := (rr γ).mp γR
  obtain ⟨B,_,ib⟩ := hf.2.2 i (ff.input_mem_of_pairMember ig)
  obtain ⟨γ',ig',br⟩ := ((hr i B).mp ib).2
  obtain rfl := ff.1.2 i γ γ' ig ig'
  exact ((br a).mp (sub i B ib a aC)).2 ξ ξγ X ξX

/-- On an ordinary club atom, an internal family of cofinalities bounded by
an index set I with actual generated-club intersection closure can be
pressed to a constant. No unrestricted Fodor property is assumed. -/
theorem atom_cofinality_constant_of_bounded_values {ω δ I A L : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (stat : Oc_stationary_d δ A)
    (atm : ∀ B, M.MemberSubset B δ → ¬ Oc_splits_d δ A B)
    (club : Oc_club_d δ L)
    (lim : ∀ a, M.mem a L → M.IsLimitOrdinal a)
    (bounded : ∀ a γ, M.mem a A → M.mem a L → M.IsCofinality J γ a → M.mem γ I)
    (complete : AtomicIndexedClubMeet z δ I) :
    ∃ γ, M.mem γ I ∧ M.IsRegularCardinal J γ ∧ ∃ C, Oc_club_d δ C ∧
      ∀ a, M.mem a A → M.mem a C → M.IsCofinality J γ a := by
  classical
  obtainₛ pow,hp := ⟪𝒫(δ)⟫
  obtainₛ (point) P,pf,pr := ⟪γ ∈ I ↦ B ∈ pow |
    ∀ a, a ∈ B ↔ a ∈ A ∧ a ∈ L ∧ isCof(γ,a)⟫ using J
  case value =>
    intro γ _
    obtainₛ B,br := ⟪a ∈ A | a ∈ L ∧ isCof(γ,a)⟫ using J
    exact ⟨B,(hp B).mpr (fun a ab => stat.1 a ((br a).mp ab).1),br,
      fun D dr => z.1.eq_of_same_members B D (fun a => (br a).trans (dr a).symm)⟩
  have fields {γ a} (h : AtomicRow J P γ a) : M.mem a A ∧ M.mem a L ∧ M.IsCofinality J γ a := by
    obtain ⟨B,γB,aB⟩ := h
    exact (((pr γ B).mp γB).2 a).mp aB
  obtain ⟨γ,γI,trace⟩ := stationary_row_of_cover z complete (P := P) (by
    intro C c
    obtain ⟨D,d,dr⟩ := oc_inter_club_l J z hw wδ reg club c
    obtain ⟨a,aA,aD⟩ := stat.2 D d
    obtain ⟨aL,aC⟩ := (dr a).mp aD
    obtain ⟨ν,cν⟩ := ZF.cofinality_exists_l J z (lim a aL)
    have νI := bounded a ν aA aL cν
    obtain ⟨B,_,νB⟩ := pf.2.2 ν νI
    exact ⟨a,aC,ν,νI,B,νB,(((pr ν B).mp νB).2 a).mpr ⟨aA,aL,cν⟩⟩)
  obtain ⟨a,_,h⟩ := trace δ (oc_self_club_l reg.isLimitOrdinal)
  refine ⟨γ,γI,(fields h).2.2.isRegularCardinal z J,?_⟩
  obtain ⟨B,bp,γB⟩ := pf.2.2 γ γI
  have read := ((pr γ B).mp γB).2
  apply Classical.byContradiction
  intro no
  apply atm B ((hp B).mp bp)
  refine ⟨(hp B).mp bp,fun D d => ⟨?_,?_⟩⟩
  · obtain ⟨b,bd,hb⟩ := trace D d
    have rb := fields hb
    exact ⟨b,rb.1,bd,(read b).mpr rb⟩
  · apply Classical.byContradiction
    intro notHit
    apply no
    refine ⟨D,d,fun b ba bd => ?_⟩
    have bb : M.mem b B := Classical.byContradiction (fun hn => notHit ⟨b,ba,bd,hn⟩)
    exact ((read b).mp bb).2.2



/-- Select one actual indexed atom from a club-large cover of a large set.
Only the ordinal length is small. The representative sets are the given
internal rows, so no choice over equivalence classes is being used. -/
theorem ultrafilter_selects_atom_from_small_cover {δ U S I P L : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := M) δ U)
    (complete : OrdComplete z δ U) (small : M.mem I δ)
    (sU : M.mem S U) (lU : M.mem L U)
    (bounds : ∀ i B, M.PairMember J i B P → M.MemberSubset B δ)
    (cover : ∀ a, M.mem a S → M.mem a L → ∃ i B, M.mem i I ∧ M.PairMember J i B P ∧ M.mem a B)
    (rows : ∀ i, M.mem i I → ∃ B, M.PairMember J i B P)
    (functional : ∀ i B B', M.PairMember J i B P → M.PairMember J i B' P → B = B') :
    ∃ i B, M.mem i I ∧ M.PairMember J i B P ∧ M.mem B U := by
  classical
  apply Classical.byContradiction
  intro none
  obtainₛ Q,hQ := ⟪𝒫(δ)⟫
  obtainₛ (point) g,gf,gr := ⟪i ∈ I ↦ T ∈ U |
    ∃ B, Formula.satisfies_orderedPairMem_iff(i,B,P) ∧
      ∀ a, a ∈ T ↔ a ∈ δ ∧ a ∉ B⟫ using J
  case value =>
    intro i hi
    obtain ⟨B,iB⟩ := rows i hi
    obtainₛ T,tr := ⟪a ∈ δ | a ∉ B⟫
    have TU : M.mem T U := (FilterZF.maximal_decides_d (ZF.modelsKP z) hQ ultra (bounds i B iB) tr).elim
      (fun bU => (none ⟨i,B,hi,iB,bU⟩).elim) id
    refine ⟨T,TU,⟨B,iB,tr⟩,?_⟩
    intro D hd
    obtain ⟨B',iB',dr⟩ := hd
    obtain rfl := functional i B B' iB iB'
    exact z.1.eq_of_same_members T D (fun a => (tr a).trans (dr a).symm)
  obtain ⟨T,TU,tr⟩ := complete I g small gf
  obtain ⟨X,xU,xS,xL⟩ := ultra.1.2.2.2 S L sU lU
  obtain ⟨Y,yU,yX,yT⟩ := ultra.1.2.2.2 X T xU TU
  obtain ⟨a,ay⟩ := ultra.2.1 Y yU
  have as' := xS a (yX a ay)
  have al := xL a (yX a ay)
  obtain ⟨i,B,hi,iB,aB⟩ := cover a as' al
  obtain ⟨T',_,iT'⟩ := gf.2.2 i hi
  obtain ⟨B',iB',read⟩ := ((gr i T').mp iT').2
  obtain rfl := functional i B B' iB iB'
  exact ((read a).mp (tr i T' hi iT' a (yT a ay))).2 aB

/-- If a proper ordinary-club extension contains an atom A, its sets are
exactly those containing A intersected with a club. -/
theorem ordinary_club_extension_equals_atom {δ U A : M.Domain}
    (fil : FilterZF.IsFilter_d (ℳ := M) δ U) (proper : FilterZF.Proper_d U)
    (contains : ∀ C, Oc_club_d δ C → M.mem C U)
    (AU : M.mem A U)
    (atm : ∀ B, M.MemberSubset B δ → ¬ Oc_splits_d δ A B) :
    Oc_slice_d δ A U := by
  intro B
  refine ⟨fun BU => ⟨fil.1 B BU,?_⟩,fun ⟨bδ,C,hC,inside⟩ => ?_⟩
  · apply Classical.byContradiction
    intro no
    apply atm B (fil.1 B BU)
    refine ⟨fil.1 B BU,fun C c => ⟨?_,?_⟩⟩
    · obtain ⟨X,xU,xA,xB⟩ := fil.2.2.2 A B AU BU
      obtain ⟨Y,yU,yX,yC⟩ := fil.2.2.2 X C xU (contains C c)
      obtain ⟨a,ay⟩ := proper Y yU
      exact ⟨a,xA a (yX a ay),yC a ay,xB a (yX a ay)⟩
    · apply Classical.byContradiction
      intro hn
      exact no ⟨C,c,fun a aA aC => Classical.byContradiction (fun nb => hn ⟨a,aA,aC,nb⟩)⟩
  · obtain ⟨X,xU,xA,xC⟩ := fil.2.2.2 A C AU (contains C hC)
    exact fil.2.2.1 X B xU (fun a xa => inside a (xA a xa) (xC a xa)) bδ

/-- If δ has a proper normal ultrafilter extending the ordinary clubs,
then either δ is weakly Mahlo, or a thin-stratum decomposition of the
kind in Goldberg 4.11 supplies a specific atom carrying that same normal
ultrafilter. Completeness is derived from normality; it is not an
additional choice principle. -/
theorem normal_ultra_is_atomic_or_weaklyMahlo {ω δ U I : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (ultra : FilterZF.Maximal_d (ℳ := M) δ U)
    (normal : OrdNormal z δ U)
    (contains : ∀ C, Oc_club_d δ C → M.mem C U)
    (small : M.mem I δ)
    (decomp : ∀ γ, M.mem γ δ → M.IsRegularCardinal J γ →
      ∃ P L Pow, M.IsPowerSetOf Pow δ ∧ M.IsSetFunctionFromTo J P I Pow ∧
        Oc_club_d δ L ∧
        (∀ a, M.mem a L → M.IsCofinality J γ a →
          ∃ i B, M.mem i I ∧ M.PairMember J i B P ∧ M.mem a B) ∧
        (∀ i B, M.PairMember J i B P →
          ∀ X, M.MemberSubset X δ → ¬ Oc_splits_d δ B X)) :
    WeaklyMahlo z ω δ ∨ ∃ A, M.mem A U ∧ Oc_slice_d δ A U ∧
      (∀ X, M.MemberSubset X δ → ¬ Oc_splits_d δ A X) := by
  classical
  by_cases good : WeaklyMahlo z ω δ
  · exact .inl good
  right
  have bad : ∃ C, Oc_club_d δ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a := by
    apply Classical.byContradiction
    intro no
    apply good
    refine ⟨wδ,reg,fun C c => ?_⟩
    apply Classical.byContradiction
    intro none
    exact no ⟨C,c,fun a aC ra => none ⟨a,aC,ra⟩⟩
  obtain ⟨C,c,no⟩ := bad
  obtain ⟨γ,S,γδ,SU,_,cf⟩ := constant_cofinality_on_bad_club z hw wδ reg normal contains c no
  obtain ⟨a,aS⟩ := ultra.2.1 S SU
  obtain ⟨P,L,Pow,pow,pf,cl,cover,atoms⟩ := decomp γ γδ ((cf a aS).2.isRegularCardinal z J)
  obtain ⟨i,A,_,iA,AU⟩ := ultrafilter_selects_atom_from_small_cover z ultra
    (normal_ultra_complete z reg ultra normal contains) small SU (contains L cl)
    (fun i B ib => (pow B).mp (pf.output_mem_of_pairMember ib))
    (fun a as' al => cover a al (cf a as').2)
    (fun i hi => (pf.2.2 i hi).imp fun _ h => h.2)
    (fun i B B' ib ib' => pf.1.2 i B B' ib ib')
  exact ⟨A,AU,ordinary_club_extension_equals_atom ultra.1 ultra.2.1 contains AU (atoms i A iA),atoms i A iA⟩


section BoundedFodorLanguage
variable {𝒞 : OrderedPairConvention} (K : 𝒞.Interpretation M)

set_predicate AvoidFiber / avoidFiber_m[𝒞] (S f i C) in M using K :=
  ⟪∀ a ∈ S, Formula.satisfies_orderedPairMem_iff(a,i,f) → a ∉ C⟫
/-- H records a relation of individual fibre indices to admissible clubs.
A club can occur in several rows, but cannot enter an earlier prefix merely
because it happens to avoid an unrelated earlier fibre. -/
set_predicate FodorPoolPrefix / fodorPoolPrefix_m[𝒞] (H b C) in M using K :=
  ⟪∃ i ∈ b, Formula.satisfies_orderedPairMem_iff(i,C,H)⟫
set_predicate FodorPoolStep / fodorPoolStep_m[𝒞] (H b d) in M using K :=
  ⟪b ∈ d ∧ ∀ C, FodorPoolPrefix(H,b,C) →
    ∃ t ∈ C, b ∈ t ∧ t ∈ d⟫
end BoundedFodorLanguage

/-- A local witness-pool criterion for full pressing down. The whole
witness relation H need not be small, functional or wellorderable. Only
the clubs assigned to fibres indexed below b must satisfy the
actual function-bound hypothesis. In particular no selection of δ club
witnesses (nor diagonal closure of the generated filter) is assumed. -/
theorem no_regressive_stationary_with_locally_bounded_club_pool
    {ω δ S f H : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (stat : Oc_stationary_d δ S)
    (ff : M.IsSetFunctionFromTo J f S δ)
    (down : ∀ a i, M.PairMember J a i f → M.mem i a)
    (pclub : ∀ i C, M.PairMember J i C H → Oc_club_d δ C ∧ AvoidFiber J S f i C)
    (hits : ∀ i, M.mem i δ → ∃ C, M.PairMember J i C H)
    (localBound : ∀ b Hb, M.mem b δ →
      (∀ C, M.mem C Hb ↔ FodorPoolPrefix J H b C) →
      BoundedIndex J Hb δ) : False := by
  let kp := ZF.modelsKP z
  let oδ := reg.isCardinal.1
  have first {b C : M.Domain} (bδ : M.mem b δ) (cH : Oc_club_d δ C) :
      ∃ t, M.mem t δ ∧ M.mem b t ∧ M.mem t C ∧
        ∀ u, M.mem u t → M.mem b u → ¬ M.mem u C := by
    obtain ⟨v,vC,bv⟩ := cH.2 b bδ
    obtainₛ D,dr := ⟪t ∈ δ | b ∈ t ∧ t ∈ C⟫
    obtain ⟨t,td,least⟩ := oδ.least_eq_l z.1 (fun t ht => ((dr t).mp ht).1)
      ⟨v,(dr v).mpr ⟨cH.1.1 v vC,bv,vC⟩⟩
    obtain ⟨tδ,bt,tC⟩ := (dr t).mp td
    refine ⟨t,tδ,bt,tC,fun u ut bu uC => ?_⟩
    have uδ := oδ.transitive t tδ u ut
    rcases least u ((dr u).mpr ⟨uδ,bu,uC⟩) with eq | tu
    · exact KP.mem_irrefl_d kp u (eq ▸ ut)
    · exact KP.mem_irrefl_d kp u ((oδ.mem uδ).transitive t tu u ut)
  have step {b : M.Domain} (bδ : M.mem b δ) : ∃ d, M.mem d δ ∧ FodorPoolStep J H b d := by
    obtainₛ Hb,hbr := ⟪C ∈ 𝒫(δ) | FodorPoolPrefix(H,b,C)⟫ using J
    have hr C : M.mem C Hb ↔ FodorPoolPrefix J H b C :=
      ⟨fun h => ((hbr C).mp h).2,fun ⟨i,ib,ic⟩ =>
        (hbr C).mpr ⟨(pclub i C ic).1.1.1,i,ib,ic⟩⟩
    obtainₛ (point) g,gf,gr := ⟪C ∈ Hb ↦ t ∈ δ |
      t ∈ δ ∧ b ∈ t ∧ t ∈ C ∧ ∀ u ∈ t, b ∈ u → u ∉ C⟫ using J
    case total =>
      intro C cHb
      obtain ⟨i,_,ic⟩ := (hr C).mp cHb
      exact first bδ (pclub i C ic).1
    case unique =>
      intro C _ t u ht hu
      obtain ⟨tδ,bt,tC,least⟩ := ht
      obtain ⟨uδ,bu,uC,least'⟩ := hu
      rcases oδ.compare_eq_l z.1 tδ uδ with eq | tu | ut
      · exact eq
      · exact (least' t tu bt tC).elim
      · exact (least u ut bu uC).elim
    obtain ⟨q,qδ,ub⟩ := localBound b Hb bδ hr g gf
    obtain ⟨d,dδ,bd,qd⟩ : ∃ d, M.mem d δ ∧ M.mem b d ∧ M.mem q d := by
      rcases oδ.compare_eq_l z.1 bδ qδ with eq | bq | qb
      · obtain ⟨d,hd,bd⟩ := reg.isLimitOrdinal.2.2 b bδ
        exact ⟨d,hd,bd,eq ▸ bd⟩
      · obtain ⟨d,hd,qd⟩ := reg.isLimitOrdinal.2.2 q qδ
        exact ⟨d,hd,(oδ.mem hd).transitive q qd b bq,qd⟩
      · obtain ⟨d,hd,bd⟩ := reg.isLimitOrdinal.2.2 b bδ
        exact ⟨d,hd,bd,(oδ.mem hd).transitive b bd q qb⟩
    refine ⟨d,dδ,bd,fun C earlier => ?_⟩
    obtain ⟨t,_,ct⟩ := gf.2.2 C ((hr C).mpr earlier)
    have r := ((gr C t).mp ct).2
    exact ⟨t,r.2.2.1,r.2.1,(oδ.mem dδ).transitive q qd t (ub C t ct)⟩
  obtainₛ (point) k,kf,kr := ⟪b ∈ δ ↦ d ∈ δ | d ∈ δ ∧ FodorPoolStep(H,b,d) ∧
    ∀ v ∈ d, ¬ FodorPoolStep(H,b,v)⟫ using J
  case total =>
    intro b bδ
    obtain ⟨d,dδ,hs⟩ := step bδ
    obtainₛ A,ar := ⟪d ∈ δ | FodorPoolStep(H,b,d)⟫ using J
    obtain ⟨v,va,least⟩ := oδ.least_eq_l z.1 (fun v hv => ((ar v).mp hv).1)
      ⟨d,(ar d).mpr ⟨dδ,hs⟩⟩
    obtain ⟨vδ,vs⟩ := (ar v).mp va
    have minimal : ∀ u, M.mem u v → ¬ FodorPoolStep J H b u := by
      intro u uv us
      rcases least u ((ar u).mpr ⟨oδ.transitive v vδ u uv,us⟩) with eq | vu
      · exact KP.mem_irrefl_d kp u (eq ▸ uv)
      · exact KP.mem_irrefl_d kp u ((oδ.mem (oδ.transitive v vδ u uv)).transitive v vu u uv)
    exact ⟨v,vδ,vs,minimal⟩
  case unique =>
    intro _ _ v u hv hu
    obtain ⟨vδ,vs,minimal⟩ := hv
    obtain ⟨uδ,us,umin⟩ := hu
    rcases oδ.compare_eq_l z.1 vδ uδ with eq | vu | uv
    · exact eq
    · exact (umin v vu vs).elim
    · exact (minimal u uv us).elim
  obtain ⟨D,d,dr⟩ := oc_fn_club_l J z hw wδ reg (fn0_of_function_l kp kf)
  obtain ⟨α,αS,αD⟩ := stat.2 D d
  obtain ⟨i,iδ,αi⟩ := ff.2.2 α αS
  have iα := down α i αi
  obtain ⟨C,iC⟩ := hits i iδ
  obtain ⟨c,avoid⟩ := pclub i C iC
  have αδ := stat.1 α αS
  have αlim := ((dr α).mp αD).2.1
  have cofinal (b : M.Domain) (bα : M.mem b α) :
      ∃ t, M.mem t α ∧ M.mem b t ∧ M.mem t C := by
    obtain ⟨c,cα,bc,ic⟩ : ∃ c, M.mem c α ∧ M.mem b c ∧ M.mem i c := by
      rcases αlim.1.compare_eq_l z.1 bα iα with eq | bi | ib
      · obtain ⟨c,cα,bc⟩ := αlim.2.2 b bα
        exact ⟨c,cα,bc,eq ▸ bc⟩
      · obtain ⟨c,cα,ic⟩ := αlim.2.2 i iα
        exact ⟨c,cα,(αlim.1.mem cα).transitive i ic b bi,ic⟩
      · obtain ⟨c,cα,bc⟩ := αlim.2.2 b bα
        exact ⟨c,cα,bc,(αlim.1.mem cα).transitive b bc i ib⟩
    obtain ⟨e,_,ce⟩ := kf.2.2 c (oδ.transitive α αδ c cα)
    have eα := ((dr α).mp αD).2.2 c e cα ce
    obtain ⟨t,tC,ct,te⟩ := ((kr c e).mp ce).2.2.1.2 C ⟨i,ic,iC⟩
    have tα := αlim.1.transitive e eα t te
    exact ⟨t,tα,(αlim.1.mem tα).transitive c ct b bc,tC⟩
  have αC := c.mem_of_limit_subset_l αlim αδ cofinal
  exact avoid α αS αi αC

#print axioms no_regressive_stationary_with_locally_bounded_club_pool

#print axioms ultrafilter_selects_atom_from_small_cover
#print axioms ordinary_club_extension_equals_atom
#print axioms normal_ultra_is_atomic_or_weaklyMahlo

#print axioms atomic_club_meet_at_singular
#print axioms atom_cofinality_constant_of_bounded_values

#print axioms normal_filter_trace_cutoff_of_bad_club
#print axioms weaklyMahlo_of_all_regular_traces_positive

#print axioms stationary_row_of_cover
#print axioms lower_row_reflects_fully_in_atom

#print axioms cf_of_regular_increasing_sequence
#print axioms club_hits_smaller_cofinality
#print axioms club_of_short_cofinalities_above
#print axioms cofinality_stratum_reflects_iff
#print axioms singular_club_avoids_regulars
#print axioms weaklyMahlo_iff_regular_reflection
end Goldberg.Internal
