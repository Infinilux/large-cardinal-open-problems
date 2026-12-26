import Goldberg.MahloReduction
import Goldberg.Q52Alternative
import YesMetaZFC.SetTheory.Ideal.ClubNormal

/-! Ordinary club reflection of the regular cardinals without Choice.
Unlike a mere limit of regulars, stationarity at an unspecified limit ordinal
already implies that the ordinal is regular. All clubs and sequences below
are sets of the single ZF model. -/

set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- At a singular limit ordinal, an explicitly internal, ordinary club
avoids every regular cardinal. Its nonlimit-index values are successors;
each limit-index value has a shorter cofinal sequence. -/
theorem singular_limit_club_avoiding_regulars {γ δ : M.Domain}
    (cf : M.IsCofinality J γ δ) (short : M.mem γ δ) :
    ∃ C, Oc_club_d δ C ∧ ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a := by
  let kp := ZF.modelsKP z
  obtain ⟨f,fc⟩ := cf.hasCofinalSequence
  have lm := fc.isLimitOrdinal
  obtainₛ S,sS := ⟪a ∈ δ | ¬ Formula.satisfies_isLimitOrdinal_iff(a)⟫
  have unb : ∀ b, M.mem b δ → ∃ y, M.mem y S ∧ M.mem b y := by
    intro b bd
    obtainₛ s,ss := ⟪succₛ(b)⟫
    obtain ⟨k,kd,bk⟩ := lm.2.2 b bd
    have sd := ordinal_down_l kp (KP.successor_isOrdinal kp (lm.1.mem bd) ss) lm.1
      (fun x hx => ((ss x).mp hx).elim ((lm.1.mem kd).transitive b bk x)
        (fun e => (z.1.eq_of_same_members x b e).symm ▸ bk)) kd
    have nl : ¬ M.IsLimitOrdinal s := by
      intro l
      obtain ⟨v,vs,bv⟩ := l.2.2 b ss.predecessor_mem
      exact ((ss v).mp vs).elim
        (fun vb => KP.mem_irrefl_d kp b ((l.1.mem ss.predecessor_mem).transitive v vb b bv))
        (fun e => KP.mem_irrefl_d kp b (z.1.eq_of_same_members v b e ▸ bv))
    exact ⟨s,(sS s).mpr ⟨sd,nl⟩,ss.predecessor_mem⟩
  obtain ⟨g,gc,gn,sel⟩ := ZF.cf_normal_cofinal_l J z cf (fun a ha => ((sS a).mp ha).1) unb
  obtainₛ R,rr := ⟪ranₛ(g)⟫ via gc.isSetFunctionFromTo
  have rc := oc_normal_range_club_l J z gc gn rr
  obtainₛ C,cr := ⟪a ∈ R | γ ∈ a⟫
  refine ⟨C,⟨⟨fun a ha => rc.1.1 a ((cr a).mp ha).1,?_⟩,?_⟩,?_⟩
  · intro a ad acc
    obtain ⟨v,va,vC⟩ := acc.1
    have accR : Oc_acc_d R a := ⟨⟨v,va,((cr v).mp vC).1⟩,by
      intro t ta
      obtain ⟨w,wa,tw,wC⟩ := acc.2 t ta
      exact ⟨w,wa,tw,((cr w).mp wC).1⟩⟩
    exact (cr a).mpr ⟨rc.1.2 a ad accR,(lm.1.mem ad).transitive v va γ ((cr v).mp vC).2⟩
  · intro b bd
    rcases lm.1.compare_eq_l z.1 bd short with e | bg | gb
    · obtain ⟨a,ar,ba⟩ := rc.2 b bd
      exact ⟨a,(cr a).mpr ⟨ar,e ▸ ba⟩,ba⟩
    · obtain ⟨a,ar,ga⟩ := rc.2 γ short
      exact ⟨a,(cr a).mpr ⟨ar,ga⟩,(lm.1.mem (rc.1.1 a ar)).transitive γ ga b bg⟩
    · obtain ⟨a,ar,ba⟩ := rc.2 b bd
      exact ⟨a,(cr a).mpr ⟨ar,(lm.1.mem (rc.1.1 a ar)).transitive b ba γ gb⟩,ba⟩
  · intro a ha reg
    obtain ⟨ar,ga⟩ := (cr a).mp ha
    obtain ⟨i,ig⟩ := (rr a).mp ar
    have iγ := gc.isSetFunctionFromTo.input_mem_of_pairMember ig
    by_cases li : M.IsLimitOrdinal i
    · obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J gc gn li ig
      have ia := reg.isCardinal.1.transitive γ ga i iγ
      rcases reg.minimal ⟨F,pc⟩ with eq | ai
      · exact KP.mem_irrefl_d kp a (eq ▸ ia)
      · exact KP.mem_irrefl_d kp a (reg.isCardinal.1.transitive i ia a ai)
    · exact ((sS a).mp (sel i a ig li)).2 reg.isLimitOrdinal

/-- Ordinary stationary reflection of regulars at a limit forces
regularity of the reflection point, in ZF. -/
theorem regular_of_stationary_regulars {δ : M.Domain} (lm : M.IsLimitOrdinal δ)
    (hit : ∀ C, Oc_club_d δ C → ∃ a, M.mem a C ∧ M.IsRegularCardinal J a) :
    M.IsRegularCardinal J δ := by
  obtain ⟨γ,cf⟩ := ZF.cofinality_exists_l J z lm
  rcases cf.minimal (lm.hasCofinalOrdinalSequence_self z J) with eq | short
  · exact eq ▸ cf
  · obtain ⟨C,cc,bad⟩ := singular_limit_club_avoiding_regulars z cf short
    obtain ⟨a,ha,reg⟩ := hit C cc
    exact (bad a ha reg).elim

/-- Eliminates the separate regularity requirement on a proposed reflection
point above λ. Finding any such stationary reflection point is still open. -/
theorem question52_iff_stationary_limit {ω lam : M.Domain} :
    Question52 z ω lam ↔ ∃ δ, M.mem lam δ ∧ M.mem ω δ ∧ M.IsLimitOrdinal δ ∧
      ∀ C, Oc_club_d δ C → ∃ a, M.mem a C ∧ M.IsRegularCardinal J a := by
  constructor
  · rintro ⟨δ,lδ,wδ,reg,hit⟩
    exact ⟨δ,lδ,wδ,reg.isLimitOrdinal,hit⟩
  · rintro ⟨δ,lδ,wδ,lm,hit⟩
    exact ⟨δ,lδ,wδ,regular_of_stationary_regulars z lm hit,hit⟩


/-- Whether j indexes a strictly larger value in f than the i-th value of g.
Taking the least such ordinal j needs no choice. -/
private set_predicate LargerIndex / largerIndex_m (i j f g) in M :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(j,y,f) ∧ x ∈ y⟫

private set_predicate FirstLargerIndex / firstLargerIndex_m (κ i j f g) in M :=
  ⟪j ∈ κ ∧ LargerIndex(i,j,f,g) ∧ ∀ k ∈ j, ¬ LargerIndex(i,k,f,g)⟫

/-- A strictly increasing cofinal sequence of regular ordinal length computes
the target cofinality. This version replaces the ZFC witness selection in
the library's cf_regular_length_l by least-index separation in ZF. -/
theorem cofinality_of_regular_length_zf {κ α f : M.Domain}
    (reg : M.IsRegularCardinal J κ) (fc : M.IsCofinalOrdinalSequence J f κ α) :
    M.IsCofinality J κ α := by
  let ko := reg.isCardinal.1
  let ao := fc.isLimitOrdinal.1
  let ff := fc.isSetFunctionFromTo
  refine ⟨reg.isCardinal,⟨f,fc⟩,?_⟩
  rintro μ ⟨g,gc⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) ko gc.isIncreasing.1.1.1 with eq | kμ | μk
  · exact Or.inl eq
  · exact Or.inr kμ
  apply False.elim
  let gf := gc.isSetFunctionFromTo
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  obtainₛ S,sr := ⟪ranₛ(g)⟫ via gc.isSetFunctionFromTo
  have ex (i : M.Domain) (hi : M.mem i μ) : ∃ j, FirstLargerIndex (M := M) κ i j f g := by
    obtain ⟨x,xa,ix⟩ := gf.2.2 i hi
    obtain ⟨y,yr,xy⟩ := ((fc.range_isCofinalSubset z.1 rr).2.2 x).mp xa
    obtain ⟨j,jy⟩ := (rr y).mp yr
    obtainₛ T,tt := ⟪k ∈ κ | LargerIndex(i,k,f,g)⟫
    obtain ⟨l,lt,least⟩ := ko.least_eq_l z.1 (fun v hv => ((tt v).mp hv).1)
      ⟨j,(tt j).mpr ⟨ff.input_mem_of_pairMember jy,x,y,ix,jy,xy⟩⟩
    obtain ⟨lk,above⟩ := (tt l).mp lt
    refine ⟨l,lk,above,fun k kl kth => ?_⟩
    rcases least k ((tt k).mpr ⟨ko.transitive l lk k kl,kth⟩) with e | lk'
    · exact KP.mem_irrefl_d (ZF.modelsKP z) l (e ▸ kl)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) l ((ko.mem lk).transitive k kl l lk')
  have uniq {i j k : M.Domain} (p : FirstLargerIndex (M := M) κ i j f g)
      (q : FirstLargerIndex (M := M) κ i k f g) : j = k := by
    rcases ko.compare_eq_l z.1 p.1 q.1 with eq | jk | kj
    · exact eq
    · exact (q.2.2 j jk p.2.1).elim
    · exact (p.2.2 k kj q.2.1).elim
  obtainₛ H,hh,read := ⟪i ∈ μ ↦ j ∈ κ | FirstLargerIndex(κ,i,j,f,g)⟫ using J
  · intro i j _ p
    exact p.1
  obtain ⟨b,bk,bound⟩ := ZF.ord_range_bound_l J z reg μk
    (ZF.exists_inclusionInjection z J (fun _ h => h)) hh
  obtain ⟨v,va,bv⟩ := ff.2.2 b bk
  obtain ⟨x,xs,vx⟩ := ((gc.range_isCofinalSubset z.1 sr).2.2 v).mp va
  obtain ⟨i,ix⟩ := (sr x).mp xs
  obtain ⟨j,jk,ij⟩ := hh.2.2 i (gf.input_mem_of_pairMember ix)
  obtain ⟨x',y,ix',jy,xy⟩ := ((read i j).mp ij).2.2.1
  obtain rfl := gf.1.2 i x x' ix ix'
  have yv := fc.isIncreasing.2 j jk b bk (bound.output_mem_of_pairMember ij) y v jy bv
  exact KP.mem_irrefl_d (ZF.modelsKP z) v ((ao.mem va).transitive x ((ao.mem va).transitive y yv x xy) v vx)

/-- Every ordinary club of an arbitrary limit ordinal of cofinality κ meets
every prescribed smaller regular cofinality, in the original ZF model.
This proves stationarity of each fixed cofinality class, *not* stationarity
of α satisfying cf(α)=α. -/
theorem club_meets_prescribed_cofinality_zf {δ κ θ C : M.Domain}
    (dc : M.IsCofinality J κ δ) (tr : M.IsRegularCardinal J θ) (small : M.mem θ κ)
    (club : Oc_club_d δ C) :
    ∃ a, M.mem a C ∧ M.IsCofinality J θ a := by
  obtain ⟨f,fc,fnorm,sel⟩ := ZF.cf_normal_cofinal_l J z dc club.1.1 club.2
  obtain ⟨a,_,ta⟩ := fc.isSetFunctionFromTo.2.2 θ small
  obtain ⟨F,_,_,_,pc⟩ := ZF.cf_normal_prefix_l J fc fnorm tr.isLimitOrdinal ta
  obtainₛ R,rr := ⟪ranₛ(f)⟫ via fc.isSetFunctionFromTo
  exact ⟨a,oc_normal_range_subset_l J z fc fnorm rr club.1 sel a ((rr a).mpr ⟨θ,ta⟩),
    cofinality_of_regular_length_zf z tr pc⟩

/-! ### ASC and Lindenbaum-number candidate screen (literature, not Lean declarations)

* Goldberg, *Choiceless cardinals and the continuum problem*, Proposition 6.1
  and Theorem 6.3: above a rank Berkeley cardinal, an isolated almost
  supercompact cardinal (the first one strictly above some ordinal) has
  cofinality ω. Thus a high regular ASC, if any, must be a genuine limit of
  ASCs. This does not assert existence of such a regular limit.
* In Corollary 8.4, ε is even and j : V_(ε+1) → V_(ε+1) has critical
  point κ. The regular cardinals in (θ_ε, θ_(ε+1)) have size < κ. Therefore
  no δ in (θ_ε, θ_(ε+1)] above κ is weakly Mahlo: otherwise the regular
  cardinals strictly between θ_ε and δ would be unbounded in the regular
  δ while injecting into an ordinal < κ < δ. The lower endpoint is not
  excluded, nor is the adjacent odd-to-even interval.
* These are source-level screens, not imported axioms or a solution of 5.2.
  Source: <https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf>,
  pp. 21–22, 31. -/

/-- Transitive restrictions can only see more regulars than the ambient model,
and every ordinary club of a member ordinal that they see is a real club.
This is the no-new-weak-Mahlo direction needed for a forcing countermodel;
it does not show preservation of rank Berkeley. -/
theorem weaklyMahlo_downward_transitive {W : M.Domain}
    (tr : M.TransitiveSet W) (nv : Nonempty {x : M.Domain // M.mem x W})
    (ω k : (rt_model_l W nv).Domain) (hm : WeaklyMahlo z ω.val k.val) :
    AltMahlo (M := rt_model_l W nv) ω k := by
  have regDown : ∀ a : (rt_model_l W nv).Domain, M.IsRegularCardinal J a.val →
      AltRegular (M := rt_model_l W nv) a := by
    intro a r
    refine ⟨(rt_limit_l tr nv (ZF.modelsKP z) a).mpr r.isLimitOrdinal, ?_⟩
    rintro ⟨i,f,h⟩
    have abs := rt_model_delta_l tr nv (shortCofinalMap_delta (.bound 0) (.bound 1) (.bound 2))
      (triple (rt_model_l W nv) a i f)
    rw [shortCofinalMap_sat (rt_model_ext_l z.1 tr nv),shortCofinalMap_sat z.1] at abs
    exact shortMap_not_regular z r (abs.mp h)
  refine ⟨hm.1,regDown k hm.2.1, ?_⟩
  intro C club
  let ρ : Env (rt_model_l W nv) 2 := ⟨Fin.cases k (fun _ => C),fun _ => k⟩
  have abs := rt_model_delta_l tr nv (oc_club_delta_l (.bound 0) (.bound 1)) ρ
  rw [oc_club_sat_l,oc_club_sat_l] at abs
  obtain ⟨a,ha,ar⟩ := hm.2.2 C.val (abs.mp club)
  have av := tr C.val C.property a ha
  exact ⟨⟨a,av⟩,ha,regDown ⟨a,av⟩ ar⟩

/-- In a commuting ordinal square, if the index map and right-hand enumerator
are cofinal then the bottom map has unbounded range. This is the internal
combinatorial core of the arbitrary-cofinality embedding-lift obstruction. -/
theorem cofinal_bottom_of_commuting_square
    {β β' δ δ' f g h k : M.Domain}
    (ff : M.IsSetFunctionFromTo J f β δ) (kk : M.IsSetFunctionFromTo J k δ δ')
    (hh : M.IsCofinalOrdinalSequence J h β β')
    (gg : M.IsCofinalOrdinalSequence J g β' δ')
    (comm : ∀ i i' a b c, M.PairMember J i i' h → M.PairMember J i a f →
      M.PairMember J a b k → M.PairMember J i' c g → b = c) :
    ∀ t, M.mem t δ' → ∃ a b, M.mem a δ ∧ M.mem b δ' ∧ M.PairMember J a b k ∧ M.mem t b := by
  intro t td
  obtainₛ R,rR := ⟪ranₛ(g)⟫ via gg.isSetFunctionFromTo
  obtain ⟨x,xR,tx⟩ := ((gg.range_isCofinalSubset z.1 rR).2.2 t).mp td
  obtain ⟨i,ig⟩ := (rR x).mp xR
  have iβ := gg.isSetFunctionFromTo.input_mem_of_pairMember ig
  obtainₛ H,rH := ⟪ranₛ(h)⟫ via hh.isSetFunctionFromTo
  obtain ⟨l,lH,il⟩ := ((hh.range_isCofinalSubset z.1 rH).2.2 i).mp iβ
  obtain ⟨j,jh⟩ := (rH l).mp lH
  obtain ⟨a,ad,jf⟩ := ff.2.2 j (hh.isSetFunctionFromTo.input_mem_of_pairMember jh)
  obtain ⟨b,bd,ak⟩ := kk.2.2 a ad
  have lβ := hh.isSetFunctionFromTo.output_mem_of_pairMember jh
  obtain ⟨c,cd,lg⟩ := gg.isSetFunctionFromTo.2.2 l lβ
  have xc := gg.isIncreasing.2 i iβ l lβ il x c ig lg
  have BC := comm j l a b c jh jf ak lg
  exact ⟨a,b,ad,bd,ak,BC.symm ▸ (gg.isLimitOrdinal.1.mem cd).transitive x xc t tx⟩

/-- If the lower map is bounded, an increasing cofinal right-hand enumerator
cannot commute with a cofinal index map. No uniform choice is needed. -/
theorem not_cofinal_index_of_bounded_commuting_square
    {β β' δ δ' f g h k t : M.Domain}
    (ff : M.IsSetFunctionFromTo J f β δ) (kk : M.IsSetFunctionFromTo J k δ δ')
    (gg : M.IsCofinalOrdinalSequence J g β' δ')
    (comm : ∀ i i' a b c, M.PairMember J i i' h → M.PairMember J i a f →
      M.PairMember J a b k → M.PairMember J i' c g → b = c)
    (td : M.mem t δ') (bound : ∀ a b, M.PairMember J a b k → M.mem b t) :
    ¬ M.IsCofinalOrdinalSequence J h β β' := by
  intro hh
  obtain ⟨a,b,_,bd,ab,tb⟩ := cofinal_bottom_of_commuting_square z ff kk hh gg comm t td
  exact KP.mem_irrefl_d (ZF.modelsKP z) b
    (((gg.isLimitOrdinal.1.mem bd).transitive t tb b (bound a b ab)))

/-- A weakly Mahlo target at a short index has a regular cardinal in the gap
above λ and all earlier enumerated targets. -/
theorem regular_gap_above_initial_targets
    {ω lam d τ θ i δ : M.Domain}
    (inc : M.IsIncreasingOrdinalSequence J d τ) (fd : M.IsSetFunctionFromTo J d τ θ)
    (it : M.mem i τ) (entry : M.PairMember J i δ d) (iδ : M.mem i δ)
    (lδ : M.mem lam δ) (hm : WeaklyMahlo z ω δ) :
    ∃ b, M.mem lam b ∧ M.mem b δ ∧ M.IsRegularCardinal J b ∧
      ∀ k, M.mem k i → ∀ a, M.PairMember J k a d → M.mem a b := by
  let kp := ZF.modelsKP z
  let reg := hm.2.1
  let od := reg.1.1
  have iSub : M.MemberSubset i τ := inc.1.1.1.transitive i it
  obtainₛ f,hf := ⟪d ↾ i⟫ using J
  have fn₀ := hf.isSetFunctionFromTo fd iSub
  have fn : M.IsSetFunctionFromTo J f i δ := ⟨fn₀.1,fn₀.2.1,fun k ki => by
    obtain ⟨a,_,ka⟩ := fn₀.2.2 k ki
    exact ⟨a,inc.2 k (iSub k ki) i it ki a δ ((hf.2 k a).mp ka).2 entry,ka⟩⟩
  obtain ⟨v,vd,bounded⟩ := ZF.ord_range_bound_l J z reg iδ
    (ZF.exists_inclusionInjection z J (fun _ h => h)) fn
  have maxB : ∃ c, M.mem c δ ∧ (c=lam ∨ M.mem lam c) ∧ (c=v ∨ M.mem v c) := by
    rcases od.compare_eq_l z.1 lδ vd with eq | lt | gt
    · exact ⟨v,vd,Or.inl eq.symm,Or.inl rfl⟩
    · exact ⟨v,vd,Or.inr lt,Or.inl rfl⟩
    · exact ⟨lam,lδ,Or.inl rfl,Or.inr gt⟩
  obtain ⟨c,cd,lc,vc⟩ := maxB
  obtain ⟨C,cc,cr⟩ := oc_tail_club_l kp reg.isLimitOrdinal cd
  obtain ⟨b,bC,br⟩ := hm.2.2 C cc
  obtain ⟨bd,cb⟩ := (cr b).mp bC
  have lb := lc.elim (fun e => e ▸ cb) (fun lc => (od.mem bd).transitive c cb lam lc)
  have vb := vc.elim (fun e => e ▸ cb) (fun vc => (od.mem bd).transitive c cb v vc)
  refine ⟨b,lb,bd,br,?_⟩
  intro k ki a ka
  have av := bounded.output_mem_of_pairMember ((hf.2 k a).mpr ⟨ki,ka⟩)
  exact (od.mem bd).transitive v vb a av

set_predicate RegularGapCandidate / regularGapCandidate_m (lam d i b) in M :=
  ⟪AltRegular(b) ∧ lam ∈ b ∧ ∃ δ, rd_entry0_sat_l(i,δ,d) ∧ b ∈ δ ∧
      ∀ k ∈ i, ∀ a, rd_entry0_sat_l(k,a,d) → a ∈ b⟫
set_predicate FirstRegularGap / firstRegularGap_m (Θ lam d i b) in M :=
  ⟪b ∈ Θ ∧ RegularGapCandidate(lam,d,i,b) ∧ ∀ a ∈ b, ¬ RegularGapCandidate(lam,d,i,a)⟫
private theorem actual_regular_iff_alt {b : M.Domain} :
    M.IsRegularCardinal J b ↔ AltRegular (M := M) b := by
  constructor
  · intro r
    refine ⟨r.isLimitOrdinal,?_⟩
    rintro ⟨i,f,sc⟩
    exact shortMap_not_regular z r sc
  · rintro ⟨lim,no⟩
    apply Classical.byContradiction
    intro nr
    exact no (shortMap_of_nonregular z lim nr)

/-- One actual strictly increasing internal sequence of least regular points
in all the disjoint gaps of the short-index weak Mahlo enumeration. -/
theorem uniform_regular_gap_assignment
    {ω lam d τ θ : M.Domain}
    (inc : M.IsIncreasingOrdinalSequence J d τ) (fd : M.IsSetFunctionFromTo J d τ θ)
    (θo : M.IsOrdinal θ)
    (targets : ∀ i δ, M.mem i τ → M.PairMember J i δ d →
      M.mem i δ ∧ M.mem lam δ ∧ WeaklyMahlo z ω δ) :
    ∃ B, M.IsSetFunctionFromTo J B τ θ ∧ M.IsIncreasingOrdinalSequence J B τ ∧
      ∀ i b, M.mem i τ → M.PairMember J i b B →
        FirstRegularGap (M := M) θ lam d i b := by
  have ex (i : M.Domain) (it : M.mem i τ) : ∃ b, FirstRegularGap (M := M) θ lam d i b := by
    obtain ⟨δ,dθ,e⟩ := fd.2.2 i it
    obtain ⟨id,ld,hm⟩ := targets i δ it e
    obtain ⟨b,lb,bd,br,prev⟩ := regular_gap_above_initial_targets z inc fd it e id ld hm
    obtainₛ S,sS := ⟪x ∈ θ | RegularGapCandidate(lam,d,i,x)⟫
    obtain ⟨a,aS,least⟩ := θo.least_eq_l z.1 (fun x hx => ((sS x).mp hx).1)
      ⟨b,(sS b).mpr ⟨θo.transitive δ dθ b bd,(actual_regular_iff_alt z).mp br,lb,δ,e,bd,prev⟩⟩
    obtain ⟨aθ,ar⟩ := (sS a).mp aS
    refine ⟨a,aθ,ar,?_⟩
    intro v va vr
    have vθ := θo.transitive a aθ v va
    rcases least v ((sS v).mpr ⟨vθ,vr⟩) with eq | gt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) a (eq ▸ va)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) a ((θo.mem aθ).transitive v va a gt)
  have uniq {i a b : M.Domain} (ha : FirstRegularGap (M := M) θ lam d i a)
      (hb : FirstRegularGap (M := M) θ lam d i b) : a = b := by
    rcases θo.compare_eq_l z.1 ha.1 hb.1 with eq | ab | ba
    · exact eq
    · exact (hb.2.2 a ab ha.2.1).elim
    · exact (ha.2.2 b ba hb.2.1).elim
  obtainₛ B,bb,br := ⟪i ∈ τ ↦ b ∈ θ | FirstRegularGap(θ,lam,d,i,b)⟫ using J
  · intro i b _ p
    exact p.1
  have first (i b : M.Domain) (e : M.PairMember J i b B) : FirstRegularGap (M := M) θ lam d i b := ((br i b).mp e).2
  refine ⟨B,bb,⟨⟨⟨inc.1.1.1,bb.1,bb.2.1⟩,fun i _ b eb => ((actual_regular_iff_alt z).mpr (first i b eb).2.1.1).1.1⟩,?_⟩,fun i b _ e => first i b e⟩
  intro i it k kt ik b c eb ec
  obtain ⟨_, _, δ, di, bδ, _⟩ := (first i b eb).2.1
  obtain ⟨cr,_,_,_,_,prev⟩ := (first k c ec).2.1
  exact ((actual_regular_iff_alt z).mpr cr).1.1.transitive δ (prev i ik δ di) b bδ

set_predicate ClubAbovePoint / clubAbovePoint_m (s a) in M :=
  ⟪∃ b ∈ s, a ∈ b⟫
set_predicate ClubLeastAbove / clubLeastAbove_m (s a b) in M :=
  ⟪b ∈ s ∧ a ∈ b ∧ ∀ v ∈ s, ¬ (a ∈ v ∧ v ∈ b)⟫
private theorem clubAbovePoint_delta {n : Nat} (s a : Term n) :
    Formula.IsDelta0 (clubAbovePoint_m s a) := .existsMem _ (.mem ..)
private theorem clubLeastAbove_delta {n : Nat} (s a b : Term n) :
    Formula.IsDelta0 (clubLeastAbove_m s a b) :=
  .conj (.mem ..) (.conj (.mem ..) (.forallMem _ (.neg (.conj (.mem ..) (.mem ..)))))
/-- Above a fixed marker, the first point of an image stem must itself be
in the image. The entire statement is about an actual elementary rank map.
This is the key necessary condition used against direct club-shooting lifts. -/
theorem least_above_fixed_marker_in_image
    {ω α β V W c d R T g δ δ' s s' a b' : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d J α V) (rank' : V_d J β W)
    (src : Smem_d J c V R) (dst : Smem_d J d W T)
    (map : Smap_d J ω c d V W g)
    (od : M.IsOrdinal δ) (od' : M.IsOrdinal δ')
    (sub : M.MemberSubset s δ) (sub' : M.MemberSubset s' δ')
    (fix : Rd_entry_d a a g) (sg : Rd_entry_d s s' g)
    (least : ClubLeastAbove (M := M) s' a b') :
    ∃ b, ClubLeastAbove (M := M) s a b ∧ Rd_entry_d b b' g := by
  let kp := ZF.modelsKP z
  have tv := v_transitive_l J rank
  have tw := v_transitive_l J rank'
  have bd : GraphDelta0 g := graphDelta0_of_smap z hw tv tw src dst map
  let ρ : Env M 2 := ⟨Fin.cases s (fun _ => a),fun _ => s⟩
  let η : Env M 2 := ⟨Fin.cases s' (fun _ => a),fun _ => s'⟩
  have tr := bd (clubAbovePoint_m (.bound 0) (.bound 1)) (clubAbovePoint_delta ..) (by decide) ρ η
    (Fin.cases sg (fun _ => fix))
  rw [clubAbovePoint_sat_l,clubAbovePoint_sat_l] at tr
  have ⟨x,xs,ax⟩ := tr.mpr ⟨b',least.1,least.2.1⟩
  obtainₛ A,rA := ⟪v ∈ s | a ∈ v⟫
  obtain ⟨b,bA,leastA⟩ := od.least_eq_l z.1 (fun v vA => sub v ((rA v).mp vA).1)
    ⟨x,(rA x).mpr ⟨xs,ax⟩⟩
  obtain ⟨bs,ab⟩ := (rA b).mp bA
  have leastB : ClubLeastAbove (M := M) s a b := by
    refine ⟨bs,ab,?_⟩
    rintro v vs ⟨av,vb⟩
    rcases leastA v ((rA v).mpr ⟨vs,av⟩) with eq | gt
    · exact KP.mem_irrefl_d kp b (eq ▸ vb)
    · exact KP.mem_irrefl_d kp b ((od.mem (sub b bs)).transitive v vb b gt)
  have sV := map.1.1.input_mem_of_pairMember sg
  obtain ⟨u,_,bu⟩ := map.1.1.2.2 b (tv s sV b bs)
  have transfer := bd (clubLeastAbove_m (.bound 0) (.bound 1) (.bound 2)) (clubLeastAbove_delta ..) (by decide)
    (triple M s a b) (triple M s' a u) (Fin.cases sg (Fin.cases fix (Fin.cases bu (fun i => Fin.elim0 i))))
  rw [clubLeastAbove_sat_l,clubLeastAbove_sat_l] at transfer
  have lu := transfer.mp leastB
  have eq : u = b' := by
    rcases od'.compare_eq_l z.1 (sub' u lu.1) (sub' b' least.1) with e | lt | gt
    · exact e
    · exact (least.2.2 u lu.1 ⟨lu.2.1,lt⟩).elim
    · exact (lu.2.2 b' least.1 ⟨least.2.1,gt⟩).elim
  exact ⟨b,leastB,eq ▸ bu⟩

end Goldberg.Internal

#print axioms Goldberg.Internal.singular_limit_club_avoiding_regulars
#print axioms Goldberg.Internal.regular_of_stationary_regulars
#print axioms Goldberg.Internal.question52_iff_stationary_limit

#print axioms Goldberg.Internal.cofinality_of_regular_length_zf
#print axioms Goldberg.Internal.club_meets_prescribed_cofinality_zf

#print axioms Goldberg.Internal.weaklyMahlo_downward_transitive

#print axioms Goldberg.Internal.cofinal_bottom_of_commuting_square
#print axioms Goldberg.Internal.not_cofinal_index_of_bounded_commuting_square

#print axioms Goldberg.Internal.regular_gap_above_initial_targets

#print axioms Goldberg.Internal.uniform_regular_gap_assignment

#print axioms Goldberg.Internal.least_above_fixed_marker_in_image
