import Goldberg.Q52TraceFilter

/-! Cofinality cuts in the Ketonen route. On the genuine bad club, every
cofinality is strictly above the canonical least bounded cut in that
club, but the cuts are unbounded modulo any extension of the trace
filter. This identifies the strict lower seed in the ordinal reduced
product without a choice of cofinal sequences. -/
set_option autoImplicit false
set_option warningAsError true
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

section Cut
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate CofinalityCut / cofinalityCut_m[𝒞] (C a b) in M using I :=
  ⟪∃ r, isCof(r,a) ∧ b ∈ r ∧
    ∀ c ∈ C, c ∈ r → (c = b ∨ c ∈ b)⟫
set_predicate CofinalityCutDefault / cofinalityCutDefault_m[𝒞] (C L d a b) in M using I :=
  ⟪(a ∈ L ∧ CofinalityCut(C,a,b)) ∨ (a ∉ L ∧ b = d)⟫
end Cut

/-- A regular member ordinal not in the club has a proper upper bound
for the club below that ordinal. -/
theorem club_cut_at_regular {δ C r : M.Domain}
    (ord : M.IsOrdinal δ) (club : Oc_club_d δ C)
    (rd : M.mem r δ) (reg : M.IsRegularCardinal J r) (outside : ¬ M.mem r C) :
    ∃ b, M.mem b r ∧ ∀ c, M.mem c C → M.mem c r → c = b ∨ M.mem c b := by
  apply Classical.byContradiction
  intro no
  apply outside
  apply club.mem_of_limit_subset_l reg.isLimitOrdinal rd
  intro b br
  have ex : ∃ c, M.mem c C ∧ M.mem c r ∧ ¬ (c=b ∨ M.mem c b) := by
    apply Classical.byContradiction
    intro noC
    exact no ⟨b,br,fun c cC cr => by
      apply Classical.byContradiction
      exact fun h => noC ⟨c,cC,cr,h⟩⟩
  obtain ⟨c,cC,cr,h⟩ := ex
  rcases (ord.mem rd).compare_eq_l z.1 cr br with e | cb | bc
  · exact (h (.inl e)).elim
  · exact (h (.inr cb)).elim
  · exact ⟨c,cr,bc,cC⟩

/-- There is an actual ordinal-valued total graph whose values on the
large accumulation club are strictly below the true cofinalities, yet
which is unbounded modulo every proper trace-filter extension.

Thus even weak normality of such an extension would imply Mahloness.
The construction neither asserts weak normality nor says that the
pushforward of the extension still contains the traces. -/
theorem trace_extension_cut_unbounded
    {ω δ F U C : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (read : ∀ A, M.mem A F ↔ Q52TraceFilter J δ A)
    (fil : IsFilter_d (ℳ := M) δ U) (extension : M.MemberSubset F U)
    (club : Oc_club_d δ C)
    (bad : ∀ a, M.mem a C → ¬ M.IsRegularCardinal J a) :
    ∃ f L, M.IsSetFunctionFromTo J f δ δ ∧ M.mem L U ∧ UnboundedMod δ U f ∧
      ∀ a y, M.mem a L → M.PairMember J a y f →
        ∃ r, M.IsCofinality J r a ∧ M.mem y r ∧ M.mem r a := by
  let kp := ZF.modelsKP z
  have ord := reg.1.1
  obtain ⟨clubs,tails⟩ := trace_filter_contains z wδ reg read
  obtain ⟨L,lc,lC,ll⟩ := club_accumulation z hw wδ reg club
  have LU := extension L (clubs L lc)
  have cfshort {a r : M.Domain} (ha : M.mem a L) (cf : M.IsCofinality J r a) :
      M.mem r a := by
    obtain ⟨f,hf⟩ := (ll a ha).hasCofinalOrdinalSequence_self z J
    exact (cf.minimal ⟨f,hf⟩).elim (fun eq => (bad a (lC a ha) (eq ▸ cf)).elim) id
  let φ : BinarySchema 3 :=
    ⟨closedₛ cofinalityCutDefault_m kpair_convention_l (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := (((⟨Fin.elim0,fun _ => C⟩ : Env M 0).push C).push L).push ω
  have sat a b : φ.denote ρ a b ↔ CofinalityCutDefault J C L ω a b :=
    readₛ cofinalityCutDefault_sat_l J z.1 ..
  obtain ⟨h,hh,hr⟩ := zf_least_in_ordinal_l z φ ρ ord (fun a ad => by
    by_cases ha : M.mem a L
    · obtain ⟨r,cf⟩ := ZF.cofinality_exists_l J z (ll a ha)
      have ra := cfshort ha cf
      have rd := ord.transitive a ad r ra
      have rr := cf.isRegularCardinal z J
      obtain ⟨b,br,up⟩ := club_cut_at_regular z ord club rd rr (fun rc => bad r rc rr)
      exact ⟨b,ord.transitive r rd b br,(sat a b).mpr (.inl ⟨ha,r,cf,br,fun c cC cr => (up c cC cr).elim (fun e => .inl (e ▸ fun _ => Iff.rfl)) Or.inr⟩)⟩
    · exact ⟨ω,wδ,(sat a ω).mpr (.inr ⟨ha,fun _ => Iff.rfl⟩)⟩)
  obtain ⟨f,ff,fr⟩ := fn0_to_interp_l J z hh
  have cut {a y} (ha : M.mem a L) (ay : M.PairMember J a y f) : CofinalityCut J C a y := by
    rcases (sat a y).mp (hr a y ((fr a y).mp ay)).2.2 with yes | no
    · exact yes.2
    · exact (no.1 ha).elim
  refine ⟨f,L,ff,LU,?_,?_⟩
  · intro b bd
    obtain ⟨c,cC,bc⟩ := club.2 b bd
    obtain ⟨T,TF,hT⟩ := tails c (club.1.1 c cC)
    obtain ⟨A,AU,al,atT⟩ := fil.2.2.2 L T LU (extension T TF)
    refine ⟨A,AU,fun a ha => ?_⟩
    obtain ⟨r,cr,rcf⟩ := ((hT a).mp (atT a ha)).2
    obtain ⟨y,_,ay⟩ := ff.2.2 a (fil.1 A AU a ha)
    obtain ⟨r',rcf',yr',upper⟩ := cut (al a ha) ay
    obtain rfl := rcf.eq rcf'
    rcases upper c cC cr with e | cy
    · exact ⟨y,ay,(z.1.eq_of_same_members c y e) ▸ bc⟩
    · exact ⟨y,ay,(ord.mem (ff.output_mem_of_pairMember ay)).transitive c cy b bc⟩
  · intro a y ha ay
    obtain ⟨r,cf,yr,_⟩ := cut ha ay
    exact ⟨r,cf,yr,cfshort ha cf⟩

/-- Weak normality says only that every regressive internal function is
bounded modulo the filter; no ultrafilter normality is needed. -/
def TraceWeakNormal (δ U : M.Domain) : Prop :=
  ∀ A f, M.mem A U → M.IsSetFunctionFromTo J f δ δ →
    (∀ a y, M.mem a A → M.PairMember J a y f → M.mem y a) →
    ¬ UnboundedMod δ U f

theorem trace_filter_weak_normal_extension_mahlo
    {ω δ F U : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (reg : M.IsRegularCardinal J δ)
    (read : ∀ A, M.mem A F ↔ Q52TraceFilter J δ A)
    (fil : IsFilter_d (ℳ := M) δ U) (weak : TraceWeakNormal z δ U)
    (extension : M.MemberSubset F U) : WeaklyMahlo z ω δ := by
  refine ⟨wδ,reg,fun C cc => Classical.byContradiction fun no => ?_⟩
  obtain ⟨f,L,ff,LU,unbounded,below⟩ := trace_extension_cut_unbounded z hw wδ reg read fil extension cc
    (fun r rc rr => no ⟨r,rc,rr⟩)
  exact weak L f LU ff (fun a y ha ay => by
    obtain ⟨r,_,yr,ra⟩ := below a y ha ay
    exact (reg.1.1.mem (fil.1 L LU a ha)).transitive r ra y yr) unbounded

#print axioms trace_extension_cut_unbounded
#print axioms trace_filter_weak_normal_extension_mahlo

section LocalSupport
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
set_predicate CofinalComplement / cofinalComplement_m[𝒞] (δ s i B) in M using I :=
  ⟪∃ v, rd_entry0_sat_l(i,v,s) ∧ ∀ x, x ∈ B ↔ x ∈ δ ∧ x ∉ v⟫
end LocalSupport

/-- A bounded local ultrafilter with completeness strictly larger than
the cofinality of its support must have strictly smaller support.
This needs only ONE actual cofinal sequence for this support. -/
theorem complete_local_ultra_smaller_support
    {δ a κ r U : M.Domain}
    (ord : M.IsOrdinal δ) (ad : M.mem a δ)
    (cf : M.IsCofinality J r a) (short : M.mem r κ)
    (ultra : Maximal_d (ℳ := M) δ U) (complete : OrdComplete z κ U)
    (support : M.mem a U) :
    ∃ b, M.mem b a ∧ M.mem b U := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,co⟩ := cf.hasCofinalSequence
  obtain ⟨R,rr,ru⟩ := co.isLimit.2.2
  have ff := co.isSetFunctionFromTo
  obtainₛ P,pow := ⟪𝒫(δ)⟫
  obtainₛ g,gg,hg := ⟪i ∈ r ↦ B ∈ U | CofinalComplement(δ,s,i,B) ∧ B ∈ U⟫ using J
  · intro i ir
    obtain ⟨v,va,iv⟩ := ff.2.2 i ir
    obtainₛ B,hB := ⟪x ∈ δ | x ∉ v⟫
    have vδ := ord.transitive a ad v va
    rcases maximal_decides_d (ZF.modelsKP z) pow ultra
      (ord.transitive v vδ) hB with vU | BU
    · exact (no ⟨v,va,vU⟩).elim
    · exact ⟨B,⟨v,iv,hB⟩,BU⟩
  · intro i _ B C hB hC
    obtain ⟨⟨v,iv,b⟩,_⟩ := hB
    obtain ⟨⟨w,iw,c⟩,_⟩ := hC
    obtain rfl := ff.1.2 i v w iv iw
    exact z.1.eq_of_same_members B C (fun x => (b x).trans (c x).symm)
  obtain ⟨Y,YU,all⟩ := complete r g short gg
  obtain ⟨Z,ZU,zy,za⟩ := ultra.1.2.2.2 Y a YU support
  obtain ⟨x,xZ⟩ := ultra.2.1 Z ZU
  obtain ⟨v,vR,xv⟩ := (ru x).mp (za x xZ)
  obtain ⟨i,iv⟩ := (rr v).mp vR
  have ir := ff.input_mem_of_pairMember iv
  obtain ⟨B,_,iB⟩ := gg.2.2 i ir
  obtain ⟨⟨w,iw,readB⟩,_⟩ := ((hg i B).mp iB).2
  obtain rfl := ff.1.2 i v w iv iw
  exact ((readB x).mp (all i B ir iB x (zy x xZ))).2 xv

private set_predicate BoundLocalRow / boundLocalRow_m (t a b) in M :=
  ⟪b ∈ a ∧ ∃ V, rd_entry0_sat_l(a,V,t) ∧ b ∈ V⟫

/-- No uniform filter can be a limit of smaller-supported κ-complete
ultrafilters along a normal filter concentrating on cofinalities <κ.

The row graph is supplied as an actual internal set. Each local witness
can exist separately; the *least support* is definable, so normality
applies without choosing cofinal sequences. This is the sharp obstruction
in the Ketonen descent argument at a normal low-cofinality measure. -/
theorem normal_low_cofinality_no_uniform_limit
    {δ κ U S H t : M.Domain}
    (ord : M.IsOrdinal δ) (fil : IsFilter_d (ℳ := M) δ U) (proper : Proper_d U)
    (normal : OrdNormal z δ U) (large : M.mem S U)
    (smallcf : ∀ a, M.mem a S → ∃ r, M.mem r κ ∧ M.IsCofinality J r a)
    (table : M.IsSetFunctionFromTo J t S H)
    (localUltra : ∀ a V, M.mem a S → M.PairMember J a V t →
      Maximal_d (ℳ := M) δ V ∧ OrdComplete z κ V ∧ M.mem a V)
    (tailLimit : ∀ b T, M.mem b δ →
      (∀ x, M.mem x T ↔ M.mem x δ ∧ ¬ M.mem x b) →
      ∃ A, M.mem A U ∧ ∀ a, M.mem a A → ∃ V, M.PairMember J a V t ∧ M.mem T V) : False := by
  let φ : BinarySchema 1 := ⟨closedₛ boundLocalRow_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := (⟨Fin.elim0,fun _ => t⟩ : Env M 0).push t
  have sat a b : φ.denote ρ a b ↔ BoundLocalRow t a b := readₛ boundLocalRow_sat_l (hE := z.1) ..
  obtain ⟨G,gg,gr⟩ := zf_least_in_ordinal_l z φ ρ ord (fun a aS => by
    obtain ⟨r,short,cf⟩ := smallcf a aS
    obtain ⟨V,_,aV⟩ := table.2.2 a aS
    obtain ⟨ultra,comp,support⟩ := localUltra a V aS aV
    obtain ⟨b,ba,bV⟩ := complete_local_ultra_smaller_support z ord (fil.1 S large a aS) cf short ultra comp support
    exact ⟨b,ord.transitive a (fil.1 S large a aS) b ba,(sat a b).mpr ⟨ba,V,aV,bV⟩⟩)
  obtain ⟨g,gf,hg⟩ := fn0_to_interp_l J z gg
  have read {a b} (ab : M.PairMember J a b g) : BoundLocalRow t a b :=
    (sat a b).mp (gr a b ((hg a b).mp ab)).2.2
  obtain ⟨b,B,bd,BU,bread⟩ := normal S g large gf (fun a c _ ac => (read ac).1)
  obtainₛ T,hT := ⟪x ∈ δ | x ∉ b⟫
  obtain ⟨A,AU,ar⟩ := tailLimit b T bd hT
  obtain ⟨X,XU,xB,xA⟩ := fil.2.2.2 B A BU AU
  obtain ⟨a,aX⟩ := proper X XU
  obtain ⟨aS,ab⟩ := bread a (xB a aX)
  obtain ⟨_,V,aV,bV⟩ := read ab
  obtain ⟨W,aW,TW⟩ := ar a (xA a aX)
  obtain rfl := table.1.2 a V W aV aW
  have ultra := (localUltra a V aS aV).1
  obtain ⟨Y,YU,yb,yT⟩ := ultra.1.2.2.2 b T bV TW
  obtain ⟨x,xY⟩ := ultra.2.1 Y YU
  exact ((hT x).mp (yT x xY)).2 (yb x xY)

#print axioms complete_local_ultra_smaller_support
#print axioms normal_low_cofinality_no_uniform_limit
end Goldberg.Internal
