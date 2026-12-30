import YesMetaZFC.SetTheory.Filter.Extension
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Tachtsis, JSL 91(4), Remark 5.10.
The model is an arbitrary model of ZF (not assumed transitive, externally
well-founded, standard, or endowed with internal choice).
All sequences, sets and injections are model-owned set codes. -/

namespace Tachtsis
open YesMetaZFC.SetTheory
open Definitional.Project
open FilterZF
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate BaseSeq_d / baseseq_m (U κ F) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F, κ, U) ∧ ∀ A ∈ U, ∃ i ∈ κ, ∃ b ∈ U,
    Formula.satisfies_orderedPairMem_iff(i,b,F) ∧ b ⊆ A⟫

set_predicate BaseLen_d / baselen_m (U κ) in M using I :=
  ⟪∃ F, BaseSeq_d(U, κ, F)⟫

set_predicate Free_d / free_m (ω U) in M :=
  ⟪∀ n ∈ ω, ∃ A ∈ U, n ∉ A⟫

set_predicate InterVal_d / interval_m (F x i y) in M using I :=
  ⟪∃ b, Formula.satisfies_orderedPairMem_iff(i,b,F) ∧
    ∀ n, n ∈ y ↔ n ∈ b ∧ n ∈ x⟫

set_predicate Bad_d / bad_m (F β x w) in M using I :=
  ⟪∀ i ∈ β, ∀ b, Formula.satisfies_orderedPairMem_iff(i,b,F) →
    ∃ n ∈ b, n ∈ x ∧ n ∉ w⟫

set_predicate BadIndex_d / badindex_m (F β x i) in M using I :=
  ⟪∃ w, Formula.satisfies_orderedPairMem_iff(i,w,F) ∧ Bad_d(F,β,x,w)⟫

set_predicate Pick_d / pick_m (κ F β x y) in M using I :=
  ⟪∃ i ∈ κ, BadIndex_d(F,β,x,i) ∧
    (∀ j ∈ i, ¬ BadIndex_d(F,β,x,j)) ∧ InterVal_d(F,x,i,y)⟫

variable (Z : M.Models ZF)

/-- The least possible ordinal length of a model-owned enumeration of
a downward-cofinal subfamily of the ultrafilter. -/
theorem least_base (Z : M.Models ZF) {U α F : M.Domain} (ho : M.IsOrdinal α)
    (hf : BaseSeq_d I U α F) :
    ∃ κ f, M.IsOrdinal κ ∧ BaseSeq_d I U κ f ∧
      ∀ β, M.mem β κ → ¬ BaseLen_d I U β := by
  obtainₛ C, hC := ⟪β ∈ α | BaseLen_d(U,β)⟫ using I
  by_cases hc : ∃ β, M.mem β C
  · obtain ⟨κ,hκ,hmin⟩ := ho.least_eq_l Z.1 (fun β hb => ((hC β).mp hb).1) hc
    obtain ⟨hκα,f,hf⟩ := (hC κ).mp hκ
    refine ⟨κ,f,ho.mem hκα,hf,?_⟩
    intro β hβ hb
    obtain hβα := ho.transitive κ hκα β hβ
    rcases hmin β ((hC β).mpr ⟨hβα,hb⟩) with he|hgt
    · subst β
      exact (ho.wellOrder.linear.irrefl κ hκα hβ)
    · exact (ho.wellOrder.linear.irrefl κ hκα
        (ho.wellOrder.linear.trans κ hκα β hβα κ hκα hgt hβ))
  · exact ⟨α,F,ho,hf,fun β hb hl => hc ⟨β,(hC β).mpr ⟨hb,hl⟩⟩⟩

/-- Intersections form an actual function on a specified initial segment.
There is no selection of infinitely many arbitrary witnesses. -/
theorem intersection_sequence (Z : M.Models ZF) {ω U κ F β x : M.Domain}
    (hu : IsFilter_d ω U) (hf : BaseSeq_d I U κ F)
    (hβ : M.MemberSubset β κ) (hx : M.mem x U) :
    ∃ g, M.IsSetFunctionFromTo I g β U ∧
      ∀ i y, M.PairMember I i y g ↔ M.mem i β ∧ InterVal_d I F x i y := by
  obtainₛ (point) g, hg, hr := ⟪i ∈ β ↦ y ∈ U | InterVal_d(F,x,i,y)⟫ using I
  case value =>
    intro i hi
    obtain ⟨b,hb,hib⟩ := hf.1.2.2 i (hβ i hi)
    obtainₛ y, hy := ⟪m ∈ b | m ∈ x⟫
    refine ⟨y,inter_mem_d hu hb hx hy,⟨b,hib,hy⟩,?_⟩
    rintro z ⟨c,hic,hz⟩
    have he := hf.1.1.2 i b c hib hic
    subst c
    exact Z.1.eq_of_same_members y z (fun n => (hy n).trans (hz n).symm)
  exact ⟨g,hg,hr⟩

theorem nonempty_length {ω U κ F : M.Domain} (hu : IsFilter_d ω U)
    (hf : BaseSeq_d I U κ F) : ∃ i, M.mem i κ := by
  obtain ⟨i,hi,_,_,_,_⟩ := hf.2 ω hu.2.1
  exact ⟨i,hi⟩

theorem no_last (Z : M.Models ZF) {ω U κ F : M.Domain}
    (hu : Maximal_d ω U) (free : Free_d ω U)
    (hk : M.IsOrdinal κ) (hf : BaseSeq_d I U κ F)
    (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β) :
    ∀ β, M.mem β κ → ∃ γ, M.mem γ κ ∧ M.mem β γ := by
  intro β hβ
  apply Classical.byContradiction
  intro hno
  have hcases i (hi : M.mem i κ) : M.mem i β ∨ i=β := by
    rcases hk.compare_eq_l Z.1 hi hβ with he|he|he
    · exact Or.inr he
    · exact Or.inl he
    · exact (hno ⟨i,hi,he⟩).elim
  obtain ⟨b,hb,hread⟩ := hf.1.2.2 β hβ
  by_cases hn : ∃ i, M.mem i β
  · obtain ⟨τ,hτ⟩ := hn
    obtain ⟨g,hg,hgr⟩ := intersection_sequence I Z hu.1 hf (hk.transitive β hβ) hb
    apply hm β hβ
    refine ⟨g,hg,?_⟩
    intro A hA
    obtain ⟨i,hi,c,hc,hic,hcA⟩ := hf.2 A hA
    rcases hcases i hi with hlt|he
    · obtain ⟨y,hy,hiy⟩ := hg.2.2 i hlt
      obtain ⟨w,hiw,hyw⟩ := ((hgr i y).mp hiy).2
      have hc' := hf.1.1.2 i w c hiw hic
      subst w
      exact ⟨i,hlt,y,hy,hiy,fun n hn => hcA n ((hyw n).mp hn).1⟩
    · subst i
      have hcb := hf.1.1.2 β c b hic hread
      subst c
      obtain ⟨y,hy,hiy⟩ := hg.2.2 τ hτ
      obtain ⟨w,hiw,hyw⟩ := ((hgr τ y).mp hiy).2
      exact ⟨τ,hτ,y,hy,hiy,fun n hn => hcA n ((hyw n).mp hn).2⟩
  · obtain ⟨n,hnB⟩ := hu.2.1 b hb
    obtain ⟨A,hA,hAn⟩ := free n (hu.1.1 b hb n hnB)
    obtain ⟨i,hi,c,hc,hic,hcA⟩ := hf.2 A hA
    rcases hcases i hi with hlt|he
    · exact hn ⟨i,hlt⟩
    · subst i
      have hcb := hf.1.1.2 β c b hic hread
      subst c
      exact hAn (hcA n hnB)

theorem bad_exists (Z : M.Models ZF) {ω U κ F β x : M.Domain}
    (hu : IsFilter_d ω U) (hk : M.IsOrdinal κ)
    (hf : BaseSeq_d I U κ F) (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hβ : M.mem β κ) (hx : M.mem x U) :
    ∃ i, M.mem i κ ∧ BadIndex_d I F β x i := by
  obtain ⟨g,hg,hgr⟩ := intersection_sequence I Z hu hf (hk.transitive β hβ) hx
  have hnot : ∃ w, M.mem w U ∧
      ∀ i, M.mem i β → ∀ y, M.PairMember I i y g → ¬ M.MemberSubset y w := by
    apply Classical.byContradiction
    intro hno
    apply hm β hβ
    refine ⟨g,hg,?_⟩
    intro A hA
    apply Classical.byContradiction
    intro hfail
    apply hno
    refine ⟨A,hA,?_⟩
    intro i hi y hiy hsub
    exact hfail ⟨i,hi,y,hg.output_mem_of_pairMember hiy,hiy,hsub⟩
  obtain ⟨w,hw,hbad⟩ := hnot
  obtain ⟨i,hi,b,hb,hib,hbw⟩ := hf.2 w hw
  refine ⟨i,hi,b,hib,?_⟩
  intro j hj c hjc
  obtain ⟨y,hy,hjy⟩ := hg.2.2 j hj
  obtain ⟨d,hjd,hyd⟩ := ((hgr j y).mp hjy).2
  have he := hf.1.1.2 j d c hjd hjc
  subst d
  apply Classical.byContradiction
  intro hn
  apply hbad j hj y hjy
  intro n hnY
  apply hbw
  apply Classical.byContradiction
  intro hnB
  exact hn ⟨n,((hyd n).mp hnY).1,((hyd n).mp hnY).2,hnB⟩

/-- Least-index choice of the next intersection; all uniqueness is internal. -/
theorem pick_exists_unique (Z : M.Models ZF) {ω U κ F β x : M.Domain}
    (hu : IsFilter_d ω U) (hk : M.IsOrdinal κ)
    (hf : BaseSeq_d I U κ F) (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hβ : M.mem β κ) (hx : M.mem x U) :
    ∃ y, M.mem y U ∧ Pick_d I κ F β x y ∧
      ∀ z, Pick_d I κ F β x z → z=y := by
  obtainₛ C, hC := ⟪i ∈ κ | BadIndex_d(F,β,x,i)⟫ using I
  obtain ⟨i,hi,hbad⟩ := bad_exists I Z hu hk hf hm hβ hx
  obtain ⟨j,hj,hmin⟩ := hk.least_eq_l Z.1 (fun j hj => ((hC j).mp hj).1)
    ⟨i,(hC i).mpr ⟨hi,hbad⟩⟩
  obtain ⟨hjκ,hjBad⟩ := (hC j).mp hj
  have hleast r (hr : M.mem r j) : ¬ BadIndex_d I F β x r := by
    intro h
    have hrκ := hk.transitive j hjκ r hr
    rcases hmin r ((hC r).mpr ⟨hrκ,h⟩) with he|hgt
    · subst r
      exact hk.wellOrder.linear.irrefl j hjκ hr
    · exact hk.wellOrder.linear.irrefl j hjκ
        (hk.wellOrder.linear.trans j hjκ r hrκ j hjκ hgt hr)
  obtain ⟨b,hb,hjb⟩ := hf.1.2.2 j hjκ
  obtainₛ y, hy := ⟪n ∈ b | n ∈ x⟫
  refine ⟨y,inter_mem_d hu hb hx hy,⟨j,hjκ,hjBad,hleast,b,hjb,hy⟩,?_⟩
  rintro z ⟨r,hr,hbad',hmin',c,hrc,hzc⟩
  have he : r=j := by
    rcases hk.compare_eq_l Z.1 hr hjκ with he|hrj|hjr
    · exact he
    · exact False.elim (hleast r hrj hbad')
    · exact False.elim (hmin' j hjr hjBad)
  subst r
  have hc := hf.1.1.2 j c b hrc hjb
  subst c
  exact Z.1.eq_of_same_members z y (fun n => (hzc n).trans (hy n).symm)

theorem pick_sub {κ F β x y : M.Domain} (h : Pick_d I κ F β x y) : M.MemberSubset y x := by
  obtain ⟨_,_,_,_,_,_,hy⟩ := h
  exact fun n hn => ((hy n).mp hn).2

theorem pick_hits {U κ F β x y i c : M.Domain} (hf : BaseSeq_d I U κ F)
    (h : Pick_d I κ F β x y) (hi : M.mem i β) (hic : M.PairMember I i c F) :
    ∃ n, M.mem n c ∧ M.mem n x ∧ ¬ M.mem n y := by
  obtain ⟨j,hj,⟨b,hjb,hb⟩,_,d,hjd,hy⟩ := h
  have he := hf.1.1.2 j b d hjb hjd
  subst d
  obtain ⟨n,hnc,hnx,hnb⟩ := hb i hi c hic
  exact ⟨n,hnc,hnx,fun hn => hnb ((hy n).mp hn).1⟩

set_predicate Twice_d / twice_m (κ F β x z) in M using I :=
  ⟪∃ y, Pick_d(κ,F,β,x,y) ∧ Pick_d(κ,F,β,y,z)⟫

set_predicate Step_d / step_m (ω κ F g S z) in M using I :=
  ⟪∃ n ∈ ω, Formula.satisfies_isDomain_iff(n,S) ∧
    (((∀ c, c ∉ n) ∧ z=ω) ∨
     ∃ j ∈ ω, Formula.satisfies_isSuccessor_iff(n,j) ∧
       ∃ x β, Formula.satisfies_orderedPairMem_iff(j,x,S) ∧
       Formula.satisfies_orderedPairMem_iff(j,β,g) ∧ Twice_d(κ,F,β,x,z))⟫

set_predicate MonoThrough_d / monothrough_m (H n) in M using I :=
  ⟪∀ i ∈ n, ∀ x y, Formula.satisfies_orderedPairMem_iff(i,x,H) →
    Formula.satisfies_orderedPairMem_iff(n,y,H) → y ⊆ x⟫

set_predicate FirstLayer_d / firstlayer_m (ω κ F g H m) in M using I :=
  ⟪∃ n ∈ ω, ∃ s ∈ ω, Formula.satisfies_isSuccessor_iff(s,n) ∧
    ∃ β x y z, Formula.satisfies_orderedPairMem_iff(n,β,g) ∧
    Formula.satisfies_orderedPairMem_iff(n,x,H) ∧
    Formula.satisfies_orderedPairMem_iff(s,z,H) ∧
    Pick_d(κ,F,β,x,y) ∧ Pick_d(κ,F,β,y,z) ∧ m ∈ x ∧ m ∉ y⟫

theorem pick_mem {ω U κ F β x y : M.Domain} (hu : IsFilter_d ω U)
    (hf : BaseSeq_d I U κ F) (hx : M.mem x U) (h : Pick_d I κ F β x y) : M.mem y U := by
  obtain ⟨_,_,_,_,b,hb,hy⟩ := h
  exact inter_mem_d hu (hf.1.output_mem_of_pairMember hb) hx hy

theorem twice_exists_unique (Z : M.Models ZF) {ω U κ F β x : M.Domain}
    (hu : IsFilter_d ω U) (hk : M.IsOrdinal κ)
    (hf : BaseSeq_d I U κ F) (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hβ : M.mem β κ) (hx : M.mem x U) :
    ∃ z, M.mem z U ∧ Twice_d I κ F β x z ∧
      ∀ w, Twice_d I κ F β x w → w=z := by
  obtain ⟨y,hy,hp,huniq⟩ := pick_exists_unique I Z hu hk hf hm hβ hx
  obtain ⟨z,hz,hq,huniq'⟩ := pick_exists_unique I Z hu hk hf hm hβ hy
  refine ⟨z,hz,⟨y,hp,hq⟩,?_⟩
  rintro w ⟨y',hp',hq'⟩
  have he := huniq y' hp'
  subst y'
  exact huniq' w hq'

theorem step_exists_unique (Z : M.Models ZF) {ω U κ F g S : M.Domain}
    (hw : M.IsOmega ω) (hu : IsFilter_d ω U) (hk : M.IsOrdinal κ)
    (hf : BaseSeq_d I U κ F) (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hg : M.IsSetFunctionFromTo I g ω κ)
    (hS : M.IsSequenceInBelow I S ω U) :
    ∃ z, M.mem z U ∧ Step_d I ω κ F g S z ∧
      ∀ z', Step_d I ω κ F g S z' → z'=z := by
  obtain ⟨_,n,hn,_,hS⟩ := hS
  by_cases hne : ∃ c, M.mem c n
  · obtain ⟨j,hj,hs⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn hne
    obtain ⟨x,hx,hjx⟩ := hS.2.2 j hs.predecessor_mem
    obtain ⟨β,hβ,hjβ⟩ := hg.2.2 j hj
    obtain ⟨z,hz,hstep,huniq⟩ := twice_exists_unique I Z hu hk hf hm hβ hx
    refine ⟨z,hz,⟨n,hn,hS.2.1,Or.inr ⟨j,hj,hs,x,β,hjx,hjβ,hstep⟩⟩,?_⟩
    rintro z' ⟨n',hn',hdom,hbranch⟩
    have he := hdom.eq Z.1 hS.2.1
    subst n'
    rcases hbranch with ⟨he,_⟩|⟨j',hj',hs',x',β',hjx',hjβ',hstep'⟩
    · exact False.elim (he j hs.predecessor_mem)
    · have hjj := hs.predecessor_eq Z.1 (hw.members_areOrdinals (ZF.modelsKP Z) j hj) hs'
      subst j'
      have hxx := hS.1.2 j x' x hjx' hjx
      subst x'
      have hββ := hg.1.2 j β' β hjβ' hjβ
      subst β'
      exact huniq z' hstep'
  · have hzero : ∀ c, ¬ M.mem c n := fun c hc => hne ⟨c,hc⟩
    refine ⟨ω,hu.2.1,⟨n,hn,hS.2.1,Or.inl ⟨hzero,fun _ => Iff.rfl⟩⟩,?_⟩
    rintro z' ⟨n',hn',hdom,hbranch⟩
    have he := hdom.eq Z.1 hS.2.1
    subst n'
    rcases hbranch with ⟨_,he⟩|⟨j,hj,hs,_⟩
    · exact Z.1.eq_of_same_members z' ω he
    · exact False.elim (hzero j hs.predecessor_mem)

/-- Actual internal omega recursion, even for nonstandard omega. -/
theorem double_run (Z : M.Models ZF) {ω U κ F g : M.Domain}
    (hw : M.IsOmega ω) (hu : IsFilter_d ω U) (hk : M.IsOrdinal κ)
    (hf : BaseSeq_d I U κ F) (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hg : M.IsSetFunctionFromTo I g ω κ) :
    ∃ H, M.IsSetFunctionFromTo I H ω U ∧
      ∀ n s β x z, M.mem n ω → M.mem s ω → M.SuccessorOf s n →
        M.PairMember I n β g → M.PairMember I n x H → M.PairMember I s z H →
        Twice_d I κ F β x z := by
  let φ : BinarySchema 4 := { code := closedₛ
    (step_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ).push F).push g
  have sat S z : φ.denote ρ S z ↔ Step_d I ω κ F g S z := readₛ step_sat_l I ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) ω U := by
    intro S hS
    obtain ⟨z,hz,hstep,huniq⟩ := step_exists_unique I Z hw hu hk hf hm hg hS
    exact ⟨z,(sat S z).mpr hstep,fun z' h => huniq z' ((sat S z').mp h)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) ω U := by
    intro S z hS hstep
    obtain ⟨z',hz',h',huniq⟩ := step_exists_unique I Z hw hu hk hf hm hg hS
    have he := huniq z ((sat S z).mp hstep)
    exact he.symm ▸ hz'
  let o := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨H,hH,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ o o (Or.inl rfl) op maps
  refine ⟨H,hH.2,?_⟩
  intro n s β x z hn hs hsucc hnβ hnx hsz
  obtain ⟨P,hP,hStep⟩ := run s hs z hsz
  obtain ⟨s',hs',hdom,hbranch⟩ := (sat P z).mp hStep
  have hP' := hP.isSetFunctionFromTo hH.2 (o.transitive s hs)
  have he := hdom.eq Z.1 hP'.2.1
  subst s'
  rcases hbranch with ⟨he,_⟩|⟨j,hj,hsucc',x',β',hjx',hjβ',ht⟩
  · exact False.elim (he n hsucc.predecessor_mem)
  · have hnj := hsucc.predecessor_eq Z.1 (o.mem hn) hsucc'
    subst j
    have hx' := hH.2.1.2 n x' x ((hP.2 n x').mp hjx').2 hnx
    subst x'
    have hb' := hg.1.2 n β' β hjβ' hnβ
    subst β'
    exact ht

theorem twice_sub {κ F β x z : M.Domain} (h : Twice_d I κ F β x z) : M.MemberSubset z x := by
  obtain ⟨y,hxy,hyz⟩ := h
  exact fun n hn => pick_sub I hxy n (pick_sub I hyz n hn)

theorem run_decreasing (Z : M.Models ZF) {ω U κ F g H : M.Domain}
    (hw : M.IsOmega ω) (hg : M.IsSetFunctionFromTo I g ω κ)
    (hH : M.IsSetFunctionFromTo I H ω U)
    (run : ∀ n s β x z, M.mem n ω → M.mem s ω → M.SuccessorOf s n →
        M.PairMember I n β g → M.PairMember I n x H → M.PairMember I s z H →
        Twice_d I κ F β x z) :
    ∀ i j x y, M.mem j ω → M.mem i j →
      M.PairMember I i x H → M.PairMember I j y H → M.MemberSubset y x := by
  have hmono : ∀ j, M.mem j ω → MonoThrough_d I H j := by
    apply hw.induction
    · obtainₛ T, hT := ⟪j ∈ ω | MonoThrough_d(H,j)⟫ using I
      exact ⟨T,hT⟩
    · intro e he i hi
      exact False.elim (he i hi)
    · intro n hn ih s hs
      obtain ⟨s',hs',hs'ω⟩ := hw.1.2 n hn
      have he := hs.eq Z.1 hs'
      have hsω : M.mem s ω := he.symm ▸ hs'ω
      obtain ⟨β,hβ,hnβ⟩ := hg.2.2 n hn
      obtain ⟨c,hc,hnc⟩ := hH.2.2 n hn
      intro i hi x y hix hsy
      have hsub := twice_sub I (run n s β c y hn hsω hs hnβ hnc hsy)
      rcases (hs i).mp hi with hin|he
      · exact fun m hm => ih i hin x c hix hnc m (hsub m hm)
      · have hin := Z.1.eq_of_same_members i n he
        subst i
        have hxc := hH.1.2 n x c hix hnc
        subst x
        exact hsub
  exact fun i j x y hj hi hx hy => hmono j hj i hi x y hx hy

theorem succ_before (Z : M.Models ZF) {ω i j s : M.Domain} (hw : M.IsOmega ω)
    (hi : M.mem i ω) (hj : M.mem j ω) (hs : M.mem s ω)
    (hij : M.mem i j) (hsi : M.SuccessorOf s i) :
    s=j ∨ M.mem s j := by
  let o := hw.isOrdinal (ZF.modelsKP Z)
  rcases o.compare_eq_l Z.1 hs hj with he|h|h
  · exact Or.inl he
  · exact Or.inr h
  · rcases (hsi j).mp h with hji|hEq
    · exact False.elim (o.wellOrder.linear.irrefl i hi
        (o.wellOrder.linear.trans i hi j hj i hi hij hji))
    · have he := Z.1.eq_of_same_members j i hEq
      subst j
      exact False.elim (o.wellOrder.linear.irrefl i hi hij)

/-- A minimal-length base cannot admit an internal cofinal sequence of length
omega. The two successive cuts per round avoid any parity coding or choice
of a simultaneously increasing cofinal subsequence. -/
theorem no_cofinal_sequence (Z : M.Models ZF) {ω U κ F g : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (hk : M.IsOrdinal κ)
    (hf : BaseSeq_d I U κ F) (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hg : M.IsSetFunctionFromTo I g ω κ)
    (hcof : ∀ i, M.mem i κ → ∃ n, M.mem n ω ∧
      ∃ β, M.PairMember I n β g ∧ M.mem i β) : False := by
  obtain ⟨H,hH,run⟩ := double_run I Z hw hu.1 hk hf hm hg
  have mono := run_decreasing I Z hw hg hH run
  obtainₛ D, hD := ⟪m ∈ ω | FirstLayer_d(ω,κ,F,g,H,m)⟫ using I
  obtainₛ E, hE := ⟪m ∈ ω | m ∉ D⟫
  have split i c (hi : M.mem i κ) (hic : M.PairMember I i c F) :
      ¬ M.MemberSubset c D ∧ ¬ M.MemberSubset c E := by
    obtain ⟨n,hn,β,hnβ,hiβ⟩ := hcof i hi
    obtain ⟨s,hs,hsω⟩ := hw.1.2 n hn
    obtain ⟨x,hx,hnx⟩ := hH.2.2 n hn
    obtain ⟨z,hz,hsz⟩ := hH.2.2 s hsω
    obtain ⟨y,hxy,hyz⟩ := run n s β x z hn hsω hs hnβ hnx hsz
    have hy := pick_mem I hu.1 hf hx hxy
    obtain ⟨m,hmc,hmx,hmY⟩ := pick_hits I hf hxy hiβ hic
    have hmD : M.mem m D := (hD m).mpr
      ⟨hu.1.1 x hx m hmx,n,hn,s,hsω,hs,β,x,y,z,hnβ,hnx,hsz,hxy,hyz,hmx,hmY⟩
    obtain ⟨p,hpc,hpy,hpz⟩ := pick_hits I hf hyz hiβ hic
    refine ⟨?_,fun h => ((hE m).mp (h m hmc)).2 hmD⟩
    intro h
    have hpD := h p hpc
    obtain ⟨_,n',hn',s',hs'ω,hs',β',x',y',z',hn'β',hn'x',hs'z',hx'y',hy'z',hpx',hpy'⟩ := (hD p).mp hpD
    have hyx := pick_sub I hxy
    have hyx' := pick_sub I hx'y'
    have hzy' := pick_sub I hy'z'
    let o := hw.isOrdinal (ZF.modelsKP Z)
    rcases o.compare_eq_l Z.1 hn' hn with he|hlt|hgt
    · subst n'
      have hb := hg.1.2 n β' β hn'β' hnβ
      subst β'
      have hxx := hH.1.2 n x' x hn'x' hnx
      subst x'
      obtain ⟨w,_,_,huniq⟩ := pick_exists_unique I Z hu.1 hk hf hm
        (hg.output_mem_of_pairMember hnβ) hx
      have he := (huniq y' hx'y').trans (huniq y hxy).symm
      subst y'
      exact hpy' hpy
    · rcases succ_before Z hw hn' hn hs'ω hlt hs' with he|hlt'
      · subst s'
        have hz'x := hH.1.2 n z' x hs'z' hnx
        subst z'
        exact hpy' (hzy' p (hyx p hpy))
      · exact hpy' (hzy' p (mono s' n z' x hn hlt' hs'z' hnx p (hyx p hpy)))
    · rcases succ_before Z hw hn hn' hsω hgt hs with he|hlt'
      · subst n'
        have he := hH.1.2 s x' z hn'x' hsz
        subst x'
        exact hpz hpx'
      · exact hpz (mono s n' z x' hn' hlt' hsz hn'x' p hpx')
  obtainₛ P, hP := ⟪𝒫(ω)⟫
  rcases maximal_decides_d (ZF.modelsKP Z) hP hu
    (fun m hm => ((hD m).mp hm).1) hE with hDU|hEU
  · obtain ⟨i,hi,c,hc,hic,hcD⟩ := hf.2 D hDU
    exact (split i c hi hic).1 hcD
  · obtain ⟨i,hi,c,hc,hic,hcE⟩ := hf.2 E hEU
    exact (split i c hi hic).2 hcE


/- Bounding covers. We work with the real code of each member of the base,
so the proof applies to *any* model-owned injection of the base into a set,
in particular to P(omega) and to the real line under its standard ZF coding. -/
set_predicate FirstIndex_d / firstindex_m (κ F b i) in M using I :=
  ⟪i ∈ κ ∧ Formula.satisfies_orderedPairMem_iff(i,b,F) ∧
    ∀ j ∈ i, ¬ Formula.satisfies_orderedPairMem_iff(j,b,F)⟫

set_predicate CodeIndex_d / codeindex_m (κ F J r i) in M using I :=
  ⟪∃ b, Formula.satisfies_orderedPairMem_iff(b,r,J) ∧ FirstIndex_d(κ,F,b,i)⟫

set_predicate Bound_d / bound_m (κ F J A γ) in M using I :=
  ⟪γ ∈ κ ∧ ∀ r ∈ A, ∀ i, CodeIndex_d(κ,F,J,r,i) → i ∈ γ⟫

set_predicate CountedIndex_d / countedindex_m (κ F J A e n i) in M using I :=
  ⟪∃ r ∈ A, Formula.satisfies_orderedPairMem_iff(r,n,e) ∧ CodeIndex_d(κ,F,J,r,i)⟫

set_predicate IndexOrZero_d / indexorzero_m (κ F J A e zero n i) in M using I :=
  ⟪CountedIndex_d(κ,F,J,A,e,n,i) ∨ ((∀ j, ¬ CountedIndex_d(κ,F,J,A,e,n,j)) ∧ i=zero)⟫

set_predicate LeastBound_d / leastbound_m (κ F J S n γ) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(n,A,S) ∧ Bound_d(κ,F,J,A,γ) ∧
    ∀ δ ∈ γ, ¬ Bound_d(κ,F,J,A,δ)⟫

set_predicate Countable_d / countable_m (ω A) in M using I :=
  ⟪∃ e, Formula.satisfies_isInjectionFromTo_iff(e,A,ω)⟫

set_predicate Covers_d / covers_m (ω A T S) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(S,ω,T) ∧
    ∀ r ∈ A, ∃ n ∈ ω, ∃ B ∈ T, Formula.satisfies_orderedPairMem_iff(n,B,S) ∧ r ∈ B⟫

set_predicate CountableUnion_d / countableunion_m (ω A) in M using I :=
  ⟪∃ T S, Covers_d(ω,A,T,S) ∧ ∀ n ∈ ω, ∀ B, Formula.satisfies_orderedPairMem_iff(n,B,S) →
    Countable_d(ω,B)⟫

set_predicate DoubleCover_d / doublecover_m (ω A) in M using I :=
  ⟪∃ T S, Covers_d(ω,A,T,S) ∧ ∀ n ∈ ω, ∀ B, Formula.satisfies_orderedPairMem_iff(n,B,S) →
    CountableUnion_d(ω,B)⟫

theorem first_index_exists (Z : M.Models ZF) {κ F b i : M.Domain}
    (hk : M.IsOrdinal κ) (hi : M.mem i κ) (hib : M.PairMember I i b F) :
    ∃ j, FirstIndex_d I κ F b j := by
  obtainₛ A, hA := ⟪j ∈ κ | Formula.satisfies_orderedPairMem_iff(j,b,F)⟫ using I
  obtain ⟨j,hj,hmin⟩ := hk.least_eq_l Z.1 (fun r hr => ((hA r).mp hr).1)
    ⟨i,(hA i).mpr ⟨hi,hib⟩⟩
  obtain ⟨hjκ,hjb⟩ := (hA j).mp hj
  refine ⟨j,hjκ,hjb,?_⟩
  intro r hr hrb
  have hrκ := hk.transitive j hjκ r hr
  rcases hmin r ((hA r).mpr ⟨hrκ,hrb⟩) with he|hgt
  · subst r
    exact hk.wellOrder.linear.irrefl j hjκ hr
  · exact hk.wellOrder.linear.irrefl j hjκ
      (hk.wellOrder.linear.trans j hjκ r hrκ j hjκ hgt hr)

theorem first_index_unique (Z : M.Models ZF) {κ F b i j : M.Domain}
    (hk : M.IsOrdinal κ) (hi : FirstIndex_d I κ F b i)
    (hj : FirstIndex_d I κ F b j) : i=j := by
  rcases hk.compare_eq_l Z.1 hi.1 hj.1 with he|hij|hji
  · exact he
  · exact False.elim (hj.2.2 i hij hi.2.1)
  · exact False.elim (hi.2.2 j hji hj.2.1)

theorem code_index_unique (Z : M.Models ZF) {κ F J r i j : M.Domain}
    (hk : M.IsOrdinal κ) (hJ : M.IsSetInjective I J)
    (hi : CodeIndex_d I κ F J r i) (hj : CodeIndex_d I κ F J r j) : i=j := by
  obtain ⟨b,hbr,hbi⟩ := hi
  obtain ⟨c,hcr,hcj⟩ := hj
  have he := hJ b c r hbr hcr
  subst c
  exact first_index_unique I Z hk hbi hcj

theorem counted_index_unique (Z : M.Models ZF) {κ F J A e n i j : M.Domain}
    (hk : M.IsOrdinal κ) (hJ : M.IsSetInjective I J)
    (he : M.IsSetInjective I e) (hi : CountedIndex_d I κ F J A e n i)
    (hj : CountedIndex_d I κ F J A e n j) : i=j := by
  obtain ⟨r,hr,hrn,hri⟩ := hi
  obtain ⟨s,hs,hsn,hsj⟩ := hj
  have heq := he r s n hrn hsn
  subst s
  exact code_index_unique I Z hk hJ hri hsj

theorem sequence_bounded (Z : M.Models ZF) {ω U κ F g : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (free : Free_d ω U)
    (hk : M.IsOrdinal κ) (hf : BaseSeq_d I U κ F)
    (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hg : M.IsSetFunctionFromTo I g ω κ) :
    ∃ γ, M.mem γ κ ∧ ∀ n i, M.PairMember I n i g → M.mem i γ := by
  have h : ∃ β, M.mem β κ ∧ ∀ n, M.mem n ω → ∀ i, M.PairMember I n i g → ¬ M.mem β i := by
    apply Classical.byContradiction
    intro hn
    apply no_cofinal_sequence I Z hw hu hk hf hm hg
    intro β hβ
    apply Classical.byContradiction
    intro hno
    exact hn ⟨β,hβ,fun n hn i hni hβi => hno ⟨n,hn,i,hni,hβi⟩⟩
  obtain ⟨β,hβ,hbound⟩ := h
  obtain ⟨γ,hγ,hβγ⟩ := no_last I Z hu free hk hf hm β hβ
  refine ⟨γ,hγ,?_⟩
  intro n i hni
  have hi := hg.output_mem_of_pairMember hni
  have hn := hg.input_mem_of_pairMember hni
  rcases hk.compare_eq_l Z.1 hi hβ with he|h|h
  · exact he.symm ▸ hβγ
  · exact (hk.mem hγ).transitive β hβγ i h
  · exact False.elim (hbound n hn i hni h)

theorem countable_bounded (Z : M.Models ZF) {ω U κ F J R A : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (free : Free_d ω U)
    (hk : M.IsOrdinal κ) (hf : BaseSeq_d I U κ F)
    (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hJ : M.IsSetInjectionFromTo I J U R) (hA : Countable_d I ω A) :
    ∃ γ, Bound_d I κ F J A γ := by
  obtain ⟨e,he⟩ := hA
  obtainₛ zero, hz := ⟪∅[M]⟫
  have hzκ : M.mem zero κ := hk.empty_mem_of_nonempty (ZF.modelsKP Z)
    (nonempty_length I hu.1 hf) hz
  obtainₛ (point) g, hg, hgr := ⟪n ∈ ω ↦ i ∈ κ | IndexOrZero_d(κ,F,J,A,e,zero,n,i)⟫ using I
  case value =>
    intro n hn
    by_cases h : ∃ i, CountedIndex_d I κ F J A e n i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨r,hr,hrn,b,hbr,hbi⟩ := hi
      refine ⟨i,hbi.1,Or.inl ⟨r,hr,hrn,b,hbr,hbi⟩,?_⟩
      intro j hj
      rcases hj with hj|⟨hno,_⟩
      · exact counted_index_unique I Z hk hJ.2 he.2 ⟨r,hr,hrn,b,hbr,hbi⟩ hj
      · exact False.elim (hno i ⟨r,hr,hrn,b,hbr,hbi⟩)
    · refine ⟨zero,hzκ,Or.inr ⟨fun j hj => h ⟨j,hj⟩,fun _ => Iff.rfl⟩,?_⟩
      intro j hj
      rcases hj with hj|⟨_,heq⟩
      · exact False.elim (h ⟨j,hj⟩)
      · exact Z.1.eq_of_same_members zero j (fun x => (heq x).symm)
  obtain ⟨γ,hγ,hbound⟩ := sequence_bounded I Z hw hu free hk hf hm hg
  refine ⟨γ,hγ,?_⟩
  intro r hr i hri
  obtain ⟨n,hn,hrn⟩ := he.1.2.2 r hr
  exact hbound n i ((hgr n i).mpr ⟨hn,Or.inl ⟨r,hr,hrn,hri⟩⟩)

theorem cover_bounded (Z : M.Models ZF) {ω U κ F J R A T S : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (free : Free_d ω U)
    (hk : M.IsOrdinal κ) (hf : BaseSeq_d I U κ F)
    (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (_hJ : M.IsSetInjectionFromTo I J U R) (hc : Covers_d I ω A T S)
    (hparts : ∀ n B, M.mem n ω → M.PairMember I n B S → ∃ γ, Bound_d I κ F J B γ) :
    ∃ γ, Bound_d I κ F J A γ := by
  obtainₛ (point) g, hg, hgr := ⟪n ∈ ω ↦ γ ∈ κ | LeastBound_d(κ,F,J,S,n,γ)⟫ using I
  case value =>
    intro n hn
    obtain ⟨B,hB,hnB⟩ := hc.1.2.2 n hn
    obtain ⟨γ,hγ⟩ := hparts n B hn hnB
    obtainₛ D, hD := ⟪δ ∈ κ | Bound_d(κ,F,J,B,δ)⟫ using I
    obtain ⟨δ,hδ,hmin⟩ := hk.least_eq_l Z.1 (fun i hi => ((hD i).mp hi).1)
      ⟨γ,(hD γ).mpr ⟨hγ.1,hγ⟩⟩
    obtain ⟨hδκ,hδB⟩ := (hD δ).mp hδ
    have hleast i (hi : M.mem i δ) : ¬ Bound_d I κ F J B i := by
      intro hb
      have hiκ := hk.transitive δ hδκ i hi
      rcases hmin i ((hD i).mpr ⟨hiκ,hb⟩) with he|hgt
      · subst i
        exact hk.wellOrder.linear.irrefl δ hδκ hi
      · exact hk.wellOrder.linear.irrefl δ hδκ
          (hk.wellOrder.linear.trans δ hδκ i hiκ δ hδκ hgt hi)
    refine ⟨δ,hδκ,⟨B,hnB,hδB,hleast⟩,?_⟩
    rintro δ' ⟨C,hnC,hδ'C,hmin'⟩
    have he := hc.1.1.2 n C B hnC hnB
    subst C
    rcases hk.compare_eq_l Z.1 hδκ hδ'C.1 with he|h|h
    · exact he
    · exact False.elim (hmin' δ h hδB)
    · exact False.elim (hleast δ' h hδ'C)
  obtain ⟨γ,hγ,hbound⟩ := sequence_bounded I Z hw hu free hk hf hm hg
  refine ⟨γ,hγ,?_⟩
  intro r hr i hri
  obtain ⟨n,hn,B,hB,hnB,hrB⟩ := hc.2 r hr
  obtain ⟨δ,hδ,hnδ⟩ := hg.2.2 n hn
  obtain ⟨C,hnC,hδC,_⟩ := ((hgr n δ).mp hnδ).2
  have he := hc.1.1.2 n C B hnC hnB
  subst C
  exact (hk.mem hγ).transitive δ (hbound n δ hnδ) i (hδC.2 r hrB i hri)

theorem countable_union_bounded (Z : M.Models ZF) {ω U κ F J R A : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (free : Free_d ω U)
    (hk : M.IsOrdinal κ) (hf : BaseSeq_d I U κ F)
    (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hJ : M.IsSetInjectionFromTo I J U R) (hA : CountableUnion_d I ω A) :
    ∃ γ, Bound_d I κ F J A γ := by
  obtain ⟨T,S,hc,hparts⟩ := hA
  exact cover_bounded I Z hw hu free hk hf hm hJ hc
    (fun n B hn h => countable_bounded I Z hw hu free hk hf hm hJ (hparts n hn B h))

theorem double_cover_bounded (Z : M.Models ZF) {ω U κ F J R A : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (free : Free_d ω U)
    (hk : M.IsOrdinal κ) (hf : BaseSeq_d I U κ F)
    (hm : ∀ β, M.mem β κ → ¬ BaseLen_d I U β)
    (hJ : M.IsSetInjectionFromTo I J U R) (hA : DoubleCover_d I ω A) :
    ∃ γ, Bound_d I κ F J A γ := by
  obtain ⟨T,S,hc,hparts⟩ := hA
  exact cover_bounded I Z hw hu free hk hf hm hJ hc
    (fun n B hn h => countable_union_bounded I Z hw hu free hk hf hm hJ (hparts n hn B h))

/-- Generalized original theorem: a set containing an injective copy of all
members of a free ultrafilter with a well-orderable base cannot have a
two-fold countable cover. The injection is a genuine internal set graph. -/
theorem no_double_cover (Z : M.Models ZF) {ω U α F J R : M.Domain}
    (hw : M.IsOmega ω) (hu : Maximal_d ω U) (free : Free_d ω U)
    (hα : M.IsOrdinal α) (hF : BaseSeq_d I U α F)
    (hJ : M.IsSetInjectionFromTo I J U R) :
    ¬ DoubleCover_d I ω R := by
  intro hR
  obtain ⟨κ,f,hk,hf,hm⟩ := least_base I Z hα hF
  obtain ⟨γ,hγ,hbound⟩ := double_cover_bounded I Z hw hu free hk hf hm hJ hR
  obtain ⟨g,hg⟩ := ZF.exists_restriction Z I f γ
  have hgF := hg.isSetFunctionFromTo hf.1 (hk.transitive γ hγ)
  apply hm γ hγ
  refine ⟨g,hgF,?_⟩
  intro A hA
  obtain ⟨i,hi,b,hb,hib,hbA⟩ := hf.2 A hA
  obtain ⟨j,hjb⟩ := first_index_exists I Z hk hi hib
  obtain ⟨r,hr,hbr⟩ := hJ.1.2.2 b hb
  have hj := hbound r hr j ⟨b,hbr,hjb⟩
  exact ⟨j,hj,b,hb,(hg.2 j b).mpr ⟨hj,hjb.2.1⟩,hbA⟩

set_predicate WobBase_d / wobbase_m (U B α F) in M using I :=
  ⟪B ⊆ U ∧ (∀ A ∈ U, ∃ b ∈ B, b ⊆ A) ∧ Formula.satisfies_isOrdinal_iff(α) ∧
    Formula.satisfies_isBijectionFromTo_iff(F,α,B)⟫

theorem base_from_wob {U B α F : M.Domain} (hw : WobBase_d I U B α F) :
    M.IsOrdinal α ∧ BaseSeq_d I U α F := by
  obtain ⟨hBU,hbase,hα,hbij⟩ := hw
  have hfn : M.IsSetFunctionFromTo I F α U := ⟨hbij.1.1.1,hbij.1.1.2.1,
    fun i hi => by
      obtain ⟨b,hb,hib⟩ := hbij.1.1.2.2 i hi
      exact ⟨b,hBU b hb,hib⟩⟩
  refine ⟨hα,hfn,?_⟩
  intro A hA
  obtain ⟨b,hb,hbA⟩ := hbase A hA
  obtain ⟨i,hi,hib⟩ := hbij.2 b hb
  exact ⟨i,hi,b,hBU b hb,hib,hbA⟩

/-- Remark 5.10, first question, in any model of ZF. A "real code space"
is the internal P(omega); arbitrary other real representations are allowed
by the previous theorem. -/
theorem Tachtsis_Remark_5_10 (Z : M.Models ZF) {ω U B α F P : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsPowerSetOf P ω)
    (hu : Maximal_d ω U) (free : Free_d ω U)
    (hbase : WobBase_d I U B α F) :
    ¬ DoubleCover_d I ω P := by
  have hUP : M.MemberSubset U P := fun A hA => (hp A).mpr (hu.1.1 A hA)
  obtainₛ (point) J, hJ, hread := ⟪A ∈ U ↦ B ∈ P | A=B⟫ using I
  case bound =>
    intro A B hA he
    exact he ▸ hUP A hA
  have hj : M.IsSetInjective I J := by
    intro A B C hAC hBC
    exact ((hread A C).mp hAC).2.trans ((hread B C).mp hBC).2.symm
  exact no_double_cover I Z hw hu free (base_from_wob I hbase).1 (base_from_wob I hbase).2 ⟨hJ,hj⟩


/-- Any usual real representation admitting the internal injection of P(omega)
inherits the exact conclusion, not just the chosen binary-real representation. -/
theorem Tachtsis_Remark_5_10_real_representation (Z : M.Models ZF)
    {ω U B α F P R e : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsPowerSetOf P ω)
    (hu : Maximal_d ω U) (free : Free_d ω U)
    (hbase : WobBase_d I U B α F)
    (he : M.IsSetInjectionFromTo I e P R) :
    ¬ DoubleCover_d I ω R := by
  have hUP : M.MemberSubset U P := fun A hA => (hp A).mpr (hu.1.1 A hA)
  obtain ⟨J,hJ⟩ := ZF.exists_restriction Z I e U
  have hJ' := hJ.isSetFunctionFromTo he.1 hUP
  have hinj : M.IsSetInjective I J := by
    intro A B x hAx hBx
    exact he.2 A B x ((hJ.2 A x).mp hAx).2 ((hJ.2 B x).mp hBx).2
  exact no_double_cover I Z hw hu free (base_from_wob I hbase).1 (base_from_wob I hbase).2 ⟨hJ',hinj⟩

/-- In any ZF model with the double cover of P(omega), the precise
well-orderably based free ultrafilter statement fails. Miller's Appendix,
Theorem 9.2 supplies this cover in his model; no new forcing construction
or assumption of AC is needed by this implication. -/
theorem Miller_model_consequence (Z : M.Models ZF) {ω P : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsPowerSetOf P ω) (hc : DoubleCover_d I ω P) :
    ¬ ∃ U B α F, Maximal_d ω U ∧ Free_d ω U ∧ WobBase_d I U B α F := by
  rintro ⟨U,B,α,F,hu,hfree,hbase⟩
  exact Tachtsis_Remark_5_10 I Z hw hp hu hfree hbase hc

/-- The family formulation allows an empty or finite countable family. It does
not assume a simultaneous choice of enumerations of the inner families. -/
set_predicate FamilyCover_d / familycover_m (ω A T) in M using I :=
  ⟪Countable_d(ω,T) ∧ ∀ r ∈ A, ∃ B ∈ T, r ∈ B⟫

set_predicate FamilyUnion_d / familyunion_m (ω A) in M using I :=
  ⟪∃ T, FamilyCover_d(ω,A,T) ∧ ∀ B ∈ T, Countable_d(ω,B)⟫

set_predicate FamilyDouble_d / familydouble_m (ω A) in M using I :=
  ⟪∃ T, FamilyCover_d(ω,A,T) ∧ ∀ B ∈ T, FamilyUnion_d(ω,B)⟫

theorem empty_countable (Z : M.Models ZF) {ω o : M.Domain}
    (ho : ∀ x, ¬ M.mem x o) : Countable_d I ω o := by
  obtainₛ (point) e, he, hr := ⟪x ∈ o ↦ n ∈ ω | x=n⟫ using I
  case bound =>
    intro x n hx _
    exact False.elim (ho x hx)
  refine ⟨e,he,?_⟩
  intro x y n hxn _
  exact False.elim (ho x ((hr x n).mp hxn).1)

theorem family_to_sequence (Z : M.Models ZF) {ω A T : M.Domain}
    (hc : FamilyCover_d I ω A T) :
    ∃ T' S o, (∀ x, ¬ M.mem x o) ∧ Covers_d I ω A T' S ∧
      (∀ B, M.mem B T' → M.mem B T ∨ B=o) := by
  obtain ⟨e,he⟩ := hc.1
  obtainₛ o,ho := ⟪∅[M]⟫
  obtain ⟨T',hT'⟩ := KP.exists_insert (ZF.modelsKP Z) T o
  obtain ⟨S,hS,hret⟩ := ZF.injection_retract_l I Z he
    (fun x hx => (hT' x).mpr (Or.inl hx)) ((hT' o).mpr (Or.inr rfl))
  refine ⟨T',S,o,ho,⟨hS,?_⟩,fun B hB => (hT' B).mp hB⟩
  intro r hr
  obtain ⟨B,hB,hrB⟩ := hc.2 r hr
  obtain ⟨n,hn,hBn⟩ := he.1.2.2 B hB
  exact ⟨n,hn,B,(hT' B).mpr (Or.inl hB),hret B n hBn,hrB⟩

theorem family_union_to_sequence (Z : M.Models ZF) {ω A : M.Domain}
    (hc : FamilyUnion_d I ω A) : CountableUnion_d I ω A := by
  obtain ⟨T,hT,hparts⟩ := hc
  obtain ⟨T',S,o,ho,hc,hrest⟩ := family_to_sequence I Z hT
  refine ⟨T',S,hc,?_⟩
  intro n _ B hnB
  rcases hrest B (hc.1.output_mem_of_pairMember hnB) with hB|he
  · exact hparts B hB
  · subst B
    exact empty_countable I Z ho

theorem family_double_to_sequence (Z : M.Models ZF) {ω A : M.Domain}
    (hc : FamilyDouble_d I ω A) : DoubleCover_d I ω A := by
  obtain ⟨T,hT,hparts⟩ := hc
  obtain ⟨T',S,o,ho,hc,hrest⟩ := family_to_sequence I Z hT
  refine ⟨T',S,hc,?_⟩
  intro n _ B hnB
  apply family_union_to_sequence I Z
  rcases hrest B (hc.1.output_mem_of_pairMember hnB) with hB|he
  · exact hparts B hB
  · subst B
    exact ⟨o,⟨empty_countable I Z ho,fun r hr => False.elim (ho r hr)⟩,
      fun b hb => False.elim (ho b hb)⟩

/-- First question of Remark 5.10 in its countable-family formulation. -/
theorem Tachtsis_Remark_5_10_family (Z : M.Models ZF) {ω U B α F P : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsPowerSetOf P ω)
    (hu : Maximal_d ω U) (free : Free_d ω U)
    (hbase : WobBase_d I U B α F) :
    ¬ FamilyDouble_d I ω P :=
  fun hc => Tachtsis_Remark_5_10 I Z hw hp hu free hbase (family_double_to_sequence I Z hc)

/-- The same family statement for any internal real representation into which
the genuine internal powerset of omega injects. -/
theorem Tachtsis_Remark_5_10_real_family (Z : M.Models ZF)
    {ω U B α F P R e : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsPowerSetOf P ω)
    (hu : Maximal_d ω U) (free : Free_d ω U)
    (hbase : WobBase_d I U B α F) (he : M.IsSetInjectionFromTo I e P R) :
    ¬ FamilyDouble_d I ω R :=
  fun hc => Tachtsis_Remark_5_10_real_representation I Z hw hp hu free hbase he
    (family_double_to_sequence I Z hc)

/-- Second question of Remark 5.10, conditional only on the already published
Miller double cover in his ZF model. -/
theorem Miller_model_family_consequence (Z : M.Models ZF) {ω P : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsPowerSetOf P ω) (hc : FamilyDouble_d I ω P) :
    ¬ ∃ U B α F, Maximal_d ω U ∧ Free_d ω U ∧ WobBase_d I U B α F :=
  Miller_model_consequence I Z hw hp (family_double_to_sequence I Z hc)

#print axioms empty_countable
#print axioms family_double_to_sequence
#print axioms Tachtsis_Remark_5_10_family
#print axioms Tachtsis_Remark_5_10_real_family
#print axioms Miller_model_family_consequence
#print axioms double_run
#print axioms no_cofinal_sequence
#print axioms sequence_bounded
#print axioms double_cover_bounded
#print axioms no_double_cover
#print axioms Tachtsis_Remark_5_10
#print axioms Tachtsis_Remark_5_10_real_representation
#print axioms Miller_model_consequence


end Tachtsis
