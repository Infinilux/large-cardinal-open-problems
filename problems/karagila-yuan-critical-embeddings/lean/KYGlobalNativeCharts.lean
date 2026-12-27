import KYGlobalMeasureAlignment

/-! Pure global charts tied to the native W-coded quotient data.
No separate choice of an ambient family or external generic occurs. -/
namespace KYGroundModel.GlobalNativeCharts

open KYForcingNames
open UniformSupportChoice.ActualNameBridge
open GroundDischarge GroundHS GroundOrbit GroundRank
  CriticalSentenceParts UltrapowerSentence UltrapowerChoiceSentence GlobalUltrapowerSentence
  GlobalChartComparison GlobalChartFormation GlobalMeasureChoice GlobalMeasureAlignment
  KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u v

variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}

local notation "X" => (Set.ofPred (InW V (acceptable H) F))
local notation "W₀" => WType V (acceptable H) F
local notation "W" => groundData O

abbrev carrier (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) :=
  BoundedUltrapower.zfSets (Set.ofPred (InW V (acceptable H) F))
    (BoundedUltrapower.actual_tr (V:=V) (H:=H) (F:=F))

local notation "S" => carrier V H F
variable (M : GroundModelZF (carrier V H F))
variable (K U : WType V (acceptable H) F)
variable (indexExact : ∀ z : ZFSet.{u}, z∈K.val ↔ ∃ i : I, idx i=z)

def asIFun (f : Representative S K) : IFun W :=
  BoundedUltrapower.decode_bounded (O:=O) K (Classical.choose f.property) f.val indexExact
    (graphFunction_iff_isFunc.mp (Classical.choose_spec f.property))

theorem asIFun_spec (f : Representative S K) (i : I) (x : W₀) :
    ZFSet.pair (idx i) x.val∈f.val.val ↔ x=(asIFun (O:=O) K indexExact f).val i :=
  BoundedUltrapower.decode_bounded_spec K (Classical.choose f.property) f.val indexExact
    (graphFunction_iff_isFunc.mp (Classical.choose_spec f.property)) i x

theorem asIFun_lands (f : Representative S K) (t : W₀)
    (hf : GraphFunction f.val.val K.val t.val) (i : I) :
    ((asIFun (O:=O) K indexExact f).val i).val∈t.val := by
  have hp := (asIFun_spec (O:=O) K indexExact f i _).mpr rfl
  exact (ZFSet.pair_mem_prod.mp ((graphFunction_iff_isFunc.mp hf).1 hp)).2

include M in
theorem bounded_rep_of_IFun (t : W₀) (f : IFun W) (hf : ∀ i, (f.val i).val∈t.val) :
    ∃ r : Representative S K,
      GraphFunction r.val.val K.val t.val ∧ asIFun (O:=O) K indexExact r=f := by
  let prod : W₀ := ⟨ZFSet.prod K.val t.val,prod_ground S M K.property t.property⟩
  obtain ⟨r,hr,hg⟩ := BoundedUltrapower.exact_bounded_graph (O:=O) (BoundedUltrapower.sep_of_zf M)
    K t prod rfl indexExact f hf
  let r' : Representative S K := ⟨r,⟨t,graphFunction_iff_isFunc.mpr hr⟩⟩
  refine ⟨r',graphFunction_iff_isFunc.mpr hr,?_⟩
  apply Subtype.ext
  funext i
  exact ((asIFun_spec (O:=O) K indexExact r' i (f.val i)).mp ((hg _).mpr ⟨i,rfl⟩)).symm

include M in
theorem asIFun_surjective : Function.Surjective (asIFun (O:=O) K indexExact) := by
  intro f
  obtain ⟨raw,hraw⟩ := f.property
  obtain ⟨t,ht⟩ := exists_least_ground_transitive S M raw
  have hb (i : I) : (f.val i).val∈t.val := by
    apply pair_right_in_transCover S ht.2.1 ht.1 (i:=idx i)
    have hr := congrFun (congrFun hraw i) (f.val i)
    exact hr ▸ rfl
  obtain ⟨r,_,he⟩ := bounded_rep_of_IFun M K indexExact t f hb
  exact ⟨r,he⟩

section Lineage

variable (C : BaseClosure (groundData O) (fun a b : WType V (acceptable H) F => a.val∈b.val))
variable (U' : InternalU (groundData O))
variable (same : ∀ a : WType V (acceptable H) F, a.val∈U.val ↔ U'.Large (fun i => idx i∈a.val) ∧ a.val⊆K.val)
variable (c : InternalUltrapower C U' → ZFSet.{u})
variable (ci : Function.Injective c)
variable (cm : ∀ x y, c x∈c y ↔ ultraMem C U' x y)
variable (ct : ∀ (y : InternalUltrapower C U') (z : ZFSet.{u}), z∈c y → ∃ x, c x=z)

include M same ci in
theorem ambient_eq (f g : Representative S K) :
    LargeComparison S false K U f.val g.val ↔
      c (classOf C U' (asIFun (O:=O) K indexExact f)) =
        c (classOf C U' (asIFun (O:=O) K indexExact g)) := by
  have he := large_iff_index S M idx indexExact U' same false
    (asIFun (O:=O) K indexExact f).val (asIFun (O:=O) K indexExact g).val
    (asIFun_spec (O:=O) K indexExact f) (asIFun_spec (O:=O) K indexExact g)
  refine he.trans ?_
  exact ⟨fun h => congrArg c (Quotient.sound h),fun h => Quotient.exact (ci h)⟩

include M same cm in
theorem ambient_mem (f g : Representative S K) :
    LargeComparison S true K U f.val g.val ↔
      c (classOf C U' (asIFun (O:=O) K indexExact f))∈
        c (classOf C U' (asIFun (O:=O) K indexExact g)) := by
  rw [cm]
  exact large_iff_index S M idx indexExact U' same true
    (asIFun (O:=O) K indexExact f).val (asIFun (O:=O) K indexExact g).val
    (asIFun_spec (O:=O) K indexExact f) (asIFun_spec (O:=O) K indexExact g)

include M cm ct in
theorem ambient_predecessor_bound (hK : ∃ i : I, idx i∈K.val) (t : W₀)
    (ht : t.val.IsTransitive) (g : Representative S K) (hg : GraphFunction g.val.val K.val t.val)
    (z : ZFSet.{u}) (hz : z∈c (classOf C U' (asIFun (O:=O) K indexExact g))) :
    ∃ f : Representative S K, GraphFunction f.val.val K.val t.val ∧
      c (classOf C U' (asIFun (O:=O) K indexExact f))=z := by
  obtain ⟨q,hq⟩ := ct (classOf C U' (asIFun (O:=O) K indexExact g)) z hz
  obtain ⟨i,_⟩ := hK
  let g' := asIFun (O:=O) K indexExact g
  have h₀ : WMem (g'.val i) t := asIFun_lands (O:=O) K indexExact g t hg i
  have hs : BoundedUltrapower.InSlice C U' t (classOf C U' g') :=
    ⟨g',rfl,asIFun_lands (O:=O) K indexExact g t hg⟩
  have hd := BoundedUltrapower.inSlice_downwards (O:=O)
    (BoundedUltrapower.pairs_of_zf
      (BoundedUltrapower.actual_tr (V:=V) (H:=H) (F:=F)) M)
    (BoundedUltrapower.sep_of_zf M) C U' t (g'.val i) h₀ ht hs
    ((cm q (classOf C U' g')).mp (hq.symm ▸ hz))
  obtain ⟨f,hf,hb⟩ := hd
  obtain ⟨r,hr,he⟩ := bounded_rep_of_IFun M K indexExact t f hb
  exact ⟨r,hr,(congrArg (fun x : IFun W => c (classOf C U' x)) he).trans
    ((congrArg c hf).trans hq)⟩

def ambientValues (hK : ∃ i : I, idx i∈K.val) : AmbientValues S K U where
  value f := c (classOf C U' (asIFun (O:=O) K indexExact f))
  equality := ambient_eq M K U indexExact C U' same c ci
  membership := ambient_mem M K U indexExact C U' same c cm
  predecessor_bound := ambient_predecessor_bound M K indexExact C U' c cm ct hK

#print axioms KYGroundModel.GlobalNativeCharts.ambientValues


include indexExact same in
theorem whole_measure : K.val∈U.val := by
  have he : (fun i => idx i∈K.val) = fun _ => True := by
    funext i
    exact propext ⟨fun _ => True.intro,fun _ => (indexExact _).mpr ⟨i,rfl⟩⟩
  exact (same K).mpr ⟨he.symm ▸ U'.whole,fun _ h => h⟩

include M indexExact same in
theorem properUltrafilter_of_native : ProperUltrafilterOn S K U := by
  refine ⟨⟨whole_measure K U indexExact U' same,?_⟩,?_,?_,?_⟩
  · intro a ha
    obtain ⟨h,sub⟩ := (same a).mp ha
    exact ⟨sub,fun he => U'.proper (by simpa only [he,ZFSet.notMem_empty] using h)⟩
  · intro a ha b hsub
    obtain ⟨hl,_⟩ := (same a).mp ha
    exact (same b).mpr ⟨U'.upwards ⟨a,rfl⟩ ⟨b,rfl⟩ (fun _ h => hsub.2 h) hl,hsub.1⟩
  · intro a ha b hb
    obtain ⟨hA,sA⟩ := (same a).mp ha
    obtain ⟨hB,_⟩ := (same b).mp hb
    let test (z : ZFSet.{u}) := z∈b.val
    have hHg := sep_ground_of_definable S M a.property (R:=test)
      ⟨1,.mem 0 1,fun _ => b,fun _ _ => Iff.rfl⟩
    let s : W₀ := ⟨_,hHg⟩
    have spec (z : ZFSet.{u}) : z∈s.val ↔ z∈a.val ∧ z∈b.val := ZFSet.mem_sep
    have hTrace : (fun i => idx i∈s.val) = fun i => idx i∈a.val ∧ idx i∈b.val :=
      funext (fun i => propext (spec (idx i)))
    refine ⟨s,(same s).mpr ⟨hTrace.symm ▸ U'.intersection ⟨a,rfl⟩ ⟨b,rfl⟩ hA hB,
      fun _ h => sA ((spec _).mp h).1⟩,fun i => ?_⟩
    exact (spec i.val).trans ⟨fun h => ⟨sA h.1,h⟩,fun h => h.2⟩
  · intro a ha
    by_cases hA : a.val∈U.val
    · exact .inl hA
    · have hn : ¬ U'.Large (fun i => idx i∈a.val) := fun h => hA ((same a).mpr ⟨h,ha⟩)
      let test (z : ZFSet.{u}) := z∉a.val
      have hHg := sep_ground_of_definable S M K.property (R:=test)
        ⟨1,.not (.mem 0 1),fun _ => a,fun _ _ => Iff.rfl⟩
      let s : W₀ := ⟨_,hHg⟩
      have spec (z : ZFSet.{u}) : z∈s.val ↔ z∈K.val ∧ z∉a.val := ZFSet.mem_sep
      have hTrace : (fun i => idx i∈s.val) = fun i => idx i∉a.val :=
        funext (fun i => propext ((spec (idx i)).trans
          (and_iff_right ((indexExact _).mpr ⟨i,rfl⟩))))
      exact .inr ⟨s,(same s).mpr ⟨hTrace.symm ▸ (U'.complement ⟨a,rfl⟩).mpr hn,
        fun _ h => ((spec _).mp h).1⟩,fun i => spec i.val⟩

include indexExact same in
theorem nonempty_index : ∃ i : I, idx i∈K.val := by
  have he : K.val≠∅ := fun h => U'.proper
    (by simpa only [h,ZFSet.notMem_empty] using ((same K).mp (whole_measure K U indexExact U' same)).1)
  obtain ⟨z,hz⟩ := Classical.not_forall.mp (fun hh => he ((ZFSet.eq_empty _).mpr hh))
  have hz' := Classical.not_not.mp hz
  obtain ⟨i,rfl⟩ := (indexExact _).mp hz'
  exact ⟨i,hz'⟩

def nativeAmbient : AmbientValues S K U :=
  ambientValues M K U indexExact C U' same c ci cm ct (nonempty_index K U indexExact U' same)

include M indexExact same ci cm ct in
theorem certificates_of_native : GlobalCertificates S K U :=
  certificates_of_ambient S M (nativeAmbient M K U indexExact C U' same c ci cm ct)
    (properUltrafilter_of_native M K U indexExact U' same)

include M indexExact same ci cm ct in
theorem relationalChoice_of_native : RelationalChoice S K U :=
  relationalChoice_of_transitive_collapse S M
    (nativeAmbient M K U indexExact C U' same c ci cm ct)
    (properUltrafilter_of_native M K U indexExact U' same)

include M indexExact same ci cm ct in
theorem globalCarrier_eq_nativeRange : globalCarrier S K U=Set.range c := by
  let A := nativeAmbient M K U indexExact C U' same c ci cm ct
  let h := certificates_of_native M K U indexExact C U' same c ci cm ct
  ext z
  constructor
  · rintro ⟨y,hy,hr⟩
    obtain ⟨f,hf⟩ := (range_iff_value S h.ultrafilter.proper.1).mp hr
    let ff : Representative S K := ⟨f,value_owned S hf⟩
    obtain ⟨t,B,Q,R,F,T,hC,he⟩ := hf
    have heq : y.val=A.value ff := chart_value_exact S M A h.ultrafilter.proper.1 (f:=ff) hC he
    exact ⟨classOf C U' (asIFun (O:=O) K indexExact ff),heq.symm.trans hy⟩
  · rintro ⟨q,rfl⟩
    induction q using Quotient.inductionOn with
    | h f =>
      obtain ⟨ff,hef⟩ := asIFun_surjective (O:=O) M K indexExact f
      obtain ⟨y,hy⟩ := value_exists S M h.ultrafilter.proper.1 h.charts ff.property
      have hr := value_in_range S hy
      obtain ⟨t,B,Q,R,F,T,hC,he⟩ := hy
      have hEq := chart_value_exact S M A h.ultrafilter.proper.1 (f:=ff) hC he
      change y.val=c (classOf C U' (asIFun (O:=O) K indexExact ff)) at hEq
      rw [hef] at hEq
      exact ⟨y,hEq,hr⟩

include M indexExact same ci cm ct in
theorem nativeDiagonal_iff (a y : W₀) :
    GlobalDiagonal S K U a y ↔ y.val=c (classOf C U' (IFun.constant W a)) := by
  let A := nativeAmbient M K U indexExact C U' same c ci cm ct
  let h := certificates_of_native M K U indexExact C U' same c ci cm ct
  have const_eq (f : Representative S K) (hf : IsConstant S K a f.val) :
      asIFun (O:=O) K indexExact f=IFun.constant W a := by
    apply Subtype.ext
    funext i
    have hi := (indexExact _).mpr ⟨i,rfl⟩
    exact ((asIFun_spec (O:=O) K indexExact f i a).mp
      (hf ⟨idx i,(carrier V H F).transitive hi K.property⟩ hi)).symm
  have diag_sound {b : W₀} (hb : GlobalDiagonal S K U a b) :
      b.val=c (classOf C U' (IFun.constant W a)) := by
    obtain ⟨f,hf,hb⟩ := hb
    let f' : Representative S K := ⟨f,value_owned S hb⟩
    obtain ⟨t,B,Q,R,F,T,hC,hv⟩ := hb
    have hEq := chart_value_exact S M A h.ultrafilter.proper.1 (f:=f') hC hv
    change b.val=c (classOf C U' (asIFun (O:=O) K indexExact f')) at hEq
    rwa [const_eq f' hf] at hEq
  refine ⟨diag_sound,fun hy => ?_⟩
  obtain ⟨y',hy',_⟩ := exists_unique_diagonal S M h a
  have he : y'=y := Subtype.ext ((diag_sound hy').trans hy.symm)
  exact he ▸ hy'

#print axioms KYGroundModel.GlobalNativeCharts.globalCarrier_eq_nativeRange
#print axioms KYGroundModel.GlobalNativeCharts.nativeDiagonal_iff

end Lineage
end
end KYGroundModel.GlobalNativeCharts
