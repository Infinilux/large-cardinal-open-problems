import KYGlobalNativeCharts

/-! Reconstruct the typed internal ultrafilter and Łoś choice input
from the pure membership candidate, on any exact index presentation. -/
namespace KYGroundModel.GlobalTypedMeasure
open KYForcingNames UniformSupportChoice.ActualNameBridge
open GroundDischarge GroundHS CriticalSentenceParts UltrapowerChoiceSentence
  GlobalUltrapowerSentence GlobalNativeCharts KaragilaYuan.InternalLos
open scoped Classical
noncomputable section
universe u v
variable {P I : Type u} {G : Type v} [Group G] [MulAction G P]
variable {V : GroundArena P} {H : ℕ → Subgroup G} {F : Set P}
variable {idx : I → ZFSet.{u}} {O : WCodeOperations V H F idx}
local notation "X" => WType V (acceptable H) F
local notation "W" => groundData O
local notation "S" => carrier V H F
variable (M : GroundModelZF (carrier V H F))
variable (K U : WType V (acceptable H) F)
variable (indexExact : ∀ z : ZFSet.{u}, z∈K.val ↔ ∃ i : I, idx i=z)

def Large (U : WType V (acceptable H) F) (P : I → Prop) : Prop :=
  ∃ a : X, a.val∈U.val ∧ ∀ i, P i ↔ idx i∈a.val

variable (hU : ProperUltrafilterOn (carrier V H F) K U)

include indexExact hU in
theorem large_mem_iff (a : X) :
    a.val∈U.val ↔ Large (idx:=idx) U (fun i => idx i∈a.val) ∧ a.val⊆K.val := by
  constructor
  · intro ha
    exact ⟨⟨a,ha,fun _ => Iff.rfl⟩,(hU.proper.2 a ha).1⟩
  · rintro ⟨⟨b,hb,h⟩,ha⟩
    have hb' := (hU.proper.2 b hb).1
    have e : a.val=b.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,rfl⟩ := (indexExact _).mp (ha hz)
        exact (h i).mp hz
      · intro hz
        obtain ⟨i,rfl⟩ := (indexExact _).mp (hb' hz)
        exact (h i).mpr hz
    exact e.symm ▸ hb

include M indexExact in
theorem exactSet_of_SetOK {A : I → Prop} (hA : (groundData O).SetOK A) :
    ∃ a : X, a.val⊆K.val ∧ ∀ i, A i ↔ idx i∈a.val := by
  obtain ⟨r,hr⟩ := hA
  have hSep := sep_ground_of_definable S M K.property (R:=fun z => z∈r.val)
    ⟨1,.mem 0 1,fun _ => r,fun _ _ => Iff.rfl⟩
  let a : X := ⟨_,hSep⟩
  have ha (z : ZFSet.{u}) : z∈a.val ↔ z∈K.val ∧ z∈r.val := ZFSet.mem_sep
  refine ⟨a,fun _ h => (ha _).mp h |>.1,fun i => ?_⟩
  rw [hr]
  exact ((ha (idx i)).trans (and_iff_right ((indexExact _).mpr ⟨i,rfl⟩))).symm

include indexExact hU in
theorem large_not_false : ¬ Large (idx:=idx) U (fun _ => False) := by
  rintro ⟨a,ha,h⟩
  have h₀ := (hU.proper.2 a ha).2
  apply h₀
  apply (ZFSet.eq_empty _).mpr
  intro z hz
  obtain ⟨i,rfl⟩ := (indexExact _).mp ((hU.proper.2 a ha).1 hz)
  exact (h i).mpr hz

include M indexExact hU in
theorem large_complement {A : I → Prop} (hA : (groundData O).SetOK A) :
    Large (idx:=idx) U (fun i => ¬ A i) ↔ ¬ Large (idx:=idx) U A := by
  constructor
  · rintro ⟨b,hb,hCompl⟩ ⟨a,ha,hObs⟩
    obtain ⟨s,hs,hspec⟩ := hU.inter a ha b hb
    apply (hU.proper.2 s hs).2
    apply (ZFSet.eq_empty _).mpr
    intro z hz
    let z' : X := ⟨z,(carrier V H F).transitive hz s.property⟩
    obtain ⟨hk,ha',hb'⟩ := (hspec z').mp hz
    obtain ⟨i,hi⟩ := (indexExact _).mp hk
    exact (hCompl i).mpr (hi.symm ▸ hb') ((hObs i).mpr (hi.symm ▸ ha'))
  · intro h
    obtain ⟨a,ha,hObs⟩ := exactSet_of_SetOK (O:=O) M K indexExact hA
    have hN : a.val∉U.val := fun hh => h ⟨a,hh,hObs⟩
    rcases hU.ultra a ha with hp|⟨b,hb,hspec⟩
    · exact (hN hp).elim
    · refine ⟨b,hb,fun i => ?_⟩
      have hi := (indexExact _).mpr ⟨i,rfl⟩
      refine (not_congr (hObs i)).trans ?_
      exact ((hspec ⟨idx i,(carrier V H F).transitive hi K.property⟩).trans
        (and_iff_right hi)).symm

include M indexExact hU in
def internalMeasure : InternalU W where
  Large := Large (idx:=idx) U
  whole := ⟨K,hU.proper.1,fun i => ⟨fun _ => (indexExact _).mpr ⟨i,rfl⟩,fun _ => True.intro⟩⟩
  proper := large_not_false K U indexExact hU
  upwards := by
    intro A B _ hB sub hA
    obtain ⟨a,ha,hObs⟩ := hA
    obtain ⟨b,hb,hVal⟩ := exactSet_of_SetOK (O:=O) M K indexExact hB
    have hab : a.val⊆b.val := by
      intro z hz
      obtain ⟨i,rfl⟩ := (indexExact _).mp ((hU.proper.2 a ha).1 hz)
      exact (hVal i).mp (sub i ((hObs i).mpr hz))
    exact ⟨b,hU.upward a ha b ⟨hb,hab⟩,hVal⟩
  intersection := by
    intro A B _ _ hA hB
    obtain ⟨a,ha,hObs⟩ := hA
    obtain ⟨b,hb,hVal⟩ := hB
    obtain ⟨s,hs,hspec⟩ := hU.inter a ha b hb
    refine ⟨s,hs,fun i => ?_⟩
    have hi := (indexExact _).mpr ⟨i,rfl⟩
    exact ((hObs i).and (hVal i)).trans
      (((hspec ⟨idx i,(carrier V H F).transitive hi K.property⟩).trans
        (and_iff_right hi)).symm)
  complement hA := large_complement (O:=O) M K U indexExact hU hA

theorem internalMeasure_same (a : X) :
    a.val∈U.val ↔ (internalMeasure (O:=O) M K U indexExact hU).Large (fun i => idx i∈a.val) ∧
      a.val⊆K.val :=
  large_mem_iff K U indexExact hU a

theorem uChoice_of_relational (h : RelationalChoice S K U) :
    UChoice (internalMeasure (O:=O) M K U indexExact hU) := by
  intro R hR hNonempty
  obtain ⟨r,hr⟩ := hR
  have trace (i : I) (y : X) : R i y ↔ ZFSet.pair (idx i) y.val∈r.val :=
    Iff.of_eq (congrFun (congrFun hr i) y)
  have hTot (i : X) (hi : i.val∈K.val) : ∃ y : X, ZFSet.pair i.val y.val∈r.val := by
    obtain ⟨j,hj⟩ := (indexExact _).mp hi
    obtain ⟨y,hy⟩ := hNonempty j
    exact ⟨y,hj ▸ (trace j y).mp hy⟩
  obtain ⟨A,hA,T,f,hF,sub⟩ := h r hTot
  refine ⟨fun i => idx i∈A.val,fun i y => ZFSet.pair (idx i) y.val∈f.val,
    ⟨A,rfl⟩,((internalMeasure_same M K U indexExact hU A).mp hA).1,
    ⟨f,rfl⟩,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,hfp⟩ := hF.total (idx i) hi
    exact ⟨⟨y,(carrier V H F).transitive hy T.property⟩,hfp,
      fun yy hf' => Subtype.ext (hF.single _ _ _ hf' hfp)⟩
  · intro i y hp
    obtain ⟨j,hj,z,_,he⟩ := hF.entries _ hp
    have hi : idx i∈A.val := (ZFSet.pair_injective he).1.symm ▸ hj
    exact ⟨hi,(trace i y).mpr (sub hp)⟩

#print axioms KYGroundModel.GlobalTypedMeasure.uChoice_of_relational

end
end KYGroundModel.GlobalTypedMeasure
