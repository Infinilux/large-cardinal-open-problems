
import KYGroundAtomicOrbit
import KYCanonicalGraphs

/-! Uniform canonical selector codes are constructed from the stage
check-code data and the actual condition-bit incidence table by ground
Separation and two ground Replacement instances. The incidence table
stores condition bits, not canonical selector name codes. -/
namespace KYGroundModel.GroundOrbit

open KYForcingNames KYForcingNames.Name GroundDischarge GroundHS
open KaragilaYuan.InternalLos KYFinalRank KYEastonCohen KYCohenNames
open UniformSupportChoice.ActualNameBridge
open scoped Classical
set_option maxHeartbeats 420000
universe u
variable {A : Type u} {I D : A → Type u}
variable {ν : A → Cardinal.{u}} {stage : A → Ordinal.{u}} {cutoffs : Set Ordinal.{u}}
local notation "ℙ" => EastonCondition I D ν stage cutoffs

/-- The raw inputs are uniform in stage, block and condition. At a one
bit, the raw entry contains only the pre-existing column check code. -/
structure SelectorData (C : CodedGround ℙ) (top : ℙ)
    (codes : ∀ a, D a → ZFSet.{u}) (sel : ∀ a, I a) where
  stageChecks : GroundType C
  stageSome : ∀ a, ∃ v, ZFSet.pair (stageCode stage a) v∈stageChecks.val ∧
    C.decode v=some (Name.check top (stageCode stage a))
  stageExact : ∀ i∈stageChecks.val, ∃ a v, i=ZFSet.pair (stageCode stage a) v ∧
    C.decode v=some (Name.check top (stageCode stage a))
  rowBound : GroundType C
  bits : GroundType C
  bitExact : ∀ n a z, z∈rowBound.val →
      ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a) z)∈bits.val →
    ∃ (p : ℙ) (b : ZFSet.{u}) (d : D a), z=ZFSet.pair (C.condCode p) b ∧
      (p.localCondition a).val (n,sel a,d)=some true ∧
      C.decode b=some (Name.check top (codes a d))
  bitSome : ∀ (n : ℕ) (a : A) (p : ℙ) (d : D a), (p.localCondition a).val (n,sel a,d)=some true →
    ∃ b, ZFSet.pair (C.condCode p) b∈rowBound.val ∧
      ZFSet.pair (natSet n) (ZFSet.pair (stageCode stage a) (ZFSet.pair (C.condCode p) b))∈bits.val ∧
      C.decode b=some (Name.check top (codes a d))

section
variable {P : Type u}
noncomputable def codedRow (C : CodedGround P) (B T a n : GroundType C) :
    ZFSet.{u} :=
  B.val.sep (fun y => y∈C.ground ∧
    ZFSet.pair n.val (ZFSet.pair a.val y)∈T.val)

-- The bound is a third parameter of the cut-output formula.
private def rowTest : Formula 5 := tripleMemAt 3 1 2 0

def rowCutFormula : Formula 5 := cutOutput 2 rowTest

def rowParams (C : CodedGround P) (a T B : GroundType C) : Fin 3 → GroundType C :=
  ![a,T,B]

private theorem cutValue_eq_codedRow (C : CodedGround P) (M : GroundModelZF C)
    (a T B n : GroundType C) :
    cutValue C (rowParams C a T B) 2 rowTest n=codedRow C B T a n := by
  ext x
  simp only [cutValue,codedRow,ZFSet.mem_sep]
  apply Iff.rfl.and
  constructor
  · rintro ⟨h,hm⟩
    exact ⟨h,(realize_tripleMemAt C M 3 1 2 0
      (extend ⟨x,h⟩ (extend n (rowParams C a T B)))).mp hm⟩
  · rintro ⟨h,hm⟩
    exact ⟨h,(realize_tripleMemAt C M 3 1 2 0
      (extend ⟨x,h⟩ (extend n (rowParams C a T B)))).mpr hm⟩

theorem row_cut_exact (C : CodedGround P) (M : GroundModelZF C) (a T B n s : GroundType C) :
    realize GroundMem rowCutFormula (extend s (extend n (rowParams C a T B))) ↔
      s.val=codedRow C B T a n := by
  rw [rowCutFormula,realize_cutOutput,cutValue_eq_codedRow C M]

theorem codedRow_ground (C : CodedGround P) (M : GroundModelZF C) (a T B n : GroundType C) :
    codedRow C B T a n∈C.ground := by
  rw [←cutValue_eq_codedRow C M a T B n]
  exact cutValue_ground C M (rowParams C a T B) 2 rowTest n

end

theorem codedRow_decode (C : CodedGround ℙ) (M : GroundModelZF C) (DC : RootCoding C)
    {top : ℙ} {codes : ∀ a, D a → ZFSet.{u}} {sel : ∀ a, I a}
    (S : SelectorData C top codes sel) (a n : GroundType C) {j : A} {k : ℕ}
    (ha : a.val=stageCode stage j) (hn : n.val=natSet k) :
    C.decode (codedRow C S.rowBound S.bits a n)=some (rowName top j k (sel j) (codes j)) := by
  apply decode_literal_root C DC (codedRow_ground C M a S.bits S.rowBound n)
  · intro z hz
    obtain ⟨hB,_,hbit⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨p,b,d,he,_,hd⟩ := S.bitExact k j z hB (by rwa [ha,hn] at hbit)
    exact ⟨p,b,Name.check top (codes j d),he,hd⟩
  · intro p x
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := mem_entries_rowName.mp he
      obtain ⟨b,hBb,hbit,hdec⟩ := S.bitSome k j p d hd
      exact ⟨b,ZFSet.mem_sep.mpr ⟨hBb,C.transitive hBb S.rowBound.property,by rwa [ha,hn]⟩,hdec⟩
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨hB,_,hbit⟩ := ZFSet.mem_sep.mp hb
      obtain ⟨p',b',d,he,hd,hdec'⟩ := S.bitExact k j _ hB (by rwa [ha,hn] at hbit)
      obtain ⟨hp,hb⟩ := ZFSet.pair_injective he
      have hp' : p=p' := DC.conditionInjective hp
      have hx : x=Name.check top (codes j d) := Option.some.inj (hdec.symm.trans (hb.symm ▸ hdec'))
      exact mem_entries_rowName.mpr ⟨d,hp'.symm ▸ hd,hx⟩


#print axioms KYGroundModel.GroundOrbit.codedRow_decode
end KYGroundModel.GroundOrbit
