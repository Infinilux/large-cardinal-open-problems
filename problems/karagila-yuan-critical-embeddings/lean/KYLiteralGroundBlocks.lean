
import KYLiteralGroundRows

/-! The legal rows are recognized by an actual one-bit condition.
Consequently the block name is a partial functional coded image of
the entire ordinal ground column bound, not a supplied stage-specific
row-index code table. -/
namespace KYGroundModel.GroundOrbit
open KYForcingNames GroundDischarge GroundHS KaragilaYuan.InternalLos
open KYFinalRank (natSet stageCode coordinateSet ωSet mem_ωSet indexName indexEntries globalFamily natCode_eq_natSet)
open KYEastonCohen KYCohenNames
open KaragilaYuan.GroundUltrapower.Actual.GroundConditions
open Cardinal
open scoped Classical
universe u

def legalLiteralRowAt {n : ℕ} (i a k one cols forcing : Fin n) : Formula n :=
  .ex (.ex (.and (.mem 1 forcing.succ.succ)
    (.and (.mem 0 cols.succ.succ)
      (literalBitAt 1 a.succ.succ k.succ.succ i.succ.succ 0 one.succ.succ))))

theorem realize_legalLiteralRowAt {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    {n : ℕ} (i a k one cols forcing : Fin n) (ρ : Fin n → GroundType C) :
    realize GroundMem (legalLiteralRowAt i a k one cols forcing) ρ ↔
      ∃ p d : GroundType C, p.val∈(ρ forcing).val ∧ d.val∈(ρ cols).val ∧
        bitTuple (ρ a).val (ρ k).val (ρ i).val d.val (ρ one).val∈p.val := by
  simp only [legalLiteralRowAt,realize,realize_literalBitAt C M]
  rfl

def LiteralLegalRow {P : Type u} (C : CodedGround P)
    (a k one cols forcing i : GroundType C) : Prop :=
  ∃ p d : GroundType C, p.val∈forcing.val ∧ d.val∈cols.val ∧
    bitTuple a.val k.val i.val d.val one.val∈p.val

def appendEnv {X : Type u} {n : ℕ} (ρ : Fin n → X) (last : X) : Fin (n+1) → X :=
  Fin.lastCases last ρ

private theorem appendEnv_extend {X : Type u} {n : ℕ} (x : X) (ρ : Fin n → X) (last : X) :
    extend x (appendEnv ρ last) = appendEnv (extend x ρ) last := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · show appendEnv ρ last (Fin.last n) = _
    simp only [appendEnv,Fin.lastCases_last]
  · rw [show appendEnv (extend x ρ) last k.castSucc = extend x ρ k from Fin.lastCases_castSucc ..]
    refine Fin.cases rfl (fun l => ?_) k
    have he : (Fin.succ l).castSucc=(Fin.castSucc l).succ := Fin.ext rfl
    rw [he]
    change appendEnv ρ last l.castSucc=ρ l
    exact Fin.lastCases_castSucc ..

private theorem extend_appendEnv_restrict {X : Type u} {n : ℕ} (y x : X) (ρ : Fin n → X) (last : X) :
    extend y (extend x (appendEnv ρ last)) ∘ Fin.castSucc = extend y (extend x ρ) := by
  rw [appendEnv_extend x,appendEnv_extend y]
  funext j
  change appendEnv (extend y (extend x ρ)) last j.castSucc=extend y (extend x ρ) j
  exact Fin.lastCases_castSucc ..

def literalBlockEnv {P : Type u} (C : CodedGround P)
    (a k q one cols bound forcing : GroundType C) : Fin 7 → GroundType C :=
  appendEnv (literalRowEnv C a k q one cols bound) forcing

def literalBlockEntry : Formula 9 :=
  .and (legalLiteralRowAt 1 2 3 5 6 8)
    (relabel Fin.castSucc (topEntryOutput 2 literalRowOut))

def literalBlockOut : Formula 9 := imageOutput literalBlockEntry

set_option maxHeartbeats 900000 in
theorem realize_literalBlockEntry {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (a k q one cols bound forcing i e : GroundType C) :
    realize GroundMem literalBlockEntry
       (extend e (extend i (literalBlockEnv C a k q one cols bound forcing))) ↔
      LiteralLegalRow C a k one cols forcing i ∧
      ∃ r : GroundType C,
        realize GroundMem literalRowOut (extend r (extend i (literalRowEnv C a k q one cols bound))) ∧
        e.val=ZFSet.pair q.val r.val := by
  simp only [literalBlockEntry,realize,realize_legalLiteralRowAt C M,realize_relabel,literalBlockEnv,
    extend_appendEnv_restrict,realize_topEntryOutput C M]
  rfl

theorem literalBlockOut_exists {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
    (a k q one cols bound forcing : GroundType C) :
    ∃ r : GroundType C, realize GroundMem literalBlockOut
      (extend r (extend cols (literalBlockEnv C a k q one cols bound forcing))) := by
  apply imageOutput_exists C M
  intro i _ e f he hf
  obtain ⟨_,r,hr,he⟩ := (realize_literalBlockEntry C M a k q one cols bound forcing i e).mp he
  obtain ⟨_,s,hs,hf⟩ := (realize_literalBlockEntry C M a k q one cols bound forcing i f).mp hf
  have h := literalRowOut_unique C a k q one cols bound i r s hr hs
  exact Subtype.ext (he.trans (h.symm ▸ hf.symm))

theorem literalBlockOut_unique {P : Type u} (C : CodedGround P)
    (a k q one cols bound forcing r r' : GroundType C)
    (h : realize GroundMem literalBlockOut (extend r (extend cols (literalBlockEnv C a k q one cols bound forcing))))
    (h' : realize GroundMem literalBlockOut (extend r' (extend cols (literalBlockEnv C a k q one cols bound forcing)))) :
    r=r' :=
  imageOutput_unique C literalBlockEntry _ _ _ _ h h'

variable {κ : Cardinal.{u}}

theorem literal_write_some_true (top : GroundCondition κ) (a : Active κ) (n : ℕ)
    (i d : LocalIx a) : ∃ p : GroundCondition κ, (p.localCondition a).val (n,i,d)=some true := by
  let b := KYLocalCohen.write (top.localCondition a).val (n,i,d) true
  have hν : ℵ₀ ≤ Order.succ (stageCard a) :=
    (stageCard_mem a).2.1.aleph0_lt.le.trans (Order.le_succ _)
  let r := setLocal top a ⟨b,KYLocalCohen.write_small hν (top.localCondition a).property _ _⟩
  refine ⟨r,?_⟩
  change ((setLocal top a _).localCondition a).val _ = _
  rw [setLocal_same]
  simp [b,KYLocalCohen.write]

theorem literalLegalRow_iff (C : CodedGround (GroundCondition κ))
    {top : GroundCondition κ} (D : LiteralRowData C top)
    (a k i : GroundType C) (a₀ : Active κ) (n : ℕ) (ha : a.val=stageCode literalStage a₀)
    (hk : k.val=natSet n) :
    LiteralLegalRow C a k D.one D.cols D.forcing i ↔ ∃ j : LocalIx a₀, i.val=ordinalColumn a₀ j := by
  constructor
  · rintro ⟨p,d,hp,_,hb⟩
    obtain ⟨p₀,he⟩ := ZFSet.mem_range.mp (D.forcing_eq ▸ hp)
    rw [ha,hk,D.one_eq,←he] at hb
    obtain ⟨a',n',i',d',b',_,heq⟩ := mem_conditionCode.mp hb
    have hstage : a'=a₀ := stageCard_injective (Cardinal.ord_injective
      (Ordinal.toZFSet_injective (ZFSet.pair_injective heq).1))
    subst a'
    exact ⟨i',((ZFSet.pair_injective ((ZFSet.pair_injective (ZFSet.pair_injective heq).2).2)).1).symm⟩
  · rintro ⟨j,hj⟩
    obtain ⟨p,hp⟩ := literal_write_some_true top a₀ n j j
    have hpf : conditionCode p∈D.forcing.val := D.forcing_eq.symm ▸ ZFSet.mem_range_self p
    have hd : ordinalColumn a₀ j∈D.cols.val := D.cols_eq.symm ▸ ordinalColumn_mem_bound a₀ j
    refine ⟨⟨_,C.transitive hpf D.forcing.property⟩,⟨_,C.transitive hd D.cols.property⟩,hpf,hd,?_⟩
    change bitTuple a.val k.val i.val (ordinalColumn a₀ j) D.one.val∈conditionCode p
    rw [ha,hk,hj,D.one_eq]
    simpa only [bitTuple,stageCode,literalStage,natSet,ordinalColumn,bitOrd,tupleCode,
      ite_true,Nat.cast_one] using (literalTuple_mem_iff p a₀ n j j true).mpr hp

theorem literalBlockOut_decodes
    (C : CodedGround (GroundCondition κ)) (M : GroundModelZF C) (DC : RootCoding C)
    {top : GroundCondition κ} (D : LiteralRowData C top)
    (a k R : GroundType C) (a₀ : Active κ) (n : ℕ)
    (ha : a.val=stageCode literalStage a₀) (hk : k.val=natSet n)
    (hR : realize GroundMem literalBlockOut
      (extend R (extend D.cols (literalBlockEnv C a k D.q D.one D.cols D.bound D.forcing)))) :
    C.decode R.val=some (blockName top a₀ n (ordinalColumn a₀)) := by
  have hm := (realize_imageOutput C literalBlockEntry _ D.cols R).mp hR
  have raw (z : GroundType C) (hz : z.val∈R.val) :
      ∃ (j : LocalIx a₀) (b : GroundType C), z.val=ZFSet.pair D.q.val b.val ∧
        C.decode b.val=some (rowName top a₀ n j (ordinalColumn a₀)) := by
    obtain ⟨i,_,h'⟩ := (hm z).mp hz
    obtain ⟨hlegal,b,hb,he⟩ := (realize_literalBlockEntry C M a k D.q D.one D.cols D.bound D.forcing i z).mp h'
    obtain ⟨j,hj⟩ := (literalLegalRow_iff C D a k i a₀ n ha hk).mp hlegal
    exact ⟨j,b,he,literalRowOut_decodes C M DC D a k i b a₀ n j ha hk hj hb⟩
  apply decode_literal_root C DC R.property
  · intro z hz
    obtain ⟨j,b,he,hb⟩ := raw ⟨z,C.transitive hz R.property⟩ hz
    change z=ZFSet.pair D.q.val b.val at he
    exact ⟨top,b.val,_,D.q_eq ▸ he,hb⟩
  · intro p x
    rw [entries_block_iff]
    constructor
    · rintro ⟨rfl,j,rfl⟩
      have hi : ordinalColumn a₀ j∈D.cols.val := D.cols_eq.symm ▸ ordinalColumn_mem_bound a₀ j
      let i : GroundType C := ⟨_,C.transitive hi D.cols.property⟩
      have hlegal := (literalLegalRow_iff C D a k i a₀ n ha hk).mpr ⟨j,rfl⟩
      obtain ⟨b,hb⟩ := literalRowOut_exists C M a k D.q D.one D.cols D.bound i
      let z : GroundType C := ⟨_,rawPair_ground C M D.q.property b.property⟩
      have hz := (hm z).mpr ⟨i,hi,
        (realize_literalBlockEntry C M a k D.q D.one D.cols D.bound D.forcing i z).mpr
          ⟨hlegal,b,hb,rfl⟩⟩
      change ZFSet.pair D.q.val b.val∈R.val at hz
      exact ⟨b.val,D.q_eq ▸ hz,literalRowOut_decodes C M DC D a k i b a₀ n j ha hk rfl hb⟩
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨j,b',he,hb'⟩ := raw ⟨_,C.transitive hb R.property⟩ hb
      change ZFSet.pair (C.condCode p) b=ZFSet.pair D.q.val b'.val at he
      rw [D.q_eq] at he
      obtain ⟨hp,hval⟩ := ZFSet.pair_injective he
      exact ⟨DC.conditionInjective hp,j,Option.some.inj (hdec.symm.trans (hval.symm ▸ hb'))⟩

#print axioms KYGroundModel.GroundOrbit.literalBlockOut_decodes
end KYGroundModel.GroundOrbit

