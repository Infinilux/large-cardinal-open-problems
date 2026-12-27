import KYUltrapowerSentence
import KYGroundNatCheckTable

set_option maxHeartbeats 450000
set_option Elab.async false

namespace KYGroundModel.GroundUltraWF
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.UltrapowerSentence
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYFinalRank (ωSet natSet mem_ωSet natSet_inj)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def measuredEdgeOutput : Formula 5 :=
  .ex (.ex (.ex (.ex ((insertAt 3 5 5).and
    ((pairMemAt 6 3 2).and ((pairMemAt 6 5 1).and ((Formula.mem 0 8).and
      ((traceAt 7 0 (pointAt true 0 3 2)).and (pairAt 4 5 0)))))))))

include M in
theorem realize_measuredEdgeOutput (out n seq K U : T) :
    realize GroundMem measuredEdgeOutput (extend out (extend n ![seq,K,U])) ↔
      ∃ j g f A : T, j.val = insert n.val n.val ∧
        ZFSet.pair j.val g.val ∈ seq.val ∧ ZFSet.pair n.val f.val ∈ seq.val ∧ A.val ∈ U.val ∧
        (∀ i : T, i.val ∈ A.val ↔ i.val ∈ K.val ∧ Point C true i g f) ∧
        out.val = ZFSet.pair n.val A.val := by
  simp only [measuredEdgeOutput,realize,realize_insertAt C,realize_pairMemAt C M,
    realize_traceAt C,realize_pointAt C M,ground_realize_pairAt C M]
  rfl

theorem unique_trace {K A B : T} {S : T → Prop}
    (hA : ∀ i : T, i.val ∈ A.val ↔ i.val ∈ K.val ∧ S i)
    (hB : ∀ i : T, i.val ∈ B.val ↔ i.val ∈ K.val ∧ S i) : A = B := by
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    let i : T := ⟨z,C.transitive hz A.property⟩
    exact (hB i).2 ((hA i).1 hz)
  · intro hz
    let i : T := ⟨z,C.transitive hz B.property⟩
    exact (hA i).2 ((hB i).1 hz)

include M in
theorem edgeSequence (Ω K U D seq : T) (hΩ : Ω.val = ωSet)
    (hseq : GraphFunction seq.val Ω.val D.val) (f : ℕ → T)
    (hf : ∀ n, ZFSet.pair (natSet n) (f n).val ∈ seq.val)
    (hlarge : ∀ n, LargeComparison C true K U (f (n+1)) (f n)) :
    ∃ W : T, GraphFunction W.val Ω.val U.val ∧
      ∀ (n : ℕ) (A : T), ZFSet.pair (natSet n) A.val ∈ W.val →
        ∀ i : T, i.val ∈ A.val ↔ i.val ∈ K.val ∧ Point C true i (f (n+1)) (f n) := by
  choose A hAu hA using hlarge
  let idx (n : ℕ) : T :=
    ⟨natSet n,C.transitive (hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩) Ω.property⟩
  have eqOut (n : ℕ) (out : T) :
      realize GroundMem measuredEdgeOutput (extend out (extend (idx n) ![seq,K,U])) ↔
        out.val = ZFSet.pair (natSet n) (A n).val := by
    rw [realize_measuredEdgeOutput C (M:=M)]
    constructor
    · rintro ⟨j,g,g',B,hj,hg,hg',_,hB,hout⟩
      have hj' : j.val = natSet (n+1) := by simpa only [natSet_succ] using hj
      have he : g = f (n+1) := Subtype.ext (hseq.single _ _ _ (hj' ▸ hg) (hf (n+1)))
      have he' : g' = f n := Subtype.ext (hseq.single _ _ _ hg' (hf n))
      subst g
      subst g'
      exact (unique_trace C hB (hA n)) ▸ hout
    · intro h
      exact ⟨idx (n+1),f (n+1),f n,A n,natSet_succ n,hf (n+1),hf n,hAu n,hA n,h⟩
  obtain ⟨g,hg,hgmem⟩ := replace_ground_range C M Ω measuredEdgeOutput ![seq,K,U] (by
    intro i hi
    obtain ⟨n,he⟩ := (mem_ωSet i.val).1 (hΩ ▸ hi)
    have hEq : i = idx n := Subtype.ext he
    subst i
    let out : T := ⟨_,rawPair_ground C M (idx n).property (A n).property⟩
    exact ⟨out,(eqOut n out).2 rfl,fun v hv => Subtype.ext ((eqOut n v).1 hv)⟩)
  let W : T := ⟨g,hg⟩
  have hW (p : T) : p.val ∈ W.val ↔ ∃ n, p.val = ZFSet.pair (natSet n) (A n).val := by
    constructor
    · intro hp
      obtain ⟨i,hi,ho⟩ := (hgmem p).1 hp
      obtain ⟨n,he⟩ := (mem_ωSet i.val).1 (hΩ ▸ hi)
      have hEq : i = idx n := Subtype.ext he
      subst i
      exact ⟨n,(eqOut n p).1 ho⟩
    · rintro ⟨n,he⟩
      refine (hgmem p).2 ⟨idx n,?_,(eqOut n p).2 he⟩
      rw [hΩ]
      exact (mem_ωSet _).2 ⟨n,rfl⟩
  refine ⟨W,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := (mem_ωSet i).1 (hΩ ▸ hi)
    let p : T := ⟨_,rawPair_ground C M (idx n).property (A n).property⟩
    exact ⟨_,hAu n,(hW p).2 ⟨n,rfl⟩⟩
  · intro p hp
    obtain ⟨n,he⟩ := (hW ⟨p,C.transitive hp W.property⟩).1 hp
    exact ⟨natSet n,hΩ.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩,_,hAu n,he⟩
  · intro i a b ha hb
    obtain ⟨n,hn⟩ := (hW ⟨_,C.transitive ha W.property⟩).1 ha
    obtain ⟨m,hm⟩ := (hW ⟨_,C.transitive hb W.property⟩).1 hb
    obtain ⟨hin,ha'⟩ := ZFSet.pair_inj.1 hn
    obtain ⟨him,hb'⟩ := ZFSet.pair_inj.1 hm
    exact ha'.trans ((natSet_inj (hin.symm.trans him)).symm ▸ hb'.symm)
  · intro n B hb
    obtain ⟨m,hm⟩ := (hW ⟨_,C.transitive hb W.property⟩).1 hb
    obtain ⟨hnm,hB⟩ := ZFSet.pair_inj.1 hm
    have hb' : B = A n := Subtype.ext ((natSet_inj hnm).symm ▸ hB)
    exact hb'.symm ▸ hA n

include M in
/-- Internal completeness is used on a genuine ground sequence manufactured
from an already ground-coded descending candidate. No external ω-family
has been declared to be in the model. -/
theorem no_coded_descending_chain (Ω K U D B seq : T)
    (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
    (hseq : GraphFunction seq.val Ω.val D.val) (f : ℕ → T)
    (hf : ∀ n, ZFSet.pair (natSet n) (f n).val ∈ seq.val)
    (hfFun : ∀ n, GraphFunction (f n).val K.val B.val)
    (hlarge : ∀ n, LargeComparison C true K U (f (n+1)) (f n)) : False := by
  obtain ⟨W,hW,hExact⟩ := edgeSequence C (M:=M) Ω K U D seq hΩ hseq f hf hlarge
  obtain ⟨s,hs,hsm⟩ := hU.complete Ω hΩK W hW
  have hne := (hU.proper.2 s hs).2
  obtain ⟨i,hi⟩ : ∃ i : ZFSet.{u}, i ∈ s.val := by
    by_contra! h
    exact hne ((ZFSet.eq_empty _).2 h)
  let a : T := ⟨i,C.transitive hi s.property⟩
  obtain ⟨hiK,hall⟩ := (hsm a).1 hi
  have point (j : ℕ) : Point C true a (f (j+1)) (f j) := by
    have hj : natSet j ∈ Ω.val := hΩ.symm ▸ (mem_ωSet _).2 ⟨j,rfl⟩
    obtain ⟨v,hv,hpair⟩ := hW.total (natSet j) hj
    let j' : T := ⟨natSet j,C.transitive hj Ω.property⟩
    let v' : T := ⟨v,C.transitive hv U.property⟩
    exact ((hExact j v' hpair a).1 (hall j' hj v' hpair)).2
  have hrows (j : ℕ) : ∃ z : ZFSet.{u}, z ∈ B.val ∧ ZFSet.pair i z ∈ (f j).val :=
    (hfFun j).total i hiK
  choose z hz hzpair using hrows
  have desc (j : ℕ) : z (j+1) ∈ z j := by
    obtain ⟨x,y,hx,hy,hxy⟩ := point j
    have hx' := (hfFun (j+1)).single _ _ _ hx (hzpair (j+1))
    have hy' := (hfFun j).single _ _ _ hy (hzpair j)
    exact hx' ▸ hy' ▸ hxy
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false ⟨z,desc⟩

#print axioms no_coded_descending_chain
end KYGroundModel.GroundUltraWF
