import KYPriorEastonAtomicRows
import KYGroundCheckNames
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 700000
set_option Elab.async false

/-! The raw typed row name belongs to the actual prior model's canonical
name arena. Its entire literal root is formed by one internal Separation
using the existing ground check-name comprehension. -/
namespace KYGroundModel.PriorEastonRowAdmission

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonAssembly (one)
open GroundCheck (checkCode checkCodeFormula realize_checkCodeFormula)
open WBaseClosure (modelSep)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def checkAt {k} (r d top : Fin k) : Formula k :=
  relabel ![r,d,top] checkCodeFormula

include M in
theorem realize_checkAt {k} (r d top : Fin k) (ρ : Fin k → T) :
    realize GroundMem (checkAt r d top) ρ ↔ (ρ r).val=checkCode (ρ top).val (ρ d).val := by
  rw [checkAt,realize_relabel]
  have eq : (ρ ∘ ![r,d,top])=extend (ρ r) (extend (ρ d) (extend (ρ top) Fin.elim0)) := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  exact realize_checkCodeFormula C M (ρ top) (ρ d) (ρ r)

def entryAt {k} (z Q top a n i α B : Fin k) : Formula k :=
  boundedEx Q (boundedEx α.succ (.ex
    ((pairAt (up3 z) 2 0).and
      ((hasTupleAt 2 (up3 a) (up3 n) (up3 i) 1 (up3 B)).and
        (checkAt 0 1 (up3 top))))))

def RowEntry (z Q top a n i α B : T) : Prop :=
  ∃ p : T, p.val∈Q.val ∧ ∃ d : T, d.val∈α.val ∧
    tuple a.val n.val i.val d.val B.val∈p.val ∧ z.val=ZFSet.pair p.val (checkCode top.val d.val)

include M in
theorem realize_entryAt {k} (z Q top a n i α B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (entryAt z Q top a n i α B) ρ ↔
      RowEntry C (ρ z) (ρ Q) (ρ top) (ρ a) (ρ n) (ρ i) (ρ α) (ρ B) := by
  simp only [entryAt,realize_boundedEx C,realize,ground_realize_pairAt C M,
    realize_hasTupleAt (M:=M),realize_checkAt C M,up3]
  change (∃ p : T, p.val∈(ρ Q).val ∧ ∃ d : T, d.val∈(ρ α).val ∧
    ∃ e : T, (ρ z).val=ZFSet.pair p.val e.val ∧
      tuple (ρ a).val (ρ n).val (ρ i).val d.val (ρ B).val∈p.val ∧
      e.val=checkCode (ρ top).val d.val) ↔ _
  constructor
  · rintro ⟨p,hp,d,hd,e,hz,hw,he⟩
    exact ⟨p,hp,d,hd,hw,he ▸ hz⟩
  · rintro ⟨p,hp,d,hd,hw,hz⟩
    exact ⟨p,hp,d,hd,⟨_,GroundCheck.checkCode_ground C M (ρ top) d⟩,hz,hw,rfl⟩

/-- Full internal formula characterizing one canonical raw row root. -/
def rowRootAt {k} (Y Q top a n i α B : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 Y.succ)
    (entryAt 0 Q.succ top.succ a.succ n.succ i.succ α.succ B.succ))

include M in
theorem realize_rowRootAt {k} (Y Q top a n i α B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (rowRootAt Y Q top a n i α B) ρ ↔
      ∀ z : T, z.val∈(ρ Y).val ↔ RowEntry C z (ρ Q) (ρ top) (ρ a) (ρ n) (ρ i) (ρ α) (ρ B) := by
  simp only [rowRootAt,Axioms.realize_all,Axioms.realize_equiv,realize_entryAt C M,realize]
  rfl

theorem rowRoot_unique {Y Y' Q top a n i α B : T}
    (hY : ∀ z : T, z.val∈Y.val ↔ RowEntry C z Q top a n i α B)
    (hY' : ∀ z : T, z.val∈Y'.val ↔ RowEntry C z Q top a n i α B) :
    Y=Y' := PriorEastonTransport.exact_set_unique C (fun z => (hY z).trans (hY' z).symm)

include M in
theorem row_root (Q top a n i α B : T) :
    ∃ Y : T, ∀ z : T, z.val∈Y.val ↔ RowEntry C z Q top a n i α B := by
  let Z := checkCode top.val α.val
  have hZ : Z∈C.ground := GroundCheck.checkCode_ground C M top α
  let Y₀ : T := ⟨_,prod_ground C M Q.property (sUnion_ground C M (sUnion_ground C M hZ))⟩
  let ρ : Fin 7 → T := ![Q,top,a,n,i,α,B]
  obtain ⟨Y,hY⟩ := modelSep (n:=7) C M (entryAt 0 1 2 3 4 5 6 7) ρ Y₀
  refine ⟨Y,fun z => ((hY z).trans (Iff.rfl.and
    (realize_entryAt C M 0 1 2 3 4 5 6 7 (extend z ρ)))).trans ⟨And.right,?_⟩⟩
  intro h
  refine ⟨?_,h⟩
  obtain ⟨p,hp,d,hd,_,he⟩ := h
  change z.val∈ZFSet.prod Q.val (ZFSet.sUnion (ZFSet.sUnion Z))
  rw [he]
  refine ZFSet.pair_mem_prod.mpr ⟨hp,?_⟩
  have hpair : ZFSet.pair top.val (checkCode top.val d.val)∈Z :=
    (GroundCheck.mem_checkCode _ _ _).mpr ⟨d.val,hd,rfl⟩
  exact ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.mpr (.inr rfl)) (ZFSet.mem_sUnion_of_mem
    (ZFSet.mem_pair.mpr (.inr rfl)) hpair)

def nativeRootCoding (Q : T) : RootCoding (codeGround C Q) :=
  CanonicalDecoder.rootCoding (code (Q:=Q.val)) code_injective C.ground C.transitive
    Q.val Q.property code_mem

/-- Exact row name, not merely an equivalent valuation, is admitted in
the prior model's arena after relabelling by the actual condition codes. -/
theorem rowName_admitted (Q : T) (top : Typed Q.val) (a n i α : T) :
    (codeGround C Q).arena.admits (rowName C M top a n i α) := by
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let D := nativeRootCoding C Q
  let q₀ : T := ⟨code top,C.transitive (code_mem top) Q.property⟩
  obtain ⟨Y,hY⟩ := row_root C M Q q₀ a n i α (one C M)
  refine ⟨Y.val,Y.property,decode_literal_root C' D (rs:=Y.val) Y.property ?_ _ ?_⟩
  · intro z hz
    obtain ⟨p,hp,d,_,_,he⟩ := (hY ⟨z,C.transitive hz Y.property⟩).mp hz
    obtain ⟨r,hr⟩ := code_surjective hp
    refine ⟨r,checkCode q₀.val d.val,Name.check top d.val,?_ ,?_⟩
    · change z=ZFSet.pair (code r) (checkCode q₀.val d.val)
      exact hr.symm ▸ he
    · exact GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from d)
  · intro p x
    rw [rowName_entries C M]
    constructor
    · rintro ⟨d,hd,hw,rfl⟩
      let d' : T := ⟨d,C.transitive hd α.property⟩
      let p' : T := ⟨code p,C.transitive (code_mem p) Q.property⟩
      let w : T := ⟨_,rawPair_ground C M p'.property (GroundCheck.checkCode_ground C M q₀ d')⟩
      exact ⟨checkCode q₀.val d,
        (hY w).mpr ⟨p',code_mem p,d',hd,hw,rfl⟩,
        GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from d')⟩
    · rintro ⟨b,hb,hdec⟩
      let w : T := ⟨_,C.transitive hb Y.property⟩
      obtain ⟨p',_,d,hd,hw,he⟩ := (hY w).mp hb
      have he' : ZFSet.pair (code p) b=ZFSet.pair p'.val (checkCode q₀.val d.val) := he
      obtain ⟨hp,rfl⟩ := ZFSet.pair_injective he'
      have hdec' := GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from d)
      refine ⟨d.val,hd,?_,Option.some.inj (hdec.symm.trans hdec')⟩
      change tuple a.val n.val i.val d.val (one C M).val∈code p
      rw [hp]
      exact hw

#print axioms row_root
#print axioms rowName_admitted

end
end KYGroundModel.PriorEastonRowAdmission
