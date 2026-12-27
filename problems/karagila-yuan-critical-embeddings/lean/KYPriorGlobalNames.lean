import KYPriorEastonFamilyAdmission
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 1100000
set_option Elab.async false

/-! Genuine stage-indexed global Cohen family and all zero-row selectors
for the literal prior-ground forcing. Construct their exact raw roots
by internal Replacement over the actual active stage set. -/
namespace KYGroundModel.PriorGlobalNames

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open CriticalSentenceParts (GraphFunction)
open UltrapowerSentence (boundedEx)
open PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonRowAdmission (checkAt realize_checkAt RowEntry row_root rowRootAt realize_rowRootAt rowRoot_unique nativeRootCoding)
open PriorEastonFamilyAdmission
open PriorEastonAssembly (zero one)
open GroundCheck (checkCode)
open UniformSupportChoice.ActualNameBridge (kpairName val_kpairName)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

/-- Exact pure root definition for the whole ω-family at a fixed stage. -/
def familyRootAt {k} (Y Ω Q top a α B : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 Y.succ)
    (boundedEx Ω.succ (relabel ![1,0,Q.succ.succ,top.succ.succ,a.succ.succ,α.succ.succ,B.succ.succ]
      familyOutput)))

include M in
theorem realize_familyRootAt {k} (Y Ω Q top a α B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (familyRootAt Y Ω Q top a α B) ρ ↔
      ∀ z : T, z.val∈(ρ Y).val ↔ FamilyEntry C z (ρ Ω) (ρ Q) (ρ top) (ρ a) (ρ α) (ρ B) := by
  simp only [familyRootAt,Axioms.realize_all,Axioms.realize_equiv,realize,UltrapowerSentence.realize_boundedEx C]
  apply forall_congr'
  intro z
  apply iff_congr Iff.rfl
  apply exists_congr
  intro n
  apply Iff.rfl.and
  rw [realize_relabel]
  have env : extend n (extend z ρ) ∘
      (![1,0,Q.succ.succ,top.succ.succ,a.succ.succ,α.succ.succ,B.succ.succ] : Fin 7 → Fin (k+1+1)) =
      extend z (extend n ![ρ Q,ρ top,ρ a,ρ α,ρ B]) := by
    funext j
    fin_cases j <;> rfl
  rw [env]
  exact realize_familyOutput C M z n (ρ Q) (ρ top) (ρ a) (ρ α) (ρ B)

/-- False is the whole local ω-family; true is the row with index
zero at the nominated block. The same stage-indexed root compiler
handles both. -/
def ChildRoot (selector : Bool) (r Ω Q top a n i α B : T) : Prop :=
  if selector then ∀ z : T, z.val∈r.val ↔ RowEntry C z Q top a n i α B
  else ∀ z : T, z.val∈r.val ↔ FamilyEntry C z Ω Q top a α B

def childRootAt {k} (selector : Bool) (r Ω Q top a n i α B : Fin k) : Formula k :=
  if selector then rowRootAt r Q top a n i α B else familyRootAt r Ω Q top a α B

include M in
theorem realize_childRootAt {k} (selector : Bool) (r Ω Q top a n i α B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (childRootAt selector r Ω Q top a n i α B) ρ ↔
      ChildRoot C selector (ρ r) (ρ Ω) (ρ Q) (ρ top) (ρ a) (ρ n) (ρ i) (ρ α) (ρ B) := by
  cases selector
  · exact realize_familyRootAt C M r Ω Q top a α B ρ
  · exact realize_rowRootAt C M r Q top a n i α B ρ

theorem childRoot_unique (selector : Bool) {r r' Ω Q top a n i α B : T}
    (h : ChildRoot C selector r Ω Q top a n i α B)
    (h' : ChildRoot C selector r' Ω Q top a n i α B) : r=r' := by
  cases selector
  · exact PriorEastonTransport.exact_set_unique C (fun z => (h z).trans (h' z).symm)
  · exact rowRoot_unique C h h'

include M in
theorem childRoot_exists (selector : Bool) (Ω Q top a n i α B : T) :
    ∃ r : T, ChildRoot C selector r Ω Q top a n i α B := by
  cases selector
  · exact family_root C M Ω Q top a α B
  · exact row_root C M Q top a n i α B

def globalOutput (selector : Bool) : Formula 9 :=
  .ex (.ex (.ex ((pairMemAt 8 4 2).and
    ((childRootAt selector 1 5 6 7 4 9 10 2 11).and
      ((checkAt 0 4 7).and (GroundOrbit.entryAt 3 7 0 1))))))

def GlobalOut (selector : Bool) (z a Ω Q top L n i B : T) : Prop :=
  ∃ α r : T, ZFSet.pair a.val α.val∈L.val ∧ ChildRoot C selector r Ω Q top a n i α B ∧
      z.val=sequenceEntry top.val (checkCode top.val a.val) r.val

include M in
theorem realize_globalOutput (selector : Bool) (z a Ω Q top L n i B : T) :
    realize GroundMem (globalOutput selector) (extend z (extend a ![Ω,Q,top,L,n,i,B])) ↔
      GlobalOut C selector z a Ω Q top L n i B := by
  -- The slots after the three quantifiers are check, row/family, α,
  -- output, stage, ω, forcing, top, bounds, block, selected row, true bit.
  simp only [globalOutput,realize,realize_pairMemAt C M,realize_childRootAt C M,
    realize_checkAt C M,GroundOrbit.realize_entryAt C M]
  constructor
  · rintro ⟨α,r,d,hα,hr,hd,hz⟩
    exact ⟨α,r,hα,hr,hd ▸ hz⟩
  · rintro ⟨α,r,hα,hr,hz⟩
    exact ⟨α,r,⟨_,GroundCheck.checkCode_ground C M top a⟩,hα,hr,rfl,hz⟩

def GlobalEntry (selector : Bool) (z A Ω Q top L n i B : T) : Prop :=
  ∃ a : T, a.val∈A.val ∧ GlobalOut C selector z a Ω Q top L n i B

include M in
theorem global_root (selector : Bool) (A Ω Q top L K n i B : T)
    (hL : GraphFunction L.val A.val K.val) :
    ∃ Y : T, ∀ z : T, z.val∈Y.val ↔ GlobalEntry C selector z A Ω Q top L n i B := by
  obtain ⟨Y,hY,h⟩ := replace_ground_range C M A (globalOutput selector) ![Ω,Q,top,L,n,i,B] (by
    intro a ha
    obtain ⟨b,hb,hLα⟩ := hL.total a.val ha
    let α : T := ⟨b,C.transitive hb K.property⟩
    obtain ⟨r,hr⟩ := childRoot_exists C M selector Ω Q top a n i α B
    have hc := GroundCheck.checkCode_ground C M top a
    let y : T := ⟨_,rawPair_ground C M top.property (kpairRoot_ground C M top.property hc r.property)⟩
    refine ⟨y,(realize_globalOutput C M selector y a Ω Q top L n i B).mpr ⟨α,r,hLα,hr,rfl⟩,?_⟩
    intro z hz
    obtain ⟨β,t,hLβ,ht,he⟩ := (realize_globalOutput C M selector z a Ω Q top L n i B).mp hz
    have hβ : β=α := Subtype.ext (hL.single _ _ _ hLβ hLα)
    subst β
    have ht' := childRoot_unique C selector ht hr
    subst t
    exact Subtype.ext he)
  exact ⟨⟨Y,hY⟩,fun z => (h z).trans
    (exists_congr fun a => Iff.rfl.and (realize_globalOutput C M selector z a Ω Q top L n i B))⟩

variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

def boundAt {A K L : T} (hL : GraphFunction L.val A.val K.val) (a : T) (ha : a.val∈A.val) : T :=
  let h := hL.total a.val ha
  ⟨h.choose,C.transitive h.choose_spec.1 K.property⟩

theorem boundAt_edge {A K L : T} (hL : GraphFunction L.val A.val K.val)
    (a : T) (ha : a.val∈A.val) :
    ZFSet.pair a.val (boundAt C hL a ha).val∈L.val :=
  (hL.total a.val ha).choose_spec.2

theorem boundAt_unique {A K L : T} (hL : GraphFunction L.val A.val K.val)
    (a : T) (ha : a.val∈A.val) (α : T) (hα : ZFSet.pair a.val α.val∈L.val) :
    α=boundAt C hL a ha := Subtype.ext (hL.single _ _ _ hα (boundAt_edge C hL a ha))

def childName (selector : Bool) (top : ℙ) (a n i α Ω : T) : Name ℙ :=
  if selector then rowName C M top a n i α else familyName C M top a α Ω

def indexedName (selector : Bool) {A K L : T}
    (hL : GraphFunction L.val A.val K.val) (top : ℙ) (Ω n i : T) : Name ℙ :=
  topImage top (fun j : Shrink.{u} (↥A.val) =>
    let z := (equivShrink.{u} (↥A.val)).symm j
    let a : T := ⟨z.val,C.transitive z.property A.property⟩
    kpairName top (Name.check top a.val) (childName C M selector top a n i (boundAt C hL a z.property) Ω))

theorem indexedName_entries (selector : Bool) {A K L : T}
    (hL : GraphFunction L.val A.val K.val) (top : ℙ) (Ω n i : T) (p : ℙ) (x : Name ℙ) :
    (p,x)∈Name.entries (indexedName C M selector hL top Ω n i) ↔ p=top ∧
      ∃ (a : T) (ha : a.val∈A.val), x=kpairName top (Name.check top a.val)
        (childName C M selector top a n i (boundAt C hL a ha) Ω) := by
  rw [indexedName,topImage_entries]
  refine Iff.rfl.and ⟨?_,?_⟩
  · rintro ⟨j,h⟩
    let a := (equivShrink.{u} (↥A.val)).symm j
    exact ⟨⟨a.val,C.transitive a.property A.property⟩,a.property,h⟩
  · rintro ⟨a,ha,rfl⟩
    refine ⟨(equivShrink.{u} (↥A.val)) ⟨a.val,ha⟩,?_⟩
    simp only [Equiv.symm_apply_apply]

theorem childRoot_decodes (selector : Bool) (top : ℙ) (a n i α Ω Y : T)
    (hY : ChildRoot C selector Y Ω Q (topObj C top) a n i α (one C M)) :
    (codeGround C Q).decode Y.val=some (childName C M selector top a n i α Ω) := by
  cases selector
  · let C' := codeGround C Q
    have M' : GroundModelZF C' := M
    let D := nativeRootCoding C Q
    let t := topObj C top
    have decodePair (n r : T) (hr : ∀ x : T, x.val∈r.val ↔ BlockEntry C x Q t a n α (one C M)) :
        C'.decode (kpairRootCode t.val (checkCode t.val n.val) r.val)=some
          (kpairName top (Name.check top n.val) (blockName C M top a n α)) :=
      decode_kpairRoot C' M' D top (GroundCheck.checkCode_ground C M t n) r.property
        (GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from n))
        (blockRoot_decodes C M top a n α r hr)
    change C'.decode Y.val=some (familyName C M top a α Ω)
    refine decode_literal_root C' D Y.property ?_ _ ?_
    · intro z hz
      obtain ⟨k,_,r,hr,hz'⟩ := (hY ⟨z,C.transitive hz Y.property⟩).mp hz
      exact ⟨top,_,_,hz',decodePair k r hr⟩
    · intro p x
      rw [familyName_entries C M]
      constructor
      · rintro ⟨rfl,k,hk,rfl⟩
        obtain ⟨r,hr⟩ := block_root C M Q t a k α (one C M)
        let z : T := ⟨_,rawPair_ground C M t.property
          (kpairRoot_ground C M t.property (GroundCheck.checkCode_ground C M t k) r.property)⟩
        exact ⟨_,(hY z).mpr ⟨k,hk,r,hr,rfl⟩,decodePair k r hr⟩
      · rintro ⟨b,hb,hdec⟩
        obtain ⟨k,hk,r,hr,he⟩ := (hY ⟨_,C.transitive hb Y.property⟩).mp hb
        change ZFSet.pair (code p) b=ZFSet.pair (code top) (kpairRootCode t.val (checkCode t.val k.val) r.val) at he
        obtain ⟨hp,rfl⟩ := ZFSet.pair_injective he
        exact ⟨code_injective hp,k,hk,Option.some.inj (hdec.symm.trans (decodePair k r hr))⟩
  · exact rowRoot_decodes C M top a n i α Y hY

theorem indexedRoot_decodes (selector : Bool) {A K L : T}
    (hL : GraphFunction L.val A.val K.val) (top : ℙ) (Ω n i Y : T)
    (hY : ∀ z : T, z.val∈Y.val ↔ GlobalEntry C selector z A Ω Q (topObj C top) L n i (one C M)) :
    (codeGround C Q).decode Y.val=some (indexedName C M selector hL top Ω n i) := by
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let D := nativeRootCoding C Q
  let t := topObj C top
  have decodePair (a α r : T)
      (hr : ChildRoot C selector r Ω Q t a n i α (one C M)) :
      C'.decode (kpairRootCode t.val (checkCode t.val a.val) r.val)=some
        (kpairName top (Name.check top a.val) (childName C M selector top a n i α Ω)) :=
    decode_kpairRoot C' M' D top (GroundCheck.checkCode_ground C M t a) r.property
      (GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from a))
      (childRoot_decodes C M selector top a n i α Ω r hr)
  refine decode_literal_root C' D Y.property ?_ _ ?_
  · intro z hz
    obtain ⟨a,_,α,r,_,hr,hz'⟩ := (hY ⟨z,C.transitive hz Y.property⟩).mp hz
    exact ⟨top,_,_,hz',decodePair a α r hr⟩
  · intro p x
    rw [indexedName_entries C M]
    constructor
    · rintro ⟨rfl,a,ha,rfl⟩
      let α := boundAt C hL a ha
      obtain ⟨r,hr⟩ := childRoot_exists C M selector Ω Q t a n i α (one C M)
      let z : T := ⟨_,rawPair_ground C M t.property
        (kpairRoot_ground C M t.property (GroundCheck.checkCode_ground C M t a) r.property)⟩
      exact ⟨_,(hY z).mpr ⟨a,ha,α,r,boundAt_edge C hL a ha,hr,rfl⟩,decodePair a α r hr⟩
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨a,ha,α,r,hα,hr,he⟩ := (hY ⟨_,C.transitive hb Y.property⟩).mp hb
      change ZFSet.pair (code p) b=ZFSet.pair (code top) (kpairRootCode t.val (checkCode t.val a.val) r.val) at he
      obtain ⟨hp,rfl⟩ := ZFSet.pair_injective he
      have hα' := boundAt_unique C hL a ha α hα
      exact ⟨code_injective hp,a,ha,hα' ▸ Option.some.inj (hdec.symm.trans (decodePair a α r hr))⟩

theorem indexedName_admitted (selector : Bool) {A K L : T}
    (hL : GraphFunction L.val A.val K.val) (top : ℙ) (Ω n i : T) :
    (codeGround C Q).arena.admits (indexedName C M selector hL top Ω n i) := by
  obtain ⟨Y,hY⟩ := global_root C M selector A Ω Q (topObj C top) L K n i (one C M) hL
  exact ⟨Y.val,Y.property,indexedRoot_decodes C M selector hL top Ω n i Y hY⟩


def globalFamilyName {A K L : T} (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω : T) : Name ℙ :=
  indexedName C M false hL top Ω (zero C M) (zero C M)

def selectorName {A K L : T} (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω n : T) : Name ℙ :=
  indexedName C M true hL top Ω n (zero C M)

theorem indexedName_val (selector : Bool) {A K L : T}
    (hL : GraphFunction L.val A.val K.val) (top : ℙ) (Ω n i : T) {F : Set ℙ}
    (ht : top∈F) (x : ZFSet.{u}) :
    x∈Name.val F (indexedName C M selector hL top Ω n i) ↔
      ∃ (a : T) (ha : a.val∈A.val),
        x=ZFSet.pair a.val (Name.val F (childName C M selector top a n i (boundAt C hL a ha) Ω)) := by
  rw [Name.mem_val_iff]
  constructor
  · rintro ⟨p,hp,z,hz,hv⟩
    obtain ⟨_,a,ha,rfl⟩ := (indexedName_entries C M selector hL top Ω n i p z).mp hz
    refine ⟨a,ha,hv.symm.trans ?_⟩
    rw [val_kpairName ht,Name.val_check ht]
  · rintro ⟨a,ha,hx⟩
    refine ⟨top,ht,_,(indexedName_entries C M selector hL top Ω n i _ _).mpr ⟨rfl,a,ha,rfl⟩,?_⟩
    rw [val_kpairName ht,Name.val_check ht,hx]

#print axioms global_root
#print axioms indexedName_admitted
#print axioms indexedName_val

end
end KYGroundModel.PriorGlobalNames
