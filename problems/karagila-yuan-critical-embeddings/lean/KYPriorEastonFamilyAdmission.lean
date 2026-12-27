import KYPriorEastonRowAdmission

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Actual prior-ground named block and ω-family roots by two exact
internal Replacement instances. -/
namespace KYGroundModel.PriorEastonFamilyAdmission

open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open UltrapowerSentence PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonRowAdmission
open PriorEastonAssembly (one)
open GroundCheck (checkCode checkCodeFormula realize_checkCodeFormula)
open UniformSupportChoice.ActualNameBridge (kpairName val_kpairName)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def topImage {Q : Type u} (top : Q) {I : Type u} (f : I → Name Q) : Name Q :=
  Name.mk ⟨I,fun _ => top,fun i => Quotient.out (f i)⟩

theorem topImage_entries {Q : Type u} (top : Q) {I : Type u} (f : I → Name Q) (p : Q) (y : Name Q) :
    (p,y)∈Name.entries (topImage top f) ↔ p=top ∧ ∃ i, y=f i := by
  change (∃ i, (top,Name.mk (Quotient.out (f i)))=(p,y)) ↔ _
  simp only [show ∀ x : Name Q, Name.mk (Quotient.out x)=x from fun x => Quotient.out_eq x,Prod.mk.injEq]
  exact ⟨fun ⟨i,hp,hy⟩ => ⟨hp.symm,i,hy.symm⟩,fun ⟨hp,i,hy⟩ => ⟨i,hp.symm,hy.symm⟩⟩

variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

def BlockEntry (z Q top a n α B : T) : Prop :=
  ∃ i : T, i.val∈α.val ∧ ∃ r : T,
    (∀ x : T, x.val∈r.val ↔ RowEntry C x Q top a n i α B) ∧ z.val=ZFSet.pair top.val r.val

def blockEntryAt {k} (z Q top a n α B : Fin k) : Formula k :=
  boundedEx α (.ex ((rowRootAt 0 Q.succ.succ top.succ.succ a.succ.succ n.succ.succ 1 α.succ.succ B.succ.succ).and
    (pairAt z.succ.succ top.succ.succ 0)))

include M in
theorem realize_blockEntryAt {k} (z Q top a n α B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (blockEntryAt z Q top a n α B) ρ ↔
      BlockEntry C (ρ z) (ρ Q) (ρ top) (ρ a) (ρ n) (ρ α) (ρ B) := by
  simp only [blockEntryAt,BlockEntry,realize_boundedEx C,realize,realize_rowRootAt C M,
    ground_realize_pairAt C M]
  rfl

def blockRootAt {k} (z Q top a n α B : Fin k) : Formula k :=
  Axioms.all (Axioms.equiv (.mem 0 z.succ)
    (blockEntryAt 0 Q.succ top.succ a.succ n.succ α.succ B.succ))

include M in
theorem realize_blockRootAt {k} (z Q top a n α B : Fin k) (ρ : Fin k → T) :
    realize GroundMem (blockRootAt z Q top a n α B) ρ ↔
      ∀ x : T, x.val∈(ρ z).val ↔ BlockEntry C x (ρ Q) (ρ top) (ρ a) (ρ n) (ρ α) (ρ B) := by
  simp only [blockRootAt,Axioms.realize_all,Axioms.realize_equiv,realize_blockEntryAt C M,realize]
  rfl

theorem blockRoot_unique {Y Y' Q top a n α B : T}
    (hY : ∀ z : T, z.val∈Y.val ↔ BlockEntry C z Q top a n α B)
    (hY' : ∀ z : T, z.val∈Y'.val ↔ BlockEntry C z Q top a n α B) :
    Y=Y' := PriorEastonTransport.exact_set_unique C (fun z => (hY z).trans (hY' z).symm)

def blockOutput : Formula 8 :=
  .ex ((rowRootAt 0 3 4 5 6 2 7 8).and (pairAt 1 4 0))

include M in
theorem realize_blockOutput (z i Q top a n α B : T) :
    realize GroundMem blockOutput (extend z (extend i ![Q,top,a,n,α,B])) ↔
      ∃ r : T, (∀ x : T, x.val∈r.val ↔ RowEntry C x Q top a n i α B) ∧
        z.val=ZFSet.pair top.val r.val := by
  simp only [blockOutput,realize,realize_rowRootAt C M,ground_realize_pairAt C M]
  rfl

include M in
theorem block_root (Q top a n α B : T) :
    ∃ Y : T, ∀ z : T, z.val∈Y.val ↔ BlockEntry C z Q top a n α B := by
  obtain ⟨Y,hY,h⟩ := replace_ground_range C M α blockOutput ![Q,top,a,n,α,B] (by
    intro i hi
    obtain ⟨r,hr⟩ := row_root C M Q top a n i α B
    let y : T := ⟨_,rawPair_ground C M top.property r.property⟩
    refine ⟨y,(realize_blockOutput C M y i Q top a n α B).mpr ⟨r,hr,rfl⟩,?_⟩
    intro z hz
    obtain ⟨r',hr',he⟩ := (realize_blockOutput C M z i Q top a n α B).mp hz
    have heq := rowRoot_unique C hr' hr
    subst r'
    exact Subtype.ext he)
  exact ⟨⟨Y,hY⟩,fun z => (h z).trans
    (exists_congr fun i => Iff.rfl.and (realize_blockOutput C M z i Q top a n α B))⟩

def topObj (top : ℙ) : T := ⟨code top,C.transitive (code_mem top) Q.property⟩

def blockName (top : ℙ) (a n α : T) : Name ℙ :=
  topImage top (fun j : Shrink.{u} (↥α.val) =>
    let i := (equivShrink.{u} (↥α.val)).symm j
    rowName C M top a n ⟨i.val,C.transitive i.property α.property⟩ α)

theorem blockName_entries (top : ℙ) (a n α : T) (p : ℙ) (x : Name ℙ) :
    (p,x)∈Name.entries (blockName C M top a n α) ↔ p=top ∧
      ∃ i : T, i.val∈α.val ∧ x=rowName C M top a n i α := by
  rw [blockName,topImage_entries]
  refine Iff.rfl.and ⟨?_,?_⟩
  · rintro ⟨j,h⟩
    let i := (equivShrink.{u} (↥α.val)).symm j
    exact ⟨⟨i.val,C.transitive i.property α.property⟩,i.property,h⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨(equivShrink.{u} (↥α.val)) ⟨i.val,hi⟩,?_⟩
    simp only [Equiv.symm_apply_apply]

theorem rowRoot_decodes (top : ℙ) (a n i α Y : T)
    (hY : ∀ z : T, z.val∈Y.val ↔ RowEntry C z Q (topObj C top) a n i α (one C M)) :
    (codeGround C Q).decode Y.val=some (rowName C M top a n i α) := by
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let D := nativeRootCoding C Q
  let q₀ := topObj C top
  refine decode_literal_root C' D (rs:=Y.val) Y.property ?_ _ ?_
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
      change PriorEastonConditions.tuple a.val n.val i.val d.val (one C M).val∈code p
      rw [hp]
      exact hw

theorem blockRoot_decodes (top : ℙ) (a n α Y : T)
    (hY : ∀ z : T, z.val∈Y.val ↔ BlockEntry C z Q (topObj C top) a n α (one C M)) :
    (codeGround C Q).decode Y.val=some (blockName C M top a n α) := by
  let C' := codeGround C Q
  let D := nativeRootCoding C Q
  refine decode_literal_root C' D (rs:=Y.val) Y.property ?_ _ ?_
  · intro z hz
    obtain ⟨i,_,r,hr,he⟩ := (hY ⟨z,C.transitive hz Y.property⟩).mp hz
    exact ⟨top,r.val,rowName C M top a n i α,he,rowRoot_decodes C M top a n i α r hr⟩
  · intro p x
    rw [blockName_entries C M]
    constructor
    · rintro ⟨rfl,i,hi,rfl⟩
      obtain ⟨r,hr⟩ := row_root C M Q (topObj C p) a n i α (one C M)
      let z : T := ⟨_,rawPair_ground C M (topObj C p).property r.property⟩
      exact ⟨r.val,(hY z).mpr ⟨i,hi,r,hr,rfl⟩,rowRoot_decodes C M p a n i α r hr⟩
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨i,hi,r,hr,he⟩ := (hY ⟨_,C.transitive hb Y.property⟩).mp hb
      change ZFSet.pair (code p) b=ZFSet.pair (code top) r.val at he
      obtain ⟨hp,rfl⟩ := ZFSet.pair_injective he
      exact ⟨code_injective hp,i,hi,Option.some.inj (hdec.symm.trans
        (rowRoot_decodes C M top a n i α r hr))⟩

def familyOutput : Formula 7 := .ex (.ex
  ((blockRootAt 1 4 5 6 3 7 8).and ((checkAt 0 3 5).and (GroundOrbit.entryAt 2 5 0 1))))

include M in
theorem realize_familyOutput (z n Q top a α B : T) :
    realize GroundMem familyOutput (extend z (extend n ![Q,top,a,α,B])) ↔
      ∃ r : T, (∀ x : T, x.val∈r.val ↔ BlockEntry C x Q top a n α B) ∧
        z.val=sequenceEntry top.val (checkCode top.val n.val) r.val := by
  simp only [familyOutput,realize,realize_blockRootAt C M,realize_checkAt C M,
    GroundOrbit.realize_entryAt C M]
  constructor
  · rintro ⟨r,d,hr,hd,hz⟩
    exact ⟨r,hr,hd ▸ hz⟩
  · rintro ⟨r,hr,hz⟩
    exact ⟨r,⟨_,GroundCheck.checkCode_ground C M top n⟩,hr,rfl,hz⟩

def FamilyEntry (z Ω Q top a α B : T) : Prop :=
  ∃ n : T, n.val∈Ω.val ∧ ∃ r : T,
    (∀ x : T, x.val∈r.val ↔ BlockEntry C x Q top a n α B) ∧
      z.val=sequenceEntry top.val (checkCode top.val n.val) r.val

include M in
theorem family_root (Ω Q top a α B : T) :
    ∃ Y : T, ∀ z : T, z.val∈Y.val ↔ FamilyEntry C z Ω Q top a α B := by
  obtain ⟨Y,hY,h⟩ := replace_ground_range C M Ω familyOutput ![Q,top,a,α,B] (by
    intro n hn
    obtain ⟨r,hr⟩ := block_root C M Q top a n α B
    have hc := GroundCheck.checkCode_ground C M top n
    let y : T := ⟨_,rawPair_ground C M top.property (kpairRoot_ground C M top.property hc r.property)⟩
    refine ⟨y,(realize_familyOutput C M y n Q top a α B).mpr ⟨r,hr,rfl⟩,?_⟩
    intro z hz
    obtain ⟨r',hr',he⟩ := (realize_familyOutput C M z n Q top a α B).mp hz
    have heq := blockRoot_unique C hr' hr
    subst r'
    exact Subtype.ext he)
  exact ⟨⟨Y,hY⟩,fun z => (h z).trans
    (exists_congr fun n => Iff.rfl.and (realize_familyOutput C M z n Q top a α B))⟩

def familyName (top : ℙ) (a α Ω : T) : Name ℙ :=
  topImage top (fun j : Shrink.{u} (↥Ω.val) =>
    let n := (equivShrink.{u} (↥Ω.val)).symm j
    kpairName top (Name.check top n.val)
      (blockName C M top a ⟨n.val,C.transitive n.property Ω.property⟩ α))

theorem familyName_entries (top : ℙ) (a α Ω : T) (p : ℙ) (x : Name ℙ) :
    (p,x)∈Name.entries (familyName C M top a α Ω) ↔ p=top ∧
      ∃ n : T, n.val∈Ω.val ∧
        x=kpairName top (Name.check top n.val) (blockName C M top a n α) := by
  rw [familyName,topImage_entries]
  refine Iff.rfl.and ⟨?_,?_⟩
  · rintro ⟨j,h⟩
    let n := (equivShrink.{u} (↥Ω.val)).symm j
    exact ⟨⟨n.val,C.transitive n.property Ω.property⟩,n.property,h⟩
  · rintro ⟨n,hn,rfl⟩
    refine ⟨(equivShrink.{u} (↥Ω.val)) ⟨n.val,hn⟩,?_⟩
    simp only [Equiv.symm_apply_apply]

theorem familyName_admitted (top : ℙ) (a α Ω : T) :
    (codeGround C Q).arena.admits (familyName C M top a α Ω) := by
  let C' := codeGround C Q
  have M' : GroundModelZF C' := M
  let D := nativeRootCoding C Q
  let t := topObj C top
  obtain ⟨Y,hY⟩ := family_root C M Ω Q t a α (one C M)
  have decodePair (n r : T) (hr : ∀ x : T, x.val∈r.val ↔ BlockEntry C x Q t a n α (one C M)) :
      C'.decode (kpairRootCode t.val (checkCode t.val n.val) r.val)=some
        (kpairName top (Name.check top n.val) (blockName C M top a n α)) :=
    decode_kpairRoot C' M' D top (GroundCheck.checkCode_ground C M t n) r.property
      (GroundCheck.checkCode_decodes C' M' D top (show GroundType C' from n))
      (blockRoot_decodes C M top a n α r hr)
  refine ⟨Y.val,Y.property,decode_literal_root C' D Y.property ?_ _ ?_⟩
  · intro z hz
    obtain ⟨n,_,r,hr,hz'⟩ := (hY ⟨z,C.transitive hz Y.property⟩).mp hz
    exact ⟨top,_,_,hz',decodePair n r hr⟩
  · intro p x
    rw [familyName_entries C M]
    constructor
    · rintro ⟨rfl,n,hn,rfl⟩
      obtain ⟨r,hr⟩ := block_root C M Q t a n α (one C M)
      let z : T := ⟨_,rawPair_ground C M t.property
        (kpairRoot_ground C M t.property (GroundCheck.checkCode_ground C M t n) r.property)⟩
      exact ⟨_,(hY z).mpr ⟨n,hn,r,hr,rfl⟩,decodePair n r hr⟩
    · rintro ⟨b,hb,hdec⟩
      obtain ⟨n,hn,r,hr,he⟩ := (hY ⟨_,C.transitive hb Y.property⟩).mp hb
      change ZFSet.pair (code p) b=ZFSet.pair (code top) (kpairRootCode t.val (checkCode t.val n.val) r.val) at he
      obtain ⟨hp,rfl⟩ := ZFSet.pair_injective he
      exact ⟨code_injective hp,n,hn,Option.some.inj (hdec.symm.trans (decodePair n r hr))⟩

#print axioms block_root
#print axioms blockRoot_decodes
#print axioms family_root
#print axioms familyName_admitted

end
end KYGroundModel.PriorEastonFamilyAdmission
