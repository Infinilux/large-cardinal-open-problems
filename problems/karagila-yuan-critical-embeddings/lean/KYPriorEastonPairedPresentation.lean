import KYPriorEastonPresentation

set_option maxHeartbeats 800000
set_option Elab.async false
set_option linter.style.haveILetI false

/-! The actual prior collapse reindexes the independently constructed native
forcing presentations. Each of the eleven fixed forcing parameters is actually
the image by j; no parameter-alignment or forcing preservation is assumed. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge GroundHS GroundOrbit GroundNameAction GroundForcing
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonAssembly (zero bits)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorEastonSupport
open KYGroundModel.PriorEastonTransport
open KYGroundModel.ForcingTransfer (Presentation Transport)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYFinalRank (natSet)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val∈K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

def retype {A B : Set ZFSet.{u}} (h : A=B) (x : A) : B :=
  ⟨x.val,h ▸ x.property⟩

theorem realize_retype {A B : Set ZFSet.{u}} (h : A=B) {n : ℕ}
    (φ : Formula n) (ρ : Fin n → A) :
    realize (fun (x y : A) => x.val∈y.val) φ ρ ↔
      realize (fun (x y : B) => x.val∈y.val) φ (fun i => retype h (ρ i)) := by
  subst B
  rfl

theorem two_natSet : (natSet.{u} 2) = {(∅ : ZFSet.{u}),{(∅ : ZFSet.{u})}} := by
  have one : natSet.{u} 1 = {(∅ : ZFSet.{u})} := by
    rw [show (1 : ℕ)=0+1 from rfl,natSet_succ,natSet_zero]
    ext x
    simp
  rw [show (2 : ℕ)=1+1 from rfl,natSet_succ,one]
  ext x
  rw [ZFSet.mem_insert_iff,ZFSet.mem_singleton,ZFSet.mem_pair,or_comm]

theorem atomic_tag_nat : ∀ (t : GroundAtomic.Tag), ∃ n : ℕ, (t.code : ZFSet.{u})=natSet n := by
  intro t
  cases t with
  | equal => exact ⟨0,natSet_zero.symm⟩
  | member =>
    refine ⟨1,?_⟩
    change ({(∅ : ZFSet.{u})} : ZFSet.{u})=natSet 1
    rw [show (1 : ℕ)=0+1 from rfl,natSet_succ,natSet_zero]
    ext x
    simp
  | reversed => exact ⟨2,two_natSet.symm⟩

theorem atomic_tagSet_nat : (GroundAtomic.tagSet : ZFSet.{u})=natSet 3 := by
  rw [show (3 : ℕ)=2+1 from rfl,natSet_succ,two_natSet]
  change insert (∅ : ZFSet.{u}) ({({∅} : ZFSet.{u}),({∅,{∅}} : ZFSet.{u})} : ZFSet.{u}) =
    insert ({∅,{∅}} : ZFSet.{u}) ({∅,{∅}} : ZFSet.{u})
  ext x
  simp only [ZFSet.mem_insert_iff,ZFSet.mem_singleton]
  tauto

theorem j_finite_code (a : GroundType C) (n : ℕ) (ha : a.val=natSet n) :
    (J a).val = a.val := by
  have e : a=natTag C hΩ n := Subtype.ext ha
  exact (congrArg (fun v => (J v).val) e).trans ((j_nat C M AC hΩ hΩK hU n).trans ha.symm)

theorem j_finite_tag (a : GroundType C) (t : GroundAtomic.Tag) (ha : a.val=t.code) :
    (J a).val = a.val := by
  obtain ⟨n,hn⟩ := atomic_tag_nat  t
  exact j_finite_code M AC hΩ hΩK hU a n (ha.trans hn)

theorem j_finite_tagSet (a : GroundType C) (ha : a.val=GroundAtomic.tagSet) :
    (J a).val = a.val :=
  j_finite_code M AC hΩ hΩK hU a 3 (ha.trans atomic_tagSet_nat)

variable (S : System C M) (X : PosetPool S)
variable (S' : System (liftedGround M AC hΩ hΩK hU) (liftedZF M AC hΩ hΩK hU)) (X' : PosetPool S')

theorem paired_literal_presentations (hQ : J X.Q = X'.Q) (hB : J S.B = S'.B) (hI : J S.Ω = S'.Ω) :
    letI := actualMulAction S X
    letI := actualMulAction S' X'
    ∃ A : Presentation (Typed X.Q.val) (group S),
    ∃ B : Presentation (Typed X'.Q.val) (group S'),
    ∃ hA : A.carrier=C.ground, ∃ _hB' : B.carrier=(V₁).ground,
      A.enc=code (Q:=X.Q.val) ∧ B.enc=code (Q:=X'.Q.val) ∧
      A.chain=chain S ∧ B.chain=chain S' ∧
      (∀ n, (A.context.supports.indexCode n).val=natSet n) ∧
      (∀ n, (B.context.supports.indexCode n).val=natSet n) ∧
      (∀ g : group S, (A.context.supports.groupCode g).val=(groupCode S g).val) ∧
      (∀ g : group S', (B.context.supports.groupCode g).val=(groupCode S' g).val) ∧
      ∃ T : Transport A B,
        ∀ a : A.Object, (T.map a).val=(J (retype hA a)).val := by
  letI := actualMulAction S X
  letI := actualMulAction S' X'
  obtain ⟨A,hA,encA,chainA,condA,grpA,idxA,orderA,incA,actA,tagA,gcodeA⟩ := exists_literal_presentation S X
  obtain ⟨B,hB',encB,chainB,condB,grpB,idxB,orderB,incB,actB,tagB,gcodeB⟩ := exists_literal_presentation S' X'
  let toA (a : A.Object) : GroundType C := retype hA a
  let toB (b : B.Object) : GroundType V₁ := retype hB' b
  let fromB (b : GroundType V₁) : B.Object := retype hB'.symm b
  let aO := toA A.context.poset.order
  let bO := toB B.context.poset.order
  let aI := toA A.context.supports.incidence
  let bI := toB B.context.supports.incidence
  let aR := toA A.context.actions.actions
  let bR := toB B.context.actions.actions
  have eZ : J (zero C M)=zero V₁ Z₁ := Subtype.ext (j_zero_tag C M AC hΩ hΩK hU)
  have eO : J aO=bO := by
    have hs := (realize_orderTableAt C (M:=M) 0 1 ![aO,X.Q]).2 orderA
    have ht := (j_elementary M AC hΩ hΩK hU (orderTableAt 0 1) ![aO,X.Q]).2 hs
    have hj : ∀ z : GroundType V₁, z.val∈(J aO).val ↔ OrderEntry V₁ z (J X.Q) :=
      (realize_orderTableAt V₁ (M:=Z₁) 0 1 (fun i => J (![aO,X.Q] i))).1 ht
    rw [hQ] at hj
    exact exact_set_unique V₁ (fun z => (hj z).trans (orderB z).symm)
  have eI : J aI=bI := by
    have hs := (realize_incidenceTableAt C (M:=M) 0 1 2 ![aI,S.B,S.Ω]).2 incA
    have ht := (j_elementary M AC hΩ hΩK hU (incidenceTableAt 0 1 2) ![aI,S.B,S.Ω]).2 hs
    have hj : ∀ z : GroundType V₁, z.val∈(J aI).val ↔ IncidenceEntry V₁ z (J S.B) (J S.Ω) :=
      (realize_incidenceTableAt V₁ (M:=Z₁) 0 1 2 (fun i => J (![aI,S.B,S.Ω] i))).1 ht
    rw [hB,hI] at hj
    exact exact_set_unique V₁ (fun z => (hj z).trans (incB z).symm)
  have eR : J aR=bR := by
    have hs := (realize_actionTableAt C (M:=M) 0 1 2 3 ![aR,S.B,X.Q,zero C M]).2 actA
    have ht := (j_elementary M AC hΩ hΩK hU (actionTableAt 0 1 2 3) ![aR,S.B,X.Q,zero C M]).2 hs
    have hj : ∀ z : GroundType V₁, z.val∈(J aR).val ↔ ActionEntry V₁ z (J S.B) (J X.Q) (J (zero C M)) :=
      (realize_actionTableAt V₁ (M:=Z₁) 0 1 2 3 (fun i => J (![aR,S.B,X.Q,zero C M] i))).1 ht
    rw [hB,hQ,eZ] at hj
    exact exact_set_unique V₁ (fun z => (hj z).trans (actB z).symm)
  have eQ : J (toA A.context.poset.conditions)=toB B.context.poset.conditions :=
    (congrArg J (Subtype.ext condA)).trans (hQ.trans (Subtype.ext condB.symm))
  have eB : J (toA A.context.supports.groups)=toB B.context.supports.groups :=
    (congrArg J (Subtype.ext grpA)).trans (hB.trans (Subtype.ext grpB.symm))
  have eΩ : J (toA A.context.supports.indices)=toB B.context.supports.indices :=
    (congrArg J (Subtype.ext idxA)).trans (hI.trans (Subtype.ext idxB.symm))
  let T : Transport A B := {
    map := fun a => fromB (J (toA a))
    elementary := by
      intro n φ ρ
      exact (realize_retype hA φ ρ).trans (((j_elementary M AC hΩ hΩK hU φ
        (fun i => toA (ρ i))).symm).trans (realize_retype hB'.symm φ (fun i => J (toA (ρ i)))))
    parameters := by
      intro i
      apply Subtype.ext
      change (J (toA (A.parameters i))).val = (B.parameters i).val
      fin_cases i
      · exact congrArg Subtype.val eQ
      · exact congrArg Subtype.val eO
      · exact j_finite_tag M AC hΩ hΩK hU (toA (A.parameters 2)) GroundAtomic.Tag.equal rfl
      · exact j_finite_tag M AC hΩ hΩK hU (toA (A.parameters 3)) GroundAtomic.Tag.member rfl
      · exact j_finite_tag M AC hΩ hΩK hU (toA (A.parameters 4)) GroundAtomic.Tag.reversed rfl
      · exact j_finite_tagSet M AC hΩ hΩK hU (toA (A.parameters 5)) rfl
      · exact congrArg Subtype.val eB
      · exact congrArg Subtype.val eΩ
      · exact congrArg Subtype.val eI
      · exact congrArg Subtype.val eR
      · exact j_finite_code M AC hΩ hΩK hU (toA (A.parameters 10)) 0 natSet_zero.symm
  }
  exact ⟨A,B,hA,hB',encA,encB,chainA,chainB,tagA,tagB,gcodeA,gcodeB,T,fun _ => rfl⟩

theorem paired_tagged_presentations (hQ : J X.Q = X'.Q) (hB : J S.B = S'.B) (hI : J S.Ω = S'.Ω) :
    letI := actualMulAction S X
    letI := actualMulAction S' X'
    ∃ A : Presentation (Typed X.Q.val) (group S),
    ∃ B : Presentation (Typed X'.Q.val) (group S'),
    ∃ hA : A.carrier=C.ground, ∃ _hB' : B.carrier=(V₁).ground,
      A.enc=code (Q:=X.Q.val) ∧ B.enc=code (Q:=X'.Q.val) ∧
      A.chain=chain S ∧ B.chain=chain S' ∧
      (∀ n, (A.context.supports.indexCode n).val=natSet n) ∧
      (∀ n, (B.context.supports.indexCode n).val=natSet n) ∧
      ∃ T : Transport A B,
        ∀ a : A.Object, (T.map a).val=(J (retype hA a)).val := by
  letI := actualMulAction S X
  letI := actualMulAction S' X'
  obtain ⟨A,B,hA,hB,encA,encB,chainA,chainB,tagA,tagB,_,_,T,hT⟩ :=
    paired_literal_presentations M AC hΩ hΩK hU S X S' X' hQ hB hI
  exact ⟨A,B,hA,hB,encA,encB,chainA,chainB,tagA,tagB,T,hT⟩

#print axioms paired_literal_presentations

theorem paired_presentations (hQ : J X.Q = X'.Q) (hB : J S.B = S'.B) (hI : J S.Ω = S'.Ω) :
    letI := actualMulAction S X
    letI := actualMulAction S' X'
    ∃ A : Presentation (Typed X.Q.val) (group S),
    ∃ B : Presentation (Typed X'.Q.val) (group S'),
    ∃ hA : A.carrier=C.ground, ∃ _hB' : B.carrier=(V₁).ground,
      A.enc=code (Q:=X.Q.val) ∧ B.enc=code (Q:=X'.Q.val) ∧
      A.chain=chain S ∧ B.chain=chain S' ∧
      ∃ T : Transport A B,
        ∀ a : A.Object, (T.map a).val=(J (retype hA a)).val := by
  letI := actualMulAction S X
  letI := actualMulAction S' X'
  obtain ⟨A,B,hA,hB,encA,encB,chainA,chainB,_,_,T,hT⟩ :=
    paired_tagged_presentations M AC hΩ hΩK hU S X S' X' hQ hB hI
  exact ⟨A,B,hA,hB,encA,encB,chainA,chainB,T,hT⟩

#print axioms paired_tagged_presentations
#print axioms paired_presentations

end KYGroundModel.PriorEastonPresentation
