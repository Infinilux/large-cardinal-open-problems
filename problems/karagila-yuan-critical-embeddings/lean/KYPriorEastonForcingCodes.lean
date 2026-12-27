import KYPriorEastonAction
import KYPriorEastonTransport
import KYGroundAtomicRowFormula

set_option maxHeartbeats 650000
set_option Elab.async false

namespace KYGroundModel.PriorEastonForcingCodes
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.PriorEastonAction
open KYGroundModel.PriorEastonTransport
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.WBaseClosure (modelSep)
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)

def orderEntryAt {n} (z Q : Fin n) : Formula n :=
  .ex (.ex ((pairAt z.succ.succ 1 0).and
    ((Formula.mem 1 Q.succ.succ).and ((Formula.mem 0 Q.succ.succ).and (subsetsAt 0 1)))))

def OrderEntry (z Q : GroundType C) : Prop :=
  ∃ p q : GroundType C, z.val = ZFSet.pair p.val q.val ∧ p.val ∈ Q.val ∧ q.val ∈ Q.val ∧ q.val ⊆ p.val

include M in
theorem realize_orderEntryAt {n} (z Q : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (orderEntryAt z Q) η ↔ OrderEntry C (η z) (η Q) := by
  simp only [orderEntryAt,OrderEntry,realize,ground_realize_pairAt C M,realize_subsetsAt C]
  rfl

include M in
theorem orderTable (Q : GroundType C) : ∃ O : GroundType C, ∀ z : GroundType C, z.val ∈ O.val ↔ OrderEntry C z Q := by
  let bound : GroundType C := ⟨ZFSet.prod Q.val Q.val,prod_ground C M Q.property Q.property⟩
  obtain ⟨O,hO⟩ := modelSep (n:=1) C M (orderEntryAt 0 1) (fun _ => Q) bound
  refine ⟨O,fun z => ((hO z).trans (and_congr Iff.rfl
    (realize_orderEntryAt C (M:=M) 0 1 (extend z (fun _ => Q))))).trans ⟨And.right,?_⟩⟩
  rintro ⟨p,q,he,hp,hq,hle⟩
  refine ⟨?_,p,q,he,hp,hq,hle⟩
  change z.val ∈ ZFSet.prod Q.val Q.val
  rw [he]
  exact ZFSet.pair_mem_prod.2 ⟨hp,hq⟩

def orderTableAt {n} (O Q : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 O.succ) (orderEntryAt 0 Q.succ))

include M in
theorem realize_orderTableAt {n} (O Q : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (orderTableAt O Q) η ↔ ∀ z : GroundType C,
      z.val ∈ (η O).val ↔ OrderEntry C z (η Q) := by
  simp only [orderTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_orderEntryAt C (M:=M)]
  rfl

/-- A universe-small type whose data are exactly the literal condition codes
of Q, with no re-interpretation as ambient cardinal functions. -/
@[ext] structure Typed (Q : ZFSet.{u}) : Type u where
  raw : Shrink.{u} (↥Q)

noncomputable def code {Q : ZFSet.{u}} (p : Typed Q) : ZFSet.{u} :=
  ((equivShrink.{u} (↥Q)).symm p.raw).val

theorem code_mem {Q : ZFSet.{u}} (p : Typed Q) : code p ∈ Q :=
  ((equivShrink.{u} (↥Q)).symm p.raw).property

theorem code_injective {Q : ZFSet.{u}} : Function.Injective (code (Q:=Q)) :=
  fun _ _ h => Typed.ext ((equivShrink.{u} (↥Q)).symm.injective (Subtype.ext h))

theorem code_surjective {Q z : ZFSet.{u}} (h : z ∈ Q) : ∃ p : Typed Q, code p = z := by
  obtain ⟨p,hp⟩ := (equivShrink.{u} (↥Q)).symm.surjective ⟨z,h⟩
  exact ⟨⟨p⟩,congrArg Subtype.val hp⟩

noncomputable instance {Q : ZFSet.{u}} : PartialOrder (Typed Q) where
  le p q := code q ⊆ code p
  lt p q := code q ⊆ code p ∧ ¬ code p ⊆ code q
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := fun _ h => h
  le_trans _ _ _ h₁ h₂ := fun _ h => h₁ (h₂ h)
  le_antisymm _ _ h₁ h₂ := code_injective (ZFSet.ext fun _ => ⟨fun h => h₂ h,fun h => h₁ h⟩)

theorem le_iff_code {Q : ZFSet.{u}} (p q : Typed Q) :
    p ≤ q ↔ code q ⊆ code p := Iff.rfl

noncomputable def codeGround (Q : GroundType C) : CodedGround (Typed Q.val) :=
  CanonicalDecoder.codedGround (code (Q:=Q.val)) code_injective C.ground C.transitive

include M in
theorem typedPosetCodes (Q : GroundType C) :
    Nonempty (GroundAtomic.PosetCodes (codeGround C Q) (code (Q:=Q.val))) := by
  obtain ⟨O,hO⟩ := orderTable C (M:=M) Q
  refine ⟨⟨⟨Q.val,Q.property⟩,⟨O.val,O.property⟩,code_mem,fun z hz => code_surjective hz,?_⟩⟩
  intro p q
  let p' : GroundType C := ⟨code p,C.transitive (code_mem p) Q.property⟩
  let q' : GroundType C := ⟨code q,C.transitive (code_mem q) Q.property⟩
  constructor
  · intro h
    let z : GroundType C := ⟨_,C.transitive h O.property⟩
    obtain ⟨a,b,he,_,_,hle⟩ := (hO z).1 h
    obtain ⟨hp,hq⟩ := ZFSet.pair_inj.1 he
    change code q ⊆ code p
    exact hp.symm ▸ hq.symm ▸ hle
  · intro h
    let z : GroundType C := ⟨_,rawPair_ground C M p'.property q'.property⟩
    exact (hO z).2 ⟨p',q',rfl,code_mem p,code_mem q,h⟩

/-- Descriptor for the external F supplied by another construction.
Every dense requirement is exactly one ground-owned subset trace on the
literal typed head. No existence assertion is included. -/
structure ExternalF (Q : GroundType C) (F : Set (Typed Q.val)) : Prop where
  nonempty : F.Nonempty
  up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F
  directed : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q
  meet : ∀ D : GroundType C, (∀ q : Typed Q.val, ∃ r ≤ q, code r ∈ D.val) →
    ∃ q ∈ F, code q ∈ D.val

theorem externalF_ground_traces (Q : GroundType C) (F : Set (Typed Q.val)) :
    ExternalF C Q F ↔
      F.Nonempty ∧ (∀ {p q}, p ∈ F → p ≤ q → q ∈ F) ∧
      (∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q) ∧
      ∀ E : Set (Typed Q.val),
        (∃ D : GroundType C, E = {p | code p ∈ D.val}) →
        (∀ q : Typed Q.val, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E := by
  constructor
  · intro h
    refine ⟨h.nonempty,@h.up,@h.directed,?_⟩
    rintro E ⟨D,rfl⟩ hd
    exact h.meet D hd
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,@h₂,@h₃,fun D hd => h₄ _ ⟨D,rfl⟩ hd⟩

def actionTag (g p q : ZFSet.{u}) := ZFSet.pair g (ZFSet.pair p q)

def actionEntryAt {n} (z G Q Zero : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex ((pairAt z.succ.succ.succ.succ 3 0).and ((pairAt 0 2 1).and
    ((Formula.mem 3 G.succ.succ.succ.succ).and
      ((Formula.mem 2 Q.succ.succ.succ.succ).and
        ((Formula.mem 1 Q.succ.succ.succ.succ).and (imageAt 3 Zero.succ.succ.succ.succ 2 1)))))))))

def ActionEntry (z G Q Zero : GroundType C) : Prop :=
  ∃ g p q : GroundType C, z.val = actionTag g.val p.val q.val ∧
    g.val ∈ G.val ∧ p.val ∈ Q.val ∧ q.val ∈ Q.val ∧ Image C g Zero p q

include M in
theorem realize_actionEntryAt {n} (z G Q Zero : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (actionEntryAt z G Q Zero) η ↔ ActionEntry C (η z) (η G) (η Q) (η Zero) := by
  simp only [actionEntryAt,ActionEntry,realize,ground_realize_pairAt C M,realize_imageAt C (M:=M)]
  change (∃ g p q t : GroundType C, (η z).val = ZFSet.pair g.val t.val ∧
    t.val = ZFSet.pair p.val q.val ∧ g.val ∈ (η G).val ∧ p.val ∈ (η Q).val ∧
      q.val ∈ (η Q).val ∧ Image C g (η Zero) p q) ↔ _
  constructor
  · rintro ⟨g,p,q,t,hz,ht,hg,hp,hq,hi⟩
    refine ⟨g,p,q,?_,hg,hp,hq,hi⟩
    rw [hz,ht]
    rfl
  · rintro ⟨g,p,q,he,hg,hp,hq,hi⟩
    exact ⟨g,p,q,⟨_,rawPair_ground C M p.property q.property⟩,he,rfl,hg,hp,hq,hi⟩

include M in
theorem actionTable (G Q Zero : GroundType C) : ∃ R : GroundType C, ∀ z : GroundType C,
    z.val ∈ R.val ↔ ActionEntry C z G Q Zero := by
  let bound : GroundType C := ⟨ZFSet.prod G.val (ZFSet.prod Q.val Q.val),
    prod_ground C M G.property (prod_ground C M Q.property Q.property)⟩
  obtain ⟨R,hR⟩ := modelSep (n:=3) C M (actionEntryAt 0 1 2 3) ![G,Q,Zero] bound
  refine ⟨R,fun z => ((hR z).trans (and_congr Iff.rfl
    (realize_actionEntryAt C (M:=M) 0 1 2 3 (extend z ![G,Q,Zero])))).trans ⟨And.right,?_⟩⟩
  rintro ⟨g,p,q,he,hg,hp,hq,hi⟩
  refine ⟨?_,g,p,q,he,hg,hp,hq,hi⟩
  change z.val ∈ ZFSet.prod G.val (ZFSet.prod Q.val Q.val)
  rw [he]
  exact ZFSet.pair_mem_prod.2 ⟨hg,ZFSet.pair_mem_prod.2 ⟨hp,hq⟩⟩

def actionTableAt {n} (R G Q Zero : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 R.succ) (actionEntryAt 0 G.succ Q.succ Zero.succ))

include M in
theorem realize_actionTableAt {n} (R G Q Zero : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (actionTableAt R G Q Zero) η ↔
      ∀ z : GroundType C, z.val ∈ (η R).val ↔ ActionEntry C z (η G) (η Q) (η Zero) := by
  simp only [actionTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_actionEntryAt C (M:=M)]
  rfl

variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)
local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Z₁" => liftedZF M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU

/-- Both relative models construct their order and action graph from their
own coded pools. Their exact literal relation sets then agree under j. -/
theorem paired_literal_order_action (G Q Zero : GroundType C) :
    ∃ O R : GroundType C, ∃ O' R' : GroundType V₁,
      (∀ z : GroundType C, z.val ∈ O.val ↔ OrderEntry C z Q) ∧
      (∀ z : GroundType C, z.val ∈ R.val ↔ ActionEntry C z G Q Zero) ∧
      (∀ z : GroundType V₁, z.val ∈ O'.val ↔ OrderEntry V₁ z (J Q)) ∧
      (∀ z : GroundType V₁, z.val ∈ R'.val ↔ ActionEntry V₁ z (J G) (J Q) (J Zero)) ∧
      J O = O' ∧ J R = R' := by
  obtain ⟨O,hO⟩ := orderTable C (M:=M) Q
  obtain ⟨R,hR⟩ := actionTable C (M:=M) G Q Zero
  obtain ⟨O',hO'⟩ := orderTable V₁ (M:=Z₁) (J Q)
  obtain ⟨R',hR'⟩ := actionTable V₁ (M:=Z₁) (J G) (J Q) (J Zero)
  have hsO := (realize_orderTableAt C (M:=M) 0 1 ![O,Q]).2 hO
  have htO := (j_elementary M AC hΩ hΩK hU (orderTableAt 0 1) ![O,Q]).2 hsO
  have hJO := (realize_orderTableAt V₁ (M:=Z₁) 0 1 (fun i => J (![O,Q] i))).1 htO
  have hsR := (realize_actionTableAt C (M:=M) 0 1 2 3 ![R,G,Q,Zero]).2 hR
  have htR := (j_elementary M AC hΩ hΩK hU (actionTableAt 0 1 2 3) ![R,G,Q,Zero]).2 hsR
  have hJR := (realize_actionTableAt V₁ (M:=Z₁) 0 1 2 3 (fun i => J (![R,G,Q,Zero] i))).1 htR
  exact ⟨O,R,O',R',hO,hR,hO',hR',
    exact_set_unique V₁ (fun z => (hJO z).trans (hO' z).symm),
    exact_set_unique V₁ (fun z => (hJR z).trans (hR' z).symm)⟩

#print axioms typedPosetCodes
#print axioms paired_literal_order_action
end KYGroundModel.PriorEastonForcingCodes
