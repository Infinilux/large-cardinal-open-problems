import KYPriorEastonGroupAction
import KYPriorEastonSupport
import KYPriorNativeGeneric

set_option maxHeartbeats 750000
set_option Elab.async false
-- These local instances carry the actual non-propositional row action.
set_option linter.style.haveILetI false

/-! Exact native normal block-support subgroups and their prior-owned
incidence. Combined with the native order and literal row-action tables,
this gives the ground forcing context for the actual prior head. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge GroundHS GroundOrbit GroundNameAction GroundForcing
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows
open KYGroundModel.PriorEastonAction
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonAssembly (zero bits)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorEastonSupport
open KYGroundModel.ForcingTransfer (Presentation)
open KYFinalRank (natSet mem_ωSet)
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C} (S : System C M)
local notation "T" => GroundType C

def chain (n : ℕ) : Subgroup (group S) where
  carrier := {g | ∀ f : Frame S, f.n.val∈natSet n → g.val f=1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh f hf
    change g.val f * h.val f = 1
    rw [hg f hf,hh f hf,mul_one]
  inv_mem' := by
    intro g hg f hf
    change (g.val f)⁻¹ = 1
    rw [hg f hf,inv_one]

theorem chain_normal (n : ℕ) : (chain S n).Normal := by
  refine ⟨?_⟩
  intro k hk g f hf
  change g.val f * k.val f * (g.val f)⁻¹ = 1
  rw [hk f hf,mul_one,mul_inv_cancel]

theorem chain_antitone : Antitone (chain S) := by
  intro n m h g hg f hf
  obtain ⟨k,hk,he⟩ := (mem_natSet_iff _ _).1 hf
  exact hg f ((mem_natSet_iff _ _).2 ⟨k,hk.trans_le h,he⟩)

theorem group_eval (g : group S) (f : Frame S) (i j : Points S f) :
    g.val f i=j ↔ RowValue C (groupCode S g) (zero C M) f.a f.n i.val j.val := by
  have e : permutation S ((groupEquiv S).symm g) = g.val :=
    congrArg Subtype.val ((groupEquiv S).apply_symm_apply g)
  rw [← e]
  exact permutation_spec S ((groupEquiv S).symm g) f i j

theorem chain_iff_fixes (n : ℕ) (g : group S) :
    g∈chain S n ↔ FixesBelow C (groupCode S g) (natTag C S.exactOmega n) := by
  constructor
  · intro hg h
    obtain ⟨a,k,i,j,b,hk,he⟩ := h
    have hgood := group_condition S g
    obtain ⟨ha,hn,_,α,hα,hi,hj⟩ := legal_of_tuple C hgood he
    let x : T := ⟨_,C.transitive he (groupCode S g).property⟩
    obtain ⟨a',n',i',j',hx',hne⟩ := (group_rows S g).moved x he
    obtain ⟨_,_,hi',hj',hb⟩ := tuple_inj C hx'
    subst i'; subst j'; subst b
    let f : Frame S := ⟨a,k,α,ha,hn,hα⟩
    let i' : Points S f := ⟨i,hi⟩
    let j' : Points S f := ⟨j,hj⟩
    have h₁ : g.val f i' = j' := (group_eval S g f i' j').2 (Or.inl he)
    have h₂ : g.val f = 1 := hg f hk
    rw [h₂] at h₁
    exact hne (congrArg Subtype.val h₁)
  · intro hg f hf
    apply Equiv.ext
    intro i
    change g.val f i = i
    refine (group_eval S g f i i).2 (Or.inr ⟨rfl,?_⟩)
    rintro ⟨j,hj⟩
    exact hg ⟨f.a,f.n,i.val,j,zero C M,hf,hj⟩

variable (X : PosetPool S)

/-- All tables are chosen from bounded Separation in the prior ground.
Their literal specifications are preserved, rather than merely their graph
behavior on an externally identified list of conditions. -/
theorem exists_literal_presentation :
    letI := actualMulAction S X
    ∃ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      A.context.poset.conditions.val=X.Q.val ∧
      A.context.supports.groups.val=S.B.val ∧ A.context.supports.indices.val=S.Ω.val ∧
      (∀ z : T, z.val∈A.context.poset.order.val ↔ OrderEntry C z X.Q) ∧
      (∀ z : T, z.val∈A.context.supports.incidence.val ↔ IncidenceEntry C z S.B S.Ω) ∧
      (∀ z : T, z.val∈A.context.actions.actions.val ↔ ActionEntry C z S.B X.Q (zero C M)) ∧
      (∀ n, (A.context.supports.indexCode n).val=natSet n) ∧
      (∀ g : group S, (A.context.supports.groupCode g).val=(groupCode S g).val) := by
  letI := actualMulAction S X
  obtain ⟨O,hO⟩ := orderTable C (M:=M) X.Q
  obtain ⟨I,hI⟩ := incidence_table C (M:=M) S.B S.Ω
  obtain ⟨R,hR⟩ := actionTable C (M:=M) S.B X.Q (zero C M)
  let N := codeGround C X.Q
  let modelN : GroundModelZF N := M
  let pos : GroundAtomic.PosetCodes N (code (Q:=X.Q.val)) := by
    refine ⟨⟨X.Q.val,X.Q.property⟩,⟨O.val,O.property⟩,code_mem,fun _ h => code_surjective h,?_⟩
    intro p q
    constructor
    · intro h
      let z : T := ⟨_,C.transitive h O.property⟩
      obtain ⟨a,b,he,_,_,hle⟩ := (hO z).1 h
      obtain ⟨hp,hq⟩ := ZFSet.pair_inj.1 he
      exact (le_iff_code p q).2 (hp.symm ▸ hq.symm ▸ hle)
    · intro h
      let p' := groundCondition S X p
      let q' := groundCondition S X q
      let z : T := ⟨_,rawPair_ground C M p'.property q'.property⟩
      exact (hO z).2 ⟨p',q',rfl,code_mem p,code_mem q,(le_iff_code p q).1 h⟩
  let sup : SupportCodes N (chain S) := by
    refine ⟨fun g => ⟨(groupCode S g).val,(groupCode S g).property⟩,
      fun n => ⟨(natTag C S.exactOmega n).val,(natTag C S.exactOmega n).property⟩,
      ⟨S.B.val,S.B.property⟩,⟨S.Ω.val,S.Ω.property⟩,⟨I.val,I.property⟩,
      groupCode_mem S,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨g,hg⟩ := groupCode_surjective S hz
      exact ⟨g,Subtype.ext hg⟩
    · intro n
      change natSet n∈S.Ω.val
      rw [S.exactOmega]
      exact (mem_ωSet _).2 ⟨n,rfl⟩
    · intro z hz
      change z.val∈S.Ω.val at hz
      rw [S.exactOmega] at hz
      obtain ⟨n,hn⟩ := (mem_ωSet _).1 hz
      exact ⟨n,Subtype.ext hn.symm⟩
    · intro n g
      let k := natTag C S.exactOmega n
      let z : T := ⟨_,rawPair_ground C M k.property (groupCode S g).property⟩
      change z.val∈I.val ↔ g∈chain S n
      rw [chain_iff_fixes S n g]
      constructor
      · intro h
        obtain ⟨k',g',he,_,_,hfix⟩ := (hI z).1 h
        obtain ⟨hk,hg⟩ := ZFSet.pair_inj.1 he
        have ek : k'=k := Subtype.ext hk.symm
        have eg : g'=groupCode S g := Subtype.ext hg.symm
        rw [ek,eg] at hfix
        exact hfix
      · intro h
        have hk : k.val∈S.Ω.val := S.exactOmega.symm ▸ (mem_ωSet _).2 ⟨n,rfl⟩
        exact (hI z).2 ⟨k,groupCode S g,rfl,hk,groupCode_mem S g,h⟩
  let act : UniformActionCodes N (code (Q:=X.Q.val)) (chain S) sup := by
    refine ⟨⟨X.Q.val,X.Q.property⟩,⟨R.val,R.property⟩,code_mem,fun _ h => code_surjective h,?_⟩
    intro g p q
    let p' := groundCondition S X p
    let q' := groundCondition S X q
    let z : T := ⟨_,rawPair_ground C M (groupCode S g).property
      (rawPair_ground C M p'.property q'.property)⟩
    change z.val∈R.val ↔ nativeAction S X g p=q
    rw [nativeAction_iff]
    constructor
    · intro h
      obtain ⟨g',a,b,he,_,_,_,him⟩ := (hR z).1 h
      obtain ⟨hg,hpair⟩ := ZFSet.pair_inj.1 he
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 hpair
      have eg : g'=groupCode S g := Subtype.ext hg.symm
      have ea : a=p' := Subtype.ext ha.symm
      have eb : b=q' := Subtype.ext hb.symm
      rw [eg,ea,eb] at him
      exact him
    · intro h
      exact (hR z).2 ⟨groupCode S g,p',q',rfl,groupCode_mem S g,code_mem p,code_mem q,h⟩
  let A : Presentation (Typed X.Q.val) (group S) :=
    ⟨code,code_injective,C.ground,C.transitive,modelN,chain S,⟨pos,sup,act,rfl⟩⟩
  exact ⟨A,rfl,rfl,rfl,rfl,rfl,rfl,hO,hI,hR,fun _ => rfl,fun _ => rfl⟩

theorem exists_tagged_presentation :
    letI := actualMulAction S X
    ∃ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      A.context.poset.conditions.val=X.Q.val ∧
      A.context.supports.groups.val=S.B.val ∧ A.context.supports.indices.val=S.Ω.val ∧
      (∀ z : T, z.val∈A.context.poset.order.val ↔ OrderEntry C z X.Q) ∧
      (∀ z : T, z.val∈A.context.supports.incidence.val ↔ IncidenceEntry C z S.B S.Ω) ∧
      (∀ z : T, z.val∈A.context.actions.actions.val ↔ ActionEntry C z S.B X.Q (zero C M)) ∧
      (∀ n, (A.context.supports.indexCode n).val=natSet n) := by
  letI := actualMulAction S X
  obtain ⟨A,hC,henc,hChain,hQ,hB,hΩ,hO,hI,hR,hTags,_⟩ := exists_literal_presentation S X
  exact ⟨A,hC,henc,hChain,hQ,hB,hΩ,hO,hI,hR,hTags⟩

#print axioms exists_literal_presentation

theorem exists_presentation :
    letI := actualMulAction S X
    ∃ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      A.context.poset.conditions.val=X.Q.val ∧
      A.context.supports.groups.val=S.B.val ∧ A.context.supports.indices.val=S.Ω.val ∧
      (∀ z : T, z.val∈A.context.poset.order.val ↔ OrderEntry C z X.Q) ∧
      (∀ z : T, z.val∈A.context.supports.incidence.val ↔ IncidenceEntry C z S.B S.Ω) ∧
      (∀ z : T, z.val∈A.context.actions.actions.val ↔ ActionEntry C z S.B X.Q (zero C M)) := by
  letI := actualMulAction S X
  obtain ⟨A,hC,henc,hChain,hQ,hB,hΩ,hO,hI,hR,_⟩ := exists_tagged_presentation S X
  exact ⟨A,hC,henc,hChain,hQ,hB,hΩ,hO,hI,hR⟩

#print axioms exists_tagged_presentation
#print axioms chain_iff_fixes
#print axioms exists_presentation

open KYGroundModel.PriorGenericTransport

/-- The native prior-head symmetric model satisfies all of ZF and the actual
ground forcing truth lemma, for the supplied ordinary generic on its own
literal code pool. No head-generic existence or stronger ambient model is
used here. -/
theorem native_prior_W (F : Set (Typed X.Q.val)) (gF : ExternalF C X.Q F) :
    letI := actualMulAction S X
    ∃ A : Presentation (Typed X.Q.val) (group S),
      A.carrier=C.ground ∧ A.enc=code (Q:=X.Q.val) ∧ A.chain=chain S ∧
      KYForcingNames.Atomic.GenericOver (FirstOrder.obligations A.Pool A.Pool) F ∧
        ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) := by
  letI := actualMulAction S X
  obtain ⟨A,hC,henc,hchain,_⟩ := exists_presentation S X
  have hEmpty : (∅ : ZFSet.{u})∈X.Q.val :=
    (X.exactPool (zero C M)).2 (PriorEastonAssembly.empty_condition C (M:=M) S.exactOmega S.stages)
  have hAnt : Antitone A.chain := hchain.symm ▸ chain_antitone S
  have hNormal : ∀ n, (A.chain n).Normal := hchain.symm ▸ chain_normal S
  obtain ⟨htruth,hZF⟩ := prior_actual_W_and_truth_of_empty C X.Q A hC henc F gF hEmpty hAnt hNormal
    (nativeAction_order S X)
  exact ⟨A,hC,henc,hchain,htruth,hZF⟩

#print axioms native_prior_W

end KYGroundModel.PriorEastonPresentation
