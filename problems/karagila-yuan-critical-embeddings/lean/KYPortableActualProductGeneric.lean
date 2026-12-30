import KYPortableTailGenericSections
import KYPortableSameHeadReindex
import KYPortableTailProjection
import KYPortableTailNativeSyntax
import KYStandardGroundDense

/-! Ordinary genericity of the literal factor in Q4.2. First pull
each model-owned dense set back along literal set union (an internal
Separation). Then use the same head generic and the actual owned
high filter, not another product generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1850000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)

def unionDenseAt {n} (z D : Fin n) : Formula n :=
  .ex (.ex (.ex ((pairAt z.succ.succ.succ 2 1).and
    ((Formula.mem 0 D.succ.succ.succ).and (factorUnionAt 0 2 1)))))

theorem realize_unionDenseAt {n} (z D : Fin n) (ρ : Fin n → B) :
    realize S (unionDenseAt z D) ρ ↔ ∃ p t, ρ z=pair S N p t ∧ S (union S N p t) (ρ D) := by
  simp only [unionDenseAt,realize,realize_pairAt_any S N,realize_factorUnionAt S N]
  exact ⟨fun ⟨p,t,q,h,hD,he⟩ => ⟨p,t,h,he ▸ hD⟩,
    fun ⟨p,t,h,hD⟩ => ⟨p,t,union S N p t,h,hD,rfl⟩⟩

theorem exists_union_dense_code (P T D : B) :
    ∃ E, sub S E (product S N P T) ∧
      ∀ p t, S p P → S t T → (S (pair S N p t) E ↔ S (union S N p t) D) := by
  let code : Def S (fun z => ∃ p t, z=pair S N p t ∧ S (union S N p t) D) :=
    ⟨1,unionDenseAt 0 1,fun _ => D,fun _ => realize_unionDenseAt S N 0 1 _⟩
  let E := sep S N (product S N P T) code
  refine ⟨E,fun z hz => ((mem_sep S N _ code z).1 hz).1,?_⟩
  intro p t hp ht
  rw [mem_sep S N _ code _,pair_mem_product S N]
  exact ⟨fun ⟨_,p',t',hp',h⟩ => by
    obtain ⟨rfl,rfl⟩ := pair_inj S N hp'
    exact h,fun h => ⟨⟨hp,ht⟩,p,t,rfl,h⟩⟩

variable (P T Q G I C Act : B)
local notation "d" => nativeValues S N Q G I C Act
local notation "Laws" => native_code_laws S N Q G I C Act
local notation "Cq" => Cond S nativeLanguage d
local notation "Bq" => codeFrame S nativeLanguage d Laws
local notation "Cp" => LiteralCond S P
local notation "Ct" => LiteralCond S T
noncomputable local instance : Preorder Cq := codePreorder S nativeLanguage d Laws
local instance : Fact (CodeLaws S nativeLanguage d) := ⟨Laws⟩

include M in
theorem literal_target_product_generic_and_meet
    (i : Cp × Ct ≃o Cq)
    (literal : ∀ (p : Cp) (t : Ct), (i (p,t)).val=union S N p.val t.val)
    (F : Set Cp) (H : A)
    (head : GenericOver (∅ : Set (Set Cp)) F)
    (hH : OwnedForcingFilter R (e.map T) H)
    (headMeet : ∀ E, CodedDenseSubset R (e.map P) E → ∃ p∈F, R (e.map p.val) E)
    (tailMeet : ∀ D, CodedDenseSubset S T D → ∃ t, R t H ∧ R t (e.map D)) :
    GenericOver (obligations Bq) (i '' (F ×ˢ {t : Ct | R (e.map t.val) H})) ∧
      (∀ D : B, (∀ p : Cq, ∃ q≤p, S q.val D) →
        ∃ q∈i '' (F ×ˢ {t : Ct | R (e.map t.val) H}), S q.val D) := by
  let Ht : Set Ct := {t | R (e.map t.val) H}
  let U : Set Cq := i '' (F ×ˢ Ht)
  have read (q : Cq) : q∈U ↔ i.symm q∈F ×ˢ Ht := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [i.symm_apply_apply] using hz
    · intro h
      exact ⟨i.symm q,h,i.apply_symm_apply _⟩
  have hNon : Ht.Nonempty := by
    obtain ⟨t,ht⟩ := hH.nonempty
    obtain ⟨t',ht',rfl⟩ := e.lift_member T t (hH.typed _ ht)
    exact ⟨⟨t',ht'⟩,ht⟩
  have hUp (a b : Ct) (ha : a∈Ht) (hab : a≤b) : b∈Ht :=
    hH.up _ _ ha ((e.mem_iff _ _).2 b.property) ((e.sub_iff S R b.val a.val).2 hab)
  have hDir (a b : Ct) (ha : a∈Ht) (hb : b∈Ht) : ∃ c∈Ht, c≤a ∧ c≤b := by
    obtain ⟨c,hc,hca,hcb⟩ := hH.directed _ _ ha hb
    obtain ⟨c',hc',rfl⟩ := e.lift_member T c (hH.typed _ hc)
    exact ⟨⟨c',hc'⟩,hc,(e.sub_iff S R a.val c').1 hca,(e.sub_iff S R b.val c').1 hcb⟩
  have meetAll : ∀ D : B, (∀ p : Cq, ∃ q≤p, S q.val D) → ∃ q∈U, S q.val D := by
    intro D dense
    obtain ⟨E,hE,exactE⟩ := exists_union_dense_code S N P T D
    have dE : CodedProductDense S N P T E := by
      refine ⟨hE,?_⟩
      intro p t hp ht
      let pt : Cp × Ct := (⟨p,hp⟩,⟨t,ht⟩)
      obtain ⟨q,hqp,hq⟩ := dense (i pt)
      let qt := i.symm q
      have lo : qt≤pt := i.le_iff_le.1 (by simpa only [qt,i.apply_symm_apply] using hqp)
      have eq : q.val=union S N qt.1.val qt.2.val :=
        (congrArg Subtype.val (i.apply_symm_apply q)).symm.trans (literal qt.1 qt.2)
      exact ⟨qt.1.val,qt.2.val,qt.1.property,qt.2.property,
        (exactE _ _ qt.1.property qt.2.property).2 (eq ▸ hq),lo.1,lo.2⟩
    let old : Set A := (fun p : Cp => e.map p.val) '' F
    have hm (E' : A) (hE' : CodedDenseSubset R (e.map P) E') :
        ∃ p∈old, R p E' := by
      obtain ⟨p,hp,he⟩ := headMeet E' hE'
      exact ⟨e.map p.val,⟨p,hp,rfl⟩,he⟩
    obtain ⟨p,⟨p',hp,rfl⟩,t,_,ht,htT,hpt⟩ :=
      head_tail_meet_target_dense R S M N e dE H hH tailMeet old hm
    obtain ⟨t',ht',rfl⟩ := e.lift_member T t htT
    let th : Ct := ⟨t',ht'⟩
    have hE' : S (pair S N p'.val t') E := by
      apply (e.mem_iff _ _).1
      rw [e.pair_map S R N M]
      exact hpt
    have hD := (exactE p'.val t' p'.property ht').1 hE'
    exact ⟨i (p',th),⟨(p',th),⟨hp,ht⟩,rfl⟩, (literal p' th).symm ▸ hD⟩
  refine ⟨?_,meetAll⟩
  apply generic_of_internal_dense_meeting S nativeLanguage d N Q (fun p => p.property) U _ _ _ meetAll
  · obtain ⟨p,hp⟩ := head.nonempty
    obtain ⟨t,ht⟩ := hNon
    exact ⟨i (p,t),⟨(p,t),⟨hp,ht⟩,rfl⟩⟩
  · intro p q hp hpq
    have h := i.symm.monotone hpq
    exact (read q).2 ⟨head.up ((read p).1 hp).1 h.1,hUp _ _ ((read p).1 hp).2 h.2⟩
  · intro p q hp hq
    obtain ⟨c,hc,hcp,hcq⟩ := head.directed ((read p).1 hp).1 ((read q).1 hq).1
    obtain ⟨b,hb,hbp,hbq⟩ := hDir _ _ ((read p).1 hp).2 ((read q).1 hq).2
    refine ⟨i (c,b),⟨(c,b),⟨hc,hb⟩,rfl⟩,?_,?_⟩
    · simpa only [i.apply_symm_apply] using i.monotone (show (c,b) ≤ i.symm p from ⟨hcp,hbp⟩)
    · simpa only [i.apply_symm_apply] using i.monotone (show (c,b) ≤ i.symm q from ⟨hcq,hbq⟩)

include M in
theorem literal_target_product_generic
    (i : Cp × Ct ≃o Cq)
    (literal : ∀ (p : Cp) (t : Ct), (i (p,t)).val=union S N p.val t.val)
    (F : Set Cp) (H : A)
    (head : GenericOver (∅ : Set (Set Cp)) F)
    (hH : OwnedForcingFilter R (e.map T) H)
    (headMeet : ∀ E, CodedDenseSubset R (e.map P) E → ∃ p∈F, R (e.map p.val) E)
    (tailMeet : ∀ D, CodedDenseSubset S T D → ∃ t, R t H ∧ R t (e.map D)) :
    GenericOver (obligations Bq) (i '' (F ×ˢ {t : Ct | R (e.map t.val) H})) := by
  exact (literal_target_product_generic_and_meet R M S N e P T Q G I C Act i literal F H head hH headMeet tailMeet).1

#print axioms literal_target_product_generic_and_meet
#print axioms literal_target_product_generic
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
