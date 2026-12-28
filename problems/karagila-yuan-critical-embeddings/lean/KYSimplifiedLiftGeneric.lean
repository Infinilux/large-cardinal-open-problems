import KYPortableActualProductGeneric

/-! Genericity on a native product factor with a target-owned graph.
The high filter is still the literal ground-owned filter; no alternate
target generic is introduced, and no Easton structure is needed. -/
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

private def factorPreimageAt {n} (z D code : Fin n) : Formula n :=
  .ex ((pairMemAt code.succ z.succ 0).and (.mem 0 D.succ))

/-- A coded factor graph in the target pulls a coded dense set back to
a coded subset of the product. There is no requirement that the code
of a product condition be set union. -/
theorem exists_factor_dense_code (P T D code : B) :
    ∃ E, sub S E (product S N P T) ∧
      ∀ p t, S p P → S t T → (S (pair S N p t) E ↔
        ∃ q, ordEdge S N code (pair S N p t) q ∧ S q D) := by
  let φ : Def S (fun z => ∃ q, ordEdge S N code z q ∧ S q D) :=
    ⟨2,factorPreimageAt 0 1 2,![D,code],fun _ => by
      simp only [factorPreimageAt,realize,realize_pairMemAt_any S N,ordEdge]
      rfl⟩
  let E := sep S N (product S N P T) φ
  refine ⟨E,fun z hz => ((mem_sep S N _ φ z).1 hz).1,?_⟩
  intro p t hp ht
  rw [mem_sep S N _ φ _,pair_mem_product S N]
  exact ⟨And.right,fun h => ⟨⟨hp,ht⟩,h⟩⟩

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
theorem coded_factor_target_generic_and_meet
    (i : Cp × Ct ≃o Cq)
    (code : B)
    (factorRead : ∀ (p : Cp) (t : Ct) (q : B),
      ordEdge S N code (pair S N p.val t.val) q ↔ q=(i (p,t)).val)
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
    obtain ⟨E,hE,exactE⟩ := exists_factor_dense_code S N P T D code
    have dE : CodedProductDense S N P T E := by
      refine ⟨hE,?_⟩
      intro p t hp ht
      let pt : Cp × Ct := (⟨p,hp⟩,⟨t,ht⟩)
      obtain ⟨q,hqp,hq⟩ := dense (i pt)
      let qt := i.symm q
      have lo : qt≤pt := i.le_iff_le.1 (by simpa only [qt,i.apply_symm_apply] using hqp)
      have eq : q.val=(i qt).val := (congrArg Subtype.val (i.apply_symm_apply q)).symm
      have hEdge := (factorRead qt.1 qt.2 q.val).2 eq
      exact ⟨qt.1.val,qt.2.val,qt.1.property,qt.2.property,
        (exactE _ _ qt.1.property qt.2.property).2 ⟨q.val,hEdge,hq⟩,lo.1,lo.2⟩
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
    obtain ⟨q,hqE,hqD⟩ := (exactE p'.val t' p'.property ht').1 hE'
    exact ⟨i (p',th),⟨(p',th),⟨hp,ht⟩,rfl⟩, ((factorRead p' th q).1 hqE) ▸ hqD⟩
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

#print axioms exists_factor_dense_code
#print axioms coded_factor_target_generic_and_meet
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
