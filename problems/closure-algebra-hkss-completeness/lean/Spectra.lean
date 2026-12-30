import Named
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace HKSS

/-- Isomorphism images of a unary relation on the original Heyting
universe, and on its embedded open part in the closure universe. -/
def HCopy.relation {A : Heyting Nat} (X : HCopy A) (R : Nat → Prop) (n : Nat) : Prop :=
  R (X.iso.toHom.fn n)

def ClosureCopy.relation {A : Heyting Nat} (D : ClosureCopy A) (R : Nat → Prop) (n : Nat) : Prop :=
  D.liftRelation (D.recoverCopy.relation R) n

theorem HCopy.relation_name {A : Heyting Nat} (X : HCopy A) (R : Nat → Prop) (a : Nat) :
    X.relation R (X.name a) ↔ R a := by
  unfold relation name
  rw [X.iso.right_inv]

theorem ClosureCopy.relation_name {A : Heyting Nat} (D : ClosureCopy A) (R : Nat → Prop) (a : Nat) :
    D.relation R (D.name a) ↔ R a := by
  change (D.isOpen (D.name a)=true ∧ D.recoverCopy.relation R (rank D.isOpen (D.name a))) ↔ _
  rw [← D.recover_name,D.recoverCopy.relation_name]; simp [D.name_isOpen]

theorem ClosureCopy.relation_nonopen {A : Heyting Nat} (D : ClosureCopy A) (R : Nat → Prop) (n : Nat)
    (h : D.isOpen n=false) : ¬ D.relation R n := by
  change ¬ (D.isOpen n=true ∧ _)
  simp [h]

/-- The copy relation is exactly the image of R on the embedded open elements
(and no other elements), regardless of the original model's enumeration. -/
theorem ClosureCopy.relation_image {A : Heyting Nat} (D : ClosureCopy A) (R : Nat → Prop) (n : Nat) :
    D.relation R n ↔ ∃ a,R a ∧ D.name a=n := by
  constructor
  · rintro ⟨ho,hr⟩
    let x : D.Open := ⟨n,of_decide_eq_true ho⟩
    let a := D.openVal x
    have h : D.name a=n := by
      apply D.model_inj
      change D.model (D.unmodel (A.embed (D.openVal x)))=D.model n
      rw [D.right_inv,D.openVal_embed]
    exact ⟨a,(D.relation_name R a).mp (h ▸ ⟨ho,hr⟩),h⟩
  · rintro ⟨a,ha,rfl⟩; exact (D.relation_name R a).mpr ha

theorem HCopy.round_relation {A : Heyting Nat} (X : HCopy A) (R : Nat → Prop) (n : Nat) :
    X.relation R n ↔ X.envelope.recoverCopy.relation R (X.roundIso.toHom.fn n) := by
  let a := X.iso.toHom.fn n
  have hn : X.name a=n := X.iso.left_inv n
  rw [← hn,X.relation_name]
  have h : X.roundIso.toHom.fn (X.name a)=X.envelope.recoverCopy.name a := by
    rw [X.envelope.recover_name,X.envelope_name]
    change (@ClosureCopy.natRecoverIso X.alg (@Heyting.natCopy X.alg X.alg.decOrder)).fromHom.fn _=_
    rw [Heyting.roundTo_model]; rfl
  rw [h,X.envelope.recoverCopy.relation_name]

/-- The actual inclusion of a recovered relation into the open domain. -/
theorem ClosureCopy.lift_image {A : Heyting Nat} (D : ClosureCopy A) (R : Nat → Prop) (n : Nat) :
    D.liftRelation R n ↔ ∃ a,R a ∧ (D.natToOpen a).val=n := by
  constructor
  · rintro ⟨ho,hr⟩
    let x : D.Open := ⟨n,of_decide_eq_true ho⟩
    exact ⟨rank D.isOpen n,hr,congrArg Subtype.val (D.natToOpen_openToNat x)⟩
  · rintro ⟨a,ha,rfl⟩; exact (D.relation_roundtrip R a).mpr ha

namespace OracleRules
variable {O : OracleClass} (hO : OracleRules O)
include hO

/-- Relative reducibility in both directions is proved for the actual
relation predicates, not assumed as a degree-spectrum property. -/
theorem lift_decidable_iff {A : Heyting Nat} (D : ClosureCopy A) (hD : O.cOps D) (R : Nat → Prop) :
    O.decidable (D.liftRelation R) ↔ O.decidable R := by
  constructor
  · intro h
    have h' := hO.preimage (f := fun n => (D.natToOpen n).val) h (hO.open_include D hD)
    have he : (fun n => D.liftRelation R (D.natToOpen n).val)=R :=
      funext fun n => propext (D.relation_roundtrip R n)
    rwa [he] at h'
  · intro h
    exact hO.inter (hO.open_test D hD) (hO.preimage h (hO.open_rank D hD))

theorem lift_ce_iff {A : Heyting Nat} (D : ClosureCopy A) (hD : O.cOps D) (R : Nat → Prop) :
    O.enumerable (D.liftRelation R) ↔ O.enumerable R := by
  constructor
  · intro h
    have h' := hO.ce_preimage (f := fun n => (D.natToOpen n).val) h (hO.open_include D hD)
    have he : (fun n => D.liftRelation R (D.natToOpen n).val)=R :=
      funext fun n => propext (D.relation_roundtrip R n)
    rwa [he] at h'
  · intro h
    have h' := hO.ce_image h (hO.open_include D hD)
    have he : (fun n => ∃ a,R a ∧ (D.natToOpen a).val=n)=D.liftRelation R :=
      funext fun n => propext (D.lift_image R n).symm
    rwa [he] at h'

theorem roundH_rel_decidable {A : Heyting Nat} (X : HCopy A) (hX : O.hOps X.alg) (R : Nat → Prop) :
    O.decidable (X.relation R) ↔ O.decidable (X.envelope.recoverCopy.relation R) := by
  have hi := hO.roundH_computable X hX
  have h := X.round_relation R
  constructor
  · intro hc
    have hh := hO.preimage hc hi.2
    have he : (fun n => X.relation R (X.roundIso.fromHom.fn n))=X.envelope.recoverCopy.relation R := by
      funext n; apply propext
      have hh' := h (X.roundIso.fromHom.fn n)
      rwa [X.roundIso.right_inv] at hh'
    rwa [he] at hh
  · intro hc
    have hh := hO.preimage hc hi.1
    have he : (fun n => X.envelope.recoverCopy.relation R (X.roundIso.toHom.fn n))=X.relation R :=
      funext fun n => propext (h n).symm
    rwa [he] at hh

theorem roundH_rel_ce {A : Heyting Nat} (X : HCopy A) (hX : O.hOps X.alg) (R : Nat → Prop) :
    O.enumerable (X.relation R) ↔ O.enumerable (X.envelope.recoverCopy.relation R) := by
  have hi := hO.roundH_computable X hX
  have h := X.round_relation R
  constructor
  · intro hc
    have hh := hO.ce_preimage hc hi.2
    have he : (fun n => X.relation R (X.roundIso.fromHom.fn n))=X.envelope.recoverCopy.relation R := by
      funext n; apply propext
      have hh' := h (X.roundIso.fromHom.fn n)
      rwa [X.roundIso.right_inv] at hh'
    rwa [he] at hh
  · intro hc
    have hh := hO.ce_preimage hc hi.1
    have he : (fun n => X.envelope.recoverCopy.relation R (X.roundIso.toHom.fn n))=X.relation R :=
      funext fun n => propext (h n).symm
    rwa [he] at hh

theorem envelope_rel_decidable {A : Heyting Nat} (X : HCopy A) (hX : O.hOps X.alg) (R : Nat → Prop) :
    O.decidable (X.relation R) ↔ O.decidable (X.envelope.relation R) :=
  (hO.roundH_rel_decidable X hX R).trans
    (hO.lift_decidable_iff X.envelope (hO.envelope_computable X hX) _).symm

theorem envelope_rel_ce {A : Heyting Nat} (X : HCopy A) (hX : O.hOps X.alg) (R : Nat → Prop) :
    O.enumerable (X.relation R) ↔ O.enumerable (X.envelope.relation R) :=
  (hO.roundH_rel_ce X hX R).trans
    (hO.lift_ce_iff X.envelope (hO.envelope_computable X hX) _).symm

/-- The intrinsic c.e. condition quantifies over every computable copy,
not merely the canonical one. -/
theorem intrinsic_ce_iff (A : Heyting Nat) (R : Nat → Prop) :
    (∀ X : HCopy A, O.hOps X.alg → O.enumerable (X.relation R)) ↔
    (∀ D : ClosureCopy A, O.cOps D → O.enumerable (D.relation R)) := by
  constructor
  · intro h D hD
    exact (hO.lift_ce_iff D hD _).mpr (h D.recoverCopy (hO.recover_computable D hD))
  · intro h X hX
    exact (hO.envelope_rel_ce X hX R).mpr (h X.envelope (hO.envelope_computable X hX))

end OracleRules

/-- A base oracle computing the copies is below every oracle used to
measure the transported relations. -/
structure OracleBelow (base measure : OracleClass) : Prop where
  unary : ∀ {f}, base.unary f → measure.unary f
  binary : ∀ {f}, base.binary f → measure.binary f

namespace OracleBelow
variable {base measure : OracleClass} (h : OracleBelow base measure)
include h

theorem hOps {A : Heyting Nat} (ha : base.hOps A) : measure.hOps A :=
  ⟨h.binary ha.1,h.binary ha.2.1,h.binary ha.2.2⟩

theorem cOps {A : Heyting Nat} {D : ClosureCopy A} (hd : base.cOps D) : measure.cOps D :=
  ⟨h.unary hd.1,h.binary hd.2.1,h.binary hd.2.2.1,h.unary hd.2.2.2⟩
end OracleBelow

/-- All-oracle equality of two predicates is equality of their Turing
degrees when the oracle family is the actual Turing degrees. -/
def SameRelDegree {ι : Type} (O : ι → OracleClass) (R S : Nat → Prop) : Prop :=
  ∀ d,(O d).decidable R ↔ (O d).decidable S

theorem relation_degree_spectrum {ι : Type} (O : ι → OracleClass)
    (rules : ∀ d, OracleRules (O d)) (base : ι) (below : ∀ d, OracleBelow (O base) (O d))
    (A : Heyting Nat) (R S : Nat → Prop) :
    (∃ X : HCopy A,(O base).hOps X.alg ∧ SameRelDegree O (X.relation R) S) ↔
    (∃ D : ClosureCopy A,(O base).cOps D ∧ SameRelDegree O (D.relation R) S) := by
  constructor
  · rintro ⟨X,hX,h⟩
    refine ⟨X.envelope,(rules base).envelope_computable X hX,?_⟩
    intro d
    exact ((rules d).envelope_rel_decidable X ((below d).hOps hX) R).symm.trans (h d)
  · rintro ⟨D,hD,h⟩
    refine ⟨D.recoverCopy,(rules base).recover_computable D hD,?_⟩
    intro d
    exact ((rules d).lift_decidable_iff D ((below d).cOps hD) _).symm.trans (h d)

#print axioms OracleRules.intrinsic_ce_iff
#print axioms relation_degree_spectrum
end HKSS
