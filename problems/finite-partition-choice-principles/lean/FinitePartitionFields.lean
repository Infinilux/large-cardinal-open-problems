import FinitePartitionSupport
import AlgebraicClosedInvolution

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u v w z
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]
variable {K : Type w} [Field K]

/-- The carrier is embedded in a possibly larger ambient object action,
so the carrier need not be invariant under every atom permutation. The
field operations are their actual graphs, supported by finite partitions. -/
def OpGraph (e : K↪X) (op : K→K→K) : Set (X×X×X) :=
  Set.range (fun p : K×K => (e p.1,e p.2,e (op p.1 p.2)))

structure SupportedField (e : K↪X) : Prop where
  carrier : FinSymmetric (α:=α) (Set.range e)
  addGraph : FinSymmetric (α:=α) (OpGraph e (·+·))
  mulGraph : FinSymmetric (α:=α) (OpGraph e (·*·))
  members : ∀ x : K, FinSymmetric (α:=α) (e x)

/-- Restrict an ambient atom permutation to a supported field carrier. -/
noncomputable def inducedMap (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e) (x : K) : K :=
  (show g•e x∈Set.range e by rw [←hg]; exact Set.smul_mem_smul_set ⟨x,rfl⟩).choose

omit [Field K] in
theorem inducedMap_spec (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e) (x : K) :
    e (inducedMap e g hg x)=g • e x :=
  (show g•e x∈Set.range e by rw [←hg]; exact Set.smul_mem_smul_set ⟨x,rfl⟩).choose_spec

noncomputable def inducedPerm (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e) : Perm K := by
  refine Equiv.ofBijective (inducedMap e g hg) ⟨?_,?_⟩
  · intro x y h
    apply e.injective
    apply smul_left_cancel g
    rw [← inducedMap_spec e g hg,← inducedMap_spec e g hg,h]
  · intro x
    have hx : e x∈g • Set.range e := by rw [hg]; exact ⟨x,rfl⟩
    obtain ⟨z,⟨y,rfl⟩,he⟩ := Set.mem_smul_set.mp hx
    exact ⟨y,e.injective ((inducedMap_spec e g hg y).trans he)⟩

omit [Field K] in
theorem inducedPerm_spec (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e) (x : K) :
    e (inducedPerm e g hg x)=g • e x := inducedMap_spec e g hg x

omit [Field K] in
theorem induced_op (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e)
    (op : K→K→K) (hOp : g • OpGraph e op=OpGraph e op) (x y : K) :
    inducedPerm e g hg (op x y)=op (inducedPerm e g hg x) (inducedPerm e g hg y) := by
  have hm : (e x,e y,e (op x y))∈OpGraph e op := ⟨(x,y),rfl⟩
  have hm' : g•(e x,e y,e (op x y))∈g • OpGraph e op := Set.smul_mem_smul_set hm
  rw [hOp] at hm'
  obtain ⟨⟨a,b⟩,he⟩ := hm'
  have ha : a=inducedPerm e g hg x := e.injective ((congrArg Prod.fst he).trans (inducedPerm_spec e g hg x).symm)
  have hb : b=inducedPerm e g hg y := e.injective ((congrArg (fun p : X×X×X => p.2.1) he).trans (inducedPerm_spec e g hg y).symm)
  have hc : op a b=inducedPerm e g hg (op x y) := e.injective ((congrArg (fun p : X×X×X => p.2.2) he).trans (inducedPerm_spec e g hg _).symm)
  rwa [ha,hb,eq_comm] at hc

/-- Stabilizing the genuine addition and multiplication graphs makes
the induced bijection of the actual carrier a field automorphism. -/
noncomputable def inducedRingEquiv (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e)
    (ha : g • OpGraph e (·+·)=OpGraph e (·+·)) (hm : g • OpGraph e (·*·)=OpGraph e (·*·)) : K≃+*K :=
  { inducedPerm e g hg with
    map_mul' := induced_op e g hg (·*·) hm
    map_add' := induced_op e g hg (·+·) ha }

theorem inducedRingEquiv_spec (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e)
    (ha : g • OpGraph e (·+·)=OpGraph e (·+·)) (hm : g • OpGraph e (·*·)=OpGraph e (·*·)) (x : K) :
    e (inducedRingEquiv e g hg ha hm x)=g • e x := inducedPerm_spec e g hg x

theorem inducedRingEquiv_invol (e : K↪X) (g : Perm α) (hg : g • Set.range e=Set.range e)
    (ha : g • OpGraph e (·+·)=OpGraph e (·+·)) (hm : g • OpGraph e (·*·)=OpGraph e (·*·))
    (hinv : Involutive g) : Involutive (inducedRingEquiv e g hg ha hm) := by
  have he : g*g=1 := by ext x; exact hinv x
  intro x
  apply e.injective
  rw [inducedRingEquiv_spec,inducedRingEquiv_spec,←mul_smul,he,one_smul]

/-- A single finite partition fixes every member of a supported
algebraically closed field, not merely each member on an individual support. -/
theorem algClosed_uniform_support [IsAlgClosed K] (e : K↪X) (h : SupportedField (α:=α) e) :
    ∃ P : FinSupport α, ∀ g : Perm α, Preserves P.lab g → ∀ x : K,g • e x=e x := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (n:=2) (by decide)
  have hPack : FinSymmetric (α:=α) (Set.range e,OpGraph e (·+·),OpGraph e (·*·),e i) :=
    h.carrier.pair (h.addGraph.pair (h.mulGraph.pair (h.members i)))
  obtain ⟨P,hP⟩ := hPack
  have hInv (g : Perm α) (hg : Preserves P.lab g) :
      g • Set.range e=Set.range e ∧ g • OpGraph e (·+·)=OpGraph e (·+·) ∧
      g • OpGraph e (·*·)=OpGraph e (·*·) ∧ g•e i=e i := by
    have he := hP g hg
    exact ⟨congrArg Prod.fst he,congrArg (fun p => p.2.1) he,congrArg (fun p => p.2.2.1) he,congrArg (fun p => p.2.2.2) he⟩
  have hinvol (g : Perm α) (hg : Preserves P.lab g) (hgI : Involutive g) (x : K) : g•e x=e x := by
    obtain ⟨hC,hA,hM,hI⟩ := hInv g hg
    let σ := inducedRingEquiv e g hC hA hM
    have hfi : σ i=i := e.injective ((inducedRingEquiv_spec e g hC hA hM i).trans hI)
    have hfx := algClosed_involution_fixed_i σ (inducedRingEquiv_invol e g hC hA hM hgI) i hi hfi x
    rw [← inducedRingEquiv_spec e g hC hA hM x]
    exact congrArg e hfx
  refine ⟨P,?_⟩
  intro g hg x
  obtain ⟨a,b,ha,hb,haI,hbI,rfl⟩ := block_two_involutions P g hg
  rw [mul_smul,hinvol b hb hbI,hinvol a ha haI]

/-- Actual ordinal enumeration graph with a finite, not countable,
partition support. -/
def FinOrdinalWO (S : Set X) : Prop :=
  ∃ (P : ActualFinSupport α) (ν : Ordinal.{v}) (e : ν.ToType ≃ S), EnumGraphSupport P.val e

theorem pointwise_to_finOrdinalWO (S : Set X) (P : FinSupport α)
    (h : ∀ g : Perm α, Preserves P.lab g → ∀ x∈S,g•x=x) : FinOrdinalWO (α:=α) S := by
  let ν := Cardinal.ord #S
  have he : #ν.ToType=#S := by rw [Cardinal.mk_toType,Cardinal.card_ord]
  let e := (Cardinal.eq.mp he).some
  exact ⟨P.toActual,ν,e,(enumGraphSupport_iff _ _).mpr (fun g hg i => h g ((P.fix_iff g).mp hg) _ (e i).property)⟩

/-- Stronger consequence: every algebraically closed field carrier in Vp
has an actual ordinal-to-carrier bijection with a finite support. -/
theorem algClosed_finOrdinalWO [IsAlgClosed K] (e : K↪X) (h : SupportedField (α:=α) e) :
    FinOrdinalWO (α:=α) (Set.range e) := by
  obtain ⟨P,hP⟩ := algClosed_uniform_support e h
  apply pointwise_to_finOrdinalWO _ P
  intro g hg x hx
  obtain ⟨k,hk⟩ := hx
  rw [←hk]
  exact hP g hg k

section Closures
variable {F : Type*} [Field F]
variable {L : Type z} [Field L] {Y : Type v} [MulAction (Perm α) Y]
variable [Algebra F K] [Algebra F L] [IsAlgClosure F K] [IsAlgClosure F L]

def IsoGraph (e : K↪X) (f : L↪Y) (φ : K≃ₐ[F] L) : Set (X×Y) := Set.range (fun x => (e x,f (φ x)))

/-- Form 233 holds: an actual base-preserving isomorphism of any two
algebraic closures has a finite partition support for its graph.
Existence of the ambient isomorphism is the standard IsAlgClosure.equiv. -/
theorem question7_1_Form233 (e : K↪X) (f : L↪Y)
    (hK : SupportedField (α:=α) e) (hL : SupportedField (α:=α) f) :
    ∃ φ : K≃ₐ[F] L, ActualFinSymmetric (α:=α) (IsoGraph e f φ) ∧
      (∀ p∈IsoGraph e f φ, ActualFinSymmetric (α:=α) p) := by
  let φ := IsAlgClosure.equiv F K L
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨P,hP⟩ := algClosed_uniform_support e hK
  obtain ⟨Q,hQ⟩ := algClosed_uniform_support f hL
  have hGraph : FinSymmetric (α:=α) (IsoGraph e f φ) := by
    refine ⟨P.common Q,?_⟩
    intro g hg
    apply pointwise_smul_eq
    rintro p ⟨x,rfl⟩
    exact Prod.ext (hP g (P.common_left Q hg) x) (hQ g (P.common_right Q hg) (φ x))
  refine ⟨φ,(finite_symm_iff_actual _).mp hGraph,?_⟩
  rintro p ⟨x,rfl⟩
  exact (finite_symm_iff_actual _).mp ((hK.members x).pair (hL.members (φ x)))

end Closures
end Banerjee

#print axioms Banerjee.algClosed_finOrdinalWO
#print axioms Banerjee.question7_1_Form233
