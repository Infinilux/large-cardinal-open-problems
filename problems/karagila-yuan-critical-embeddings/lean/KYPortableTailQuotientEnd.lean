import KYPortableTailQuotient
import KYSyntacticEndExtension

/-! The actual sliced quotient identifies the target with a transitive
substructure of the same symmetric model. The additional end property
is a consequence of real root rows, not a separate requirement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000
universe u v w x y
variable {A : Type u} {P : Type v} {Q : Type w} {N : Type x} {T : Type y}
variable [Preorder P] [Preorder Q]
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (Bp : Frame P N) (Bq : Frame Q T)
variable (Fp : Set P) (Fq : Set Q)
variable (hp : GenericOver (obligations Bp) Fp) (hq : GenericOver (obligations Bq) Fq)

def sliced_endExtension
    (Qset L : A) (p : P → A) (q : Q → A) (n : N → A) (t : T → A)
    (codeInj : Function.Injective n)
    (tgtCond : ∀ r, R r Qset ↔ ∃ x, q x=r)
    (src : RootReader R M Bp Fp hp p n) (tgt : RootReader R M Bq Fq hq q t)
    (survive : ∀ j i, R (pair R M (q j) (p i)) L → (j∈Fq ↔ i∈Fp))
    (projTotal : ∀ j∈Fq, ∃ i, R (pair R M (q j) (p i)) L)
    (tgtChildren : ∀ (j : Q) (c : A) (b : T), R (pair R M (q j) c) (t b) → ∃ d, t d=c)
    (slice : T → N) (rows : ∀ a, Slice R M Qset L (t a) (n (slice a)))
    (he : ∀ a b, eventualEq Bq Fq a b ↔ eventualEq Bp Fp (slice a) (slice b)) :
    EndExtension (genericMem Bq Fq hq) (genericMem Bp Fp hp) where
  map := ⟨evalSlice Bp Bq Fp Fq hp hq slice (fun u v => (he u v).mp),by
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    intro hab
    have e := (classOf_eq Bp Fp hp _ _).1 hab
    exact (classOf_eq Bq Fq hq a b).2 ((he a b).2 e)⟩
  mem_iff a b :=
    (sliced_quotient_membership R M Bp Bq Fp Fq hp hq Qset L p q n t codeInj tgtCond
      src tgt survive projTotal tgtChildren slice rows he a b).symm
  lift_member a z h := by
    induction a using Quotient.inductionOn with | _ a =>
    change genericMem Bp Fp hp z (classOf Bp Fp hp (slice a)) at h
    obtain ⟨i,hi,v,hiv,hz⟩ := (src.mem z (slice a)).1 h
    obtain ⟨r,c,p',s,hr,hrc,hp',hS,hE⟩ := (slice_row_exact R M (rows a) _).1 hiv
    obtain ⟨ep,es⟩ := pair_inj R M hE
    obtain ⟨j,rfl⟩ := (tgtCond r).1 hr
    obtain ⟨d,rfl⟩ := tgtChildren j c a hrc
    have lo : R (pair R M (q j) (p i)) L := ep.symm ▸ hp'
    have eq : v=slice d := codeInj (es.trans (slice_unique R M hS (rows d)))
    refine ⟨classOf Bq Fq hq d,(tgt.mem _ a).2
      ⟨j,(survive j i lo).2 hi,d,hrc,rfl⟩,?_⟩
    change classOf Bp Fp hp (slice d)=z
    exact (eq ▸ hz).symm

#print axioms sliced_endExtension
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
