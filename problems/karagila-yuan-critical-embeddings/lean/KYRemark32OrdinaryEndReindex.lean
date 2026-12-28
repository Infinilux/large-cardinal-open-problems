import KYRemark32OrdinaryEndCore

/-! An exact condition reindexing need not be implemented by Lean's
definitional equality of the two coded forcing-condition carriers. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32.EndCore
open InternalLos InternalZF PortableTail
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 170000
universe u p q v w
variable {A : Type u} {P : Type p} {Q : Type q} {H : Type v} {O : Type w}
variable [Preorder P] [Preorder Q]
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (B : Frame P H) (C : Frame Q O) (F : Set P) (J : Set Q)
variable (f : GenericOver (obligations B) F) (g : GenericOver (obligations C) J)
variable (inc : H → O)
variable (eqSame : ∀ a b, eventualEq C J (inc a) (inc b) ↔ eventualEq B F a b)
variable (memSame : ∀ a b, eventualMem C J (inc a) (inc b) ↔ eventualMem B F a b)

def includeReindexedQuotient : GenericModel B F f ↪ GenericModel C J g where
  toFun := Quotient.map inc (fun a b hc => (eqSame a b).2 hc)
  inj' := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y he => ?_)
    exact (classOf_eq B F f x y).2 ((eqSame x y).1 ((classOf_eq C J g (inc x) (inc y)).1 he))

def actualReindexedEnd {p : P → A} {q : Q → A} {h : H → A} {o : O → A}
    (rB : RootReader R M B F f p h) (rC : RootReader R M C J g q o)
    (reflect : ∀ j∈J, ∃ i∈F, p i=q j)
    (same : ∀ a, o (inc a)=h a)
    (child : ∀ j a b, R (pair R M (q j) (o b)) (h a) → ∃ x, inc x=b) :
    EndExtension (genericMem B F f) (genericMem C J g) where
  map := includeReindexedQuotient B C F J f g inc eqSame
  mem_iff := by
    intro x y
    exact Quotient.inductionOn₂ x y (fun a b => memSame a b)
  lift_member := by
    intro x z
    refine Quotient.inductionOn x (fun a hz => ?_)
    change genericMem C J g z (classOf C J g (inc a)) at hz
    obtain ⟨j,hj,b,hE,hEq⟩ := (rC.mem z (inc a)).1 hz
    rw [same a] at hE
    obtain ⟨c,rfl⟩ := child j a b hE
    obtain ⟨i,hi,hei⟩ := reflect j hj
    rw [same c,← hei] at hE
    exact ⟨classOf B F f c,(rB.mem _ a).2 ⟨i,hi,c,hE,rfl⟩,hEq.symm⟩

#print axioms actualReindexedEnd
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32.EndCore
