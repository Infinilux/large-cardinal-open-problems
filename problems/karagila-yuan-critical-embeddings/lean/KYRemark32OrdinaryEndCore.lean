import KYPortableTailQuotient
import KYSyntacticEndExtension

/-! Guard comparison for two generic quotients over the same condition
type and filter. The reader on the larger model recovers a direct child
of each admitted root, and the hereditary guard closes on that child. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32.EndCore
open InternalLos InternalZF PortableTail
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
set_option maxHeartbeats 140000
universe u p v w
variable {A : Type u} {P : Type p} {H : Type v} {O : Type w} [Preorder P]
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (B : Frame P H) (C : Frame P O) (F : Set P)
variable (f : GenericOver (obligations B) F) (g : GenericOver (obligations C) F)
variable (inc : H → O)
variable (eqSame : ∀ a b, eventualEq C F (inc a) (inc b) ↔ eventualEq B F a b)
variable (memSame : ∀ a b, eventualMem C F (inc a) (inc b) ↔ eventualMem B F a b)

def includeQuotient : GenericModel B F f ↪ GenericModel C F g where
  toFun := Quotient.map inc (fun a b hc => (eqSame a b).2 hc)
  inj' := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y he => ?_)
    exact (classOf_eq B F f x y).2 ((eqSame x y).1 ((classOf_eq C F g (inc x) (inc y)).1 he))

def actualEnd {p : P → A} {h : H → A} {o : O → A}
    (rB : RootReader R M B F f p h) (rC : RootReader R M C F g p o)
    (same : ∀ a, o (inc a)=h a)
    (child : ∀ q a b, R (pair R M (p q) (o b)) (h a) → ∃ x, inc x=b) :
    EndExtension (genericMem B F f) (genericMem C F g) where
  map := includeQuotient B C F f g inc eqSame
  mem_iff := by
    intro x y
    exact Quotient.inductionOn₂ x y (fun a b => memSame a b)
  lift_member := by
    intro x z
    refine Quotient.inductionOn x (fun a hz => ?_)
    change genericMem C F g z (classOf C F g (inc a)) at hz
    obtain ⟨q,hq,b,hE,hEq⟩ := (rC.mem z (inc a)).1 hz
    rw [same a] at hE
    obtain ⟨c,rfl⟩ := child q a b hE
    rw [same c] at hE
    exact ⟨classOf B F f c,(rB.mem _ a).2 ⟨q,hq,c,hE,rfl⟩,hEq.symm⟩

#print axioms actualEnd
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32.EndCore
