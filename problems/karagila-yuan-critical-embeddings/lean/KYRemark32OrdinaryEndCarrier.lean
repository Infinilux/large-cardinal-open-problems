import KYSyntacticActualEastonFrame
open KaragilaYuan.SyntacticForcingModel
open KaragilaYuan.SyntacticForcingModel.InternalAtomic
open KYGroundModel
open ZFSyntax GroundDischarge
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 30000
universe u

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32

noncomputable def nativeConditionAsPool {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
    (Q G I Inc Act : A) :
    Cond R nativeLanguage (nativeValues R M Q G I Inc Act) ≃ {x : A // R x Q} where
  toFun p := ⟨p.val,native_condition_complete R M Q G I Inc Act p⟩
  invFun p := ⟨p.val,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
#print axioms nativeConditionAsPool

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
