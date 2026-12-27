import KY.TailFirst
import KY.Global

/-! Filter choices for the actual normal ultrapower, with the order of
the quantifiers visible. The same tail works for every initial head. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
open InnerModel LargeCardinal Guarded
universe u v w
variable {M : Structure.{u}} (C : M.Models ZFC) {κ U : M.Domain}
  (m : Nm_measure_d κ U) {P : Order M} {T : Type w} {R : PO_pre T}
local_alias "N" => ultrapowerGround C m
local_alias "D" => nu_models_zfc_l C (Nm_measure_d.ultra m)
local_alias "j" => diag C m
local_alias "el" => diagElementary C m
local_alias "Q" => imageOrder C D j el P

variable (s : Split P Q R) {top : T}
  (greatest : ∀ t, R.le t top)
  (embed : ∀ p, (s.join p top).val = j p.val)

/-- The tail can be specified outside the ground. The two filters
work simultaneously for every hereditary guard. -/
def GoodHead (J : PO_filter R) (F : PO_filter P.pre) : Prop :=
  let G := P.raw F
  let H := (Q).raw (s.product F J)
  Generic_d M P.B P.R P.z G ∧ Generic_d (N) (j P.B) (j P.R) (j P.z) H ∧
  ∃ a : ∀ t, G t → H (j t), ∀ (K : Guard) (A : Pool K P),
    Pe_d (M := model A G) (N := model (imagePool C D j el A) H)
      (lift C D j el A a)

include greatest embed
theorem liftAfterTail (e : Nat → M.Domain) (he : Function.Surjective e)
    (J : PO_filter R) (ok : s.MeetsSections J) (p : P.Pos) :
    ∃ F : PO_filter P.pre, F.mem p ∧ GoodHead C m s J F := by
  obtain ⟨d,hd⟩ := countableUltra C m e he
  obtain ⟨F,hp,g,h⟩ := s.afterTail J ok e he d hd p
  have a := s.accepts greatest embed F J
  exact ⟨F,hp,g,h,a,fun _ A => elementaryLift C D j el A a g h⟩

theorem tailFirstLift (e : Nat → M.Domain) (he : Function.Surjective e) :
    ∃ J : PO_filter R, s.MeetsSections J ∧
      ∀ p : P.Pos, ∃ F : PO_filter P.pre, F.mem p ∧ GoodHead C m s J F := by
  obtain ⟨d,hd⟩ := countableUltra C m e he
  obtain ⟨J,_,ok⟩ := s.chooseTail e he d hd top
  exact ⟨J,ok,liftAfterTail C m s greatest embed e he J ok⟩
end KY
