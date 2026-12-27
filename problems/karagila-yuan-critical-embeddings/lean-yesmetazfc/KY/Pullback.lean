import KY.Generic
import YesMetaZFC.Model.Forcing.Embedding.Rank
import YesMetaZFC.Model.Forcing.Stage.AntichainDense

/-! Pull the target generic back through an elementary map. It suffices
that every internal antichain has no new members in its image. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

variable {M : Structure.{u}} {N : Structure.{v}}

set_predicate Predense / predenseCode (B R z p A) in M :=
  ⟪∀ q, below_sat_l(B,R,z,q,p) → ∃ a ∈ A, cmp_sat_l(B,R,z,q,a)⟫

namespace Order

variable (C : M.Models ZFC) (D : N.Models ZFC) (j : M.Domain → N.Domain) (el : Pe_d j)
variable (P : Order M)

def NoNewOnAntichains (P : Order M) (j : M.Domain → N.Domain) : Prop :=
  ∀ A, Antichain_d M P.B P.R P.z A → ∀ b, N.mem b (j A) → ∃ a, M.mem a A ∧ j a = b

def ChainCondition (Z : M.Models ZF) (P : Order M) (κ : M.Domain) : Prop :=
  ∀ A, Antichain_d M P.B P.R P.z A →
    ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual (InnerModel.kp_pair_l (ZF.modelsKP Z)) A μ

variable {H : N.Domain → Prop}
  (small : P.NoNewOnAntichains j) (gen : Generic_d N (j P.B) (j P.R) (j P.z) H)

include C D el
theorem transport {A p : M.Domain} (pre : Predense P.B P.R P.z p A) :
    Predense (j P.B) (j P.R) (j P.z) (j p) (j A) := by
  let ρ : Env M 5 := ⟨fun i => [A,p,P.z,P.R,P.B].get i,fun _ => A⟩
  let φ : Formula 1 5 := predenseCode (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have eq := el φ (by simp -implicitDefEqProofs [φ]) ρ
  simp only [φ,predenseCode_sat_l C.1,predenseCode_sat_l D.1] at eq
  exact eq.mp pre

theorem compatible {p q : M.Domain} (h : Cmp_d N (j P.B) (j P.R) (j P.z) (j p) (j q)) :
    Cmp_d M P.B P.R P.z p q := by
  let ρ : Env M 5 := ⟨fun i => [q,p,P.z,P.R,P.B].get i,fun _ => p⟩
  let φ : Formula 1 5 := cmp_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have eq := el φ (by simp -implicitDefEqProofs [φ]) ρ
  simp only [φ,cmp_sat_l M C.1,cmp_sat_l N D.1] at eq
  exact eq.mpr h

include small gen
theorem pullMeets {p} (hp : H (j p)) (X)
    (dense : Dense_d M P.B P.R P.z (fun q => M.mem q X) p) :
    ∃ q, H (j q) ∧ M.mem q X := by
  have mem := em_member_l j el
  have z := ZFC.models_zf_l D
  obtain ⟨A,anti,sub,pre⟩ :=
    antichain_dense_l C P.laws ((mem _ _).mpr (gen.proper _ hp).1) dense
  have moved := transport C D j el P pre
  let B := j P.B
  let R := j P.R
  let S := j A
  obtainₛ T, ht := ⟪r ∈ B | ∃ a ∈ S, entry_sat_l(r,a,R)⟫
  have d : Dense_d N B R (j P.z) (fun r => N.mem r T) (j p) := by
    intro q hq
    obtain ⟨a,ha,r,hr,ra⟩ := moved q hq
    exact ⟨r,hr,(ht r).mpr ⟨hr.1,a,ha,ra⟩⟩
  obtain ⟨r,hr,rt⟩ := gen.meets _ hp T d
  obtain ⟨_,a,ha,ra⟩ := (ht r).mp rt
  obtain ⟨b,hb,rfl⟩ := small A anti a ha
  exact ⟨b,gen.upward _ _ hr ((mem _ _).mp (anti.1 _ hb).1) ra,(sub _ hb).1⟩

/-- A relative generic in the target gives an actual relative generic
on the head. A single accepted image ensures nonemptiness. -/
theorem pullGeneric {p} (hp : H (j p)) :
    Generic_d M P.B P.R P.z (fun q => H (j q)) := by
  have mem := em_member_l j el
  have edge := em_entry_l C.1 D.1 j el
  have proper (a) (ha : H (j a)) : M.mem a P.B ∧ a ≠ P.z :=
    ⟨(mem _ _).mpr (gen.proper _ ha).1,fun h => (gen.proper _ ha).2 (congrArg j h)⟩
  refine ⟨proper,⟨p,hp⟩,fun _ _ ha hb ab => gen.upward _ _ ha ((mem _ _).mp hb)
    ((edge _ _ _).mp ab),?_,fun _ ha => pullMeets C D j el P small gen ha⟩
  intro a b ha hb
  have z := ZFC.models_zf_l C
  let B := P.B
  let R := P.R
  let w := P.z
  obtainₛ X, hx := ⟪q ∈ B | entry_sat_l(q,a,R) ∧ (entry_sat_l(q,b,R) ∨ ¬ Cmp_d(B,R,w,q,b))⟫
  have dx : Dense_d M B R w (fun q => M.mem q X) a := by
    intro q hq
    by_cases c : Cmp_d M B R w q b
    · obtain ⟨r,hr,rb⟩ := c
      exact ⟨r,hr,(hx r).mpr ⟨hr.1,(below_trans_l P.laws (proper _ ha).1 hr hq).2.2,.inl rb⟩⟩
    · exact ⟨q,below_refl_l P.laws hq.1 hq.2.1,(hx q).mpr ⟨hq.1,hq.2.2,.inr c⟩⟩
  obtain ⟨q,hq,qX⟩ := pullMeets C D j el P small gen ha X dx
  obtain ⟨_,qa,qb⟩ := (hx q).mp qX
  refine ⟨q,hq,qa,qb.resolve_right (fun h => h ?_)⟩
  obtain ⟨s,hs,sq,sb⟩ := gen.directed _ _ hq hb
  exact compatible C D j el P ⟨s,⟨(gen.proper _ hs).1,(gen.proper _ hs).2,sq⟩,sb⟩
end Order
end KY
