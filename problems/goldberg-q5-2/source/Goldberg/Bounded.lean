import Goldberg.Question

/- Certificates for the bounded formulas used to reflect transversals
and missing membership patterns. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate AgreeOn / agreeOn_m (C A B) in M satisfies agreeOn_sat :=
  ⟪∀ x ∈ C, x ∈ A ↔ x ∈ B⟫

set_predicate Equivalent / equiv_m (F A B) in M satisfies equiv_sat :=
  ⟪∃ C ∈ F, AgreeOn(C, A, B)⟫

set_predicate Transversal / transversal_m (P F R) in M satisfies transversal_sat :=
  ⟪R ⊆ P ∧ (∀ A ∈ P, ∃ B ∈ R, Equivalent(F, A, B)) ∧
    ∀ A ∈ R, ∀ B ∈ R, Equivalent(F, A, B) → A = B⟫

set_predicate HasSection / hasSection_m (P F U) in M satisfies hasSection_sat :=
  ⟪∃ R ∈ U, Transversal(P, F, R)⟫

set_predicate Avoid / avoid_m (C R D) in M satisfies avoid_sat :=
  ⟪∀ y ∈ C, ¬ (∀ B ∈ R, B ∈ D ↔ y ∈ B)⟫

set_predicate Avoidable / avoidable_m (F R D) in M satisfies avoidable_sat :=
  ⟪∃ C ∈ F, Avoid(C, R, D)⟫

theorem agreeOn_bdd {n} (C A B : Term n) : Formula.IsDelta0 (agreeOn_m C A B) :=
  .forallMem _ (.iff (.mem ..) (.mem ..))

theorem equiv_bdd {n} (F A B : Term n) : Formula.IsDelta0 (equiv_m F A B) :=
  .existsMem _ (agreeOn_bdd ..)

theorem transversal_bdd {n} (P F R : Term n) : Formula.IsDelta0 (transversal_m P F R) :=
  .conj (.atom ..) (.conj (.forallMem _ (.existsMem _ (equiv_bdd ..)))
    (.forallMem _ (.forallMem _ (.imp (equiv_bdd ..) (.atom ..)))))

theorem hasSection_bdd {n} (P F U : Term n) : Formula.IsDelta0 (hasSection_m P F U) :=
  .existsMem _ (transversal_bdd ..)

theorem avoid_bdd {n} (C R D : Term n) : Formula.IsDelta0 (avoid_m C R D) :=
  .forallMem _ (.neg (.forallMem _ (.iff (.mem ..) (.mem ..))))

theorem avoidable_bdd {n} (F R D : Term n) : Formula.IsDelta0 (avoidable_m F R D) :=
  .existsMem _ (avoid_bdd ..)

def triple (M : Structure.{u}) (a b c : M.Domain) : Env M 3 :=
  (((⟨Fin.elim0,fun _ => a⟩ : Env M 0).push c).push b).push a

theorem section_iff (z : M.Models ZF) {X P F R : M.Domain} (hp : M.IsPowerSetOf P X) :
    Transversal (M := M) P F R ↔ Section M X F R := by
  constructor
  · intro h
    exact ⟨fun B hb => (hp B).mp (h.1 B hb),
      fun A ha => h.2.1 A ((hp A).mpr ha),fun A B ha hb e => z.1.eq_of_same_members A B (h.2.2 A ha B hb e)⟩
  · intro h
    exact ⟨fun B hb => (hp B).mpr (h.bound B hb),
      fun A ha => h.cover A ((hp A).mp ha),fun A ha B hb e x => by rw [h.unique A B ha hb e]⟩

theorem exists_iff (z : M.Models ZF) {X P F U : M.Domain} (hp : M.IsPowerSetOf P X)
    (hu : M.IsPowerSetOf U P) : HasSection (M := M) P F U ↔ ∃ R, Section M X F R := by
  constructor
  · rintro ⟨R,_,h⟩
    exact ⟨R,(section_iff z hp).mp h⟩
  · rintro ⟨R,h⟩
    exact ⟨R,(hu R).mpr (fun A ha => (hp A).mpr (h.bound A ha)),(section_iff z hp).mpr h⟩

end Goldberg.Internal
