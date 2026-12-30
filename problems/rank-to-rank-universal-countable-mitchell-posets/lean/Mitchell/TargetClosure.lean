import Mitchell.FiniteRecovery

/-! # Definable constructions in the transitive ultrapower target

The parameters may be arbitrary members of the target, not just values
in the range of the elementary embedding.
-/
namespace Mitchell
open V
universe u

namespace Formula

def universally : {n : Nat} → Formula n → Formula 0
  | 0, p => p
  | _+1, p => universally (.neg (.ex (.neg p)))

theorem sat_universally (M : V.{u} → Prop) {n : Nat} (p : Formula n) :
    Sat M p.universally Fin.elim0 ↔
      ∀ v : Env.{u} n, (∀ i, M (v i)) → Sat M p v := by
  induction n with
  | zero =>
    constructor
    · intro h v _
      have e : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst v
      exact h
    · intro h
      exact h _ (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [universally, ih (.neg (.ex (.neg p)))]
    constructor
    · intro h v hv
      have h' := h (tail v) (fun i => hv i.succ)
      simp only [Sat] at h'
      have e : push (v 0) (tail v) = v := by
        funext i
        cases i using Fin.cases <;> rfl
      exact Classical.byContradiction (fun hn => h' ⟨v 0,hv 0,e.symm ▸ hn⟩)
    · intro h v hv
      simp only [Sat]
      rintro ⟨x,hx,hn⟩
      exact hn (h (push x v) (by intro i; cases i using Fin.cases; exact hx; exact hv _))

end Formula

theorem IsElementary.transfer_universal {j : V.{u} → V.{u}} {M}
    (hj : IsElementary j M) {n : Nat} (p : Formula n)
    (h : ∀ v : Env.{u} n, Sat AllV p v) :
    ∀ v : Env.{u} n, (∀ i, M (v i)) → Sat M p v := by
  have e : j ∘ (Fin.elim0 : Env.{u} 0) = Fin.elim0 := funext fun i => Fin.elim0 i
  have hp := hj.2 p.universally Fin.elim0
  rw [e] at hp
  exact (Formula.sat_universally M p).mp
    (hp.mpr ((Formula.sat_universally AllV p).mpr (fun v _ => h v)))

/-- If a bounded formula has a witness in the universe for every parameter
assignment, it has a witness in the transitive target for every assignment
from that target. -/
theorem BD.target_exists {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {n : Nat} {R : V.{u} → Env.{u} n → Prop}
    (hR : BD (fun w => R (w 0) (tail w)))
    (hex : ∀ v, ∃ z, R z v)
    (v : Env.{u} n) (hv : ∀ i, M (v i)) : ∃ z, M z ∧ R z v := by
  obtain ⟨p,hp⟩ := hR
  have h : ∀ w : Env.{u} n, Sat AllV (.ex p) w := by
    intro w
    obtain ⟨z,hz⟩ := hex w
    refine ⟨z,trivial,(hp AllV (fun _ _ => trivial) _ (fun _ => trivial)).mpr ?_⟩
    exact hz
  obtain ⟨z,hz,hs⟩ := hj.transfer_universal (.ex p) h v hv
  refine ⟨z,hz,(hp M hm (push z v) ?_).mp hs⟩
  intro i
  cases i using Fin.cases
  · exact hz
  · exact hv _

/-- Bounded separation in the target, for a parameterized predicate on
the elements of a target set. The first parameter is the bounding set. -/
theorem BD.target_separate {j : V.{u} → V.{u}} {M} (hj : IsElementary j M)
    (hm : ClassTrans M) {n : Nat} {P : Env.{u} (n+1) → V.{u} → Prop}
    (hP : BD (fun w => P (tail w) (w 0)))
    (v : Env.{u} (n+1)) (hv : ∀ i, M (v i)) :
    ∃ T, M T ∧ Sub T (v 0) ∧ ∀ x, x ∈ᵥ v 0 → (x ∈ᵥ T ↔ P v x) := by
  have bd : BD (fun w : Env (n+2) => Sub (w 0) (w (Fin.succ 0)) ∧
      ∀ x, x ∈ᵥ w (Fin.succ 0) → (x ∈ᵥ w 0 ↔ P (tail w) x)) := by
    apply BD.and (bd_sub Var.new Var.new.old)
    apply BD.all Var.new.old
    apply BD.iff (BD.mem Var.new Var.new.old)
    exact hP.rename (Fin.cases 0 (fun i => i.succ.succ))
  apply BD.target_exists hj hm bd (v := v) (hv := hv)
  intro w
  refine ⟨subset (w 0) (fun i => P w (item (w 0) i)),subset_sub _ _,fun x hx => ?_⟩
  rw [subset,mem_collect]
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro h
    obtain ⟨i,e⟩ := hx
    change item (w 0) i = x at e
    exact ⟨⟨i,e.symm ▸ h⟩,e⟩

end Mitchell

#print axioms Mitchell.BD.target_exists

#print axioms Mitchell.BD.target_separate
