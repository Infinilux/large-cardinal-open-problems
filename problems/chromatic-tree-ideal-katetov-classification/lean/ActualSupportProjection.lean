import ActualTraceQuotient

namespace TraceIdeal
open IdealHierarchy
open TraceQuotient

variable (e : Nat → Chromatic.Branch) (hd : DenseDictionary e) (he : Chromatic.Injective e)

theorem localHome_one (s : List Nat) :
    (localHomogeneity e s hd he).toFun (localOne e s) = localOne e [] := by
  change localClass e [] (fun _ => True) = localClass e [] (fun _ => True)
  rfl

def cylinderUnion (P : Pred Nat) : Points :=
  fun i => ∃ n, P n ∧ Extends (e i) [n]

theorem cylinder_section (P : Pred Nat) (n : Nat) :
    localClass e [n] (cylinderUnion e P) = localClass e [n] (fun _ => P n) := by
  apply Quotient.sound
  apply eq_on_cylinder
  intro i hi
  constructor
  · rintro ⟨m,hm,hc⟩
    have heq : m = n := cylinder_disjoint (s := []) (extends_traceIdeal.mpr hc) hi
    simpa [heq] using hm
  · intro hp
    exact ⟨n,hp,extends_traceIdeal.mp hi⟩

theorem section_cylinderUnion (P : Pred Nat) :
    sectionRep e hd he (cylinderUnion e P) = baseEmbed (baseAlgebra e hd) P := by
  classical
  funext n
  change (localHomogeneity e [n] hd he).toFun (localClass e [n] (cylinderUnion e P)) =
    trim (baseAlgebra e hd) P (fun _ => localOne e []) n
  rw [cylinder_section]
  by_cases hp : P n
  · have heq : (fun _ : Nat => P n) = (fun _ => True) :=
      funext fun _ => propext ⟨fun _ => trivial,fun _ => hp⟩
    rw [heq,trim,ite_eq_left hp]
    exact localHome_one e hd he [n]
  · have heq : (fun _ : Nat => P n) = (fun _ => False) :=
      funext fun _ => propext ⟨hp,False.elim⟩
    rw [heq,trim,ite_eq_right hp]
    exact localHome_zero e [n] hd he

theorem rep_cylinderUnion (P : Pred Nat) :
    Eventually (fun n => globalRep e hd he (localClass e [] (cylinderUnion e P)) n =
      baseEmbed (baseAlgebra e hd) P n) := by
  have h := rep_section e hd he (cylinderUnion e P)
  rw [section_cylinderUnion e hd he P] at h
  exact h

theorem modFinPositive_congr {B : Type} (A : BoolAlgebra B) {x y : Seq B}
    (h : Eventually (fun n => x n = y n)) :
    ModFinPositive A x ↔ ModFinPositive A y := by
  constructor
  · intro hx
    exact infinite_eventual hx (eventually_mono h (fun n he h => by
      change x n ≠ A.zero at h
      change y n ≠ A.zero
      rwa [← he]))
  · intro hy
    exact infinite_eventual hy (eventually_mono h (fun n he h => by
      change y n ≠ A.zero at h
      change x n ≠ A.zero
      rwa [he]))

theorem source_positive (q : LocalQuot e []) :
    q ≠ localZero e [] ↔ ModFinPositive (baseAlgebra e hd) (globalRep e hd he q) := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep q
  change localClass e [] X ≠ localZero e [] ↔ ModFinPositive (baseAlgebra e hd) (globalRep e hd he (localClass e [] X))
  rw [local_nonzero_iff,local_equation,modFinPositive_congr _ (rep_section e hd he X)]
  exact ⟨fun h n => by
    obtain ⟨i,hi,hp⟩ := h n
    exact ⟨i,hi,(section_support e hd he X i).mpr hp⟩,fun h n => by
      obtain ⟨i,hi,hp⟩ := h n
      exact ⟨i,hi,(section_support e hd he X i).mp hp⟩⟩

def SourceCompatible (x y : LocalQuot e []) : Prop :=
  ∃ z, z ≠ localZero e [] ∧ localLe e [] z x ∧ localLe e [] z y

theorem sourceCompatible_rep (x y : LocalQuot e []) :
    SourceCompatible e x y ↔ CompatibleFin (baseAlgebra e hd)
      (globalRep e hd he x) (globalRep e hd he y) := by
  constructor
  · rintro ⟨z,hz,hzx,hzy⟩
    exact ⟨globalRep e hd he z,(source_positive e hd he z).mp hz,
      (rep_order e hd he z x).mp hzx,(rep_order e hd he z y).mp hzy⟩
  · rintro ⟨z,hz,hzx,hzy⟩
    let q := fromSeq e hd he z
    have heq := rep_fromSeq e hd he z
    have hle := eqFin_leFin (baseAlgebra e hd) heq
    exact ⟨q,(source_positive e hd he q).mpr ((modFinPositive_congr _ heq).mpr hz),
      (rep_order e hd he q x).mpr (leFin_trans _ hle hzx),
      (rep_order e hd he q y).mpr (leFin_trans _ hle hzy)⟩

theorem sourceCompatible_base (q : LocalQuot e []) (P : Pred Nat) :
    SourceCompatible e q (localClass e [] (cylinderUnion e P)) ↔
      CompatibleFin (baseAlgebra e hd) (globalRep e hd he q)
        (baseEmbed (baseAlgebra e hd) P) := by
  rw [sourceCompatible_rep e hd he]
  have heq := rep_cylinderUnion e hd he P
  constructor
  · rintro ⟨z,hz,hzq,hzP⟩
    exact ⟨z,hz,hzq,leFin_trans _ hzP (eqFin_leFin _ heq)⟩
  · rintro ⟨z,hz,hzq,hzP⟩
    exact ⟨z,hz,hzq,leFin_trans _ hzP (eqFin_leFin _ (eqFin_symm heq))⟩

-- The quotient conditions really are exactly those compatible with
-- every base condition of the embedded P(omega)/Fin in U.
theorem source_induced_condition (U : FreeUltrafilter) (q : LocalQuot e []) :
    TraceInduced e hd he U q ↔
      ∀ P, U.large P → SourceCompatible e q (localClass e [] (cylinderUnion e P)) := by
  exact (induced_condition_iff (A := baseAlgebra e hd) (U := U)
    (x := globalRep e hd he q)).symm.trans
    ⟨fun h P hp => (sourceCompatible_base e hd he q P).mpr (h P hp),
      fun h P hp => (sourceCompatible_base e hd he q P).mp (h P hp)⟩

#print axioms source_positive
#print axioms source_induced_condition
end TraceIdeal
