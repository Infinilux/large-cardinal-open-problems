import KY.Submodel
import KY.Pullback

/-! Lifting along the two guarded quotients. The argument using the
images of name values and reflection by negation is adapted from
YesMetaZFC Model/Forcing/Embedding/Rank.lean (fdf328e5, Apache-2.0).
The name domain on the target side is derived by elementarity. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

variable {M : Structure.{u}} {N : Structure.{v}} (C : M.Models ZFC) (D : N.Models ZFC)
  (j : M.Domain → N.Domain) (el : Pe_d j) (P : Order M)

noncomputable def imageOrder : Order N :=
  ⟨j P.B,j P.R,j P.z,em_order_l C.1 D.1 j el P.laws⟩

variable {K : Guard} {P}
include C D el
theorem admitImage {t : M.Domain} (h : Allowed K P t) :
    Allowed K (imageOrder C D j el P) (j t) := by
  refine ⟨(em_name_l C.1 D.1 j el).mp h.1,?_⟩
  let ρ := fenv_l (⟨Fin.elim0,fun _ => t⟩ : Env M 0) P.B P.R P.z t
  have tr := (el K.body K.closed ρ).mp h.2
  exact (Formula.closed_env_l _ K.closed (ρ := image_env_l j ρ)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))).mp tr

omit C D el in
noncomputable def hereditary (K : Guard) : Formula 1 4 :=
  .forallE (.imp (test K) (.forallE (.forallE (.imp
    (entry_m (.bound 1) .newest (.bound 2))
    ((test K (n := 0)).rename
      (Fin.cases 1 (fun i => ⟨i.val+3,by omega⟩)))))))

omit C D el in
theorem hereditaryRead (K : Guard) (P : Order M) (ext : Extensional M) (ρ : Env M 0)
    (p : M.Domain) :
    Formula.satisfies (fenv_l ρ P.B P.R P.z p) (hereditary K) ↔
    ∀ t, Allowed K P t → ∀ s b, Entry_d M s b t → Allowed K P s := by
  simp only [hereditary,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    testRead K M ext,entry_sat_l M ext,Formula.satisfies_rename]
  refine forall_congr' fun t => imp_congr_right fun _ => forall_congr' fun s =>
    forall_congr' fun b => imp_congr_right fun _ => ?_
  have eq : (((((fenv_l ρ P.B P.R P.z p).push t).push s).push b).reindex
      (Fin.cases 1 (fun i : Fin 4 => (⟨i.val+3,by omega⟩ : Fin 7)))) =
      (fenv_l ρ P.B P.R P.z p).push s := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))),rfl⟩
  rw [eq]
  exact testRead K M ext P.B P.R P.z ρ p s

theorem imagePool (A : Pool K P) : Pool K (imageOrder C D j el P) := by
  obtain ⟨t,h⟩ := A.inhabited
  refine ⟨⟨_,admitImage C D j el h⟩,?_⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => t⟩
  have read := (hereditaryRead K P C.1 ρ t).mpr fun _ ht _ _ sb => A.child ht sb
  have fc : (hereditary K).FreeClosed := by
    simp -implicitDefEqProofs [hereditary,Definitional.Formula.FreeClosed,testClosed]
  have tr := (el _ fc _).mp read
  let η := image_env_l (M := M) (N := N) j ρ
  have eq : @image_env_l M N j 4 (fenv_l ρ P.B P.R P.z t) =
      fenv_l η (j P.B) (j P.R) (j P.z) (j t) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i))))),rfl⟩
  rw [eq] at tr
  exact fun {_ _ _} ht sb =>
    (hereditaryRead K (imageOrder C D j el P) D.1 η (j t)).mp tr _ ht _ _ sb

omit C D in
theorem forceImage {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (ρ : Env M n)
    (B R z p : M.Domain) :
    Code_d M B R z (translate K φ) ρ p ↔
    Code_d N (j B) (j R) (j z) (translate K φ) (image_env_l j ρ) (j p) := by
  have tr := el _ (closed K φ fc) (fenv_l ρ B R z p)
  have eq : @image_env_l M N j (n + 4) (fenv_l ρ B R z p) =
      fenv_l (image_env_l j ρ) (j B) (j R) (j z) (j p) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun _ => rfl))))),rfl⟩
  rw [eq] at tr
  exact tr

variable (A : Pool K P) {G : M.Domain → Prop} {H : N.Domain → Prop}
    (accept : ∀ p, G p → H (j p))

noncomputable def lift : (model A G).Domain → (model (imagePool C D j el A) H).Domain :=
  fun x => ⟨em_lift_l C.1 D.1 j el accept x.val, by
    obtain ⟨t,ht,hx⟩ := x.property
    exact ⟨j t,admitImage C D j el ht,em_lift_value_l C.1 D.1 j el accept hx⟩⟩

theorem liftValue {t} {x : (model A G).Domain} (hx : value A t x) :
    value (imagePool C D j el A) (j t) (lift C D j el A accept x) :=
  ⟨admitImage C D j el hx.1,em_lift_value_l C.1 D.1 j el accept hx.2⟩

theorem elementaryLift (g : Generic_d M P.B P.R P.z G)
    (h : Generic_d N (j P.B) (j P.R) (j P.z) H) :
    Pe_d (M := model A G) (N := model (imagePool C D j el A) H)
      (lift C D j el A accept) := by
  intro n φ fc ρ
  let f := lift C D j el A accept
  let η := @image_env_l (model A G) (model (imagePool C D j el A) H) f n ρ
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun i => representative A (ρ.bound i))
  let σ : Env M n := ⟨b,fun _ => P.z⟩
  have forward (ψ : Formula 1 n) (cl : ψ.FreeClosed) (sat : Formula.satisfies ρ ψ) :
      Formula.satisfies η ψ := by
    obtain ⟨p,gp,force⟩ := (evaluation A (ZFC.models_zf_l C) g ψ cl σ ρ hb).2.mpr sat
    exact (evaluation (imagePool C D j el A) (ZFC.models_zf_l D) h ψ cl
      (image_env_l j σ) η (fun i => liftValue C D j el A accept (hb i))).2.mp
      ⟨j p,accept p gp,(forceImage (K := K) j el ψ cl σ P.B P.R P.z p).mp force⟩
  exact ⟨forward φ fc,fun t => Classical.byContradiction fun no => forward (.neg φ) fc no t⟩
end KY.Guarded
