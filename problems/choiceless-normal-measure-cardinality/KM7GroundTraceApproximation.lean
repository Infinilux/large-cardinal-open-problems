import KM7KaplanGroundReduction

/-! The approximation route to the measure restriction used in Kaplan:
a complete ultrafilter's trace on any small family of ground subsets is
a ground point-evaluation. This avoids the full embedding version of the
gap theorem. -/
set_option autoImplicit false
namespace KM7
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project InnerModel Model.Forcing.Internal
open LargeCardinal FilterZF
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include Z W ei ef in
theorem measureTraceSmall {κ δ A : M.Domain} (δκ : M.mem δ κ)
    (sub : ∀ B, M.mem B A → M.MemberSubset B κ)
    (small : M.CardinalLessOrEqual I A δ)
    {ν : N.Domain} (normal : Nm_measure_d (e κ) ν) :
    ∃ T, ∀ B, M.mem B T ↔ M.mem B A ∧ N.mem (e B) ν := by
  classical
  have em {x a : M.Domain} := KP.kp_mem_image_l e ei ef (x := x) (a := a)
  obtain ⟨f,finj⟩ := small
  have inj := image_injection_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W)) e ei ef finj
  let A' := e A
  let δ' := e δ
  let κ' := e κ
  let f' := e f
  have sub' B (BA : N.mem B A') : N.MemberSubset B κ' := by
    obtain ⟨C,hC,rfl⟩ := (ef A B).mp BA
    exact KP.kp_sub_image_l e ef (sub C hC)
  obtainₛ pow,hpow := ⟪𝒫(κ')⟫
  obtainₛ (point) g,gf,gr := ⟪i ∈ δ' ↦ Y ∈ ν |
    (∃ B ∈ A', Entry_d(B,i,f') ∧
      ((B ∈ ν ∧ Y = B) ∨ (B ∉ ν ∧ ∀ x, x ∈ Y ↔ x ∈ κ' ∧ x ∉ B))) ∨
      ((¬ ∃ B ∈ A', Entry_d(B,i,f')) ∧ Y = κ')⟫ using J
  case value =>
    intro i hi
    by_cases existsB : ∃ B, N.mem B A' ∧ Entry_d N B i f'
    · obtain ⟨B,BA,Bi⟩ := existsB
      have uniqueB C (Ci : Entry_d N C i f') : B = C := inj.2 B C i Bi Ci
      by_cases Bν : N.mem B ν
      · refine ⟨B,Bν,.inl ⟨B,BA,Bi,.inl ⟨Bν,rfl⟩⟩,?_⟩
        intro Y hY
        rcases hY with ⟨C,_,Ci,h⟩|⟨no,_⟩
        · have eq := uniqueB C Ci
          subst C
          exact h.elim (fun h => h.2.symm) (fun h => (h.1 Bν).elim)
        · exact (no ⟨B,BA,Bi⟩).elim
      · obtainₛ Y,hY := ⟪x ∈ κ' | x ∉ B⟫
        have Yν := (maximal_decides_d (ZF.modelsKP W) hpow normal.ultra (sub' B BA) hY).resolve_left Bν
        refine ⟨Y,Yν,.inl ⟨B,BA,Bi,.inr ⟨Bν,hY⟩⟩,?_⟩
        intro T hT
        rcases hT with ⟨C,_,Ci,h⟩|⟨no,_⟩
        · have eq := uniqueB C Ci
          subst C
          exact h.elim (fun h => (Bν h.1).elim)
            (fun h => W.1.eq_of_same_members Y T (fun x => (hY x).trans (h.2 x).symm))
        · exact (no ⟨B,BA,Bi⟩).elim
    · refine ⟨κ',normal.ultra.1.2.1,.inr ⟨existsB,rfl⟩,?_⟩
      intro Y hY
      exact hY.elim (fun ⟨B,BA,Bi,_⟩ => (existsB ⟨B,BA,Bi⟩).elim) (fun h => h.2.symm)
  obtain ⟨D,Dν,read⟩ := normal.complete δ' (em.mpr δκ) g (fn0_of_function_l (ZF.modelsKP W) gf)
  obtain ⟨y,hy⟩ := normal.ultra.2.1 D Dν
  obtain ⟨yk,all⟩ := (read y).mp hy
  obtain ⟨a,ak,rfl⟩ := (ef κ y).mp yk
  have test B (BA : M.mem B A) : N.mem (e B) ν ↔ M.mem a B := by
    obtain ⟨i,hi,Bi⟩ := inj.1.2.2 (e B) (em.mpr BA)
    have selected Y (GY : Entry_d N i Y g) : N.mem (e B) ν → Y = e B := by
      intro Bν
      rcases ((gr i Y).mp GY).2 with ⟨C,_,Ci,case⟩|⟨no,_⟩
      · have eq := inj.2 (e B) C i Bi Ci
        subst C
        exact case.elim (fun h => h.2) (fun h => (h.1 Bν).elim)
      · exact (no ⟨e B,em.mpr BA,Bi⟩).elim
    obtain ⟨Y,Yν,iY⟩ := gf.2.2 i hi
    have ay := all i hi Y Yν iY
    constructor
    · intro h
      exact em.mp ((selected Y iY h) ▸ ay)
    · intro ab
      apply Classical.byContradiction
      intro Bν
      rcases ((gr i Y).mp iY).2 with ⟨C,_,Ci,case⟩|⟨no,_⟩
      · have eq := inj.2 (e B) C i Bi Ci
        subst C
        exact case.elim (fun h => Bν h.1) (fun h => ((h.2 _).mp ay).2 (em.mpr ab))
      · exact no ⟨e B,em.mpr BA,Bi⟩
  obtainₛ T,hT := ⟪B ∈ A | a ∈ B⟫
  exact ⟨T,fun B => (hT B).trans (and_congr_right fun h => (test B h).symm)⟩

/-- A small-approximation interface for actual set forcing extensions,
restricted to a single old set. -/
def SetApproximationAt (δ : M.Domain) : Prop :=
  ∀ D : M.Domain, ∀ T : N.Domain, N.MemberSubset T (e D) →
    (∀ B : M.Domain, M.MemberSubset B D → M.CardinalLessOrEqual I B δ →
      ∃ A, ∀ x, M.mem x A ↔ M.mem x B ∧ N.mem (e x) T) →
    ∃ A, e A = T

include Z W ei ef in
theorem normalTraceOfApproximation {κ δ : M.Domain} (δκ : M.mem δ κ)
    (approx : SetApproximationAt Z e δ) {ν : N.Domain} (normal : Nm_measure_d (e κ) ν) :
    ∃ U : M.Domain, Nm_measure_d κ U ∧ ∀ x, M.mem x U ↔ N.mem (e x) ν := by
  have em {x a : M.Domain} := KP.kp_mem_image_l e ei ef (x := x) (a := a)
  obtainₛ P,hP := ⟪𝒫(κ)⟫
  let P' := e P
  obtainₛ T,hT := ⟪x ∈ P' | x ∈ ν⟫
  have sub' : N.MemberSubset T P' := fun x hx => ((hT x).mp hx).1
  obtain ⟨U,eq⟩ := approx P T sub' (fun A sub small => by
    obtain ⟨B,rd⟩ := measureTraceSmall Z W e ei ef δκ
      (fun x hx => (hP x).mp (sub x hx)) small normal
    refine ⟨B,fun x => (rd x).trans (and_congr_right fun xa => ?_)⟩
    exact ((hT (e x)).trans (and_iff_right (em.mpr (sub x xa)))).symm)
  have trace x : M.mem x U ↔ N.mem (e x) ν := by
    rw [← em (x := x) (a := U),eq,hT]
    refine ⟨And.right,fun h => ⟨em.mpr ((hP x).mpr ?_),h⟩⟩
    exact fun a ha => em.mp (normal.ultra.1.1 (e x) h (e a) (em.mpr ha))
  have nU := K7.normalTraceDownward W Z e ei ef trace normal
  exact ⟨U,nU,trace⟩

include Z W ei ef in
theorem normalExtendsUniqueGround {κ δ U : M.Domain} (δκ : M.mem δ κ)
    (approx : SetApproximationAt Z e δ)
    (unique : ∀ V : M.Domain, Nm_measure_d κ V → V = U)
    {ν : N.Domain} (normal : Nm_measure_d (e κ) ν) :
    N.MemberSubset (e U) ν := by
  obtain ⟨V,nV,trace⟩ := normalTraceOfApproximation Z W e ei ef δκ approx normal
  have eq := unique V nV
  subst V
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (ef U x).mp hx
  exact (trace a).mp ha

#print axioms measureTraceSmall
#print axioms normalTraceOfApproximation
#print axioms normalExtendsUniqueGround
end KM7
