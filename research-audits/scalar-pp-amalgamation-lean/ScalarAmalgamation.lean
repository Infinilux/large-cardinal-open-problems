module
public import PPModule
public import PPAmalgamation
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic
@[expose] public section

/-! # 单标量正原始测试的精确合并性质判据
复用已证一般 PP 推挤判据与循环群嵌入，不把合并性质本身作为参数。 -/
namespace ScalarAmalgamation
open PPModule
universe u

abbrev scalar (a b : ℕ) : PP ℤ :=
  ⟨1,1,1,fun _ _ => a,fun _ _ => b⟩

def test (a b : ℕ) {M : Type u} [AddCommGroup M] (x : M) : Prop :=
  ∃ y : M,a•y=b•x

theorem scalar_sat (a b : ℕ) {M : Type u} [AddCommGroup M] [Module ℤ M] (x : Fin 1→M) :
    pp_sat (scalar a b) x ↔ test a b (x 0) := by
  constructor
  · rintro ⟨y,h⟩
    refine ⟨y 0,?_⟩
    simpa [pp_mat,scalar,Fin.sum_univ_one,Nat.cast_smul_eq_nsmul] using congrFun h 0
  · rintro ⟨y,h⟩
    refine ⟨fun _ => y,?_⟩
    ext i
    simpa [pp_mat,scalar,Fin.sum_univ_one,Nat.cast_smul_eq_nsmul] using h

theorem scalar_strong (a b : ℕ) {M N : ModuleCat.{u} ℤ} (f : M →ₗ[ℤ] N) :
    pp_strong {scalar a b} f ↔ Function.Injective f ∧
      ∀ x : M,test a b (f x) → test a b x := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun x hx => ?_⟩
    exact (scalar_sat a b (fun _ => x)).mp (k (scalar a b) (by simp) (fun _ => x)
      ((scalar_sat a b (f ∘ fun _ => x)).mpr hx))
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro φ rfl x hx
    exact (scalar_sat a b x).mpr (k _ ((scalar_sat a b (f ∘ x)).mp hx))

def ap (a b : ℕ) : Prop :=
  ∀ (A B C : ModuleCat.{u} ℤ) (f : A→ₗ[ℤ] B) (g : A→ₗ[ℤ] C),
    pp_strong {scalar a b} f → pp_strong {scalar a b} g →
    ∃ (D : ModuleCat.{u} ℤ) (i : B→ₗ[ℤ] D) (j : C→ₗ[ℤ] D),
      pp_strong {scalar a b} i ∧ pp_strong {scalar a b} j ∧ i.comp f=j.comp g

private theorem lin_named {A B : ModuleCat.{u} ℤ} (f : A→ₗ[ℤ] B) :
    pp_lin (⟨B,f⟩ : Point ℤ A) = f.comp (Finsupp.linearCombination ℤ (fun a : A => a)) := by
  apply Finsupp.lhom_ext
  intro i r
  simp

private theorem u_named (a : ℕ) {A B : ModuleCat.{u} ℤ} (f : A→ₗ[ℤ] B)
    (d : Fin (scalar a 1).r→A→₀ℤ) :
    pp_U (⟨B,f⟩ : Point ℤ A) (scalar a 1) d ↔
      test a 1 (f (Finsupp.linearCombination ℤ (fun a : A => a) (d 0))) := by
  rw [pp_U,lin_named]
  constructor
  · rintro ⟨y,h⟩
    refine ⟨y 0,?_⟩
    simpa [pp_mat,scalar,Fin.sum_univ_one,Function.comp_def,Nat.cast_smul_eq_nsmul] using congrFun h 0
  · rintro ⟨y,h⟩
    refine ⟨fun _ => y,?_⟩
    ext i
    have e : i=0 := Subsingleton.elim _ _
    subst i
    simpa [pp_mat,scalar,Fin.sum_univ_one,Function.comp_def,Nat.cast_smul_eq_nsmul] using h

/-- 普通单除数测试的合并性质：推挤判据的两个 U 条件由原嵌入的反映性推出。 -/
theorem div_ap (a : ℕ) : ap.{u} a 1 := by
  intro A B C f g hf hg
  obtain ⟨hf,hf'⟩ := (scalar_strong a 1 f).mp hf
  obtain ⟨hg,hg'⟩ := (scalar_strong a 1 g).mp hg
  let P : Point ℤ A := ⟨B,f⟩
  let Q : Point ℤ A := ⟨C,g⟩
  have hk : pp_ker P Q := by
    unfold pp_ker P Q
    rw [lin_named,lin_named]
    intro d
    constructor <;> intro h
    · have e : Finsupp.linearCombination ℤ (fun a : A => a) d=0 := hf (by simpa using h)
      simp [e]
    · have e : Finsupp.linearCombination ℤ (fun a : A => a) d=0 := hg (by simpa using h)
      simp [e]
  have e : pp_atom {scalar a 1} P Q := by
    apply pp_atom_iff.mpr
    refine ⟨hk,?_⟩
    rintro φ rfl d
    change (pp_U (⟨C,g⟩ : Point ℤ A) _ d → _ → pp_U (⟨B,f⟩ : Point ℤ A) _ d) ∧ _
    have hfD (x : A) (hx : test a 1 x) : test a 1 (f x) := by
      obtain ⟨y,hy⟩ := hx
      exact ⟨f y,by rw [← map_nsmul,hy,map_nsmul]⟩
    have hgD (x : A) (hx : test a 1 x) : test a 1 (g x) := by
      obtain ⟨y,hy⟩ := hx
      exact ⟨g y,by rw [← map_nsmul,hy,map_nsmul]⟩
    constructor
    · intro h _
      exact (u_named a f d).mpr (hfD _ (hg' _ ((u_named a g d).mp h)))
    · intro h _
      exact (u_named a g d).mpr (hgD _ (hf' _ ((u_named a f d).mp h)))
  obtain ⟨D,i,j,hi,hj,h⟩ := e
  exact ⟨D,i,j,hi,hj,LinearMap.ext fun a => h a⟩


-- 最大公约数分解后，若剩余除数与 v 互素，由 Bézout 得到等价的普通整除测试。
theorem test_split {a b g c d : ℕ} (ha : a=g*c) (hb : b=g*d)
    (h : Nat.Coprime c b) {M : Type u} [AddCommGroup M] (x : M) :
    test a b x ↔ test c 1 x := by
  constructor
  · rintro ⟨y,hy⟩
    let r := Nat.gcdA c b
    let s := Nat.gcdB c b
    have e : (c : ℤ)*r+(b : ℤ)*s=1 := by
      have e := Nat.gcd_eq_gcd_ab c b
      simpa [r,s,h.gcd_eq_one] using e.symm
    have z : c • (g • y)=b • x := by
      rw [← mul_nsmul,← ha]; exact hy
    have z' : (c:ℤ) • (g • y) = (b:ℤ) • x := by simpa only [natCast_zsmul] using z
    refine ⟨r • x+s • (g • y),?_⟩
    rw [one_nsmul,← natCast_zsmul,smul_add,smul_comm (c:ℤ) s,z',
      ← mul_smul,← mul_smul,mul_comm s (b:ℤ),← add_smul,e,one_smul]
  · rintro ⟨y,hy⟩
    rw [one_nsmul] at hy
    refine ⟨d • y,?_⟩
    rw [← hy,ha,hb,← mul_nsmul,← mul_nsmul]
    congr 1; ring

theorem ap_split {a b g c d : ℕ} (ha : a=g*c) (hb : b=g*d)
    (h : Nat.Coprime c b) : ap.{u} a b := by
  have e {M N : ModuleCat.{u} ℤ} (f : M→ₗ[ℤ] N) :
      pp_strong {scalar a b} f ↔ pp_strong {scalar c 1} f := by
    simp only [scalar_strong,test_split ha hb h]
  intro A B C f k hf hk
  obtain ⟨D,i,j,hi,hj,H⟩ := div_ap c A B C f k ((e f).mp hf) ((e k).mp hk)
  exact ⟨D,i,j,(e i).mpr hi,(e j).mpr hj,H⟩

-- 循环群提升到任意论域宇宙；标准嵌入复用旧 Q4.19 实现。
abbrev Cyc (p : ℕ) := ModuleCat.of ℤ (ULift.{u} (ZMod p))

def inc (p q : ℕ) : Cyc.{u} p →ₗ[ℤ] Cyc.{u} (q*p) :=
  ULift.moduleEquiv.symm.toLinearMap.comp ((PP.pp_inc p q).toIntLinearMap.comp ULift.moduleEquiv.toLinearMap)

theorem inc_inj (p q : ℕ) (h : q≠0) : Function.Injective (inc.{u} p q) :=
  ULift.moduleEquiv.symm.injective.comp ((PP.pp_inc_inj p q h).comp ULift.moduleEquiv.injective)

abbrev gen (p : ℕ) : Cyc.{u} p := ULift.up 1

theorem inc_gen (p q : ℕ) : inc.{u} p q (gen p)=q • gen (q*p) := by
  apply ULift.down_injective
  exact PP.pp_inc_one p q

theorem cyc_annihilate {p n : ℕ} (h : p∣n) (x : Cyc.{u} p) : n • x=0 := by
  apply ULift.down_injective
  change n • x.down =0
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff n p).mpr h,zero_mul]

theorem cyc_fail {p a b : ℕ} (ha : p∣a) (hb : ¬p∣b) : ¬test a b (gen.{u} p) := by
  rintro ⟨y,h⟩
  rw [cyc_annihilate ha] at h
  have k := congrArg ULift.down h
  change (0 : ZMod p)=b • (1 : ZMod p) at k
  rw [nsmul_eq_mul,mul_one] at k
  exact hb ((ZMod.natCast_eq_zero_iff b p).mp k.symm)

theorem inc_strong (a b p q : ℕ) (hq : q≠0) (hb : p∣b) :
    pp_strong {scalar a b} (inc.{u} p q) := by
  apply (scalar_strong a b (inc p q)).mpr
  exact ⟨inc_inj p q hq,fun x _ => ⟨0,by rw [nsmul_zero,cyc_annihilate hb]⟩⟩

/-- 较一般的同一失败构造：C_p 嵌入 C_(gp) 与 C_(ap)，g p 整除 a 而不整除 b；
g 整除 b，所以任一合并都会强迫左生成元满足原标量测试。 -/
theorem ap_bad (a b g p : ℕ) (ha : a≠0) (hg : g≠0)
    (hu : g*p∣a) (hv : g∣b) (hp : p∣b) (hn : ¬g*p∣b) :
    ¬ap.{u} a b := by
  intro H
  obtain ⟨D,i,j,hi,hj,e⟩ := H (Cyc p) (Cyc (g*p)) (Cyc (a*p))
    (inc p g) (inc p a) (inc_strong a b p g hg hp) (inc_strong a b p a ha hp)
  have k := LinearMap.congr_fun e (gen p)
  change i (inc p g (gen p))=j (inc p a (gen p)) at k
  rw [inc_gen,inc_gen,map_nsmul,map_nsmul] at k
  obtain ⟨d,hd⟩ := hv
  apply cyc_fail hu hn
  apply ((scalar_strong a b i).mp hi).2
  refine ⟨d • j (gen (a*p)),?_⟩
  calc a • (d • j (gen (a*p))) = d • (a • j (gen (a*p))) := by
        rw [← mul_nsmul,← mul_nsmul,mul_comm]
    _ = d • (g • i (gen (g*p))) := by rw [k]
    _ = b • i (gen (g*p)) := by rw [← mul_nsmul,← hd]

/-- gcd 商的判据与原素数指数条件严格等价，且便于实际构造。 -/
theorem ap_iff_coprime {a b : ℕ} (ha : 0<a) (_hb : 0<b) :
    ap.{u} a b ↔ Nat.Coprime (a / Nat.gcd a b) b := by
  let g := Nat.gcd a b
  let c := a/g
  let d := b/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have ea : a=g*c := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have eb : b=g*d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  refine ⟨?_,ap_split ea eb⟩
  intro H
  by_contra k
  obtain ⟨p,hp,hc,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp k
  have e : g*p∣a := by rw [ea]; exact Nat.mul_dvd_mul_left g hc
  have hn : ¬g*p∣b := by
    intro e'
    have hpd : p∣d := Nat.dvd_of_mul_dvd_mul_left hg (by rwa [← eb])
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hc,hpd⟩)
      (Nat.coprime_div_gcd_div_gcd (m:=a) (n:=b) hg)
  exact ap_bad a b g p ha.ne' hg.ne' e (Nat.gcd_dvd_right a b) hd hn H

theorem coprime_factorization {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    Nat.Coprime (a/Nat.gcd a b) b ↔
      ∀ p : ℕ,p.Prime → ¬(0<b.factorization p ∧ b.factorization p<a.factorization p) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hd : a/Nat.gcd a b≠0 := by
    intro e
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    rw [e,mul_zero] at h
    exact ha.ne' h.symm
  have eq (p : ℕ) : (a/Nat.gcd a b).factorization p =
      a.factorization p - min (a.factorization p) (b.factorization p) := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left a b),Nat.factorization_gcd ha.ne' hb.ne']
    rfl
  constructor
  · rintro h p hp ⟨h₁,h₂⟩
    have e : p∣a/Nat.gcd a b := (hp.dvd_iff_one_le_factorization hd).mpr (by rw [eq]; omega)
    have f : p∣b := (hp.dvd_iff_one_le_factorization hb.ne').mpr h₁
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,e,f⟩) h
  · intro h
    by_contra k
    obtain ⟨p,hp,e,f⟩ := Nat.Prime.not_coprime_iff_dvd.mp k
    have e' := (hp.dvd_iff_one_le_factorization hd).mp e
    have f' := (hp.dvd_iff_one_le_factorization hb.ne').mp f
    rw [eq] at e'
    exact h p hp ⟨f',by omega⟩

/-- 原纸稿 §4 的精确单标量 pp 合并判据：没有素数在右标量中出现较低的正指数。 -/
theorem scalar_ap_iff {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    ap.{u} a b ↔ ∀ p : ℕ,p.Prime → ¬(0<b.factorization p ∧ b.factorization p<a.factorization p) :=
  (ap_iff_coprime ha hb).trans (coprime_factorization ha hb)

end ScalarAmalgamation
