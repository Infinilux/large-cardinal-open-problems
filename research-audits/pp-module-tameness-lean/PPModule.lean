module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Filter Set
namespace PPModule
universe u v
variable {R : Type v} {I : Type u} [Ring R]

/-- 任意（不要求交换）环上的有限正原始公式 H y = K x。 -/
structure PP (R : Type v) where
  r : ℕ
  l : ℕ
  s : ℕ
  H : Fin r → Fin l → R
  K : Fin r → Fin s → R

def pp_mat {M : Type u} [AddCommGroup M] [Module R M] {r l : ℕ}
    (A : Fin r → Fin l → R) (x : Fin l → M) : Fin r → M := fun i => ∑ j, A i j • x j

theorem pp_map {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {r l : ℕ} (A : Fin r → Fin l → R) (f : M →ₗ[R] N) (x : Fin l → M) :
    f ∘ pp_mat A x = pp_mat A (f ∘ x) := by
  ext i; simp [pp_mat,map_sum]

theorem pp_sub {M : Type u} [AddCommGroup M] [Module R M] {r l : ℕ}
    (A : Fin r → Fin l → R) (x y : Fin l → M) :
    pp_mat A (x-y) = pp_mat A x-pp_mat A y := by
  ext i; simp [pp_mat,smul_sub,Finset.sum_sub_distrib]

def pp_sat (φ : PP R) {M : Type u} [AddCommGroup M] [Module R M]
    (x : Fin φ.s → M) : Prop := ∃ y : Fin φ.l → M, pp_mat φ.H y = pp_mat φ.K x

def pp_strong (S : Set (PP R)) {M N : ModuleCat.{u} R} (f : M →ₗ[R] N) : Prop :=
  Function.Injective f ∧ ∀ φ ∈ S, ∀ x : Fin φ.s → M, pp_sat φ (f ∘ x) → pp_sat φ x

structure Point (R : Type v) [Ring R] (I : Type u) where
  M : ModuleCat.{u} R
  x : I → M

noncomputable abbrev pp_lin (P : Point R I) : (I →₀ R) →ₗ[R] P.M := Finsupp.linearCombination R P.x

def pp_U (P : Point R I) (φ : PP R) (d : Fin φ.r → I →₀ R) : Prop :=
  ∃ y : Fin φ.l → P.M, pp_mat φ.H y = pp_lin P ∘ d

def pp_W (P : Point R I) (φ : PP R) (d : Fin φ.r → I →₀ R) : Prop :=
  ∃ (y : Fin φ.l → P.M) (x : Fin φ.s → P.M), pp_mat φ.H y - pp_mat φ.K x = pp_lin P ∘ d

def pp_atom (S : Set (PP R)) (P Q : Point R I) : Prop :=
  ∃ (N : ModuleCat.{u} R) (f : P.M →ₗ[R] N) (g : Q.M →ₗ[R] N),
    pp_strong S f ∧ pp_strong S g ∧ ∀ i, f (P.x i) = g (Q.x i)

def pp_ker (P Q : Point R I) : Prop := ∀ d, pp_lin P d = 0 ↔ pp_lin Q d = 0

theorem pp_equal_linear {P Q : Point R I} {N : ModuleCat.{u} R} (f : P.M →ₗ[R] N)
    (g : Q.M →ₗ[R] N) (h : ∀ i, f (P.x i) = g (Q.x i)) :
    f.comp (pp_lin P) = g.comp (pp_lin Q) := by
  apply Finsupp.lhom_ext
  intro i r; simp [h]

theorem pp_dir {S : Set (PP R)} {P Q : Point R I} {N : ModuleCat.{u} R}
    {f : P.M →ₗ[R] N} {g : Q.M →ₗ[R] N} (hf : pp_strong S f)
    (h : ∀ i, f (P.x i) = g (Q.x i)) {φ : PP R} (hφ : φ ∈ S)
    {d : Fin φ.r → I →₀ R} (hu : pp_U Q φ d) (hw : pp_W P φ d) : pp_U P φ d := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,x,hv⟩ := hw
  have he (i : Fin φ.r) := LinearMap.congr_fun (pp_equal_linear f g h) (d i)
  have hsat : pp_sat φ (f ∘ x) := by
    refine ⟨f ∘ v - g ∘ u,?_⟩
    rw [pp_sub,← pp_map,← pp_map,← pp_map]
    ext i
    have hv' := congrFun hv i; have hu' := congrFun hu i
    simp only [Pi.sub_apply,Function.comp_apply,LinearMap.comp_apply] at *
    rw [hu',← he i,← hv',map_sub]; abel
  obtain ⟨w,hw⟩ := hf.2 φ hφ x hsat
  exact ⟨v-w,by rw [pp_sub,hw,hv]⟩

/-- 推挤空间：自由线性组合的两幅像之差生成商关系。 -/
noncomputable abbrev pp_rel (P Q : Point R I) : Submodule R (P.M × Q.M) :=
  LinearMap.range ((pp_lin P).prod (-pp_lin Q))
noncomputable abbrev pp_left (P Q : Point R I) : P.M →ₗ[R] (P.M × Q.M) ⧸ pp_rel P Q :=
  (pp_rel P Q).mkQ.comp (LinearMap.inl R P.M Q.M)
noncomputable abbrev pp_right (P Q : Point R I) : Q.M →ₗ[R] (P.M × Q.M) ⧸ pp_rel P Q :=
  (pp_rel P Q).mkQ.comp (LinearMap.inr R P.M Q.M)

theorem pp_left_inj {P Q : Point R I} (h : pp_ker P Q) : Function.Injective (pp_left P Q) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  ext x; simp only [LinearMap.mem_ker,Submodule.mem_bot]
  change Submodule.Quotient.mk (x,0) = 0 ↔ x=0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨d,hd⟩
    have h1 := congrArg Prod.fst hd; have h2 := congrArg Prod.snd hd
    change pp_lin P d = x at h1; change -pp_lin Q d = 0 at h2
    rw [neg_eq_zero] at h2
    rw [← h1,(h d).mpr h2]
  · rintro rfl; exact (pp_rel P Q).zero_mem

theorem pp_right_inj {P Q : Point R I} (h : pp_ker P Q) : Function.Injective (pp_right P Q) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  ext x; simp only [LinearMap.mem_ker,Submodule.mem_bot]
  change Submodule.Quotient.mk (0,x) = 0 ↔ x=0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨d,hd⟩
    have h1 := congrArg Prod.fst hd; have h2 := congrArg Prod.snd hd
    change pp_lin P d = 0 at h1; change -pp_lin Q d = x at h2
    rw [← h2,(h d).mp h1,neg_zero]
  · rintro rfl; exact (pp_rel P Q).zero_mem

theorem pp_agree (P Q : Point R I) (i : I) : pp_left P Q (P.x i) = pp_right P Q (Q.x i) := by
  change Submodule.Quotient.mk (P.x i,0) = Submodule.Quotient.mk (0,Q.x i)
  apply (Submodule.Quotient.eq' _).mpr
  exact ⟨Finsupp.single i (-1),by simp⟩

theorem pp_push_reflect {P Q : Point R I} {φ : PP R}
    (H : ∀ d, pp_U Q φ d → pp_W P φ d → pp_U P φ d)
    (x : Fin φ.s → P.M) (h : pp_sat φ (pp_left P Q ∘ x)) : pp_sat φ x := by
  obtain ⟨y,hy⟩ := h
  choose v hv using fun j => (pp_rel P Q).mkQ_surjective (y j)
  let b : Fin φ.l → P.M := Prod.fst ∘ v
  let c : Fin φ.l → Q.M := Prod.snd ∘ v
  have he (i : Fin φ.r) : (pp_mat φ.H b i-pp_mat φ.K x i,pp_mat φ.H c i) ∈ pp_rel P Q := by
    have hy' := congrFun hy i
    have h1 : (pp_rel P Q).mkQ (pp_mat φ.H v i) = pp_mat φ.H y i := by
      have HH := pp_map φ.H (pp_rel P Q).mkQ v
      rw [show (pp_rel P Q).mkQ ∘ v = y by exact funext hv] at HH
      exact congrFun HH i
    have h2 := congrFun (pp_map φ.K (pp_rel P Q).mkQ (LinearMap.inl R P.M Q.M ∘ x)) i
    have heq : (pp_rel P Q).mkQ (pp_mat φ.H v i) =
        (pp_rel P Q).mkQ (pp_mat φ.K (LinearMap.inl R P.M Q.M ∘ x) i) :=
      h1.trans (hy'.trans h2.symm)
    have HH := (Submodule.Quotient.eq' (pp_rel P Q)).mp heq.symm
    have H1 := congrFun (pp_map φ.H (LinearMap.fst R P.M Q.M) v) i
    have H2 := congrFun (pp_map φ.H (LinearMap.snd R P.M Q.M) v) i
    have K1 := congrFun (pp_map φ.K (LinearMap.fst R P.M Q.M) (LinearMap.inl R P.M Q.M ∘ x)) i
    have K2 := congrFun (pp_map φ.K (LinearMap.snd R P.M Q.M) (LinearMap.inl R P.M Q.M ∘ x)) i
    simp [Function.comp_def] at H1 H2 K1 K2
    convert HH using 1
    ext
    · simp [b,Function.comp_def]; rw [← H1,← K1]; abel
    · simp [c,Function.comp_def]; rw [← H2]; rw [K2]; simp [pp_mat]
  choose d hd using he
  have hp : pp_W P φ d := ⟨b,x,funext fun i => (congrArg Prod.fst (hd i)).symm⟩
  have hq : pp_U Q φ d := by
    refine ⟨(0:Fin φ.l → Q.M)-c,?_⟩
    rw [pp_sub]; ext i
    have H' := congrArg Prod.snd (hd i)
    simp [pp_mat] at H' ⊢
    exact (neg_eq_iff_eq_neg.mpr H'.symm)
  obtain ⟨w,hw⟩ := H d hq hp
  refine ⟨b-w,?_⟩
  rw [pp_sub,hw]
  ext i
  have hi := congrArg Prod.fst (hd i)
  change pp_lin P (d i) = pp_mat φ.H b i - pp_mat φ.K x i at hi
  change pp_mat φ.H b i - pp_lin P (d i) = pp_mat φ.K x i
  rw [hi]; abel

/-- 推挤嵌入的真实判据，公式集可任意。 -/
theorem pp_atom_iff {S : Set (PP R)} {P Q : Point R I} :
    pp_atom S P Q ↔ pp_ker P Q ∧ ∀ φ ∈ S, ∀ d,
      (pp_U Q φ d → pp_W P φ d → pp_U P φ d) ∧ (pp_U P φ d → pp_W Q φ d → pp_U Q φ d) := by
  constructor
  · rintro ⟨N,f,g,hf,hg,h⟩
    refine ⟨fun d => ?_,fun φ hφ d => ⟨pp_dir hf h hφ,pp_dir hg (fun i => (h i).symm) hφ⟩⟩
    have he := LinearMap.congr_fun (pp_equal_linear f g h) d
    change f (pp_lin P d) = g (pp_lin Q d) at he
    constructor <;> intro e
    · apply hg.1; rw [← he,e,map_zero,map_zero]
    · apply hf.1; rw [he,e,map_zero,map_zero]
  · rintro ⟨hk,H⟩
    -- 用交换两个坐标的线性同构把右嵌入归约为左嵌入。
    let σ : P.M × Q.M →ₗ[R] Q.M × P.M := (LinearEquiv.prodComm R P.M Q.M).toLinearMap
    have hσ : pp_rel P Q ≤ (pp_rel Q P).comap σ := by
      rintro a ⟨d,rfl⟩
      exact ⟨-d,by simp [σ]⟩
    let f := (pp_rel P Q).mapQ (pp_rel Q P) σ hσ
    have hf (a : Q.M) : f (pp_right P Q a) = pp_left Q P a := rfl
    refine ⟨ModuleCat.of R _,pp_left P Q,pp_right P Q,⟨pp_left_inj hk,fun φ hφ => pp_push_reflect (fun d => (H φ hφ d).1)⟩,
      ⟨pp_right_inj hk,?_⟩,pp_agree P Q⟩
    intro φ hφ x hx
    obtain ⟨y,hy⟩ := hx
    apply pp_push_reflect (fun d => (H φ hφ d).2) x
    refine ⟨f ∘ y,?_⟩
    rw [← pp_map,hy,pp_map]
    congr 1


abbrev pp_prod (P Q : Point R I) : Point R I := ⟨ModuleCat.of R (P.M × Q.M),fun i => (P.x i,Q.x i)⟩

theorem pp_lin_prod (P Q : Point R I) (d : I →₀ R) :
    pp_lin (pp_prod P Q) d = (pp_lin P d,pp_lin Q d) := by
  have h : pp_lin (pp_prod P Q) = (pp_lin P).prod (pp_lin Q) := by
    apply Finsupp.lhom_ext; intro i r; simp [pp_prod,pp_lin]
  rw [h]; rfl

theorem pp_U_prod (P Q : Point R I) (φ : PP R) (d : Fin φ.r → I →₀ R) :
    pp_U (pp_prod P Q) φ d ↔ pp_U P φ d ∧ pp_U Q φ d := by
  constructor
  · rintro ⟨y,h⟩
    refine ⟨⟨Prod.fst ∘ y,funext fun i => ?_⟩,⟨Prod.snd ∘ y,funext fun i => ?_⟩⟩
    · have H := congrArg Prod.fst (congrFun h i); change _ = (pp_lin (pp_prod P Q) (d i)).1 at H; rw [pp_lin_prod] at H; simpa [pp_mat,Function.comp_apply,Prod.fst_sum,Prod.snd_sum] using H
    · have H := congrArg Prod.snd (congrFun h i); change _ = (pp_lin (pp_prod P Q) (d i)).2 at H; rw [pp_lin_prod] at H; simpa [pp_mat,Function.comp_apply,Prod.fst_sum,Prod.snd_sum] using H
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    refine ⟨fun i => (y i,z i),funext fun i => ?_⟩
    apply Prod.ext
    · change _ = (pp_lin (pp_prod P Q) (d i)).1; rw [pp_lin_prod]; simpa [pp_mat,Prod.fst_sum,Function.comp_apply] using congrFun hy i
    · change _ = (pp_lin (pp_prod P Q) (d i)).2; rw [pp_lin_prod]; simpa [pp_mat,Prod.snd_sum,Function.comp_apply] using congrFun hz i

theorem pp_W_prod (P Q : Point R I) (φ : PP R) (d : Fin φ.r → I →₀ R) :
    pp_W (pp_prod P Q) φ d ↔ pp_W P φ d ∧ pp_W Q φ d := by
  constructor
  · rintro ⟨y,x,h⟩
    refine ⟨⟨Prod.fst ∘ y,Prod.fst ∘ x,funext fun i => ?_⟩,⟨Prod.snd ∘ y,Prod.snd ∘ x,funext fun i => ?_⟩⟩
    · have H := congrArg Prod.fst (congrFun h i); change _ = (pp_lin (pp_prod P Q) (d i)).1 at H; rw [pp_lin_prod] at H; simpa [pp_mat,Function.comp_apply,Prod.fst_sum,Prod.snd_sum] using H
    · have H := congrArg Prod.snd (congrFun h i); change _ = (pp_lin (pp_prod P Q) (d i)).2 at H; rw [pp_lin_prod] at H; simpa [pp_mat,Function.comp_apply,Prod.fst_sum,Prod.snd_sum] using H
  · rintro ⟨⟨y,x,hy⟩,⟨z,w,hz⟩⟩
    refine ⟨fun i => (y i,z i),fun i => (x i,w i),funext fun i => ?_⟩
    apply Prod.ext
    · change _ = (pp_lin (pp_prod P Q) (d i)).1; rw [pp_lin_prod]; simpa [pp_mat,Prod.fst_sum,Function.comp_apply] using congrFun hy i
    · change _ = (pp_lin (pp_prod P Q) (d i)).2; rw [pp_lin_prod]; simpa [pp_mat,Prod.snd_sum,Function.comp_apply] using congrFun hz i

theorem pp_atom_refl (S : Set (PP R)) (P : Point R I) : pp_atom S P P :=
  ⟨P.M,LinearMap.id,LinearMap.id,⟨fun _ _ h => h,fun _ _ _ h => h⟩,⟨fun _ _ h => h,fun _ _ _ h => h⟩,fun _ => rfl⟩

theorem pp_atom_symm {S : Set (PP R)} {P Q : Point R I} (h : pp_atom S P Q) : pp_atom S Q P := by
  obtain ⟨N,f,g,hf,hg,h⟩ := h; exact ⟨N,g,f,hg,hf,fun i => (h i).symm⟩

/-- 任意有限原子等价链可缩成两个原子步：中间模取链上模的乘积。 -/
theorem pp_two_step {S : Set (PP R)} {P Q : Point R I}
    (h : Relation.ReflTransGen (pp_atom S) P Q) :
    ∃ M, pp_atom S P M ∧ pp_atom S Q M ∧
      ∀ φ ∈ S, ∀ d, (pp_U M φ d → pp_U P φ d ∧ pp_U Q φ d) ∧
        (pp_W M φ d → pp_W P φ d ∧ pp_W Q φ d) := by
  induction h with
  | refl => exact ⟨P,pp_atom_refl S P,pp_atom_refl S P,fun _ _ _ => ⟨fun h => ⟨h,h⟩,fun h => ⟨h,h⟩⟩⟩
  | @tail B C _ h ih =>
    obtain ⟨M,hPM,hBM,hm⟩ := ih
    obtain ⟨kPM,hPM⟩ := pp_atom_iff.mp hPM
    obtain ⟨kBM,hBM⟩ := pp_atom_iff.mp hBM
    obtain ⟨kBC,hBC⟩ := pp_atom_iff.mp h
    have kMC (d : I →₀ R) := (kBM d).symm.trans (kBC d)
    have kPC (d : I →₀ R) := (kPM d).trans (kMC d)
    refine ⟨pp_prod M C,pp_atom_iff.mpr ⟨fun d => ?_,?_⟩,pp_atom_iff.mpr ⟨fun d => ?_,?_⟩,?_⟩
    · rw [pp_lin_prod]; rw [Prod.ext_iff]; change (_ ↔ pp_lin M d = 0 ∧ pp_lin C d = 0); rw [← kPM d,← kPC d,and_self]
    · intro φ hf d
      rw [pp_U_prod,pp_W_prod]
      exact ⟨fun hu _ => ((hm φ hf d).1 hu.1).1,fun hu hw =>
        let u := (hPM φ hf d).2 hu hw.1
        ⟨u,(hBC φ hf d).2 ((hm φ hf d).1 u).2 hw.2⟩⟩
    · rw [pp_lin_prod]; rw [Prod.ext_iff]; change (_ ↔ pp_lin M d = 0 ∧ pp_lin C d = 0); rw [kMC d,and_self]
    · intro φ hf d
      rw [pp_U_prod,pp_W_prod]
      exact ⟨fun hu _ => hu.2,fun hu hw => ⟨(hBM φ hf d).2
        ((hBC φ hf d).1 hu ((hm φ hf d).2 hw.1).2) hw.1,hu⟩⟩
    · intro φ hf d
      rw [pp_U_prod,pp_W_prod]
      exact ⟨fun hu => ⟨((hm φ hf d).1 hu.1).1,hu.2⟩,fun hw => ⟨((hm φ hf d).2 hw.1).1,hw.2⟩⟩

theorem pp_type_iff {S : Set (PP R)} {P Q : Point R I} :
    Relation.ReflTransGen (pp_atom S) P Q ↔ ∃ M, pp_atom S P M ∧ pp_atom S Q M := by
  constructor
  · intro h; obtain ⟨M,h1,h2,_⟩ := pp_two_step h; exact ⟨M,h1,h2⟩
  · rintro ⟨M,h1,h2⟩; exact (Relation.ReflTransGen.single h1).tail (pp_atom_symm h2)


section Reduced
variable {K : Type u} (F : Filter K) (M : K → ModuleCat.{u} R)

/-- 逐点乘积模商去滤子几乎处处为零的函数；取超滤子时即超积。 -/
def pp_null : Submodule R (∀ k, M k) where
  carrier := {x | ∀ᶠ k in F, x k=0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy; change (∀ᶠ k in F, x k=0) at hx; change (∀ᶠ k in F, y k=0) at hy
    change (∀ᶠ k in F, x k+y k=0); filter_upwards [hx,hy] with k ha hb; simp [ha,hb]
  smul_mem' := by
    intro r x hx; change (∀ᶠ k in F, x k=0) at hx
    change (∀ᶠ k in F, r • x k=0); filter_upwards [hx] with k h; simp [h]

abbrev pp_red := ModuleCat.of R ((∀ k, M k) ⧸ pp_null F M)

theorem pp_mk_eq (x y : ∀ k, M k) :
    (pp_null F M).mkQ x = (pp_null F M).mkQ y ↔ ∀ᶠ k in F, x k=y k := by
  change Submodule.Quotient.mk x = (Submodule.Quotient.mk y : (∀ k, M k) ⧸ pp_null F M) ↔ _
  rw [Submodule.Quotient.eq']
  change (∀ᶠ k in F, -x k+y k=0) ↔ _
  simp [neg_add_eq_zero]

theorem pp_mk_mat {r l : ℕ} (A : Fin r → Fin l → R) (x : Fin l → ∀ k, M k) :
    pp_mat A (fun j => (pp_null F M).mkQ (x j)) =
      fun i => (pp_null F M).mkQ (fun k => pp_mat A (fun j => x j k) i) := by
  ext i
  change pp_mat A ((pp_null F M).mkQ ∘ x) i = _
  rw [← congrFun (pp_map A (pp_null F M).mkQ x) i]
  exact congrArg (pp_null F M).mkQ (funext fun k => by simp [pp_mat,Finset.sum_apply])

/-- pp 公式的 Łoś 等价；有限合取与存在量词甚至不要求滤子极大。 -/
theorem pp_red_sat (φ : PP R) (x : Fin φ.s → ∀ k, M k) :
    pp_sat φ (fun j => (pp_null F M).mkQ (x j)) ↔
      ∀ᶠ k in F, pp_sat φ (fun j => x j k) := by
  constructor
  · rintro ⟨y,hy⟩
    choose v hv using fun j => (pp_null F M).mkQ_surjective (y j)
    rw [← funext hv,pp_mk_mat,pp_mk_mat] at hy
    have hh : ∀ᶠ k in F, ∀ i, pp_mat φ.H (fun j => v j k) i = pp_mat φ.K (fun j => x j k) i :=
      eventually_all.mpr fun i => (pp_mk_eq F M _ _).mp (congrFun hy i)
    filter_upwards [hh] with k hk
    exact ⟨fun j => v j k,funext hk⟩
  · intro hx
    classical
    have H (k : K) : ∃ y : Fin φ.l → M k,
        pp_sat φ (fun j => x j k) → pp_mat φ.H y = pp_mat φ.K (fun j => x j k) := by
      by_cases h : pp_sat φ (fun j => x j k)
      · obtain ⟨y,hy⟩ := h; exact ⟨y,fun _ => hy⟩
      · exact ⟨0,fun e => (h e).elim⟩
    choose y hy using H
    refine ⟨fun j => (pp_null F M).mkQ (fun k => y k j),?_⟩
    rw [pp_mk_mat,pp_mk_mat]
    ext i
    apply (pp_mk_eq F M _ _).mpr
    filter_upwards [hx] with k hk
    exact congrFun (hy k hk) i

variable {N : K → ModuleCat.{u} R}

abbrev pp_pi (f : ∀ k, M k →ₗ[R] N k) : (∀ k, M k) →ₗ[R] (∀ k, N k) where
  toFun x k := f k (x k)
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp

theorem pp_pi_null (f : ∀ k, M k →ₗ[R] N k) : pp_null F M ≤ (pp_null F N).comap (pp_pi M f) := by
  intro x hx
  change (∀ᶠ k in F, x k=0) at hx
  change (∀ᶠ k in F, f k (x k)=0)
  filter_upwards [hx] with k hk; simp [hk]

abbrev pp_qmap (f : ∀ k, M k →ₗ[R] N k) : pp_red F M →ₗ[R] pp_red F N :=
  (pp_null F M).mapQ (pp_null F N) (pp_pi M f) (pp_pi_null F M f)

theorem pp_qstrong {S : Set (PP R)} (f : ∀ k, M k →ₗ[R] N k) (hf : ∀ k, pp_strong S (f k)) :
    pp_strong S (pp_qmap F M f) := by
  refine ⟨?_,?_⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := (pp_null F M).mkQ_surjective a
    obtain ⟨y,rfl⟩ := (pp_null F M).mkQ_surjective b
    apply (pp_mk_eq F M x y).mpr
    have hh := (pp_mk_eq F N _ _).mp h
    filter_upwards [hh] with k hk
    exact (hf k).1 hk
  · intro φ hφ x hx
    choose a ha using fun j => (pp_null F M).mkQ_surjective (x j)
    rw [← funext ha] at hx ⊢
    change pp_sat φ (fun j => (pp_null F N).mkQ (fun k => f k (a j k))) at hx
    rw [pp_red_sat] at hx ⊢
    filter_upwards [hx] with k hk
    exact (hf k).2 φ hφ _ hk

abbrev pp_diag (B : ModuleCat.{u} R) : B →ₗ[R] pp_red F (fun _ => B) :=
  (pp_null F (fun _ => B)).mkQ.comp (LinearMap.pi fun _ => LinearMap.id)

theorem pp_diag_strong [F.NeBot] (B : ModuleCat.{u} R) (S : Set (PP R)) :
    pp_strong S (pp_diag F B) := by
  refine ⟨fun x y h => eventually_const.mp ((pp_mk_eq F (fun _ => B) (fun _ => x) (fun _ => y)).mp h),?_⟩
  intro φ hφ x h
  exact eventually_const.mp ((pp_red_sat F (fun _ => B) φ (fun j _ => x j)).mp h)

end Reduced

theorem pp_strong_comp {S : Set (PP R)} {A B C : ModuleCat.{u} R}
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : pp_strong S f) (hg : pp_strong S g) :
    pp_strong S (g.comp f) :=
  ⟨hg.1.comp hf.1,fun φ hφ x h => hf.2 φ hφ x (hg.2 φ hφ (f ∘ x) h)⟩

def pp_restrict (P : Point R I) (s : Finset I) : Point R (↑s : Type u) := ⟨P.M,fun i => P.x i⟩

/-- 有限参数和坐标上的 Galois 类型相等蕴含完整类型相等。
    对每个有限集合选两步链，用扩张有限锥滤子的超滤子统一所有标记。 -/
theorem pp_finite_tame {S : Set (PP R)} {P Q : Point R I}
    (h : ∀ s : Finset I, Relation.ReflTransGen (pp_atom S) (pp_restrict P s) (pp_restrict Q s)) :
    Relation.ReflTransGen (pp_atom S) P Q := by
  classical
  choose M hM using fun s => pp_type_iff.mp (h s)
  choose A f g hf hg ha using fun s => (hM s).1
  choose B u v hu hv hb using fun s => (hM s).2
  let U : Ultrafilter (Finset I) := Ultrafilter.of atTop
  let F : Filter (Finset I) := U
  have hF : F ≤ atTop := Ultrafilter.of_le _
  let : F.NeBot := U.neBot
  let m : Finset I → ModuleCat.{u} R := fun s => (M s).M
  let X : Point R I := ⟨pp_red F m,fun i => (pp_null F m).mkQ
    (fun s => if hi : i ∈ s then (M s).x ⟨i,hi⟩ else 0)⟩
  have hc (i : I) : ∀ᶠ s in F, i ∈ s := hF ((eventually_ge_atTop ({i}:Finset I)).mono fun _ h => h (by simp))
  apply pp_type_iff.mpr
  refine ⟨X,⟨pp_red F A,(pp_qmap F (fun _ => P.M) f).comp (pp_diag F P.M),
    pp_qmap F m g, pp_strong_comp (pp_diag_strong F P.M S) (pp_qstrong F _ f hf),
    pp_qstrong F m g hg,fun i => ?_⟩,
    ⟨pp_red F B,(pp_qmap F (fun _ => Q.M) u).comp (pp_diag F Q.M),
    pp_qmap F m v,pp_strong_comp (pp_diag_strong F Q.M S) (pp_qstrong F _ u hu),
    pp_qstrong F m v hv,fun i => ?_⟩⟩
  · apply (pp_mk_eq F A _ _).mpr
    filter_upwards [hc i] with s hs
    change f s (P.x i) = g s (if hi : i ∈ s then (M s).x ⟨i,hi⟩ else 0)
    rw [dite_eq_left hs]; exact ha s ⟨i,hs⟩
  · apply (pp_mk_eq F B _ _).mpr
    filter_upwards [hc i] with s hs
    change u s (Q.x i) = v s (if hi : i ∈ s then (M s).x ⟨i,hi⟩ else 0)
    rw [dite_eq_left hs]; exact hb s ⟨i,hs⟩


theorem pp_sat_map {M N : ModuleCat.{u} R} (f : M →ₗ[R] N) (φ : PP R)
    {x : Fin φ.s → M} (h : pp_sat φ x) : pp_sat φ (f ∘ x) := by
  obtain ⟨y,hy⟩ := h
  exact ⟨f ∘ y,by rw [← pp_map,hy,pp_map]⟩


theorem pp_type_restrict {S : Set (PP R)} {P Q : Point R I}
    (h : Relation.ReflTransGen (pp_atom S) P Q) (s : Finset I) :
    Relation.ReflTransGen (pp_atom S) (pp_restrict P s) (pp_restrict Q s) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨N,f,g,hf,hg,H⟩ := h
    exact ih.tail ⟨N,f,g,hf,hg,fun i => H i⟩

theorem pp_finite_tame_iff {S : Set (PP R)} {P Q : Point R I} :
    Relation.ReflTransGen (pp_atom S) P Q ↔
      ∀ s : Finset I, Relation.ReflTransGen (pp_atom S) (pp_restrict P s) (pp_restrict Q s) :=
  ⟨pp_type_restrict,pp_finite_tame⟩

/-- 参数 X 与元组坐标 J 分开编码，等价于合并标签的有限温和性。 -/
theorem pp_tame_parameters {X J : Type u} {S : Set (PP R)} {P Q : Point R (X ⊕ J)}
    (h : ∀ (s : Finset X) (t : Finset J),
      Relation.ReflTransGen (pp_atom S) (pp_restrict P (s.disjSum t)) (pp_restrict Q (s.disjSum t))) :
    Relation.ReflTransGen (pp_atom S) P Q := by
  apply pp_finite_tame
  intro s
  exact Eq.mp (congrArg (fun t : Finset (X ⊕ J) => Relation.ReflTransGen (pp_atom S) (pp_restrict P t) (pp_restrict Q t)) (Finset.toLeft_disjSum_toRight)) (h s.toLeft s.toRight)

end PPModule
