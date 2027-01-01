module

public import PPModule
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Tactic

@[expose] public section
open PPModule
open scoped BigOperators
namespace DivisibilityInstability
universe u

/-- 非纯 AEC 的强嵌入，仅要求无限阶元素的整除性反映。 -/
def di_inf {M : Type u} [AddCommGroup M] (x : M) : Prop :=
  ∀ n : ℕ, 0<n → n • x ≠ 0

def di_div {M : Type u} [AddCommGroup M] (n : ℕ) (x : M) : Prop :=
  ∃ y : M, n • y = x

def di_strong {M N : ModuleCat.{u} ℤ} (f : M →ₗ[ℤ] N) : Prop :=
  Function.Injective f ∧ ∀ x : M, di_inf x → ∀ n : ℕ, 0<n → di_div n (f x) → di_div n x

def di_atom {I : Type u} (P Q : Point ℤ I) : Prop :=
  ∃ (N : ModuleCat.{u} ℤ) (f : P.M →ₗ[ℤ] N) (g : Q.M →ₗ[ℤ] N),
    di_strong f ∧ di_strong g ∧ ∀ i, f (P.x i) = g (Q.x i)

abbrev di_type {I : Type u} := Relation.ReflTransGen (@di_atom I)

theorem di_inf_map {M N : ModuleCat.{u} ℤ} {f : M →ₗ[ℤ] N} (hf : Function.Injective f) (x : M) :
    di_inf (f x) ↔ di_inf x := by
  constructor <;> intro H n hn h
  · apply H n hn; rw [← map_nsmul,h,map_zero]
  · apply H n hn; apply hf; rw [map_nsmul,h,map_zero]

theorem di_div_map {M N : ModuleCat.{u} ℤ} (f : M →ₗ[ℤ] N) {n : ℕ} {x : M}
    (h : di_div n x) : di_div n (f x) := by obtain ⟨y,hy⟩ := h; exact ⟨f y,by rw [← map_nsmul,hy]⟩

/-- 无限阶标记的整除型沿每个真实强合并保持。 -/
theorem di_atom_profile {I : Type u} {P Q : Point ℤ I} (h : di_atom P Q) (d : I →₀ ℤ) (n : ℕ) (hn : 0<n) :
    (di_inf (pp_lin P d) ↔ di_inf (pp_lin Q d)) ∧
    (di_inf (pp_lin P d) → (di_div n (pp_lin P d) ↔ di_div n (pp_lin Q d))) := by
  obtain ⟨N,f,g,hf,hg,H⟩ := h
  have E := LinearMap.congr_fun (pp_equal_linear f g H) d
  change f (pp_lin P d) = g (pp_lin Q d) at E
  have Hinf : di_inf (pp_lin P d) ↔ di_inf (pp_lin Q d) := by
    rw [← di_inf_map hf.1, E, di_inf_map hg.1]
  refine ⟨Hinf,fun hi => ⟨fun hp => ?_,fun hq => ?_⟩⟩
  · apply hg.2 _ (Hinf.mp hi) n hn; rw [← E]; exact di_div_map f hp
  · apply hf.2 _ hi n hn; rw [E]; exact di_div_map g hq

theorem di_type_profile {I : Type u} {P Q : Point ℤ I} (h : di_type P Q) (d : I →₀ ℤ) (n : ℕ) (hn : 0<n) :
    (di_inf (pp_lin P d) ↔ di_inf (pp_lin Q d)) ∧
    (di_inf (pp_lin P d) → (di_div n (pp_lin P d) ↔ di_div n (pp_lin Q d))) := by
  induction h with
  | refl => exact ⟨Iff.rfl,fun _ => Iff.rfl⟩
  | tail _ h ih =>
    have H := di_atom_profile h d n hn
    exact ⟨ih.1.trans H.1,fun hi => (ih.2 hi).trans (H.2 (ih.1.mp hi))⟩

variable {I : Type u}
abbrev Base (I : Type u) := I →₀ ZMod 2
abbrev Free (s : Set I) := Base I × (ℤ × (s →₀ ℤ))

/-- p=2 的原纸稿呈示：2y_i - t - a_i，每个 i∈s 有独立的整数坐标。 -/
noncomputable abbrev di_relator (s : Set I) (i : s) : Free s :=
  (-Finsupp.single i.val 1,(-1, (2:ℤ) • Finsupp.single i 1))
noncomputable abbrev di_relmap (s : Set I) : (s →₀ ℤ) →ₗ[ℤ] Free s :=
  Finsupp.linearCombination ℤ (di_relator s)
noncomputable abbrev di_rel (s : Set I) : Submodule ℤ (Free s) := LinearMap.range (di_relmap s)
noncomputable abbrev di_B (s : Set I) := ModuleCat.of ℤ (Free s ⧸ di_rel s)
noncomputable abbrev di_A (s : Set I) : Base I →ₗ[ℤ] di_B s :=
  (di_rel s).mkQ.comp (LinearMap.inl ℤ (Base I) (ℤ × (s →₀ ℤ)))
noncomputable abbrev di_t (s : Set I) : di_B s := (di_rel s).mkQ (0,(1,0))

theorem di_relmap_y (s : Set I) (d : s →₀ ℤ) : (di_relmap s d).2.2 = (2:ℤ) • d := by
  let pr : Free s →ₗ[ℤ] (s →₀ ℤ) :=
    (LinearMap.snd ℤ ℤ (s →₀ ℤ)).comp (LinearMap.snd ℤ (Base I) (ℤ × (s →₀ ℤ)))
  have E : pr.comp (di_relmap s) = (2:ℤ) • LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i r; simp [di_relmap,di_relator,pr,mul_comm r (2:ℤ)]
  exact LinearMap.congr_fun E d

/-- 底模嵌入真实单射，不能靠给商空间额外假设。 -/
theorem di_A_injective (s : Set I) : Function.Injective (di_A s) := by
  apply LinearMap.ker_eq_bot.mp
  ext a; simp only [LinearMap.mem_ker,Submodule.mem_bot]
  change Submodule.Quotient.mk (a,(0,0)) = (0 : di_B s) ↔ a=0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨d,hd⟩
    have H := congrArg (fun v : Free s => v.2.2) hd
    rw [di_relmap_y] at H
    have hd0 : d=0 := by
      ext i; have H' := congrArg (fun w : s →₀ ℤ => w i) H
      change (2 • d) i = 0 at H'; simp [Finsupp.smul_apply] at H'; omega
    have H' := congrArg Prod.fst hd
    simpa [hd0] using H'.symm
  · rintro rfl; exact (di_rel s).zero_mem

theorem di_A_strong (s : Set I) : di_strong (M := ModuleCat.of ℤ (Base I)) (di_A s) := by
  refine ⟨di_A_injective s,?_⟩
  intro x hx
  exfalso
  apply hx 2 (by decide)
  ext i
  change (2 • x) i=0
  simp [Finsupp.smul_apply]
  have : (2:ZMod 2)=0 := by decide
  exact Or.inl this

/-- 到整数的同态：t 映到 2，y_i 映到 1，A 映到 0。 -/
noncomputable abbrev di_rank_free (s : Set I) : Free s →ₗ[ℤ] ℤ :=
  (((2:ℤ) • LinearMap.id).coprod (Finsupp.linearCombination ℤ (fun _ : s => (1:ℤ)))).comp
    (LinearMap.snd ℤ (Base I) (ℤ × (s →₀ ℤ)))

theorem di_rank_zero (s : Set I) : di_rel s ≤ LinearMap.ker (di_rank_free s) := by
  have H : (di_rank_free s).comp (di_relmap s)=0 := by
    apply Finsupp.lhom_ext; intro i r; simp [di_relmap,di_rank_free,di_relator]; ring
  rintro _ ⟨d,rfl⟩
  exact LinearMap.congr_fun H d

noncomputable abbrev di_rank (s : Set I) : di_B s →ₗ[ℤ] ℤ := (di_rel s).liftQ (di_rank_free s) (di_rank_zero s)

theorem di_t_inf (s : Set I) (a : Base I) : di_inf (di_t s + di_A s a) := by
  intro n hn h
  have H := congrArg (di_rank s) h
  rw [map_nsmul,map_zero,map_add] at H
  have ht : di_rank s (di_t s)=2 := by simp [di_rank,di_t,di_rank_free]
  have ha : di_rank s (di_A s a)=0 := by simp [di_rank,di_A,di_rank_free]
  rw [ht,ha,add_zero] at H
  simp at H
  omega

theorem di_member_div (s : Set I) (i : I) (hi : i ∈ s) :
    di_div 2 (di_t s + di_A s (Finsupp.single i 1)) := by
  refine ⟨(di_rel s).mkQ (0,(0,Finsupp.single ⟨i,hi⟩ 1)),?_⟩
  rw [← map_nsmul]
  change (di_rel s).mkQ _ = (di_rel s).mkQ (0,(1,0)) + (di_rel s).mkQ (Finsupp.single i 1,(0,0))
  rw [← map_add]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  apply (Submodule.Quotient.eq' _).mpr
  refine ⟨Finsupp.single ⟨i,hi⟩ (-1),?_⟩
  simp [di_relmap,di_relator]

noncomputable abbrev di_eval_free (s : Set I) (i : I) : Free s →ₗ[ℤ] ZMod 2 :=
  (Finsupp.lapply i).comp (LinearMap.fst ℤ (Base I) (ℤ × (s →₀ ℤ)))

theorem di_eval_zero (s : Set I) (i : I) (hi : i ∉ s) : di_rel s ≤ LinearMap.ker (di_eval_free s i) := by
  classical
  have H : (di_eval_free s i).comp (di_relmap s)=0 := by
    apply Finsupp.lhom_ext
    intro j r
    have hj : j.val≠i := fun h => hi (h ▸ j.property)
    simp [di_relmap,di_relator,di_eval_free,Finsupp.single_eq_of_ne hj.symm]
  rintro _ ⟨d,rfl⟩
  exact LinearMap.congr_fun H d

theorem di_nonmember_ndiv (s : Set I) (i : I) (hi : i ∉ s) :
    ¬di_div 2 (di_t s + di_A s (Finsupp.single i 1)) := by
  rintro ⟨y,hy⟩
  let f := (di_rel s).liftQ (di_eval_free s i) (di_eval_zero s i hi)
  have H := congrArg f hy
  rw [map_nsmul,map_add] at H
  have ht : f (di_t s)=0 := by simp [f,di_t,di_eval_free]
  have ha : f (di_A s (Finsupp.single i 1))=1 := by simp [f,di_A,di_eval_free]
  rw [ht,ha,zero_add] at H
  have H' : (2:ℕ) • f y=0 := by rw [nsmul_eq_mul,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul]
  exact zero_ne_one (H'.symm.trans H)

noncomputable abbrev di_point (s : Set I) : Point ℤ (Base I ⊕ Unit) :=
  ⟨di_B s,Sum.elim (di_A s) (fun _ => di_t s)⟩

theorem di_marker (s : Set I) (i : I) :
    pp_lin (di_point s) (Finsupp.single (Sum.inr ()) 1 + Finsupp.single (Sum.inl (Finsupp.single i 1)) 1) =
      di_t s + di_A s (Finsupp.single i 1) := by simp [pp_lin,di_point]

/-- 每个子集给出一个真正的强扩张上的 1-类型，且任意两个子集可区分。 -/
theorem di_distinct_types (s t : Set I) (h : di_type (di_point s) (di_point t)) : s=t := by
  ext i
  let d : (Base I ⊕ Unit) →₀ ℤ :=
    Finsupp.single (Sum.inr ()) 1 + Finsupp.single (Sum.inl (Finsupp.single i 1)) 1
  have H := di_type_profile h d 2 (by decide)
  change (_ ↔ _) ∧ (_ → (_ ↔ _)) at H
  dsimp [d] at H
  rw [di_marker,di_marker] at H
  have E := H.2 (di_t_inf s _)
  constructor
  · intro hi; by_contra ht; exact di_nonmember_ndiv t i ht (E.mp (di_member_div s i hi))
  · intro hi; by_contra hs; exact di_nonmember_ndiv s i hs (E.mpr (di_member_div t i hi))


theorem di_type_symm {P Q : Point ℤ I} (h : di_type P Q) : di_type Q P := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨N,f,g,hf,hg,H⟩ := h
    exact (Relation.ReflTransGen.single ⟨N,g,f,hg,hf,fun i => (H i).symm⟩).trans ih

theorem di_type_ker {P Q : Point ℤ I} (h : di_type P Q) : pp_ker P Q := by
  induction h with
  | refl => exact fun _ => Iff.rfl
  | tail _ h ih =>
    obtain ⟨N,f,g,hf,hg,H⟩ := h
    intro d
    have E := LinearMap.congr_fun (pp_equal_linear f g H) d
    change f (pp_lin _ d) = g (pp_lin _ d) at E
    rw [ih d]
    constructor <;> intro e
    · apply hg.1; rw [← E,e,map_zero,map_zero]
    · apply hf.1; rw [E,e,map_zero,map_zero]

theorem di_ker_inf {P Q : Point ℤ I} (h : pp_ker P Q) (d : I →₀ ℤ) :
    di_inf (pp_lin P d) ↔ di_inf (pp_lin Q d) := by
  unfold di_inf
  simp only [← map_nsmul]
  exact forall_congr' fun n => imp_congr_right fun _ => not_congr (h (n•d))

theorem di_div_translate {M : Type u} [AddCommGroup M] (n : ℕ) (x z : M) :
    di_div n (x+n•z) ↔ di_div n x := by
  constructor
  · rintro ⟨y,hy⟩; exact ⟨y-z,by rw [nsmul_sub,hy,add_sub_cancel_right]⟩
  · rintro ⟨y,hy⟩; exact ⟨y+z,by rw [nsmul_add,hy]⟩

theorem di_inf_translate {M : Type u} [AddCommGroup M] {x z : M} (hx : ¬di_inf x)
    (hz : di_inf z) {n : ℕ} (hn : 0<n) : di_inf (x+n•z) := by
  unfold di_inf at hx
  push Not at hx
  obtain ⟨m,hm,hx⟩ := hx
  intro k hk h
  apply hz (m*k*n) (by positivity)
  have hx' : (m*k) • x=0 := by rw [mul_comm,← smul_smul,hx,smul_zero]
  rw [nsmul_add,smul_smul] at h
  have H := congrArg (fun v : M => (m:ℕ) • v) h
  rw [nsmul_zero,nsmul_add,smul_smul,smul_smul,hx',zero_add,← Nat.mul_assoc] at H
  exact H

/-- 公式族 ny=x；借用上批已经证明的实际推挤判据。 -/
abbrev di_formula (n : ℕ) : PP ℤ := ⟨1,1,1,fun _ _ => n,fun _ _ => 1⟩

theorem di_formula_sat {M : Type u} [AddCommGroup M] [hM : Module ℤ M] (n : ℕ) (x : Fin (di_formula n).s → M) :
    pp_sat (di_formula n) x ↔ di_div n (x 0) := by
  constructor
  · rintro ⟨y,h⟩
    have H := congrFun h 0
    simp only [pp_mat,Fin.sum_univ_one] at H
    change hM.smul (n:ℤ) (y 0) = hM.smul 1 (x 0) at H
    rw [int_smul_eq_zsmul hM,int_smul_eq_zsmul hM,natCast_zsmul,one_zsmul] at H
    exact ⟨y 0,H⟩
  · rintro ⟨y,hy⟩
    refine ⟨fun _ => y,?_⟩
    ext i; have E : i=0 := Subsingleton.elim _ _; subst i
    simp only [pp_mat,Fin.sum_univ_one]
    change hM.smul (n:ℤ) y = hM.smul 1 (x 0)
    rw [int_smul_eq_zsmul hM,int_smul_eq_zsmul hM,natCast_zsmul,one_zsmul]
    exact hy

theorem di_formula_U (P : Point ℤ I) (n : ℕ) (d : Fin (di_formula n).r → I →₀ ℤ) :
    pp_U P (di_formula n) d ↔ di_div n (pp_lin P (d 0)) := by
  have h : pp_U P (di_formula n) d ↔ pp_sat (di_formula n) (pp_lin P ∘ d) := by
    have E : pp_mat (di_formula n).K (pp_lin P ∘ d) = pp_lin P ∘ d := by
      ext i; fin_cases i; simp only [pp_mat,Fin.sum_univ_one,Function.comp_apply]; exact (int_smul_eq_zsmul P.M.isModule 1 _).trans (one_zsmul _)
    rw [pp_U,pp_sat,E]
  exact h.trans (di_formula_sat n _)

theorem di_equal_div_atom {P Q : Point ℤ I} (hk : pp_ker P Q)
    (h : ∀ n > 0, ∀ d, di_div n (pp_lin P d) ↔ di_div n (pp_lin Q d)) : di_atom P Q := by
  let S : Set (PP ℤ) := di_formula '' {n : ℕ | 0<n}
  have H : pp_atom S P Q := pp_atom_iff.mpr ⟨hk,by
    intro φ hφ d; obtain ⟨n,hn,rfl⟩ := hφ
    rw [di_formula_U,di_formula_U]
    exact ⟨fun hu _ => (h n hn _).mpr hu,fun hu _ => (h n hn _).mp hu⟩⟩
  obtain ⟨N,f,g,hf,hg,H⟩ := H
  have hs {M : ModuleCat.{u} ℤ} (f : M →ₗ[ℤ] N) (hf : pp_strong S f) : di_strong f := by
    refine ⟨hf.1,fun x _ n hn hd => ?_⟩
    have H := hf.2 (di_formula n) (Set.mem_image_of_mem _ hn) (fun _ => x)
      ((di_formula_sat n _).mpr hd)
    exact (di_formula_sat n _).mp H
  exact ⟨N,f,g,hs f hf,hs g hg,H⟩

/-- 全部标记生成的子模。若所有线性组合均为有限阶，包含映射自动强。 -/
noncomputable abbrev di_span (P : Point ℤ I) : Point ℤ I :=
  ⟨ModuleCat.of ℤ (LinearMap.range (pp_lin P)),fun i => ⟨P.x i,Finsupp.single i 1,by rw [pp_lin,Finsupp.linearCombination_single]; exact (int_smul_eq_zsmul P.M.isModule 1 _).trans (one_zsmul _)⟩⟩

abbrev di_span_incl (P : Point ℤ I) : (di_span P).M →ₗ[ℤ] P.M where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' r x := by
    change ((di_span P).M.isModule.smul r x).val = P.M.isModule.smul r x.val
    rw [int_smul_eq_zsmul (di_span P).M.isModule,int_smul_eq_zsmul P.M.isModule]
    rfl

theorem di_span_lin (P : Point ℤ I) (d : I →₀ ℤ) :
    (pp_lin (di_span P) d).val = pp_lin P d := by
  have H : (di_span_incl P).comp (pp_lin (di_span P)) = pp_lin P := by
    apply Finsupp.lhom_ext; intro i r; simp [pp_lin,di_span,di_span_incl]; exact (int_smul_eq_zsmul P.M.isModule r (P.x i)).symm
  exact LinearMap.congr_fun H d

theorem di_span_torsion (P : Point ℤ I) (hP : ∀ d, ¬di_inf (pp_lin P d)) :
    ∀ x : (di_span P).M, ¬di_inf x := by
  intro x he
  obtain ⟨d,hd⟩ := x.property
  apply hP d
  intro n hn H
  apply he n hn
  apply Subtype.ext
  change n • x.val = 0
  rw [← hd,H]

theorem di_torsion_domain {M N : ModuleCat.{u} ℤ} (f : M →ₗ[ℤ] N) (hf : Function.Injective f)
    (h : ∀ x : M, ¬di_inf x) : di_strong f := ⟨hf,fun x hx => (h x hx).elim⟩

theorem di_torsion_type {P Q : Point ℤ I} (hk : pp_ker P Q)
    (hP : ∀ d, ¬di_inf (pp_lin P d)) (hQ : ∀ d, ¬di_inf (pp_lin Q d)) : di_type P Q := by
  have H (A : Point ℤ I) (hA : ∀ d, ¬di_inf (pp_lin A d)) : di_atom (di_span A) A :=
    ⟨A.M,di_span_incl A,LinearMap.id,
      di_torsion_domain _ (fun _ _ h => Subtype.ext h) (di_span_torsion A hA),⟨fun _ _ h => h,fun _ _ _ _ h => h⟩,fun _ => rfl⟩
  have hPQ : pp_atom (∅ : Set (PP ℤ)) (di_span P) (di_span Q) := pp_atom_iff.mpr ⟨by
    intro d; rw [← Subtype.val_inj,← Subtype.val_inj,di_span_lin,di_span_lin]; exact hk d,by simp⟩
  obtain ⟨N,f,g,hf,hg,h⟩ := hPQ
  have E : di_atom (di_span P) (di_span Q) :=
    ⟨N,f,g,di_torsion_domain f hf.1 (di_span_torsion P hP),di_torsion_domain g hg.1 (di_span_torsion Q hQ),h⟩
  exact ((di_type_symm (Relation.ReflTransGen.single (H P hP))).tail E).tail (H Q hQ)

/-- 类型的编码只使用标记线性方程及无限阶元素的整除型；不引入环境模型大小假设。 -/
def di_code (P : Point ℤ I) : Set ((I →₀ ℤ) ⊕ (ℕ × (I →₀ ℤ))) :=
  {v | match v with
    | .inl d => pp_lin P d=0
    | .inr (n,d) => 0<n ∧ di_inf (pp_lin P d) ∧ di_div n (pp_lin P d)}

theorem di_code_iff {P Q : Point ℤ I} : di_type P Q ↔ di_code P = di_code Q := by
  constructor
  · intro h
    ext (d|⟨n,d⟩)
    · exact di_type_ker h d
    · change (0<n ∧ di_inf (pp_lin P d) ∧ di_div n (pp_lin P d)) ↔ _
      by_cases hn : 0<n
      · have H := di_type_profile h d n hn
        exact ⟨fun ⟨_,hi,hd⟩ => ⟨hn,H.1.mp hi,(H.2 hi).mp hd⟩,
          fun ⟨_,hi,hd⟩ => ⟨hn,H.1.mpr hi,(H.2 (H.1.mpr hi)).mpr hd⟩⟩
      · simp [di_code,hn]
  · intro he
    have hk : pp_ker P Q := fun d => Set.ext_iff.mp he (Sum.inl d)
    have hi (d : I →₀ ℤ) := di_ker_inf hk d
    by_cases ht : ∃ d, di_inf (pp_lin P d)
    · obtain ⟨e,he'⟩ := ht
      apply Relation.ReflTransGen.single
      apply di_equal_div_atom hk
      intro n hn d
      have H (d : I →₀ ℤ) (hp : di_inf (pp_lin P d)) :
          di_div n (pp_lin P d) ↔ di_div n (pp_lin Q d) := by
        have E := Set.ext_iff.mp he (Sum.inr (n,d))
        change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) at E
        simpa [hn,hp,(hi d).mp hp] using E
      by_cases hd : di_inf (pp_lin P d)
      · exact H d hd
      · have HH := H (d+n•e) (by rw [map_add,map_nsmul]; exact di_inf_translate hd he' hn)
        simp only [map_add,map_nsmul,di_div_translate] at HH
        exact HH
    · have hP : ∀ d, ¬di_inf (pp_lin P d) := fun d hd => ht ⟨d,hd⟩
      exact di_torsion_type hk hP (fun d hd => hP d ((hi d).mpr hd))


/-- 固定底模的真正强扩张及其一个标记元素。 -/
structure Over (A : ModuleCat.{u} ℤ) where
  M : ModuleCat.{u} ℤ
  f : A →ₗ[ℤ] M
  strong : di_strong f
  b : M

def di_over_point {A : ModuleCat.{u} ℤ} (B : Over A) : Point ℤ (A ⊕ Unit) :=
  ⟨B.M,Sum.elim B.f (fun _ => B.b)⟩

def di_setoid (A : ModuleCat.{u} ℤ) : Setoid (Over A) where
  r B C := di_type (di_over_point B) (di_over_point C)
  iseqv := ⟨fun _ => .refl,fun h => di_type_symm h,fun h k => h.trans k⟩

abbrev di_types (A : ModuleCat.{u} ℤ) := Quotient (di_setoid A)

def di_qcode (A : ModuleCat.{u} ℤ) : di_types A → Set (((A ⊕ Unit) →₀ ℤ) ⊕ (ℕ × ((A ⊕ Unit) →₀ ℤ))) :=
  Quotient.lift (fun B => di_code (di_over_point B)) (fun _ _ h => di_code_iff.mp h)

theorem di_qcode_inj (A : ModuleCat.{u} ℤ) : Function.Injective (di_qcode A) := by
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | _ B C =>
    intro h
    exact Quotient.sound (di_code_iff.mpr h)

open Cardinal

theorem di_code_card (A : ModuleCat.{u} ℤ) [Infinite A] :
    #((Set (((A ⊕ Unit) →₀ ℤ) ⊕ (ℕ × ((A ⊕ Unit) →₀ ℤ))))) = 2 ^ #A := by
  have hA : ℵ₀ ≤ #A := aleph0_le_mk A
  have h1 : #(A ⊕ Unit) = #A := by simp [mk_sum,add_one_eq hA]
  have h2 : #((A ⊕ Unit) →₀ ℤ) = #A := by
    rw [mk_finsupp_lift_of_infinite,h1,mk_int]
    simp
  rw [mk_set,mk_sum,mk_prod,h2]
  simp [aleph0_mul_eq hA,add_eq_left hA le_rfl]

/-- 任意无限底模的全局 1-类型数至多 2^|A|。 -/
theorem di_upper (A : ModuleCat.{u} ℤ) [Infinite A] :
    #(di_types A) ≤ lift.{u+1} (2 ^ #A) := by
  have H := lift_mk_le_lift_mk_of_injective (di_qcode_inj A)
  rw [lift_id'.{u,u+1},di_code_card A] at H
  exact H

noncomputable abbrev di_family (s : Set I) : di_types (ModuleCat.of ℤ (Base I)) :=
  Quotient.mk _ ⟨di_B s,di_A s,di_A_strong s,di_t s⟩

theorem di_family_inj : Function.Injective (di_family (I := I)) := by
  intro s t h
  exact di_distinct_types s t (Quotient.exact h)

theorem di_base_card [Infinite I] : #(Base I) = #I := by
  rw [mk_finsupp_lift_of_infinite]
  have h2 : #(ZMod 2) = 2 := by rw [mk_fintype,ZMod.card]; norm_num
  have H : (2:Cardinal.{u}) ≤ #I := (natCast_le_aleph0 (n:=2)).trans (aleph0_le_mk I)
  simpa using H

/-- 每个无限基数 λ 的尖锐例子：底模大小 λ，1-类型恰为 2^λ。 -/
theorem di_exact_spectrum [Infinite I] :
    #(di_types (ModuleCat.of ℤ (Base I))) = lift.{u+1} (2 ^ #I) := by
  have hA : #(Base I) = #I := di_base_card
  let : Infinite (Base I) := infinite_iff.mpr (aleph0_le_mk I |>.trans_eq hA.symm)
  apply le_antisymm
  · simpa only [hA] using di_upper (ModuleCat.of ℤ (Base I))
  · have H := lift_mk_le_lift_mk_of_injective (di_family_inj (I := I))
    rw [lift_id'.{u,u+1},mk_set] at H
    exact H


/-- 与一般 pp-AEC 不同的新关系也有限温和：profile 的每个测试只有有限支持。 -/
theorem di_finite_tame {P Q : Point ℤ I}
    (h : ∀ s : Finset I, di_type (pp_restrict P s) (pp_restrict Q s)) : di_type P Q := by
  have H (A : Point ℤ I) (d : I →₀ ℤ) :
      pp_lin (pp_restrict A d.support) (d.subtypeDomain (· ∈ d.support)) = pp_lin A d := by
    classical
    unfold pp_lin
    change Finsupp.linearCombination ℤ (A.x ∘ Subtype.val) _ = _
    have E := Finsupp.linearCombination_embDomain ℤ (v' := A.x) (Function.Embedding.subtype (· ∈ d.support)) (d.subtypeDomain (· ∈ d.support))
    rw [← Finsupp.extendDomain_eq_embDomain_subtype,Finsupp.extendDomain_subtypeDomain _ (fun _ h => h)] at E
    exact E.symm
  apply di_code_iff.mpr
  ext (d|⟨n,d⟩)
  · have E := di_type_ker (h d.support) (d.subtypeDomain (· ∈ d.support))
    rw [H P d,H Q d] at E
    exact E
  · change (0<n ∧ di_inf (pp_lin P d) ∧ di_div n (pp_lin P d)) ↔ _
    by_cases hn : 0<n
    · have E := di_type_profile (h d.support) (d.subtypeDomain (· ∈ d.support)) n hn
      rw [H P d,H Q d] at E
      exact ⟨fun ⟨_,hi,hd⟩ => ⟨hn,E.1.mp hi,(E.2 hi).mp hd⟩,
        fun ⟨_,hi,hd⟩ => ⟨hn,E.1.mpr hi,(E.2 (E.1.mpr hi)).mpr hd⟩⟩
    · simp [di_code,hn]

end DivisibilityInstability
