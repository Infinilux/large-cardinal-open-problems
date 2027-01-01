module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! # Suzuki 的加强后继公理

严格因果时空上的有效性与七点反框架；沿用纸面的不可比叉证明。 -/
namespace StrictCausal
variable {W : Type}
abbrev Rel (W : Type) := W → W → Prop
def sc_dia (R : Rel W) (P : W → Prop) (x : W) := ∃ y, R x y ∧ P y
def sc_box (R : Rel W) (P : W → Prop) (x : W) := ∀ y, R x y → P y
def sc_chi (R : Rel W) (p s q r : W → Prop) (x : W) : Prop :=
  sc_dia R (fun y =>
    sc_dia R (fun a => p a ∧ ¬ s a ∧ sc_box R (fun z => ¬ s z) a) y ∧
    sc_dia R (fun b => s b ∧ ¬ p b ∧ sc_box R (fun z => ¬ p z) b) y) x ∧
    sc_dia R q x ∧ sc_dia R r x →
  sc_dia R (fun y => sc_dia R p y ∧ sc_dia R q y) x ∨
    sc_dia R (fun y => sc_dia R s y ∧ sc_dia R r y) x
def sc_valid (R : Rel W) := ∀ p s q r x, sc_chi R p s q r x
abbrev sc_E (R : Rel W) (x a b : W) := ∃ u, R x u ∧ R u a ∧ R u b
abbrev sc_perp (R : Rel W) (a b : W) := a ≠ b ∧ ¬ R a b ∧ ¬ R b a
abbrev sc_property (R : Rel W) :=
  ∀ x y a b q r, R x y → R y a → R y b → sc_perp R a b →
    R x q → R x r → sc_E R x a q ∨ sc_E R x b r
-- 四个命题变元的单点赋值给出充分必要的框架条件。
theorem sc_equiv (R : Rel W) : sc_valid R ↔ sc_property R := by
  constructor
  · intro h x y a b q r hxy hya hyb hab hxq hxr
    have v := h (· = a) (· = b) (· = q) (· = r) x
    rcases v ⟨⟨y,hxy,⟨a,hya,rfl,hab.1,fun z hz e => hab.2.1 (e ▸ hz)⟩,
      ⟨b,hyb,rfl,hab.1.symm,fun z hz e => hab.2.2 (e ▸ hz)⟩⟩,
      ⟨q,hxq,rfl⟩,⟨r,hxr,rfl⟩⟩ with ⟨u,hxu,⟨_,hua,rfl⟩,_,huq,rfl⟩ |
        ⟨u,hxu,⟨_,hub,rfl⟩,_,hur,rfl⟩
    · exact Or.inl ⟨u,hxu,hua,huq⟩
    · exact Or.inr ⟨u,hxu,hub,hur⟩
  · rintro h p s q r x ⟨⟨y,hxy,⟨a,hya,hp,hs',hsa⟩,⟨b,hyb,hs,hp',hpb⟩⟩,
      ⟨c,hxc,hq⟩,⟨d,hxd,hr⟩⟩
    have hab : sc_perp R a b := ⟨fun e => hs' (e ▸ hs),fun e => hsa b e hs,fun e => hpb a e hp⟩
    rcases h x y a b c d hxy hya hyb hab hxc hxd with ⟨u,hu,ha,hc⟩ | ⟨u,hu,hb,hd⟩
    · exact Or.inl ⟨u,hu,⟨a,ha,hp⟩,c,hc,hq⟩
    · exact Or.inr ⟨u,hu,⟨b,hb,hs⟩,d,hd,hr⟩

section Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Event := ℝ × E
def sc_R (x y : Event (E := E)) := 0 < y.1 - x.1 ∧ ‖y.2-x.2‖ ≤ y.1-x.1
def sc_timelike (x y : Event (E := E)) := ‖y.2-x.2‖ < y.1-x.1

omit [InnerProductSpace ℝ E] in theorem sc_R_exact {x y : Event (E := E)} :
    sc_R x y ↔ x ≠ y ∧ ‖y.2-x.2‖ ≤ y.1-x.1 := by
  refine ⟨fun ⟨h,k⟩ => ⟨by rintro rfl; simp at h,k⟩,fun ⟨h,k⟩ => ⟨?_,k⟩⟩
  refine lt_of_le_of_ne (le_trans (norm_nonneg _) k) fun e => h ?_
  exact Prod.ext (sub_eq_zero.mp e.symm).symm
    (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (e ▸ k) (norm_nonneg _)))).symm
-- 两段零间隔的未来因果边必须具有同一条射线的方向。
private theorem sc_ray {x y a : Event (E := E)} (h : sc_R x y) (k : sc_R y a)
    (h' : ¬ sc_timelike x a) :
    ‖y.2-x.2‖ = y.1-x.1 ∧ (y.1-x.1) • (a.2-x.2) = (a.1-x.1) • (y.2-x.2) := by
  have e : a.2-x.2 = (y.2-x.2)+(a.2-y.2) := by abel
  have l := norm_add_le (y.2-x.2) (a.2-y.2)
  have n : ‖(y.2-x.2)+(a.2-y.2)‖ ≥ a.1-x.1 := by
    rw [← e]; exact le_of_not_gt h'
  have m : ‖y.2-x.2‖ = y.1-x.1 := by linarith [h.2,k.2]
  have m' : ‖a.2-y.2‖ = a.1-y.1 := by linarith [h.2,k.2]
  have j := norm_add_eq_iff_real.mp (show ‖(y.2-x.2)+(a.2-y.2)‖ =
    ‖y.2-x.2‖+‖a.2-y.2‖ by linarith)
  rw [m,m'] at j
  refine ⟨m,?_⟩
  rw [e,smul_add,← j,← add_smul]
  congr 1
  ring
private theorem sc_fork {x y a b : Event (E := E)}
    (h : sc_R x y) (k : sc_R y a) (l : sc_R y b) (p : sc_perp sc_R a b) :
    sc_timelike x a ∨ sc_timelike x b := by
  by_contra! hn
  obtain ⟨n,u⟩ := sc_ray h k hn.1
  obtain ⟨_,v⟩ := sc_ray h l hn.2
  have z := congrArg norm (show (y.1-x.1) • (b.2-a.2) = (b.1-a.1) • (y.2-x.2) by
    rw [show b.2-a.2 = (b.2-x.2)-(a.2-x.2) by abel,smul_sub,v,u,← sub_smul]
    congr 1; ring)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.1,n] at z
  have z' : ‖b.2-a.2‖ = |b.1-a.1| := mul_left_cancel₀ (ne_of_gt h.1) (z.trans (mul_comm _ _))
  rcases lt_trichotomy a.1 b.1 with e|e|e
  · exact p.2.1 ⟨sub_pos.mpr e,(abs_of_pos (sub_pos.mpr e)) ▸ z'.le⟩
  · have s : b.2 = a.2 := by
      have : ‖b.2-a.2‖ = 0 := by rwa [← e,sub_self,abs_zero] at z'
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    exact p.1 (Prod.ext e s.symm)
  · have z'' := z'
    rw [abs_of_neg (sub_neg.mpr e)] at z''
    exact p.2.2 ⟨sub_pos.mpr e,by rw [norm_sub_rev,z'']; linarith⟩
-- 在 x 到 q 的线段上取足够靠近 x 的严格内部点。
private theorem sc_middle {x a q : Event (E := E)} (h : sc_timelike x a) (k : sc_R x q) :
    sc_E sc_R x a q := by
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min zero_lt_one
    (div_pos (sub_pos.mpr h) (by linarith [k.1] : 0 < 2*(q.1-x.1))))
  have e₁ := lt_of_lt_of_le hε' (min_le_left _ _)
  have e₂ := (lt_div_iff₀ (by linarith [k.1] : 0 < 2*(q.1-x.1))).mp
    (lt_of_lt_of_le hε' (min_le_right _ _))
  let u : ℝ × E := (x.1+ε*(q.1-x.1),x.2+ε • (q.2-x.2))
  have nu : ‖u.2-x.2‖ = ε*‖q.2-x.2‖ := by
    dsimp [u]; rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  have nq : ‖q.2-u.2‖ = (1-ε)*‖q.2-x.2‖ := by
    dsimp [u]; rw [show q.2-(x.2+ε • (q.2-x.2)) = (1-ε) • (q.2-x.2) by
      rw [sub_add_eq_sub_sub,sub_smul,one_smul],norm_smul,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr e₁)]
  have t := mul_le_mul_of_nonneg_left k.2 hε.le
  refine ⟨u,⟨by dsimp [u]; nlinarith [mul_pos hε k.1],by rw [nu]; dsimp [u]; linarith⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · dsimp [u]; nlinarith [norm_nonneg (a.2-x.2),mul_pos hε k.1]
  · have j := norm_add_le (a.2-x.2) (x.2-u.2)
    rw [show (a.2-x.2)+(x.2-u.2) = a.2-u.2 by abel,norm_sub_rev x.2 u.2,nu] at j
    dsimp [u]; nlinarith
  · dsimp [u]; nlinarith [mul_pos (sub_pos.mpr e₁) k.1]
  · rw [nq]; dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left k.2 (sub_nonneg.mpr e₁.le)]
theorem sc_minkowski : sc_valid (@sc_R E _) := by
  apply (sc_equiv _).2
  intro x y a b q r hxy hya hyb hab hxq hxr
  rcases sc_fork hxy hya hyb hab with h|h
  · exact Or.inl (sc_middle h hxq)
  · exact Or.inr (sc_middle h hxr)
end Geometry
-- x=0，m₁,m₂,m₃=1,2,3，a,b=4,5，t=6。
abbrev sc_F (x y : Fin 7) : Prop :=
  (x = y ∧ x ≠ 0) ∨ (x = 0 ∧ y ≠ 0) ∨ y = 6 ∨
  (y = 4 ∧ (x = 1 ∨ x = 2)) ∨ (y = 5 ∧ (x = 2 ∨ x = 3))
private instance sc_dec (x y : Fin 7) : Decidable (sc_F x y) := by
  unfold sc_F
  infer_instance
private instance sc_decE (x a b : Fin 7) : Decidable (sc_E sc_F x a b) :=
  Nat.decidableExistsFin _
private instance sc_decPerp (a b : Fin 7) : Decidable (sc_perp sc_F a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ ¬ sc_F a b ∧ ¬ sc_F b a))
abbrev sc_old (R : Rel W) := ∀ p s q x, sc_chi R p s q q x
private theorem sc_Fold : ∀ y a b c, sc_F 0 y → sc_F y a → sc_F y b →
    sc_perp sc_F a b → sc_F 0 c → sc_E sc_F 0 a c ∨ sc_E sc_F 0 b c := by decide
private theorem sc_Fcon : ∀ x y z, sc_F x y → sc_F x z → ∃ t, sc_F y t ∧ sc_F z t :=
  fun _ y z _ _ => ⟨6,by simp [sc_F],by simp [sc_F]⟩
private theorem sc_Ffail : ¬ (sc_E sc_F 0 4 3 ∨ sc_E sc_F 0 5 1) := by decide
private theorem sc_old_F : sc_old sc_F := by
  intro p s q x
  -- 旧公理对应新式中令 r=q 的单一测试。
  rintro ⟨⟨y,hxy,⟨a,hya,hp,hs',hsa⟩,⟨b,hyb,hs,hp',hpb⟩⟩,
    ⟨c,hxc,hq⟩,_⟩
  have hab : sc_perp sc_F a b := ⟨fun e => hs' (e ▸ hs),fun e => hsa b e hs,fun e => hpb a e hp⟩
  have h : sc_E sc_F x a c ∨ sc_E sc_F x b c := by
    by_cases e : x = 0
    · subst x
      exact sc_Fold y a b c hxy hya hyb hab hxc
    · exact Or.inl ⟨x,Or.inl ⟨rfl,e⟩, (by decide : ∀ x y a, sc_F x y → sc_F y a → sc_F x a) x y a hxy hya,hxc⟩
  rcases h with ⟨u,hu,ha,hc⟩ | ⟨u,hu,hb,hc⟩
  · exact Or.inl ⟨u,hu,⟨a,ha,hp⟩,c,hc,hq⟩
  · exact Or.inr ⟨u,hu,⟨b,hb,hs⟩,c,hc,hq⟩

/-- 七点框架验证 D、4、.2、ad、旧后继公理，但不验证新公理。 -/
theorem sc_counterframe :
    (∀ x, ∃ y, sc_F x y) ∧ (∀ x y z, sc_F x y → sc_F y z → sc_F x z) ∧
      (∀ x y z, sc_F x y → sc_F x z → ∃ t, sc_F y t ∧ sc_F z t) ∧
      (∀ x y, sc_F x y → ∃ z, sc_F x z ∧ sc_F z y) ∧
      sc_old sc_F ∧ ¬ sc_valid sc_F := by
  refine ⟨fun x => ⟨6,by simp [sc_F]⟩,by decide,sc_Fcon,
    fun x y h => ⟨y,h,(by decide : ∀ x y, sc_F x y → sc_F y y) x y h⟩,sc_old_F,?_⟩
  intro h
  exact sc_Ffail
    ((sc_equiv _).1 h 0 2 4 5 3 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
-- 基础逻辑的四种模态公理及旧后继公理，均按任意赋值的框架有效性解释。
def sc_base (R : Rel W) := sc_old R ∧ ∀ (p : W → Prop) x,
  (sc_box R p x → sc_dia R p x) ∧ (sc_box R p x → sc_box R (sc_box R p) x) ∧
  (sc_dia R (sc_box R p) x → sc_box R (sc_dia R p) x) ∧
  (sc_dia R p x → sc_dia R (sc_dia R p) x)
/-- n 个空间维度：严格因果框架验证新式，七点框架验证基础公理而否定新式。 -/
theorem sc_separation (n : ℕ) :
    sc_valid (sc_R (E := EuclideanSpace ℝ (Fin n))) ∧ sc_base sc_F ∧ ¬ sc_valid sc_F := by
  obtain ⟨D,T,C,A,O,N⟩ := sc_counterframe
  refine ⟨sc_minkowski,⟨O,?_⟩,N⟩
  intro p x
  refine ⟨fun h => ?_,fun h y e z f => h z (T x y z e f),?_,?_⟩
  · obtain ⟨y,e⟩ := D x; exact ⟨y,e,h y e⟩
  · rintro ⟨y,hy,hp⟩ z hz
    obtain ⟨t,e,f⟩ := C x y z hy hz; exact ⟨t,f,hp t e⟩
  · rintro ⟨y,hy,hp⟩
    obtain ⟨z,e,f⟩ := A x y hy; exact ⟨z,e,y,f,hp⟩
end StrictCausal
