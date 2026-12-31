import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Rat.Encodable
import Mathlib.Basic.Denumerable
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.TypeTags.Basic



/-!
# 全对称群 S_ω 无余有限表示（Schembecker Question 9）

原文：paper/NoCofinitaryRepresentation.md（arXiv:2512.24318v1 Question 9）。
整题覆盖范围：
- 主定理 `csg_question_9`：S_ω 不同构于 S_ω 的任何余有限子群，
  故无余有限表示、更无极大余有限表示（极大性根本用不到）。
- 原文末段一般化 `csg_abstract`：任何含交换子群 H、K 的群
  （H 非平凡且无非平凡有限商、K 不可数）都无余有限作用。
- 原文末段 `csg_faithful_auto`：余有限作用自动忠实。
路线按原文：偶点上 ℚ 平移 H、奇点上独立对换 K，两者交换；
H 轨道无穷（ℚ 无非平凡有限商），K 不可数故某非平凡元固定轨道一点，
由交换性固定整个无穷轨道，与余有限矛盾。定义域用 ℚ ⊕ (ℕ × Bool)
模型偶/奇分解，再经可数双射搬回 ℕ。
仓库原有文件已含主定理证明，本次迁移改名并补齐末段两条。
-/

namespace Csg

open Equiv Function
open scoped Classical

/-- Any homomorphism from the additive rational group to a finite group is trivial. -/
theorem csg_rat_hom_finite {G : Type*} [Group G] [Finite G]
    (f : Multiplicative ℚ →* G) (q : Multiplicative ℚ) : f q = 1 := by
  let d := Nat.card G
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.card_pos (α := G)))
  let r := Multiplicative.ofAdd (q.toAdd / (d : ℚ))
  have hr : r ^ d = q := by
    change Multiplicative.ofAdd (d • (q.toAdd / (d : ℚ))) = q
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hd]
    rfl
  rw [← hr, map_pow]
  exact pow_card_eq_one'

/-- Consequently every finite orbit of a rational group action is pointwise fixed. -/
theorem csg_finite_orbit_fixed {X : Type*} [MulAction (Multiplicative ℚ) X]
    {x : X} (h : (MulAction.orbit (Multiplicative ℚ) x).Finite) (q : Multiplicative ℚ) :
    q • x = x := by
  let O := MulAction.orbit (Multiplicative ℚ) x
  let _ : Finite O := h.to_subtype
  let u : O := ⟨x, MulAction.mem_orbit_self x⟩
  have hfix : MulAction.toPermHom (Multiplicative ℚ) O q = 1 :=
    csg_rat_hom_finite _ q
  have he := congrArg (fun p : Equiv.Perm O => (p u : O)) hfix
  exact congrArg Subtype.val he

/-- A countably infinite model of the source permutation domain:
the first summand carries rational translations, the second independent swaps. -/
abbrev CsgDomain := ℚ ⊕ (ℕ × Bool)

def csgTranslation : Multiplicative ℚ →* Equiv.Perm CsgDomain where
  toFun q := Equiv.sumCongr (Equiv.addLeft q.toAdd) (Equiv.refl _)
  map_one' := by
    ext x
    cases x with
    | inl r => change Sum.inl (0 + r) = Sum.inl r; simp
    | inr p => rfl
  map_mul' q r := by
    ext x
    cases x with
    | inl t =>
      change Sum.inl ((q.toAdd + r.toAdd) + t) = Sum.inl (q.toAdd + (r.toAdd + t))
      rw [add_assoc]
    | inr p => rfl

theorem csg_translation_injective : Injective csgTranslation := by
  intro q r h
  have he := congrArg (fun p : Equiv.Perm CsgDomain => p (Sum.inl (0 : ℚ))) h
  change Sum.inl (q.toAdd + 0) = Sum.inl (r.toAdd + 0) at he
  simpa using he

/-- Swap each pair indicated by the binary sequence `s`. -/
def csgPairFlip (s : ℕ → Bool) : Equiv.Perm (ℕ × Bool) where
  toFun p := (p.1, if s p.1 then !p.2 else p.2)
  invFun p := (p.1, if s p.1 then !p.2 else p.2)
  left_inv := by
    rintro ⟨n,b⟩
    cases hs : s n <;> simp [hs]
  right_inv := by
    rintro ⟨n,b⟩
    cases hs : s n <;> simp [hs]

def csgFlips (s : ℕ → Bool) : Equiv.Perm CsgDomain :=
  Equiv.sumCongr (Equiv.refl _) (csgPairFlip s)

theorem csg_flips_injective : Injective csgFlips := by
  intro s t h
  funext n
  have he := congrArg (fun p : Equiv.Perm CsgDomain => p (Sum.inr (n,false))) h
  change Sum.inr (n, if s n then !false else false) =
    Sum.inr (n, if t n then !false else false) at he
  cases hs : s n <;> cases ht : t n <;> simp_all

theorem csg_flips_commute (s : ℕ → Bool) (q : Multiplicative ℚ) :
    csgFlips s * csgTranslation q = csgTranslation q * csgFlips s := by
  ext x
  cases x <;> rfl

/-- Cantor's diagonal argument, so the independent csgFlips cannot inject into the
countable set of possible images of one point. -/
theorem csg_binary_uncountable : Uncountable (ℕ → Bool) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun m => !(f m m))
  have he := congrFun hn n
  cases h : f n n <;> simp [h] at he

/-- In a cofinitary representation two distinct group elements agree only
at finitely many points. -/
theorem csg_finite_agreement {G : Type*} [Group G]
    (ρ : G →* Equiv.Perm ℕ)
    (hcof : ∀ g : G, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite)
    {a b : G} (hab : a ≠ b) :
    {x : ℕ | ρ a x = ρ b x}.Finite := by
  have hnon : a⁻¹ * b ≠ 1 := by
    intro h
    exact hab (inv_mul_eq_one.mp h)
  apply (hcof _ hnon).subset
  intro x hx
  change ρ a x = ρ b x at hx
  change ρ (a⁻¹ * b) x = x
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hx]
  exact (ρ a).symm_apply_apply x

/-- No faithful cofinitary permutation representation of the full permutation
group of the countable disjoint-union domain on the natural numbers. -/
theorem csg_no_rep_domain
    (ρ : Equiv.Perm CsgDomain →* Equiv.Perm ℕ) (hinj : Injective ρ)
    (hcof : ∀ g : Equiv.Perm CsgDomain, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite) :
    False := by
  let q₀ := Multiplicative.ofAdd (1 : ℚ)
  have hq₀ : q₀ ≠ 1 := by
    intro he
    have h : (1 : ℚ) = 0 := congrArg Multiplicative.toAdd he
    exact one_ne_zero h
  have hnon : ρ (csgTranslation q₀) ≠ 1 := by
    intro he
    apply hq₀
    apply csg_translation_injective
    apply hinj
    rw [he, map_one, map_one]
  have hex : ∃ x : ℕ, ρ (csgTranslation q₀) x ≠ x := by
    by_contra! h
    apply hnon
    ext x
    exact h x
  obtain ⟨x,hx⟩ := hex
  let _ : MulAction (Multiplicative ℚ) ℕ := MulAction.compHom ℕ (ρ.comp csgTranslation)
  have horb : (MulAction.orbit (Multiplicative ℚ) x).Infinite := by
    apply Set.not_finite.mp
    intro h
    exact hx (csg_finite_orbit_fixed h q₀)
  let _ : Uncountable (ℕ → Bool) := csg_binary_uncountable
  obtain ⟨a,b,habx,hab⟩ :=
    Function.not_injective_iff.mp
      (not_injective_uncountable_countable (fun s : ℕ → Bool => ρ (csgFlips s) x))
  have hcomm (s : ℕ → Bool) (q : Multiplicative ℚ) (y : ℕ) :
      ρ (csgFlips s) (ρ (csgTranslation q) y) =
      ρ (csgTranslation q) (ρ (csgFlips s) y) := by
    have he := congrArg ρ (csg_flips_commute s q)
    rw [map_mul, map_mul] at he
    exact congrArg (fun p : Equiv.Perm ℕ => p y) he
  have hsubset : MulAction.orbit (Multiplicative ℚ) x ⊆
      {y : ℕ | ρ (csgFlips a) y = ρ (csgFlips b) y} := by
    rintro y ⟨q,rfl⟩
    change ρ (csgFlips a) (ρ (csgTranslation q) x) =
      ρ (csgFlips b) (ρ (csgTranslation q) x)
    rw [hcomm, hcomm, habx]
  have hfin := csg_finite_agreement ρ hcof (fun he => hab (csg_flips_injective he))
  exact horb (hfin.subset hsubset)

/-- The same theorem on the literal full symmetric group of `ℕ`. -/
theorem csg_no_faithful_hom
    (ρ : Equiv.Perm ℕ →* Equiv.Perm ℕ) (hinj : Injective ρ)
    (hcof : ∀ g : Equiv.Perm ℕ, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite) : False := by
  obtain ⟨e⟩ : Nonempty (CsgDomain ≃ ℕ) := nonempty_equiv_of_countable
  let φ := e.permCongrHom
  apply csg_no_rep_domain (ρ.comp φ.toMonoidHom) (hinj.comp φ.injective)
  intro g hg
  exact hcof (φ g) (fun he => hg (φ.injective (he.trans φ.map_one.symm)))

/-- Schembecker's definition: each nonidentity member has finitely many
fixed points. No maximality assumption is required. -/
def CsgIsCofinitary (H : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ g : H, g ≠ 1 → {x : ℕ | (g : Equiv.Perm ℕ) x = x}.Finite

/-- Negative answer to Question 9, including the maximal-cofinitary variant. -/
theorem csg_question_9 :
    ¬ ∃ H : Subgroup (Equiv.Perm ℕ), CsgIsCofinitary H ∧
      Nonempty (Equiv.Perm ℕ ≃* H) := by
  rintro ⟨H,hH,⟨e⟩⟩
  let ρ := H.subtype.comp e.toMonoidHom
  exact csg_no_faithful_hom ρ (Subtype.val_injective.comp e.injective)
    (fun g hg => hH (e g) (fun he => hg (e.injective (he.trans e.map_one.symm))))



/-- 原文末段：余有限作用自动忠实——核中非平凡元固定每一点。 -/
theorem csg_faithful_auto {G : Type*} [Group G] (ρ : G →* Equiv.Perm ℕ)
    (hcof : ∀ g : G, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite) :
    Function.Injective ρ := by
  intro a b hab
  by_contra hne
  have h := csg_finite_agreement ρ hcof hne
  rw [hab] at h
  exact Set.infinite_univ (h.subset (fun x _ => rfl))

/-- 原文末段一般化：含交换子群 H（非平凡、无非平凡有限商）与
不可数子群 K 的群无余有限作用。 -/
theorem csg_abstract {G : Type*} [Group G] (ρ : G →* Equiv.Perm ℕ)
    (hcof : ∀ g : G, g ≠ 1 → {x : ℕ | ρ g x = x}.Finite)
    (H K : Subgroup G) (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    (hH : ∃ h ∈ H, h ≠ 1)
    (hfin : ∀ (F : Type) [Group F] [Finite F] (φ : H →* F) (h : H), φ h = 1)
    (hK : Uncountable K) : False := by
  obtain ⟨h, hhH, hh1⟩ := hH
  have hρ : ρ h ≠ 1 := by
    intro he
    exact Set.infinite_univ ((hcof h hh1).subset (fun x _ => by rw [he]; rfl))
  obtain ⟨x, hx⟩ : ∃ x : ℕ, ρ h x ≠ x := by
    by_contra! hc
    exact hρ (Equiv.ext hc)
  letI : MulAction H ℕ := MulAction.compHom ℕ (ρ.comp H.subtype)
  have horb : (MulAction.orbit H x).Infinite := by
    apply Set.not_finite.mp
    intro hf
    let O := MulAction.orbit H x
    letI : Finite O := hf.to_subtype
    have hfix := hfin (Equiv.Perm O) (MulAction.toPermHom H O) ⟨h, hhH⟩
    have he := congrArg (fun p : Equiv.Perm O => (p ⟨x, MulAction.mem_orbit_self x⟩ : O)) hfix
    exact hx (congrArg Subtype.val he)
  obtain ⟨a, b, habx, hab⟩ :=
    Function.not_injective_iff.mp
      (not_injective_uncountable_countable (fun k : K => ρ k x))
  have hsub : MulAction.orbit H x ⊆ {y : ℕ | ρ a y = ρ b y} := by
    rintro y ⟨t, rfl⟩
    change ρ a (ρ t x) = ρ b (ρ t x)
    have hc : ∀ k : K, ρ k (ρ t x) = ρ t (ρ k x) := by
      intro k
      have he := congrArg ρ (hcomm t t.2 k k.2)
      rw [map_mul, map_mul] at he
      have := congrArg (fun p : Equiv.Perm ℕ => p x) he
      simpa [Equiv.Perm.mul_apply] using this.symm
    rw [hc, hc, habx]
  have hfin' := csg_finite_agreement ρ hcof
    (fun he => hab (Subtype.ext he))
  exact horb (hfin'.subset hsub)

end Csg
