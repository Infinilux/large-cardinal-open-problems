/-
Classification of the compatible bases of a bilinear algebra of the Rado graph.

Formalizes the classification theorem of
`problems/rado-bilinear-bases/paper/RadoBilinearBases.md` (§1–§6):
for a graph `Adj` on `V` satisfying the Rado extension property
(assumed as a hypothesis, together with symmetry and irreflexivity),
with `W = V →₀ 𝔽₂` and `b(x_a, x_b) = e(a,b) • (x_a + x_b)`,
the compatible bases of `W` are exactly the standard basis
`{x_v}` and the star bases `{x_c} ∪ {x_c + x_v : v ≠ c}`.

Not formalized: §7 (automorphisms of the bilinear map) and §8
(source/priority notes).  The Rado graph itself is not constructed;
its extension property is a hypothesis, as in the paper's proof.
-/
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Module

open scoped Classical

namespace RadoBilinear

variable {V : Type*} {Adj : V → V → Prop}

/-- The ambient space `W = ⊕_v 𝔽₂ x_v`. -/
abbrev W (V : Type*) := V →₀ ZMod 2

/-- The standard basis vector `x_v`. -/
noncomputable def xv (v : V) : W V := Finsupp.single v 1

/-- The adjacency indicator `e(a,b) ∈ 𝔽₂`. -/
noncomputable def e (Adj : V → V → Prop) (a b : V) : ZMod 2 := if Adj a b then 1 else 0

/-- `phi Adj w k = ∑_{b adjacent to k} w_b`, the coordinate helper for `b`. -/
noncomputable def phi (Adj : V → V → Prop) (w : W V) (k : V) : ZMod 2 :=
  w.sum fun b c => if Adj k b then c else 0

/-- The bilinear map, defined coordinatewise:
`(b u w)_k = u_k · phi w k + w_k · phi u k`, which on basis vectors
gives `b(x_a, x_b) = e(a,b) • (x_a + x_b)` (see `bmap_xv_xv`). -/
noncomputable def bmap (Adj : V → V → Prop) (u w : W V) : W V :=
  Finsupp.onFinset (u.support ∪ w.support)
    (fun k => u k * phi Adj w k + w k * phi Adj u k)
    (by
      intro k hk
      by_contra hkmem
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hkmem
      rw [hkmem.1, hkmem.2] at hk
      simp at hk)

/-- A compatible basis: a basis `Y` of `W` with
`b(y,z) ∈ span {y,z}` for all `y, z ∈ Y`. -/
def IsCompatibleBasis (Adj : V → V → Prop) (Y : Set (W V)) : Prop :=
  LinearIndependent (ZMod 2) (fun y : Y => (y : W V)) ∧
  Submodule.span (ZMod 2) Y = ⊤ ∧
  ∀ y ∈ Y, ∀ z ∈ Y, bmap Adj y z ∈ Submodule.span (ZMod 2) {y, z}

/-- The standard basis `{x_v : v ∈ V}`. -/
noncomputable def stdBasis : Set (W V) := Set.range xv

/-- The star basis `Y_c = {x_c} ∪ {x_c + x_v : v ≠ c}`. -/
noncomputable def starBasis (c : V) : Set (W V) :=
  {xv c} ∪ {w | ∃ v ≠ c, w = xv c + xv v}

/-! ### Elementary facts about `ZMod 2` and coordinates -/

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma zmod2_mul_self_add (a : ZMod 2) : a * a + a = 0 := by revert a; decide

lemma eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp_all

lemma one_add_ne_self (a : ZMod 2) : 1 + a ≠ a := by revert a; decide

lemma coeff_eq_one {w : W V} {v : V} (h : v ∈ w.support) : w v = 1 := by
  have hne : w v ≠ 0 := Finsupp.mem_support_iff.mp h
  rcases zmod2_cases (w v) with h0 | h1
  · exact absurd h0 hne
  · exact h1

lemma vec_add_self (w : W V) : w + w = 0 := by
  ext k
  simp [zmod2_add_self]

lemma xv_apply (a k : V) : xv a k = if a = k then 1 else 0 := by
  simp [xv, Finsupp.single_apply]

lemma xv_inj : Function.Injective (xv : V → W V) := by
  intro a b hab
  by_contra hne
  have h := congrFun (congrArg DFunLike.coe hab) a
  simp [xv_apply, hne, Ne.symm hne] at h
  exact zmod2_one_ne_zero h

lemma pair_apply_self {a b : V} (h : a ≠ b) : (xv a + xv b) a = 1 := by
  simp [Finsupp.add_apply, xv_apply, h, Ne.symm h]

lemma pair_apply_self_right {a b : V} (h : a ≠ b) : (xv a + xv b) b = 1 := by
  simp [Finsupp.add_apply, xv_apply, h, Ne.symm h]

lemma pair_apply_of_ne {a b k : V} (ha : k ≠ a) (hb : k ≠ b) :
    (xv a + xv b) k = 0 := by
  simp [Finsupp.add_apply, xv_apply, Ne.symm ha, Ne.symm hb]

lemma xv_ne_pair {r a b : V} (h : a ≠ b) : xv r ≠ xv a + xv b := by
  intro heq
  by_cases hra : r = a
  · have hcoord := congrFun (congrArg DFunLike.coe heq) b
    rw [pair_apply_self_right h] at hcoord
    simp [xv_apply, hra, h] at hcoord
    exact zmod2_zero_ne_one hcoord
  · have hcoord := congrFun (congrArg DFunLike.coe heq) a
    rw [pair_apply_self h] at hcoord
    simp [xv_apply, hra] at hcoord
    exact zmod2_zero_ne_one hcoord

/-! ### The bilinear map -/

lemma phi_add (w₁ w₂ : W V) (k : V) :
    phi Adj (w₁ + w₂) k = phi Adj w₁ k + phi Adj w₂ k := by
  apply Finsupp.sum_add_index'
  · intro a; simp
  · intro a b₁ b₂; by_cases h : Adj k a <;> simp [h]

lemma phi_xv (a k : V) : phi Adj (xv a) k = e Adj k a := by
  simp [phi, xv, e, Finsupp.sum_single_index]

lemma bmap_apply (u w : W V) (k : V) :
    bmap Adj u w k = u k * phi Adj w k + w k * phi Adj u k := by
  by_cases hk : k ∈ u.support ∪ w.support
  · simp [bmap, Finsupp.onFinset_apply, hk]
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hk
    simp [bmap, Finsupp.onFinset_apply, hk.1, hk.2,
      show k ∉ u.support ∪ w.support from by
        simp [Finset.mem_union, Finsupp.mem_support_iff, hk.1, hk.2]]

lemma bmap_add_right (u w₁ w₂ : W V) :
    bmap Adj u (w₁ + w₂) = bmap Adj u w₁ + bmap Adj u w₂ := by
  ext k
  simp [bmap_apply, Finsupp.add_apply, phi_add]
  ring

lemma bmap_add_left (u₁ u₂ w : W V) :
    bmap Adj (u₁ + u₂) w = bmap Adj u₁ w + bmap Adj u₂ w := by
  ext k
  simp [bmap_apply, Finsupp.add_apply, phi_add]
  ring

lemma bmap_smul_right (u w : W V) (α : ZMod 2) :
    bmap Adj u (α • w) = α • bmap Adj u w := by
  rcases zmod2_cases α with rfl | rfl
  · ext k
    simp [bmap_apply, phi]
  · simp

lemma bmap_smul_left (u w : W V) (α : ZMod 2) :
    bmap Adj (α • u) w = α • bmap Adj u w := by
  rcases zmod2_cases α with rfl | rfl
  · ext k
    simp [bmap_apply, phi]
  · simp

lemma bmap_self (w : W V) : bmap Adj w w = 0 := by
  ext k
  rw [bmap_apply]
  simp [zmod2_add_self]

lemma bmap_zero_right (u : W V) : bmap Adj u 0 = 0 := by
  ext k
  simp [bmap_apply, phi]

lemma bmap_xv_xv (hsymm : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
    (a b : V) :
    bmap Adj (xv a) (xv b) = e Adj a b • (xv a + xv b) := by
  ext k
  by_cases hab : Adj a b
  · have he : e Adj a b = 1 := by simp [e, hab]
    have hab_ne : a ≠ b := fun h => hirr a (h ▸ hab)
    rw [he, one_smul]
    by_cases hka : k = a
    · rw [hka]
      simp [bmap_apply, phi_xv, Finsupp.add_apply, xv_apply, e, hab, hirr,
        hab_ne, Ne.symm hab_ne]
    · by_cases hkb : k = b
      · rw [hkb]
        simp [bmap_apply, phi_xv, Finsupp.add_apply, xv_apply, e,
          hsymm a b hab, hirr, hab_ne, Ne.symm hab_ne]
      · simp [bmap_apply, phi_xv, Finsupp.add_apply, xv_apply,
          Ne.symm hka, Ne.symm hkb]
  · have he : e Adj a b = 0 := by simp [e, hab]
    have hba : ¬ Adj b a := fun h => hab (hsymm b a h)
    rw [he, zero_smul]
    by_cases hka : k = a
    · rw [hka]
      simp [bmap_apply, phi_xv, xv_apply, e, hab, hirr]
    · by_cases hkb : k = b
      · rw [hkb]
        simp [bmap_apply, phi_xv, xv_apply, e, hba, hirr,
          show b ≠ a from fun h => hka (hkb.trans h)]
      · simp [bmap_apply, phi_xv, xv_apply, Ne.symm hka, Ne.symm hkb]

lemma e_symm (hsymm : ∀ a b, Adj a b → Adj b a) (a b : V) :
    e Adj a b = e Adj b a := by
  by_cases h : Adj a b
  · simp [e, h, hsymm a b h]
  · have h' : ¬ Adj b a := fun hb => h (hsymm b a hb)
    simp [e, h, h']

lemma e_eq_one_iff {a b : V} : e Adj a b = 1 ↔ Adj a b := by
  by_cases h : Adj a b <;> simp [e, h] <;> decide

lemma e_eq_zero_iff {a b : V} : e Adj a b = 0 ↔ ¬ Adj a b := by
  by_cases h : Adj a b <;> simp [e, h] <;> decide


/-! ### Necessity, part 1: every basis vector has support of size at most two -/

lemma sum_xv_apply (S : Finset V) (k : V) :
    (∑ v ∈ S, xv v) k = if k ∈ S then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, xv_apply]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · by_cases hkS : k ∈ S
      · simp [hka, hkS, Ne.symm hka]
      · simp [hka, hkS, Ne.symm hka]

section Necessity

variable {Y : Set (W V)}
variable (hindep : LinearIndependent (ZMod 2) (fun y : Y => (y : W V)))
variable (hspan : Submodule.span (ZMod 2) Y = ⊤)
variable (hcompat : ∀ y ∈ Y, ∀ z ∈ Y,
  bmap Adj y z ∈ Submodule.span (ZMod 2) {y, z})
variable (hsymm : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
variable (hext : ∀ A B : Finset V, Disjoint A B →
  ∃ j, j ∉ A ∪ B ∧ (∀ a ∈ A, Adj j a) ∧ ∀ b ∈ B, ¬ Adj j b)

include hindep in
lemma ne_zero_of_mem {y : W V} (hy : y ∈ Y) : y ≠ 0 := by
  intro hy0
  have h := (linearIndependent_iff.mp hindep)
    (Finsupp.single ⟨y, hy⟩ 1) (by
      rw [Finsupp.linearCombination_single]
      simp [hy0])
  have hcoord := congrFun (congrArg DFunLike.coe h) ⟨y, hy⟩
  simp at hcoord
  exact zmod2_one_ne_zero hcoord

include hspan hcompat in
/-- Equation (3) of the paper: `b(u, b(u,w)) + b(u,w) ∈ ⟨u⟩` for `u ∈ Y`. -/
lemma idempotent_mod {u : W V} (hu : u ∈ Y) (w : W V) :
    bmap Adj u (bmap Adj u w) + bmap Adj u w ∈
      Submodule.span (ZMod 2) {u} := by
  have hw : w ∈ Submodule.span (ZMod 2) Y := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (hcompat u hu y hy)
    have hb : bmap Adj u y = α • u + β • y := hαβ.symm
    have hbb : bmap Adj u (bmap Adj u y) = β • bmap Adj u y := by
      nth_rewrite 1 [hb]
      rw [bmap_add_right, bmap_smul_right, bmap_smul_right, bmap_self]
      simp
    have heq : bmap Adj u (bmap Adj u y) + bmap Adj u y = (β * α + α) • u := by
      rw [hbb, hb, smul_add, ← mul_smul, ← mul_smul]
      have hβ : β * β + β = 0 := zmod2_mul_self_add β
      have hzero : (β * β) • y + β • y = 0 := by
        rw [← add_smul, hβ, zero_smul]
      calc (β * α) • u + (β * β) • y + (α • u + β • y)
          = ((β * α) • u + α • u) + ((β * β) • y + β • y) := by module
        _ = (β * α + α) • u := by rw [hzero, add_zero, add_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | zero =>
    simp [bmap_zero_right]
  | add x y _ _ ihx ihy =>
    have heq : bmap Adj u (bmap Adj u (x + y)) + bmap Adj u (x + y)
        = (bmap Adj u (bmap Adj u x) + bmap Adj u x)
          + (bmap Adj u (bmap Adj u y) + bmap Adj u y) := by
      rw [bmap_add_right, bmap_add_right]
      abel
    rw [heq]
    exact Submodule.add_mem _ ihx ihy
  | smul α x _ ihx =>
    have heq : bmap Adj u (bmap Adj u (α • x)) + bmap Adj u (α • x)
        = α • (bmap Adj u (bmap Adj u x) + bmap Adj u x) := by
      rw [bmap_smul_right, bmap_smul_right, smul_add]
    rw [heq]
    exact Submodule.smul_mem _ _ ihx

include hspan hcompat hsymm hext in
/-- Equation (4) of the paper, for every `S ⊆ supp u`. -/
lemma key_eq {u : W V} (hu : u ∈ Y) (S : Finset V) (hS : S ⊆ u.support) :
    bmap Adj u (∑ v ∈ S, xv v) + ((S.card : ZMod 2) + 1) • (∑ v ∈ S, xv v) ∈
      Submodule.span (ZMod 2) {u} := by
  obtain ⟨j, hj, hAdjS, hAdjB⟩ := hext S (u.support \ S) Finset.disjoint_sdiff
  have hjU : j ∉ u.support := by
    intro hjmem
    apply hj
    by_cases hjS : j ∈ S
    · exact Finset.mem_union_left _ hjS
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjmem, hjS⟩)
  have hadj_iff : ∀ v ∈ u.support, Adj j v ↔ v ∈ S := by
    intro v hv
    constructor
    · intro hadj
      by_contra hvS
      exact hAdjB v (Finset.mem_sdiff.mpr ⟨hv, hvS⟩) hadj
    · intro hvS
      exact hAdjS v hvS
  set s : W V := ∑ v ∈ S, xv v with hs_def
  have hs_apply : ∀ k, s k = if k ∈ S then 1 else 0 := fun k => sum_xv_apply S k
        · simp [hka, hkS, Ne.symm hka]
  have hphi_uj : phi Adj u j = (S.card : ZMod 2) := by
    have h1 : phi Adj u j
        = ∑ v ∈ u.support, (if v ∈ S then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      show (if Adj j v then u v else 0) = if v ∈ S then 1 else 0
      by_cases hvS : v ∈ S
      · rw [if_pos hvS, if_pos ((hadj_iff v hv).mpr hvS), coeff_eq_one hv]
      · rw [if_neg hvS, if_neg (fun h => hvS ((hadj_iff v hv).mp h))]
    rw [h1, ← Finset.sum_subset hS
      (f := fun v => if v ∈ S then (1 : ZMod 2) else 0)
      (fun v _ hvS => if_neg hvS)]
    simp
  have hbj : bmap Adj u (xv j) = s + (S.card : ZMod 2) • xv j := by
    ext k
    rw [bmap_apply, phi_xv, Finsupp.add_apply, Finsupp.smul_apply, hs_apply]
    by_cases hkj : k = j
    · rw [hkj]
      have huj : u j = 0 := Finsupp.notMem_support_iff.mp hjU
      have hjS : j ∉ S := fun h => hjU (hS h)
      simp [xv_apply, huj, hjS, hphi_uj, smul_eq_mul]
    · have hxjk : xv j k = 0 := by simp [xv_apply, Ne.symm hkj]
      rw [hxjk]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_mul, add_zero]
      by_cases hkS : k ∈ S
      · rw [if_pos hkS, coeff_eq_one (hS hkS)]
        have hadj : Adj k j := hsymm j k (hAdjS k hkS)
        simp [e, hadj]
      · rw [if_neg hkS]
        by_cases hkU : k ∈ u.support
        · have hnad : ¬ Adj k j := by
            intro h
            exact hAdjB k (Finset.mem_sdiff.mpr ⟨hkU, hkS⟩) (hsymm k j h)
          simp [e, hnad]
        · have huk : u k = 0 := Finsupp.notMem_support_iff.mp hkU
          rw [huk]
          simp
  have hidem := idempotent_mod hspan hcompat hu (xv j)
  rw [hbj, bmap_add_right, bmap_smul_right, hbj] at hidem
  have heq : bmap Adj u s + (S.card : ZMod 2) • (s + (S.card : ZMod 2) • xv j)
        + (s + (S.card : ZMod 2) • xv j)
      = bmap Adj u s + ((S.card : ZMod 2) + 1) • s := by
    have hp : (S.card : ZMod 2) * (S.card : ZMod 2) + (S.card : ZMod 2) = 0 :=
      zmod2_mul_self_add _
    have hzero : ((S.card : ZMod 2) * (S.card : ZMod 2)) • xv j
        + (S.card : ZMod 2) • xv j = 0 := by
      rw [← add_smul, hp, zero_smul]
    calc bmap Adj u s + (S.card : ZMod 2) • (s + (S.card : ZMod 2) • xv j)
          + (s + (S.card : ZMod 2) • xv j)
        = (bmap Adj u s + ((S.card : ZMod 2) • s + s))
          + (((S.card : ZMod 2) * (S.card : ZMod 2)) • xv j
            + (S.card : ZMod 2) • xv j) := by
          rw [smul_add, mul_smul]
          module
      _ = bmap Adj u s + ((S.card : ZMod 2) + 1) • s := by
          rw [hzero, add_zero]
          congr 1
          rw [add_smul, one_smul]
  rw [heq] at hidem
  exact hidem

include hspan hcompat hsymm hext in
lemma bmap_xv_eq_smul {u : W V} (hu : u ∈ Y) {i : V} (hi : i ∈ u.support) :
    ∃ α : ZMod 2, bmap Adj u (xv i) = α • u := by
  have h := key_eq hspan hcompat hsymm hext hu {i}
    (Finset.singleton_subset_iff.mpr hi)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h
  have h11 : (1 : ZMod 2) + 1 = 0 := zmod2_add_self 1
  rw [h11, zero_smul, add_zero] at h
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨α, hα.symm⟩

lemma bmap_xv_coord {u : W V} {i l : V} (hl : l ∈ u.support) (h : l ≠ i) :
    bmap Adj u (xv i) l = e Adj l i := by
  rw [bmap_apply, phi_xv, coeff_eq_one hl]
  have hx : xv i l = 0 := by simp [xv_apply, Ne.symm h]
  rw [hx]
  simp

include hspan hcompat hsymm hext in
lemma support_card_le_two {u : W V} (hu : u ∈ Y) : u.support.card ≤ 2 := by
  by_contra hcard
  push_neg at hcard
  obtain ⟨i, hi, l, hl, hil⟩ := Finset.one_lt_card.mp (by omega : 1 < u.support.card)
  obtain ⟨m, hm, hmnot⟩ : ∃ m ∈ u.support, m ∉ ({i, l} : Finset V) := by
    by_contra hcon
    push_neg at hcon
    have hsub : u.support ⊆ {i, l} := fun v hv => hcon v hv
    have := Finset.card_le_card hsub
    simp [Finset.card_pair hil] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmnot
  have hkey := key_eq hspan hcompat hsymm hext hu {i, l}
    (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hil, Finset.card_pair hil] at hkey
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_add, one_smul] at hkey
  obtain ⟨α, hα⟩ := bmap_xv_eq_smul hspan hcompat hsymm hext hu hi
  obtain ⟨β, hβ⟩ := bmap_xv_eq_smul hspan hcompat hsymm hext hu hl
  have hαβ : α = β := by
    have h1 : e Adj l i = α := by
      have hc := congrFun (congrArg DFunLike.coe hα) l
      rw [bmap_xv_coord hl (Ne.symm hil)] at hc
      rw [Finsupp.smul_apply, coeff_eq_one hl, smul_eq_mul, mul_one] at hc
      exact hc
    have h2 : e Adj i l = β := by
      have hc := congrFun (congrArg DFunLike.coe hβ) i
      rw [bmap_xv_coord hi hil] at hc
      rw [Finsupp.smul_apply, coeff_eq_one hi, smul_eq_mul, mul_one] at hc
      exact hc
    rw [← h1, ← h2, e_symm hsymm]
  have hb0 : bmap Adj u (xv i + xv l) = 0 := by
    rw [bmap_add_right, hα, hβ, ← hαβ, ← add_smul, zmod2_add_self, zero_smul]
  rw [hb0, zero_add] at hkey
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp hkey
  rcases zmod2_cases γ with rfl | rfl
  · rw [zero_smul] at hγ
    have hc := congrFun (congrArg DFunLike.coe hγ) i
    rw [pair_apply_self hil] at hc
    simp only [Finsupp.zero_apply] at hc
    exact zmod2_zero_ne_one hc
  · rw [one_smul] at hγ
    have hc := congrFun (congrArg DFunLike.coe hγ) m
    rw [pair_apply_of_ne hmnot.1 hmnot.2, coeff_eq_one hm] at hc
    exact zmod2_one_ne_zero hc

include hindep hspan hcompat hsymm hext in
/-- Every element of `Y` is `x_v` or `x_a + x_b` with `a ≠ b`. -/
lemma exists_single_or_pair {y : W V} (hy : y ∈ Y) :
    (∃ v, y = xv v) ∨ (∃ a b, a ≠ b ∧ y = xv a + xv b) := by
  have hcard := support_card_le_two hspan hcompat hsymm hext hy
  have hne : y ≠ 0 := ne_zero_of_mem hindep hy
  have hpos : 0 < y.support.card := by
    rw [Finset.card_pos]
    exact Finsupp.support_nonempty_iff.mpr hne
  have hcases : y.support.card = 1 ∨ y.support.card = 2 := by omega
  rcases hcases with h | h
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    left
    refine ⟨v, ?_⟩
    ext k
    by_cases hkv : k = v
    · rw [hkv, coeff_eq_one (by rw [hv]; exact Finset.mem_singleton_self v)]
      simp [xv_apply]
    · have hk : k ∉ y.support := by rw [hv]; simp [hkv]
      rw [Finsupp.notMem_support_iff.mp hk]
      simp [xv_apply, Ne.symm hkv]
  · obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp h
    right
    refine ⟨a, b, hab, ?_⟩
    ext k
    by_cases hka : k = a
    · rw [hka, coeff_eq_one (by rw [hsupp]; simp), pair_apply_self hab]
    · by_cases hkb : k = b
      · rw [hkb, coeff_eq_one (by rw [hsupp]; simp), pair_apply_self_right hab]
      · have hk : k ∉ y.support := by rw [hsupp]; simp [hka, hkb]
        rw [Finsupp.notMem_support_iff.mp hk, pair_apply_of_ne hka hkb]

end Necessity

/-! ### Necessity, part 2: the support forest and its roots -/

section Forest

variable {Y : Set (W V)}
variable (hindep : LinearIndependent (ZMod 2) (fun y : Y => (y : W V)))
variable (hspan : Submodule.span (ZMod 2) Y = ⊤)
variable (hcompat : ∀ y ∈ Y, ∀ z ∈ Y,
  bmap Adj y z ∈ Submodule.span (ZMod 2) {y, z})
variable (hsymm : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
variable (hext : ∀ A B : Finset V, Disjoint A B →
  ∃ j, j ∉ A ∪ B ∧ (∀ a ∈ A, Adj j a) ∧ ∀ b ∈ B, ¬ Adj j b)

/-- The auxiliary support graph `F`: `a ~ b` iff `x_a + x_b ∈ Y`. -/
def Fgraph (Y : Set (W V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ xv a + xv b ∈ Y
  symm := ⟨fun {a b} h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

lemma Fadj_iff {a b : V} :
    (Fgraph Y).Adj a b ↔ a ≠ b ∧ xv a + xv b ∈ Y := Iff.rfl

/-- A walk in `F` gives a linear combination of pair vectors
equal to `x_r + x_r'` (telescoping in characteristic two). -/
lemma walk_combination {r r' : V} (p : (Fgraph Y).Walk r r') :
    ∃ l : Y →₀ ZMod 2,
      Finsupp.linearCombination (ZMod 2) (fun y : Y => (y : W V)) l
        = xv r + xv r' ∧
      ∀ y : Y, l y ≠ 0 → ∃ a b, a ≠ b ∧ (y : W V) = xv a + xv b := by
  induction p with
  | nil =>
    refine ⟨0, by simp [vec_add_self], fun y hy => absurd hy (by simp)⟩
  | cons h p ih =>
    rename_i u v w
    obtain ⟨l, hl, hsupp⟩ := ih
    obtain ⟨hne, hpair⟩ := h
    refine ⟨l + Finsupp.single ⟨xv u + xv v, hpair⟩ 1, ?_, ?_⟩
    · rw [map_add, Finsupp.linearCombination_single, hl]
      simp only [one_smul]
      change (xv v + xv w) + (xv u + xv v) = xv u + xv w
      calc (xv v + xv w) + (xv u + xv v)
          = xv u + (xv v + xv v) + xv w := by abel
        _ = xv u + xv w := by rw [vec_add_self, add_zero]
    · intro y hy
      rw [Finsupp.add_apply] at hy
      by_cases hl0 : l y = 0
      · rw [hl0, zero_add] at hy
        have hyy : y = ⟨xv u + xv v, hpair⟩ := by
          by_contra hne'
          rw [Finsupp.single_apply, if_neg (Ne.symm hne')] at hy
          exact hy rfl
        exact ⟨_, _, hne, by rw [hyy]⟩
      · exact hsupp y hl0

include hindep in
/-- Each component of `F` has at most one root. -/
lemma root_unique {r r' : V} (hr : xv r ∈ Y) (hr' : xv r' ∈ Y)
    (hreach : (Fgraph Y).Reachable r r') : r = r' := by
  by_contra hne
  obtain ⟨p⟩ := hreach
  obtain ⟨l, hl, hsupp⟩ := walk_combination p
  set l₂ := l + Finsupp.single ⟨xv r, hr⟩ 1
    + Finsupp.single ⟨xv r', hr'⟩ 1 with hl₂
  have htotal : Finsupp.linearCombination (ZMod 2) (fun y : Y => (y : W V)) l₂
      = 0 := by
    rw [hl₂, map_add, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, hl]
    simp only [one_smul]
    change (xv r + xv r') + xv r + xv r' = 0
    calc (xv r + xv r') + xv r + xv r'
        = (xv r + xv r) + (xv r' + xv r') := by abel
      _ = 0 := by rw [vec_add_self, vec_add_self, add_zero]
  have hl₂0 : l₂ = 0 := (linearIndependent_iff.mp hindep) l₂ htotal
  have hcoord := congrFun (congrArg DFunLike.coe hl₂0) ⟨xv r, hr⟩
  rw [hl₂] at hcoord
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true,
    Finsupp.zero_apply] at hcoord
  have hne' : (⟨xv r, hr⟩ : Y) ≠ ⟨xv r', hr'⟩ := by
    intro h
    apply hne
    apply xv_inj
    exact congrArg Subtype.val h
  rw [if_neg (Ne.symm hne')] at hcoord
  have hl0 : l ⟨xv r, hr⟩ = 0 := by
    by_contra hne0
    obtain ⟨a, b, hab, hpair⟩ := hsupp ⟨xv r, hr⟩ hne0
    exact xv_ne_pair hab hpair
  rw [hl0] at hcoord
  simp at hcoord

/-- Each component of `F` has at least one root:
from any vertex, a root is reachable. -/
include hindep hspan hcompat hsymm hext in
lemma root_exists (v : V) :
    ∃ r, xv r ∈ Y ∧ (Fgraph Y).Reachable v r := by
  by_contra hcon
  push_neg at hcon
  -- The parity functional of the component of `v`.
  set C : Set V := {w | (Fgraph Y).Reachable v w} with hC
  set φ : W V →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) (fun w => if w ∈ C then 1 else 0) with hφ
  have hφ_xv : ∀ a, φ (xv a) = if a ∈ C then 1 else 0 := by
    intro a
    rw [hφ]
    simp [xv, Finsupp.linearCombination_single]
  have hφ_zero : ∀ y ∈ Y, φ y = 0 := by
    intro y hy
    rcases exists_single_or_pair hindep hspan hcompat hsymm hext hy with
      ⟨r, rfl⟩ | ⟨a, b, hab, rfl⟩
    · rw [hφ_xv]
      have hrC : r ∉ C := hcon r hy
      rw [if_neg hrC]
    · rw [map_add, hφ_xv, hφ_xv]
      have hiff : a ∈ C ↔ b ∈ C := by
        constructor
        · intro ha
          exact ha.trans ⟨SimpleGraph.Walk.cons ⟨hab, hy⟩ SimpleGraph.Walk.nil⟩
        · intro hb
          exact hb.trans ⟨SimpleGraph.Walk.cons
            ⟨hab.symm, by rw [add_comm]; exact hy⟩ SimpleGraph.Walk.nil⟩
      by_cases ha : a ∈ C
      · rw [if_pos ha, if_pos (hiff.mp ha)]
        exact zmod2_add_self 1
      · rw [if_neg ha, if_neg (fun hb => ha (hiff.mpr hb)), add_zero]
  have hle : Submodule.span (ZMod 2) Y ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    intro y hy
    exact LinearMap.mem_ker.mpr (hφ_zero y hy)
  have hvspan : xv v ∈ Submodule.span (ZMod 2) Y := by rw [hspan]; trivial
  have hφv : φ (xv v) = 0 := LinearMap.mem_ker.mp (hle hvspan)
  rw [hφ_xv] at hφv
  have hvC : v ∈ C := SimpleGraph.Reachable.refl v
  rw [if_pos hvC] at hφv
  exact zmod2_one_ne_zero hφv

/-! ### The `χ` constraints -/

/-- `χ_e(v) = e(a,v) + e(b,v)` for an edge `e = {a,b}` of `F`. -/
noncomputable def chi (Adj : V → V → Prop) (a b v : V) : ZMod 2 := e Adj a v + e Adj b v

include hcompat in
lemma chi_root {a b r : V} (hab : a ≠ b) (hpair : xv a + xv b ∈ Y)
    (hr : xv r ∈ Y) (hra : r ≠ a) (hrb : r ≠ b) :
    chi Adj a b r = 0 := by
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (hcompat _ hpair _ hr)
  have hcoord_a := congrFun (congrArg DFunLike.coe hαβ) a
  have hcoord_b := congrFun (congrArg DFunLike.coe hαβ) b
  have hxr_a : xv r a = 0 := by simp [xv_apply, hra]
  have hxr_b : xv r b = 0 := by simp [xv_apply, hrb]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    pair_apply_self hab, pair_apply_self_right hab, hxr_a, hxr_b,
    bmap_apply, phi_xv, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    at hcoord_a hcoord_b
  -- hcoord_a : α = e a r, hcoord_b : α = e b r
  rw [chi, ← hcoord_a, ← hcoord_b]
  exact zmod2_add_self α

include hcompat hsymm in
lemma chi_disjoint {a b v w : V} (hab : a ≠ b) (hpair : xv a + xv b ∈ Y)
    (hvw : v ≠ w) (hpair' : xv v + xv w ∈ Y)
    (hva : v ≠ a) (hvb : v ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    chi Adj a b v = chi Adj a b w := by
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (hcompat _ hpair _ hpair')
  have hcoord_v := congrFun (congrArg DFunLike.coe hαβ) v
  have hcoord_w := congrFun (congrArg DFunLike.coe hαβ) w
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    pair_apply_of_ne hva hvb, pair_apply_of_ne hwa hwb,
    pair_apply_self hvw, pair_apply_self_right hvw,
    bmap_apply, phi_add, phi_xv, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    at hcoord_v hcoord_w
  -- hcoord_v : β = e v a + e v b, hcoord_w : β = e w a + e w b
  rw [chi, chi, e_symm hsymm a v, e_symm hsymm b v,
    e_symm hsymm a w, e_symm hsymm b w, ← hcoord_v, ← hcoord_w]

include hindep hspan hcompat hsymm hext in
/-- `χ_e` vanishes outside the component of `e`. -/
lemma chi_eq_zero_of_not_reachable {a b v : V} (hab : a ≠ b)
    (hpair : xv a + xv b ∈ Y) (hv : ¬ (Fgraph Y).Reachable a v) :
    chi Adj a b v = 0 := by
  obtain ⟨r, hr, hreach⟩ := root_exists hindep hspan hcompat hsymm hext v
  have hr_not : ¬ (Fgraph Y).Reachable a r := by
    intro har
    exact hv (har.trans hreach.symm)
  have hra : r ≠ a := by
    intro h; apply hr_not; rw [h]
  have hrb : r ≠ b := by
    intro h
    apply hr_not
    rw [h]
    exact ⟨SimpleGraph.Walk.cons ⟨hab, hpair⟩ SimpleGraph.Walk.nil⟩
  have hchi_r : chi Adj a b r = 0 := chi_root hcompat hab hpair hr hra hrb
  obtain ⟨p⟩ := hreach.symm
  -- Induction along the walk from `r` to `v`.
  have key : ∀ {x y : V}, (Fgraph Y).Walk x y →
      ¬ (Fgraph Y).Reachable a y → ¬ (Fgraph Y).Reachable a x →
      chi Adj a b x = 0 → chi Adj a b y = 0 := by
    intro x y p
    induction p with
    | nil => intro _ _ h; exact h
    | cons hxy p ih =>
      rename_i z
      intro hy_not hx_not hchi
      obtain ⟨hxy_ne, hxy_pair⟩ := hxy
      have hy_not' : ¬ (Fgraph Y).Reachable a z := by
        intro hay
        exact hy_not (hay.trans p.reachable)
      have hxa : x ≠ a := by
        intro h; apply hx_not; rw [h]; exact SimpleGraph.Reachable.refl a
      have hxb : x ≠ b := by
        intro h
        apply hx_not
        rw [h]
        exact ⟨SimpleGraph.Walk.cons ⟨hab, hpair⟩ SimpleGraph.Walk.nil⟩
      have hya : z ≠ a := by
        intro h; apply hy_not'; rw [h]; exact SimpleGraph.Reachable.refl a
      have hyb : z ≠ b := by
        intro h
        apply hy_not'
        rw [h]
        exact ⟨SimpleGraph.Walk.cons ⟨hab, hpair⟩ SimpleGraph.Walk.nil⟩
      have hchi_y : chi Adj a b z = 0 := by
        rw [← hchi]
        exact chi_disjoint hcompat hsymm hab hpair hxy_ne hxy_pair
          hxa hxb hya hyb
      exact ih hy_not hy_not' hchi_y
  exact key p hv hr_not hchi_r

include hindep hspan hcompat hsymm hext in
/-- If `F` has an edge, `F` is connected (§4 of the paper). -/
lemma connected_of_edge {a b : V} (hab : a ≠ b) (hpair : xv a + xv b ∈ Y)
    (v : V) : (Fgraph Y).Reachable a v := by
  by_contra hv
  obtain ⟨r, hr, hreach⟩ := root_exists hindep hspan hcompat hsymm hext v
  have hr_not : ¬ (Fgraph Y).Reachable a r := by
    intro har
    exact hv (har.trans hreach.symm)
  have hra : r ≠ a := by
    intro h; apply hr_not; rw [h]
  have hrb : r ≠ b := by
    intro h
    apply hr_not
    rw [h]
    exact ⟨SimpleGraph.Walk.cons ⟨hab, hpair⟩ SimpleGraph.Walk.nil⟩
  -- Adjacency to `r` is constant on the component of `a`.
  have hadj_const : ∀ x, (Fgraph Y).Reachable a x → e Adj x r = e Adj a r := by
    have key : ∀ {x y : V}, (Fgraph Y).Walk x y →
        (Fgraph Y).Reachable a x → e Adj x r = e Adj y r := by
      intro x y p
      induction p with
      | nil => intro _; rfl
      | cons hxy p ih =>
        rename_i z
        intro hx
        obtain ⟨hxy_ne, hxy_pair⟩ := hxy
        have hy : (Fgraph Y).Reachable a z :=
          hx.trans ⟨SimpleGraph.Walk.cons ⟨hxy_ne, hxy_pair⟩ SimpleGraph.Walk.nil⟩
        have hxr : r ≠ x := by
          intro h; apply hr_not; rw [h]; exact hx
        have hyr : r ≠ z := by
          intro h; apply hr_not; rw [h]; exact hy
        have hchi : chi Adj x z r = 0 :=
          chi_root hcompat hxy_ne hxy_pair hr hxr hyr
        have heq : e Adj _ r = e Adj _ r := eq_of_add_eq_zero hchi
        rw [heq]
        exact ih hy
    intro x hx
    obtain ⟨p⟩ := hx
    exact (key p (SimpleGraph.Reachable.refl a)).symm
  -- A Rado vertex with `χ_e = 1` and adjacency to `r` different from `a`'s.
  by_cases har : Adj a r
  · obtain ⟨j, hj, hAdjA, hAdjB⟩ := hext {a} {b, r} (by
      rw [Finset.disjoint_singleton_left]
      simp [hab, Ne.symm hra])
    have hja : Adj j a := hAdjA a (Finset.mem_singleton_self a)
    have hjb : ¬ Adj j b := hAdjB b (by simp)
    have hjr : ¬ Adj j r := hAdjB r (by simp)
    have hchi_j : chi Adj a b j = 1 := by
      rw [chi, e_eq_one_iff.mpr (hsymm j a hja),
        e_eq_zero_iff.mpr (fun h => hjb (hsymm b j h))]
      simp
    have hreach_j : (Fgraph Y).Reachable a j := by
      by_contra hnot
      rw [chi_eq_zero_of_not_reachable hindep hspan hcompat hsymm hext
        hab hpair hnot] at hchi_j
      exact zmod2_zero_ne_one hchi_j
    have hconst := hadj_const j hreach_j
    rw [e_eq_zero_iff.mpr hjr,
      e_eq_one_iff.mpr har] at hconst
    exact zmod2_zero_ne_one hconst
  · obtain ⟨j, hj, hAdjA, hAdjB⟩ := hext {a, r} {b} (by
      rw [Finset.disjoint_singleton_right]
      simp [Ne.symm hab, Ne.symm hrb])
    have hja : Adj j a := hAdjA a (by simp)
    have hjr : Adj j r := hAdjA r (by simp)
    have hjb : ¬ Adj j b := hAdjB b (Finset.mem_singleton_self b)
    have hchi_j : chi Adj a b j = 1 := by
      rw [chi, e_eq_one_iff.mpr (hsymm j a hja),
        e_eq_zero_iff.mpr (fun h => hjb (hsymm b j h))]
      simp
    have hreach_j : (Fgraph Y).Reachable a j := by
      by_contra hnot
      rw [chi_eq_zero_of_not_reachable hindep hspan hcompat hsymm hext
        hab hpair hnot] at hchi_j
      exact zmod2_zero_ne_one hchi_j
    have hconst := hadj_const j hreach_j
    rw [e_eq_one_iff.mpr hjr,
      e_eq_zero_iff.mpr har] at hconst
    exact zmod2_one_ne_zero hconst

end Forest

/-! ### Necessity, part 3: the connected support tree is a star -/

section Star

variable {Y : Set (W V)}
variable (hindep : LinearIndependent (ZMod 2) (fun y : Y => (y : W V)))
variable (hspan : Submodule.span (ZMod 2) Y = ⊤)
variable (hcompat : ∀ y ∈ Y, ∀ z ∈ Y,
  bmap Adj y z ∈ Submodule.span (ZMod 2) {y, z})
variable (hsymm : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
variable (hext : ∀ A B : Finset V, Disjoint A B →
  ∃ j, j ∉ A ∪ B ∧ (∀ a ∈ A, Adj j a) ∧ ∀ b ∈ B, ¬ Adj j b)

include hindep hspan hcompat hsymm hext in
/-- `F` contains no path of length three (§5 of the paper). -/
lemma no_p4 {v₀ v₁ v₂ v₃ : V}
    (h01 : (Fgraph Y).Adj v₀ v₁) (h12 : (Fgraph Y).Adj v₁ v₂)
    (h23 : (Fgraph Y).Adj v₂ v₃)
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃) : False := by
  obtain ⟨h01ne, h01pair⟩ := h01
  obtain ⟨h12ne, h12pair⟩ := h12
  obtain ⟨h23ne, h23pair⟩ := h23
  set η := chi Adj v₀ v₁ v₂ with hη
  set θ := chi Adj v₂ v₃ v₀ with hθ
  have hchi_e3 : chi Adj v₀ v₁ v₃ = η :=
    (chi_disjoint hcompat hsymm h01ne h01pair h23ne h23pair
      (Ne.symm h02) (Ne.symm h12ne) (Ne.symm h03) (Ne.symm h13)).symm
  have hchi_f1 : chi Adj v₂ v₃ v₁ = θ :=
    (chi_disjoint hcompat hsymm h23ne h23pair h01ne h01pair
      h02 h03 h12ne h13).symm
  -- Every vertex satisfies `χ_f = θ` or `χ_e = η` (walk induction to `v₀`).
  have key : ∀ {x y : V}, (Fgraph Y).Walk x y → y = v₀ →
      chi Adj v₂ v₃ x = θ ∨ chi Adj v₀ v₁ x = η := by
    intro x y p
    induction p with
    | nil =>
      intro hy
      exact Or.inl (by rw [hy])
    | cons hxy p ih =>
      rename_i x y z
      intro hz
      obtain ⟨hxy_ne, hxy_pair⟩ := hxy
      have ih' := ih hz
      by_cases hx0 : x = v₀
      · exact Or.inl (by rw [hx0])
      by_cases hx1 : x = v₁
      · exact Or.inl (by rw [hx1]; exact hchi_f1)
      by_cases hx2 : x = v₂
      · exact Or.inr (by rw [hx2])
      by_cases hx3 : x = v₃
      · exact Or.inr (by rw [hx3]; exact hchi_e3)
      by_cases hy0 : y = v₀
      · refine Or.inl ?_
        have h := chi_disjoint hcompat hsymm h23ne h23pair hxy_ne hxy_pair
          hx2 hx3 (by rw [hy0]; exact h02) (by rw [hy0]; exact h03)
        rw [hy0] at h
        exact h
      by_cases hy1 : y = v₁
      · refine Or.inl ?_
        have h := chi_disjoint hcompat hsymm h23ne h23pair hxy_ne hxy_pair
          hx2 hx3 (by rw [hy1]; exact h12ne) (by rw [hy1]; exact h13)
        rw [hy1, hchi_f1] at h
        exact h
      by_cases hy2 : y = v₂
      · refine Or.inr ?_
        have h := chi_disjoint hcompat hsymm h01ne h01pair hxy_ne hxy_pair
          hx0 hx1 (by rw [hy2]; exact Ne.symm h02) (by rw [hy2]; exact Ne.symm h12ne)
        rw [hy2] at h
        exact h
      by_cases hy3 : y = v₃
      · refine Or.inr ?_
        have h := chi_disjoint hcompat hsymm h01ne h01pair hxy_ne hxy_pair
          hx0 hx1 (by rw [hy3]; exact Ne.symm h03) (by rw [hy3]; exact Ne.symm h13)
        rw [hy3, hchi_e3] at h
        exact h
      have hf : chi Adj v₂ v₃ x = chi Adj v₂ v₃ y :=
        chi_disjoint hcompat hsymm h23ne h23pair hxy_ne hxy_pair
          hx2 hx3 hy2 hy3
      have he : chi Adj v₀ v₁ x = chi Adj v₀ v₁ y :=
        chi_disjoint hcompat hsymm h01ne h01pair hxy_ne hxy_pair
          hx0 hx1 hy0 hy1
      rcases ih' with h | h
      · exact Or.inl (hf.trans h)
      · exact Or.inr (he.trans h)
  -- A Rado vertex violating both alternatives.
  have hreach : ∀ x, (Fgraph Y).Reachable x v₀ := by
    intro x
    exact (connected_of_edge hindep hspan hcompat hsymm hext
      h01ne h01pair x).symm
  have hcontra : ∀ j, chi Adj v₀ v₁ j = 1 + η → chi Adj v₂ v₃ j = 1 + θ →
      False := by
    intro j hje hjf
    obtain ⟨p⟩ := hreach j
    rcases key p rfl with h | h
    · rw [hjf] at h
      exact one_add_ne_self θ h
    · rw [hje] at h
      exact one_add_ne_self η h
  rcases zmod2_cases η with hη0 | hη1 <;> rcases zmod2_cases θ with hθ0 | hθ1
  · obtain ⟨j, hj, hAdjA, hAdjB⟩ := hext {v₀, v₂} {v₁, v₃} (by
      simp [Finset.disjoint_left, h01ne, h03, Ne.symm h12ne, h23ne])
    apply hcontra j
    · rw [chi, e_eq_one_iff.mpr (hsymm j v₀ (hAdjA v₀ (by simp))),
        e_eq_zero_iff.mpr (fun h => hAdjB v₁ (by simp) (hsymm v₁ j h)), hη0]
    · rw [chi, e_eq_one_iff.mpr (hsymm j v₂ (hAdjA v₂ (by simp))),
        e_eq_zero_iff.mpr (fun h => hAdjB v₃ (by simp) (hsymm v₃ j h)), hθ0]
  · obtain ⟨j, hj, hAdjA, hAdjB⟩ := hext {v₀} {v₁, v₂, v₃} (by
      simp [Finset.disjoint_left, h01ne, h02, h03])
    apply hcontra j
    · rw [chi, e_eq_one_iff.mpr (hsymm j v₀ (hAdjA v₀ (by simp))),
        e_eq_zero_iff.mpr (fun h => hAdjB v₁ (by simp) (hsymm v₁ j h)), hη0]
    · rw [chi, e_eq_zero_iff.mpr (fun h => hAdjB v₂ (by simp) (hsymm v₂ j h)),
        e_eq_zero_iff.mpr (fun h => hAdjB v₃ (by simp) (hsymm v₃ j h)), hθ1]
      decide
  · obtain ⟨j, hj, hAdjA, hAdjB⟩ := hext {v₂} {v₀, v₁, v₃} (by
      simp [Finset.disjoint_left, Ne.symm h02, Ne.symm h12ne, h23ne])
    apply hcontra j
    · rw [chi, e_eq_zero_iff.mpr (fun h => hAdjB v₀ (by simp) (hsymm v₀ j h)),
        e_eq_zero_iff.mpr (fun h => hAdjB v₁ (by simp) (hsymm v₁ j h)), hη1]
      decide
    · rw [chi, e_eq_one_iff.mpr (hsymm j v₂ (hAdjA v₂ (by simp))),
        e_eq_zero_iff.mpr (fun h => hAdjB v₃ (by simp) (hsymm v₃ j h)), hθ0]
  · obtain ⟨j, hj, hAdjA, hAdjB⟩ := hext ∅ {v₀, v₁, v₂, v₃} (by simp)
    apply hcontra j
    · rw [chi, e_eq_zero_iff.mpr (fun h => hAdjB v₀ (by simp) (hsymm v₀ j h)),
        e_eq_zero_iff.mpr (fun h => hAdjB v₁ (by simp) (hsymm v₁ j h)), hη1]
      decide
    · rw [chi, e_eq_zero_iff.mpr (fun h => hAdjB v₂ (by simp) (hsymm v₂ j h)),
        e_eq_zero_iff.mpr (fun h => hAdjB v₃ (by simp) (hsymm v₃ j h)), hθ1]
      decide

/-- An edge of `F` dominates: every vertex is an endpoint or adjacent
to an endpoint. -/
include hindep hspan hcompat hsymm hext in
lemma dominating {a b : V} (hab : a ≠ b) (hpair : xv a + xv b ∈ Y) (v : V) :
    v = a ∨ v = b ∨ (Fgraph Y).Adj v a ∨ (Fgraph Y).Adj v b := by
  have hreach : (Fgraph Y).Reachable v a :=
    (connected_of_edge hindep hspan hcompat hsymm hext hab hpair v).symm
  obtain ⟨p⟩ := hreach
  have key : ∀ {x y : V}, (Fgraph Y).Walk x y → y = a →
      x = a ∨ x = b ∨ (Fgraph Y).Adj x a ∨ (Fgraph Y).Adj x b := by
    intro x y p
    induction p with
    | nil =>
      intro hy
      exact Or.inl hy
    | cons hxy p ih =>
      rename_i x y z
      intro hz
      rcases ih hz with rfl | rfl | hya | hyb
      · exact Or.inr (Or.inr (Or.inl hxy))
      · exact Or.inr (Or.inr (Or.inr hxy))
      · by_cases hx : x = a ∨ x = b ∨ (Fgraph Y).Adj x a ∨ (Fgraph Y).Adj x b
        · exact hx
        · push_neg at hx
          obtain ⟨hxa, hxb, -, hxnb⟩ := hx
          exfalso
          have hyb : y ≠ b := by
            intro h
            apply hxnb
            rw [← h]
          exact no_p4 hindep hspan hcompat hsymm hext hxy hya
            ⟨hab, hpair⟩ hxa hxb hyb
      · by_cases hx : x = a ∨ x = b ∨ (Fgraph Y).Adj x a ∨ (Fgraph Y).Adj x b
        · exact hx
        · push_neg at hx
          obtain ⟨hxa, hxb, hxna, -⟩ := hx
          exfalso
          have hya : y ≠ a := by
            intro h
            apply hxna
            rw [← h]
          exact no_p4 hindep hspan hcompat hsymm hext hxy hyb
            ⟨hab.symm, by rw [add_comm]; exact hpair⟩
            hxb hxa hya
  exact key p rfl

include hindep hspan hcompat hsymm hext in
/-- One endpoint of an edge of `F` is adjacent to every other vertex. -/
lemma exists_center {a b : V} (hab : a ≠ b) (hpair : xv a + xv b ∈ Y) :
    (∀ v ≠ a, (Fgraph Y).Adj v a) ∨ (∀ v ≠ b, (Fgraph Y).Adj v b) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨v, hva, hvna⟩, ⟨w, hwb, hwnb⟩⟩ := hcon
  have hvb : (Fgraph Y).Adj v b := by
    rcases dominating hindep hspan hcompat hsymm hext hab hpair v with
      h | h | h | h
    · exact absurd h hva
    · rw [h] at hvna
      exact absurd ⟨hab.symm, by rw [add_comm]; exact hpair⟩ hvna
    · exact absurd h hvna
    · exact h
  have hwa : (Fgraph Y).Adj w a := by
    rcases dominating hindep hspan hcompat hsymm hext hab hpair w with
      h | h | h | h
    · rw [h] at hwnb
      exact absurd ⟨hab, hpair⟩ hwnb
    · exact absurd h hwb
    · exact h
    · exact absurd h hwnb
  have hvw : v ≠ w := by
    intro h
    apply hvna
    rw [h]
    exact hwa
  exact no_p4 hindep hspan hcompat hsymm hext hvb
    ⟨hab.symm, by rw [add_comm]; exact hpair⟩ hwa.symm
    hva hvw (Ne.symm hwb)

include hindep hspan hcompat hsymm hext in
/-- Necessity: a compatible basis is standard or a star basis. -/
lemma eq_std_or_star :
    Y = stdBasis ∨ ∃ c, Y = starBasis c := by
  by_cases hedge : ∃ a b, a ≠ b ∧ xv a + xv b ∈ Y
  · obtain ⟨a, b, hab, hpair⟩ := hedge
    obtain ⟨c, hcenter⟩ : ∃ c, ∀ v ≠ c, (Fgraph Y).Adj v c := by
      rcases exists_center hindep hspan hcompat hsymm hext hab hpair with
        h | h
      · exact ⟨a, h⟩
      · exact ⟨b, h⟩
    right
    refine ⟨c, ?_⟩
    -- The centre is the unique root.
    have hc_root : xv c ∈ Y := by
      obtain ⟨r, hr, hreach⟩ := root_exists hindep hspan hcompat hsymm hext c
      suffices hrc : r = c by rw [← hrc]; exact hr
      by_contra hrc
      have hconst : ∀ v ≠ c, v ≠ r → e Adj c r = e Adj v r := by
        intro v hvc hvr
        have hchi : chi Adj c v r = 0 := by
          apply chi_root hcompat (Ne.symm hvc) _ hr hrc (Ne.symm hvr)
          have h := (hcenter v hvc).2
          rwa [add_comm] at h
        exact eq_of_add_eq_zero hchi
      obtain ⟨j, hj, hAdjA, -⟩ := hext {r} ∅ (by simp)
      have hjr : Adj j r := hAdjA r (Finset.mem_singleton_self r)
      have hj_ne : j ≠ r := by
        intro h
        apply hj
        simp [h]
      have he1 : e Adj c r = 1 := by
        by_cases hjc : j = c
        · rw [← hjc]
          exact e_eq_one_iff.mpr hjr
        · rw [hconst j hjc hj_ne]
          exact e_eq_one_iff.mpr hjr
      obtain ⟨k, hk, -, hAdjB⟩ := hext ∅ {r} (by simp)
      have hkr : ¬ Adj k r := hAdjB r (Finset.mem_singleton_self r)
      have hk_ne : k ≠ r := by
        intro h
        apply hk
        simp [h]
      have he0 : e Adj c r = 0 := by
        by_cases hkc : k = c
        · rw [← hkc]
          exact e_eq_zero_iff.mpr hkr
        · rw [hconst k hkc hk_ne]
          exact e_eq_zero_iff.mpr hkr
      rw [he1] at he0
      exact zmod2_one_ne_zero he0
    ext y
    constructor
    · intro hy
      rcases exists_single_or_pair hindep hspan hcompat hsymm hext hy with
        ⟨r, rfl⟩ | ⟨p, q, hpq, rfl⟩
      · have hrc : r = c := by
          apply root_unique hindep hy hc_root
          exact ((connected_of_edge hindep hspan hcompat hsymm hext
            hab hpair r).symm.trans
            (connected_of_edge hindep hspan hcompat hsymm hext hab hpair c))
        rw [hrc]
        exact Or.inl rfl
      · by_cases hpc : p = c
        · subst hpc
          exact Or.inr ⟨q, Ne.symm hpq, rfl⟩
        · by_cases hqc : q = c
          · subst hqc
            refine Or.inr ⟨p, hpc, ?_⟩
            rw [add_comm]
          · exfalso
            obtain ⟨u, hu, -, -⟩ := hext ∅ {c, p, q} (by simp)
            have huc : u ≠ c := by
              intro h; apply hu; simp [h]
            have hup : u ≠ p := by
              intro h; apply hu; simp [h]
            have huq : u ≠ q := by
              intro h; apply hu; simp [h]
            exact no_p4 hindep hspan hcompat hsymm hext
              (hcenter u huc)
              ⟨Ne.symm hpc, by
                have h := (hcenter p hpc).2
                rwa [add_comm] at h⟩
              ⟨hpq, hy⟩
              hup huq (Ne.symm hqc)
    · intro hy
      rcases hy with rfl | ⟨v, hvc, rfl⟩
      · exact hc_root
      · have h := (hcenter v hvc).2
        rwa [add_comm] at h
  · left
    push_neg at hedge
    ext y
    constructor
    · intro hy
      rcases exists_single_or_pair hindep hspan hcompat hsymm hext hy with
        ⟨v, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact ⟨v, rfl⟩
      · exact absurd hy (hedge a b hab)
    · rintro ⟨v, rfl⟩
      obtain ⟨r, hr, hreach⟩ := root_exists hindep hspan hcompat hsymm hext v
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => exact hr
      | cons hxy p =>
        exact absurd hxy.2 (hedge _ _ hxy.1)

end Star

/-! ### Sufficiency: the standard and star bases are compatible -/

section Sufficiency

variable (hsymm : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)

lemma span_stdBasis : Submodule.span (ZMod 2) (stdBasis : Set (W V)) = ⊤ := by
  have h := (Finsupp.basisSingleOne (R := ZMod 2) (ι := V)).span_eq
  rw [Finsupp.coe_basisSingleOne] at h
  exact h

include hsymm hirr in
lemma stdBasis_compatible : IsCompatibleBasis Adj (stdBasis : Set (W V)) := by
  refine ⟨?_, span_stdBasis, ?_⟩
  · -- Linear independence of the range of `xv`.
    rw [linearIndependent_iff]
    intro l hl
    ext ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := hy
    have hcoord := congrFun (congrArg DFunLike.coe hl) v
    rw [Finsupp.linearCombination_apply] at hcoord
    simp only [Finsupp.sum_apply, Finsupp.zero_apply] at hcoord
    change (∑ a ∈ l.support, (l a • (a : W V)) v) = 0 at hcoord
    rw [Finset.sum_eq_single ⟨xv v, ⟨v, rfl⟩⟩] at hcoord
    · simp only [Finsupp.smul_apply, smul_eq_mul] at hcoord
      have : xv v v = 1 := by simp [xv_apply]
      rw [this, mul_one] at hcoord
      simpa using hcoord
    · rintro ⟨y, hy⟩ _ hne
      obtain ⟨u, rfl⟩ := hy
      have huv : u ≠ v := by
        intro h
        apply hne
        rw [h]
      simp [Finsupp.smul_apply, xv_apply, huv]
    · intro hnotmem
      simp [Finsupp.notMem_support_iff.mp hnotmem]
  · rintro y ⟨a, rfl⟩ z ⟨b, rfl⟩
    rw [bmap_xv_xv hsymm hirr]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)

include hsymm hirr in
lemma starBasis_compatible (c : V) :
    IsCompatibleBasis Adj (starBasis c : Set (W V)) := by
  have hmem_center : xv c ∈ starBasis c := Or.inl rfl
  have hmem_pair : ∀ v ≠ c, xv c + xv v ∈ starBasis c :=
    fun v hv => Or.inr ⟨v, hv, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Linear independence.
    rw [linearIndependent_iff]
    intro l hl
    have hcoeff_pair : ∀ v (hv : v ≠ c), l ⟨xv c + xv v, hmem_pair v hv⟩ = 0 := by
      intro v hv
      have hcoord := congrFun (congrArg DFunLike.coe hl) v
      rw [Finsupp.linearCombination_apply] at hcoord
      simp only [Finsupp.sum_apply, Finsupp.zero_apply] at hcoord
      change (∑ a ∈ l.support, (l a • (a : W V)) v) = 0 at hcoord
      rw [Finset.sum_eq_single ⟨xv c + xv v, hmem_pair v hv⟩] at hcoord
      · simp only [Finsupp.smul_apply, smul_eq_mul] at hcoord
        rw [pair_apply_self_right (Ne.symm hv), mul_one] at hcoord
        simpa using hcoord
      · rintro ⟨y, hy⟩ _ hne
        simp only [Finsupp.smul_apply, smul_eq_mul]
        rcases hy with rfl | ⟨u, hu, rfl⟩
        · simp [xv_apply, Ne.symm hv]
        · have huv : u ≠ v := by
            intro h
            apply hne
            exact Subtype.ext (by rw [h])
          rw [pair_apply_of_ne hv (Ne.symm huv), mul_zero]
      · intro hnotmem
        simp [Finsupp.notMem_support_iff.mp hnotmem]
    ext ⟨y, hy⟩
    rcases hy with rfl | ⟨v, hv, rfl⟩
    · -- Centre coefficient: all pair coefficients vanish.
      have hl_eq : l = Finsupp.single ⟨xv c, hmem_center⟩
          (l ⟨xv c, hmem_center⟩) := by
        ext ⟨y, hy⟩
        rcases hy with rfl | ⟨v, hv, rfl⟩
        · simp
        · rw [hcoeff_pair v hv, Finsupp.single_apply, if_neg]
          intro h
          have hval := congrArg Subtype.val h
          have hc := congrFun (congrArg DFunLike.coe hval) v
          rw [pair_apply_self_right (Ne.symm hv)] at hc
          simp [xv_apply, Ne.symm hv] at hc
          exact zmod2_one_ne_zero hc
      rw [hl_eq, Finsupp.linearCombination_single] at hl
      have hcoord := congrFun (congrArg DFunLike.coe hl) c
      simp only [Finsupp.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have : xv c c = 1 := by simp [xv_apply]
      rw [this, mul_one] at hcoord
      simpa using hcoord
    · simpa using hcoeff_pair v hv
  · -- Spanning: every `x_v` is in the span.
    apply eq_top_iff.mpr
    rw [← span_stdBasis]
    apply Submodule.span_le.mpr
    rintro y ⟨v, rfl⟩
    by_cases hvc : v = c
    · subst hvc
      exact Submodule.subset_span hmem_center
    · have heq : xv v = (xv c + xv v) + xv c := by
        calc xv v = xv v + (xv c + xv c) := by rw [vec_add_self, add_zero]
          _ = (xv c + xv v) + xv c := by abel
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.subset_span (hmem_pair v hvc))
        (Submodule.subset_span hmem_center)
  · -- Compatibility.
    intro y hy z hz
    rcases hy with rfl | ⟨u, hu, rfl⟩ <;> rcases hz with rfl | ⟨v, hv, rfl⟩
    · rw [bmap_self]
      exact Submodule.zero_mem _
    · have heq : bmap Adj (xv c) (xv c + xv v)
          = e Adj c v • (xv c + xv v) := by
        rw [bmap_add_right, bmap_self, bmap_xv_xv hsymm hirr, zero_add]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have heq : bmap Adj (xv c + xv u) (xv c)
          = e Adj u c • (xv c + xv u) := by
        rw [bmap_add_left, bmap_self, bmap_xv_xv hsymm hirr, zero_add,
          add_comm (xv u) (xv c)]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have heq : bmap Adj (xv c + xv u) (xv c + xv v)
          = e Adj c v • (xv c + xv v) + e Adj u c • (xv c + xv u)
            + e Adj u v • ((xv c + xv u) + (xv c + xv v)) := by
        rw [bmap_add_left, bmap_add_right, bmap_add_right, bmap_self,
          bmap_xv_xv hsymm hirr, bmap_xv_xv hsymm hirr, bmap_xv_xv hsymm hirr]
        have hsum : xv u + xv v = (xv c + xv u) + (xv c + xv v) := by
          calc xv u + xv v = (xv u + xv v) + (xv c + xv c) := by
                rw [vec_add_self, add_zero]
            _ = (xv c + xv u) + (xv c + xv v) := by abel
        rw [hsum, add_comm (xv u) (xv c)]
        module
      rw [heq]
      apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · apply Submodule.smul_mem
        apply Submodule.add_mem
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)

end Sufficiency

/-- **Classification theorem.** Under the Rado extension property,
the compatible bases are exactly the standard basis and the star bases. -/
theorem compatible_basis_classification
    (hsymm : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a)
    (hext : ∀ A B : Finset V, Disjoint A B →
      ∃ j, j ∉ A ∪ B ∧ (∀ a ∈ A, Adj j a) ∧ ∀ b ∈ B, ¬ Adj j b)
    (Y : Set (W V)) :
    IsCompatibleBasis Adj Y ↔ Y = stdBasis ∨ ∃ c, Y = starBasis c := by
  constructor
  · rintro ⟨hindep, hspan, hcompat⟩
    exact eq_std_or_star hindep hspan hcompat hsymm hext
  · rintro (rfl | ⟨c, rfl⟩)
    · exact stdBasis_compatible hsymm hirr
    · exact starBasis_compatible hsymm hirr c

end RadoBilinear
