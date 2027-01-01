module

public import WadgeUnionBounds
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# 从最终为零序列到 Σ⁰₃ 完备的可数并

对应纸稿 §1、§5 的具体完备集。用闭集与有限前缀圆柱是否相交，
确定当前最早尚未被排除的闭集；记录候选编号的变化即得所需归约。
-/

@[expose] public section

namespace WadgeUnion

open Set PiNat

/-- 最终为零的 Baire 序列。 -/
def W_H : Set X := {x | ∃ N, ∀ n ≥ N, x n = 0}

/-- Mathlib 用 IsGδ 表示可数开交；其补类恰为 Fσ。 -/
theorem W_H_compl_gdelta : IsGδ W_Hᶜ := by
  let S (N : ℕ) : Set X := ⋂ (n : ℕ) (_ : N ≤ n), (fun x : X => x n) ⁻¹' {0}
  have hc (N : ℕ) : IsClosed (S N) := isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply n)
  have he : W_H = ⋃ N, S N := by ext x; simp [W_H, S]
  rw [he, compl_iUnion]
  exact .iInter_of_isOpen fun N => (hc N).isOpen_compl

/-- 每个 Fσ 集均连续归约到最终为零序列；采用纸稿的有限前缀判别法。 -/
theorem W_H_complete (C : ℕ → Set X) (hc : ∀ k, IsClosed (C k)) :
    W_red (⋃ k, C k) W_H := by
  classical
  let q (x : X) (n k : ℕ) := n < k ∨ (C k ∩ cylinder x n).Nonempty
  have ex (x : X) (n : ℕ) : ∃ k, q x n k := ⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩
  let j (x : X) (n : ℕ) := Nat.find (ex x n)
  have hm (x : X) : Monotone (j x) := by
    intro n m h
    apply Nat.find_min'
    rcases Nat.find_spec (ex x m) with he | ⟨y, hy, hy'⟩
    · exact Or.inl (lt_of_le_of_lt h he)
    · exact Or.inr ⟨y, hy, cylinder_anti x h hy'⟩
  have hj (n : ℕ) : Continuous (fun x : X => j x n) := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    refine ⟨cylinder x n, isOpen_cylinder _ _ _, self_mem_cylinder _ _, fun y hy => ?_⟩
    exact Nat.find_congr' (fun {_} => by simp only [q, mem_cylinder_iff_eq.mp hy])
  let F (x : X) (n : ℕ) : ℕ := if j x n = j x (n+1) then 0 else 1
  have hF : Continuous F := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun p : ℕ × ℕ => if p.1 = p.2 then 0 else (1 : ℕ))).comp
      ((hj n).prodMk (hj (n+1)))
  refine ⟨F, hF, fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨k, hx⟩ := mem_iUnion.mp h
    have hb : BddAbove (range (j x)) :=
      ⟨k, by rintro _ ⟨n, rfl⟩; exact Nat.find_min' (ex x n) (Or.inr ⟨x, hx, self_mem_cylinder _ _⟩)⟩
    obtain ⟨N, hN⟩ := Nat.sSup_mem (range_nonempty (j x)) hb
    have hs (n : ℕ) (hn : N ≤ n) : j x n = j x N :=
      le_antisymm (hN ▸ le_csSup hb (mem_range_self n)) (hm x hn)
    exact ⟨N, fun n hn => by simp [F, hs n hn, hs (n+1) (Nat.le_succ_of_le hn)]⟩
  · rintro ⟨N, hN⟩
    have hs (n : ℕ) (hn : N ≤ n) : j x n = j x N := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have he : j x n = j x (n+1) := by simpa [F] using hN n hn
        exact he.symm.trans ih
    refine mem_iUnion.mpr ⟨j x N, ?_⟩
    by_contra hx
    obtain ⟨k, hk⟩ := exists_disjoint_cylinder (hc _) hx
    let m := max N (max k (j x N))
    have hNm : N ≤ m := le_max_left ..
    have hkm : k ≤ m := (le_max_left ..).trans (le_max_right ..)
    have hjm : j x N ≤ m := (le_max_right ..).trans (le_max_right ..)
    have he : q x m (j x N) := hs m hNm ▸ Nat.find_spec (ex x m)
    rcases he with h | ⟨y, hy, hy'⟩
    · exact (not_lt_of_ge hjm) h
    · exact disjoint_left.mp hk hy (cylinder_anti x hkm hy')

/-- Σ⁰₃ 的原始定义：可数个 Gδ 集之并。 -/
def W_sigma3 (S : Set X) : Prop :=
  ∃ C : ℕ → Set X, (∀ n, IsGδ (C n)) ∧ S = ⋃ n, C n

/-- 忽略偶数行，奇数各行是否不是最终为零？ -/
def W_V : Set X := {x | ∃ n : ℕ, W_rows x (true, n) ∉ W_H}

/-- §5 的具体例子：所有操作数与 Hᶜ **普通** Wadge 等价，
其并是 Σ⁰₃ 集，且所有 Σ⁰₃ 集都普通归约到这个并。 -/
theorem W_V_complete :
    (∃ A : ℕ → Set X, (∀ n, W_red (A n) W_Hᶜ ∧ W_red W_Hᶜ (A n)) ∧
       (⋃ n, A n) = W_V) ∧ W_sigma3 W_V ∧ ∀ S, W_sigma3 S → W_red S W_V := by
  let A (n : ℕ) := (fun x => W_rows x (true, n)) ⁻¹' W_Hᶜ
  have hA (n : ℕ) : Continuous (fun x => W_rows x (true,n)) :=
    (continuous_apply _).comp W_rows.continuous
  have hU : (⋃ n, A n) = W_V := by ext x; exact mem_iUnion
  refine ⟨⟨A, fun n => ?_, hU⟩, ⟨A, fun n => W_H_compl_gdelta.preimage (hA n), hU.symm⟩, ?_⟩
  · refine ⟨⟨_, hA n, fun _ => Iff.rfl⟩, ⟨fun x => W_rows.symm (fun _ => x),
      W_rows.symm.continuous.comp (continuous_pi fun _ => continuous_id), fun x => ?_⟩⟩
    change x ∉ W_H ↔ W_rows (W_rows.symm (fun _ => x)) (true, n) ∉ W_H
    rw [W_rows.apply_symm_apply]
  · rintro S ⟨B, hB, rfl⟩
    have h (n : ℕ) : W_red (B n) W_Hᶜ := by
      obtain ⟨D, hD, hd⟩ := (hB n).eq_iInter_nat
      obtain ⟨f, hf, he⟩ := W_H_complete (fun k => (D k)ᶜ) (fun k => (hD k).isClosed_compl)
      refine ⟨f, hf, fun x => ?_⟩
      rw [hd]
      simpa [mem_iInter, mem_iUnion] using not_congr (he x)
    choose f hf he using h
    refine ⟨fun x => W_rows.symm (fun i => f i.2 x),
      W_rows.symm.continuous.comp (continuous_pi fun i => hf i.2), fun x => ?_⟩
    change x ∈ ⋃ n, B n ↔ ∃ n, W_rows (W_rows.symm (fun i => f i.2 x)) (true,n) ∉ W_H
    simp only [mem_iUnion, W_rows.apply_symm_apply]
    exact exists_congr fun n => he n x


private theorem W_s3_pre {A : Set X} (h : W_sigma3 A) {f : X → X} (hf : Continuous f) :
    W_sigma3 (f ⁻¹' A) := by
  obtain ⟨C, hc, rfl⟩ := h
  exact ⟨fun n => f ⁻¹' C n, fun n => (hc n).preimage hf, preimage_iUnion⟩

private theorem W_s3_algebra {A B : Set X} (ha : W_sigma3 A) (hb : W_sigma3 B) :
    W_sigma3 (A ∪ B) ∧ W_sigma3 (A ∩ B) := by
  obtain ⟨C, hc, rfl⟩ := ha
  obtain ⟨D, hd, rfl⟩ := hb
  constructor
  · refine ⟨fun n => C n ∪ D n, fun n => (hc n).union (hd n), ?_⟩
    ext x
    simp [exists_or]
  · refine ⟨fun t => C (Nat.unpair t).1 ∩ D (Nat.unpair t).2,
      fun t => (hc _).inter (hd _), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨Nat.pair i j, by simpa using And.intro hi hj⟩
    · rintro ⟨t, hi, hj⟩
      exact ⟨⟨_, hi⟩, ⟨_, hj⟩⟩

/-- 显式对角化：Σ⁰₃ 完备集 V 的补集不可能仍是 Σ⁰₃。
一个实数可为每个 (i,j) 指定一列基开集，因而编码任意 Σ⁰₃ 集。 -/
theorem W_V_compl_not_sigma3 : ¬ W_sigma3 W_Vᶜ := by
  classical
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis X
  let e (i j k : ℕ) := Nat.pair i (Nat.pair j k)
  let U (t x : X) := ∃ i, ∀ j, ∃ k, t (e i j k) ≠ 0 ∧ x ∈ B k
  have universal (S : Set X) (h : W_sigma3 S) : ∃ t, ∀ x, x ∈ S ↔ U t x := by
    obtain ⟨C, hc, rfl⟩ := h
    choose O ho he using (fun i => (hc i).eq_iInter_nat)
    let t (m : ℕ) : ℕ :=
      let ij := Nat.unpair m
      let jk := Nat.unpair ij.2
      if B jk.2 ⊆ O ij.1 jk.1 then 1 else 0
    have ht (i j k : ℕ) : t (e i j k) ≠ 0 ↔ B k ⊆ O i j := by simp [t, e]
    refine ⟨t, fun x => ?_⟩
    simp only [U, mem_iUnion, he, mem_iInter, ht]
    apply exists_congr
    intro i
    apply forall_congr'
    intro j
    constructor
    · intro hx
      obtain ⟨_, ⟨k, rfl⟩, h₁, h₂⟩ := hB.exists_subset_of_mem_open hx (ho i j)
      exact ⟨k, h₂, h₁⟩
    · rintro ⟨_, h₁, h₂⟩
      exact h₁ h₂
  let D : Set X := {x | U x x}
  have hD : W_sigma3 D := by
    let O (i j k : ℕ) : Set X := {x | x (e i j k) ≠ 0} ∩ B k
    have ho (i j k : ℕ) : IsOpen (O i j k) :=
      (isOpen_ne_fun (continuous_apply _) continuous_const).inter (hB.isOpen (mem_range_self k))
    refine ⟨fun i => ⋂ j, ⋃ k, O i j k,
      fun i => .iInter_of_isOpen (fun j => isOpen_iUnion (ho i j)), ?_⟩
    ext x
    simp [D, U, O]
  intro hV
  obtain ⟨f, hf, he⟩ := W_V_complete.2.2 _ hD
  have eqv : Dᶜ = f ⁻¹' W_Vᶜ := Set.ext (fun x => not_congr (he x))
  obtain ⟨t, ht⟩ := universal Dᶜ (eqv ▸ W_s3_pre hV hf)
  exact not_iff_self (ht t)

/-- 二元有符号并 U 与其补都是 Σ⁰₃，可数并 V 则严格超过 U 的粗度；
拼成 U 的两个操作数确实都与 H 同粗度。 -/
theorem W_two_lt_countable :
    ∃ A B : Set X, W_eq A W_H ∧ W_eq B W_H ∧ A ∪ B = W_bin false true W_H ∧
      W_red (A ∪ B) W_V ∧ ¬ W_co W_V (A ∪ B) := by
  let l := fun x : X => (W_axes x).1
  let r := fun x : X => (W_axes x).2
  let d := fun x : X => W_axes.symm (x, x)
  have hl : Continuous l := continuous_fst.comp W_axes.continuous
  have hr : Continuous r := continuous_snd.comp W_axes.continuous
  have hd : Continuous d := W_axes.symm.continuous.comp (continuous_id.prodMk continuous_id)
  let A := l ⁻¹' W_H
  let B := r ⁻¹' W_Hᶜ
  refine ⟨A, B, W_cylinder false W_H l d hl hd
    (fun x => congrArg Prod.fst (W_axes.apply_symm_apply (x,x))),
    W_cylinder true W_H r d hr hd
    (fun x => congrArg Prod.snd (W_axes.apply_symm_apply (x,x))), rfl, ?_⟩
  have hH : W_sigma3 W_H := by
    let O (N n : ℕ) : Set X := {x | N ≤ n → x n = 0}
    have ho (N n : ℕ) : IsOpen (O N n) := by
      by_cases e : N ≤ n
      · convert (isOpen_discrete ({0} : Set ℕ)).preimage (continuous_apply (A := fun _ : ℕ => ℕ) n) using 1
        ext x
        simp [O, e]
      · simp [O, e]
    refine ⟨fun N => ⋂ n, O N n, fun N => .iInter_of_isOpen (ho N), ?_⟩
    ext x
    simp [W_H, O]
  have hC : W_sigma3 W_Hᶜ := ⟨fun _ => _, fun _ => W_H_compl_gdelta, (iUnion_const _).symm⟩
  have hu : W_sigma3 (A ∪ B) := (W_s3_algebra (W_s3_pre hH hl) (W_s3_pre hC hr)).1
  have hc : W_sigma3 (A ∪ B)ᶜ := by
    simpa [A, B, compl_union] using (W_s3_algebra (W_s3_pre hC hl) (W_s3_pre hH hr)).2
  refine ⟨W_V_complete.2.2 _ hu, ?_⟩
  rintro (⟨f, hf, he⟩ | ⟨f, hf, he⟩)
  · have eqv : W_Vᶜ = f ⁻¹' (A ∪ B)ᶜ := Set.ext (fun x => not_congr (he x))
    exact W_V_compl_not_sigma3 (eqv ▸ W_s3_pre hc hf)
  · have eqv : W_Vᶜ = f ⁻¹' (A ∪ B) := Set.ext (fun x => by
      simpa only [mem_compl_iff, not_not, mem_preimage] using not_congr (he x))
    exact W_V_compl_not_sigma3 (eqv ▸ W_s3_pre hu hf)


/-- 每个有限前缀可接全 0 尾或全 1 尾。若 H 也是 Gδ，Baire 定理
会令两个不相交的稠密 Gδ 集有非空交。 -/
theorem W_H_not_gdelta : ¬ IsGδ W_H := by
  have dense_tail (a : ℕ) : Dense {x : X | ∃ N, ∀ n ≥ N, x n = a} := by
    apply (isTopologicalBasis_cylinders (fun _ => ℕ)).dense_iff.mpr
    rintro _ ⟨x, N, rfl⟩ _
    refine ⟨fun n => if n < N then x n else a, mem_cylinder_iff.mpr ?_, N, ?_⟩
    · intro n hn; simp [hn]
    · intro n hn; simp [Nat.not_lt.mpr hn]
  have hd : Dense W_Hᶜ := (dense_tail 1).mono (by
    rintro x ⟨N, hN⟩ ⟨M, hM⟩
    have := (hN (max N M) (le_max_left ..)).symm.trans (hM _ (le_max_right ..))
    contradiction)
  intro h
  obtain ⟨x, hx, hn⟩ := (Dense.inter_of_Gδ h W_H_compl_gdelta (dense_tail 0) hd).nonempty
  exact hn hx

/-- 首次严格跃升：H 严格低于 U，而非仅与其两个圆柱同粗度。 -/
theorem W_H_lt_two : W_red W_H (W_bin false true W_H) ∧ ¬ W_co (W_bin false true W_H) W_H := by
  let p : X := fun _ => 0
  let q : X := fun _ => 1
  have hp : p ∈ W_H := ⟨0, by simp [p]⟩
  have hq : q ∉ W_H := fun ⟨N, h⟩ => Nat.one_ne_zero (h N le_rfl)
  have h₁ : W_red W_H (W_bin false true W_H) := by
    refine ⟨fun x => W_axes.symm (x, p), W_axes.symm.continuous.comp
      (continuous_id.prodMk continuous_const), fun x => ?_⟩
    simp [W_bin, W_sign, hp]
  have h₂ : W_red W_Hᶜ (W_bin false true W_H) := by
    refine ⟨fun x => W_axes.symm (q, x), W_axes.symm.continuous.comp
      (continuous_const.prodMk continuous_id), fun x => ?_⟩
    simp [W_bin, W_sign, hq]
  refine ⟨h₁, ?_⟩
  rintro (⟨g, hg, eg⟩ | ⟨g, hg, eg⟩)
  · obtain ⟨f, hf, ef⟩ := h₂
    have e : W_H = (g ∘ f) ⁻¹' W_Hᶜ := Set.ext (fun x => by
      simpa only [mem_preimage, Function.comp_apply, mem_compl_iff, not_not] using not_congr ((ef x).trans (eg _)))
    exact W_H_not_gdelta (e ▸ W_H_compl_gdelta.preimage (hg.comp hf))
  · obtain ⟨f, hf, ef⟩ := h₁
    have e : W_H = (g ∘ f) ⁻¹' W_Hᶜ := Set.ext (fun x => (ef x).trans (eg _))
    exact W_H_not_gdelta (e ▸ W_H_compl_gdelta.preimage (hg.comp hf))

end WadgeUnion
