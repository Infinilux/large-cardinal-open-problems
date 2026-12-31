import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.SymmDiff

open scoped symmDiff

/-!
# 独立族与滤子扩张给出选择（原文 §5 组合核心）

形式化范围：原文 §5 中纯组合的三步。取
`Ω = Σ ℓ, Set (Fin ℓ → Bool)`（原文的 `(ℓ, S)`，`S ⊆ 2^ℓ`），
每条二进制实数 `x : ℕ → Bool` 给出 `D_x = {(ℓ,S) | x↾ℓ ∈ S}`。

1. 独立族：有限多条实数与任意预定比特，满足比特要求的
   `(ℓ,S)` 有无限多（取足够大的 `ℓ` 使初始段两两不同，再令 `S`
   恰含比特为真的那些初始段）——原文「每个有限布尔组合无限」。
2. 约束族有限交无限：`φ x = some (n,t)` 编码 `x ∈ A_(n,t)`
   （每条实数至多属一个半集，即原文各半集两两不交）。同半集
   `x,y` 约束 `(D_x △ D_y)ᶜ`、同块异半集约束 `D_x △ D_y`；
   任一有限子族交无限（按半集指标赋比特，独立族实现之），
   故该族生成真滤子。
3. 超滤子扩张给出选择：扩张该族的超滤子 `U` 使 `b(x) = [D_x ∈ U]`
   在每个 `A_(n,t)` 上为常数、两半集常数相反；半集非空时
   每块恰有一个半集上 `b` 恒为真，即原文的选择函数。

未做部分：§1–§4、§6 的 forcing 与对称模型构造、§5 中「无选择函数」
的对称性论证、`Ω` 与 `ω` 的双射搬运。Lean 含选择公理，此处只
形式化原文的组合论证，不声称 ZF 内部结论。
-/

namespace Wob

/-- `Ω`：长度 `ℓ` 与 `2^ℓ` 的子集 `S` 组成的对。 -/
def wob_Ω : Type := Σ ℓ : ℕ, Set (Fin ℓ → Bool)

/-- `x` 的长 `ℓ` 初始段。 -/
def wob_seg (x : ℕ → Bool) (ℓ : ℕ) : Fin ℓ → Bool := fun i => x i

/-- 独立族成员 `D_x = {(ℓ,S) | x↾ℓ ∈ S}`。 -/
def wob_D (x : ℕ → Bool) : Set wob_Ω := {p | wob_seg x p.1 ∈ p.2}

/-- 独立性：有限条实数、任意比特要求，实现点无限多。
原文路线：`ℓ` 大到使各初始段两两不同后，每 `ℓ` 给一个实现点。 -/
theorem wob_indep_infinite (F : Finset (ℕ → Bool)) (b : (ℕ → Bool) → Bool) :
    {p : wob_Ω | ∀ x ∈ F, (p ∈ wob_D x ↔ b x = true)}.Infinite := by
  -- 每对不同实数有首个分歧位置，有限对取统一上界 `L`
  have key : ∀ q : (ℕ → Bool) × (ℕ → Bool), ∃ n, q.1 ≠ q.2 → q.1 n ≠ q.2 n := by
    intro q
    by_cases h : q.1 = q.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨n, hn⟩ := Function.ne_iff.mp h
      exact ⟨n, fun _ => hn⟩
  choose f hf using key
  set L := (F ×ˢ F).sup (fun q => f q + 1) with hL
  have hseg : ∀ ℓ ≥ L, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → wob_seg x ℓ ≠ wob_seg y ℓ := by
    intro ℓ hℓ x hx y hy hxy hseg_eq
    have hmem : (x, y) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hx, hy⟩
    have hle : f (x, y) + 1 ≤ (F ×ˢ F).sup (fun q => f q + 1) := Finset.le_sup (f := fun q => f q + 1) hmem
    have hdiff : x (f (x, y)) ≠ y (f (x, y)) := hf (x, y) hxy
    exact hdiff (by
      have h := congrFun hseg_eq ⟨f (x, y), by omega⟩
      simpa [wob_seg] using h)
  -- 实现点：`S` 恰含比特为真的初始段；`ℓ = L + k` 两两不同
  apply Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => (⟨L + k,
      {s | ∃ x ∈ F, b x = true ∧ wob_seg x (L + k) = s}⟩ : wob_Ω))
  · intro i j hij
    have h := congrArg Sigma.fst hij
    dsimp only at h
    omega
  · intro k x hx
    constructor
    · intro hp
      obtain ⟨y, hy, hby, hseg_eq⟩ := hp
      by_cases hxy : x = y
      · subst hxy; exact hby
      · exact absurd hseg_eq.symm (hseg (L + k) (by omega) x hx y hy hxy)
    · intro hb
      exact ⟨x, hx, hb, rfl⟩

/-- 半集指标给出的比特：`x ∈ A_(n,t)` 时为 `t`，不在任何半集时为 `false`。 -/
def wob_bit (φ : (ℕ → Bool) → Option (ℕ × Bool)) (x : ℕ → Bool) : Bool :=
  ((φ x).map Prod.snd).getD false

/-- 一对实数的约束集：同半集要求比特相等，同块异半集要求比特相反，
其余情形无约束。 -/
def wob_constr (φ : (ℕ → Bool) → Option (ℕ × Bool)) (x y : ℕ → Bool) : Set wob_Ω :=
  match φ x, φ y with
  | some (n, t), some (m, s) =>
    if n = m then (if t = s then (wob_D x ∆ wob_D y)ᶜ else wob_D x ∆ wob_D y)
    else Set.univ
  | _, _ => Set.univ

/-- 约束族：同块两半集内一切实数对的约束。 -/
def wob_coll (φ : (ℕ → Bool) → Option (ℕ × Bool)) : Set (Set wob_Ω) :=
  {C | ∃ x y n t s, φ x = some (n, t) ∧ φ y = some (n, s) ∧ C = wob_constr φ x y}

theorem wob_constr_same {φ : (ℕ → Bool) → Option (ℕ × Bool)} {x y : ℕ → Bool}
    {n : ℕ} {t : Bool} (hx : φ x = some (n, t)) (hy : φ y = some (n, t)) :
    wob_constr φ x y = (wob_D x ∆ wob_D y)ᶜ := by
  simp [wob_constr, hx, hy]

theorem wob_constr_opp {φ : (ℕ → Bool) → Option (ℕ × Bool)} {x y : ℕ → Bool}
    {n : ℕ} {t : Bool} (hx : φ x = some (n, t)) (hy : φ y = some (n, !t)) :
    wob_constr φ x y = wob_D x ∆ wob_D y := by
  cases t <;> simp [wob_constr, hx, hy]

theorem wob_constr_univ {φ : (ℕ → Bool) → Option (ℕ × Bool)} {x y : ℕ → Bool}
    {n m : ℕ} {t s : Bool} (hx : φ x = some (n, t)) (hy : φ y = some (m, s))
    (h : n ≠ m) : wob_constr φ x y = Set.univ := by
  simp [wob_constr, hx, hy, h]

/-- 有限多条实数的一切约束之交无限：按半集指标赋比特，
独立族的实现点落在每个约束里。 -/
theorem wob_inter_infinite (φ : (ℕ → Bool) → Option (ℕ × Bool))
    (F : Finset (ℕ → Bool)) :
    (⋂ x ∈ F, ⋂ y ∈ F, wob_constr φ x y).Infinite := by
  apply Set.Infinite.mono _ (wob_indep_infinite F (wob_bit φ))
  intro p hp
  simp only [Set.mem_iInter]
  intro x hx y hy
  have hpx := hp x hx
  have hpy := hp y hy
  rcases hx' : φ x with _ | ⟨n, t⟩
  · simp [wob_constr, hx']
  rcases hy' : φ y with _ | ⟨m, s⟩
  · simp [wob_constr, hx', hy']
  by_cases hnm : n = m
  · subst hnm
    by_cases hts : t = s
    · subst hts
      rw [wob_constr_same hx' hy']
      have hb : wob_bit φ x = wob_bit φ y := by simp [wob_bit, hx', hy']
      have hiff : p ∈ wob_D x ↔ p ∈ wob_D y := by rw [hpx, hpy, hb]
      rw [Set.mem_compl_iff, Set.mem_symmDiff]
      rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
      · exact h3 (hiff.mp h2)
      · exact h3 (hiff.mpr h2)
    · have hs : s = !t := by cases t <;> cases s <;> simp_all
      subst hs
      rw [wob_constr_opp hx' hy']
      have hb : wob_bit φ y = !(wob_bit φ x) := by simp [wob_bit, hx', hy']
      have hiff : p ∈ wob_D x ↔ p ∉ wob_D y := by
        cases hbx : wob_bit φ x <;> simp [hpx, hpy, hb, hbx]
      rw [Set.mem_symmDiff]
      by_cases h3 : p ∈ wob_D y
      · exact Or.inr ⟨h3, fun h4 => (hiff.mp h4) h3⟩
      · exact Or.inl ⟨hiff.mpr h3, h3⟩
  · rw [wob_constr_univ hx' hy' hnm]
    trivial

/-- 约束族任一有限子族交无限，故生成真滤子（原文 §5）。 -/
theorem wob_coll_finite_inter_infinite (φ : (ℕ → Bool) → Option (ℕ × Bool))
    (𝒞 : Finset (Set wob_Ω)) (h𝒞 : ∀ C ∈ 𝒞, C ∈ wob_coll φ) :
    (⋂₀ (𝒞 : Set (Set wob_Ω))).Infinite := by
  classical
  have key : ∀ 𝒞 : Finset (Set wob_Ω), (∀ C ∈ 𝒞, C ∈ wob_coll φ) →
      ∃ F : Finset (ℕ → Bool),
        (⋂ x ∈ F, ⋂ y ∈ F, wob_constr φ x y) ⊆ ⋂₀ (𝒞 : Set (Set wob_Ω)) := by
    intro 𝒞
    induction 𝒞 using Finset.induction with
    | empty => intro _; exact ⟨∅, by simp⟩
    | insert C 𝒞 _ ih =>
      intro h𝒞
      obtain ⟨F, hF⟩ := ih (fun C' hC' => h𝒞 C' (Finset.mem_insert_of_mem hC'))
      obtain ⟨x, y, n, t, s, hx, hy, rfl⟩ := h𝒞 C (Finset.mem_insert_self C 𝒞)
      refine ⟨insert x (insert y F), ?_⟩
      intro p hp
      have hC : p ∈ wob_constr φ x y := by
        simp only [Set.mem_iInter] at hp
        exact hp x (by simp) y (by simp)
      have hrest : p ∈ ⋂₀ (𝒞 : Set (Set wob_Ω)) := by
        apply hF
        simp only [Set.mem_iInter] at hp ⊢
        intro a ha b hb
        exact hp a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
          b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))
      simpa [Finset.coe_insert, Set.sInter_insert] using ⟨hC, hrest⟩
  obtain ⟨F, hF⟩ := key 𝒞 h𝒞
  exact (wob_inter_infinite φ F).mono hF

/-- 超滤子不能同时含一集及其补集。 -/
theorem wob_not_both {U : Ultrafilter wob_Ω} {A : Set wob_Ω}
    (h1 : A ∈ U) (h2 : Aᶜ ∈ U) : False := by
  have h := Filter.inter_mem h1 h2
  rw [Set.inter_compl_self] at h
  simp at h

/-- `(A △ B)ᶜ ∈ U` 迫使 `A, B` 在 `U` 中同进同出。 -/
theorem wob_mem_iff_of_compl_symmDiff_mem {U : Ultrafilter wob_Ω}
    {A B : Set wob_Ω} (h : (A ∆ B)ᶜ ∈ U) : A ∈ U ↔ B ∈ U := by
  constructor <;> intro hA
  · by_contra hB
    have hBc : Bᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hB
    have hsym : A ∆ B ∈ U := Filter.mem_of_superset (Filter.inter_mem hA hBc)
      (fun p hp => by rw [Set.mem_symmDiff]; exact Or.inl hp)
    exact wob_not_both hsym h
  · by_contra hB
    have hBc : Aᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hB
    have hsym : A ∆ B ∈ U := Filter.mem_of_superset (Filter.inter_mem hA hBc)
      (fun p hp => by rw [Set.mem_symmDiff]; exact Or.inr ⟨hp.1, hp.2⟩)
    exact wob_not_both hsym h

/-- `A △ B ∈ U` 迫使 `A, B` 在 `U` 中恰一进一出。 -/
theorem wob_not_mem_iff_of_symmDiff_mem {U : Ultrafilter wob_Ω}
    {A B : Set wob_Ω} (h : A ∆ B ∈ U) : A ∈ U ↔ B ∉ U := by
  constructor
  · intro hA hB
    have hcompl : (A ∆ B)ᶜ ∈ U := Filter.mem_of_superset (Filter.inter_mem hA hB)
      (fun p hp => by
        rw [Set.mem_compl_iff, Set.mem_symmDiff]
        rintro (⟨-, h2⟩ | ⟨-, h2⟩)
        · exact h2 hp.2
        · exact h2 hp.1)
    exact wob_not_both h hcompl
  · intro hB
    by_contra hA
    have hAc : Aᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hA
    have hBc : Bᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hB
    have hcompl : (A ∆ B)ᶜ ∈ U :=
      Filter.mem_of_superset (Filter.inter_mem hAc hBc)
        (fun p hp => by
          rw [Set.mem_compl_iff, Set.mem_symmDiff]
          rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact hp.1 h1
          · exact hp.2 h1)
    exact wob_not_both h hcompl

/-- 主定理：扩张约束族的超滤子在每块恰选出一个半集，
即原文 §5 中超滤子扩张给出 `P_n` 的选择函数一步。
半集非空是原文 `A_(n,t)` 非空的编码。 -/
theorem wob_ultrafilter_choice (φ : (ℕ → Bool) → Option (ℕ × Bool))
    (hne : ∀ n t, ∃ x, φ x = some (n, t))
    (U : Ultrafilter wob_Ω) (hU : ∀ C ∈ wob_coll φ, C ∈ U) (n : ℕ) :
    ∃! t, ∀ x, φ x = some (n, t) → wob_D x ∈ U := by
  obtain ⟨x0, hx0⟩ := hne n false
  obtain ⟨x1, hx1⟩ := hne n true
  have hsame : ∀ (t : Bool) (x y : ℕ → Bool),
      φ x = some (n, t) → φ y = some (n, t) → (wob_D x ∈ U ↔ wob_D y ∈ U) := by
    intro t x y hx hy
    apply wob_mem_iff_of_compl_symmDiff_mem
    rw [← wob_constr_same hx hy]
    exact hU _ ⟨x, y, n, t, t, hx, hy, rfl⟩
  have hopp : wob_D x0 ∈ U ↔ wob_D x1 ∉ U := by
    apply wob_not_mem_iff_of_symmDiff_mem
    rw [← wob_constr_opp hx0 (by simpa using hx1)]
    exact hU _ ⟨x0, x1, n, false, true, hx0, hx1, rfl⟩
  by_cases h0 : wob_D x0 ∈ U
  · refine ⟨false, fun x hx => (hsame false x x0 hx hx0).mpr h0, ?_⟩
    intro t ht
    cases t
    · rfl
    · exact absurd (ht x1 hx1) (hopp.mp h0)
  · have h1 : wob_D x1 ∈ U := by
      by_contra h1
      exact h0 (hopp.mpr h1)
    refine ⟨true, fun x hx => (hsame true x x1 hx hx1).mpr h1, ?_⟩
    intro t ht
    cases t
    · exact absurd (ht x0 hx0) h0
    · rfl

end Wob
