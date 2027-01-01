module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Fintype.Pi

@[expose] public section
open Set Filter
open scoped Filter
namespace Schilhan

variable {b : ℕ → ℕ}
abbrev bl_Real (b : ℕ → ℕ) := (n : ℕ) → Fin (b n)
abbrev bl_Slalom (b : ℕ → ℕ) := (n : ℕ) → Finset (Fin (b n))

-- 离散有限坐标的可数乘积，正条件取其真实 Borel 集。
local instance (n : ℕ) : TopologicalSpace (Finset (Fin n)) := ⊥
local instance (n : ℕ) : DiscreteTopology (Finset (Fin n)) := ⟨rfl⟩
def bl_Borel (P : Set (bl_Slalom b)) : Prop :=
  @MeasurableSet _ (borel (bl_Slalom b)) P

def bl_Cap (S : bl_Slalom b) (x : bl_Real b) : Prop :=
  ∀ᶠ n in atTop, x n ∈ S n

/-- 与由单个函数捕获失败集生成的 σ 理想互补的正性。 -/
def bl_Pos (P : Set (bl_Slalom b)) : Prop :=
  ∀ A : Set (bl_Real b), A.Countable → ∃ S ∈ P, ∀ x ∈ A, bl_Cap S x

def bl_Good (b : ℕ → ℕ) : Set (bl_Slalom b) :=
  {S | ∀ᶠ n in atTop, S n = Finset.univ}

/-- 有界宽度参数的原空间；任意趋于无穷的宽度保证该空间非空且正。 -/
def bl_Width (b u : ℕ → ℕ) : Set (bl_Slalom b) :=
  {S | ∀ n, (S n).card ≤ u n}

/-- 有界有限字母表的完整正性刻画，而不只是某个特殊条件存在原子。 -/
theorem bl_positive_iff (hb : ∀ n, 0 < b n) {B : ℕ} (hB : ∀ n, b n ≤ B)
    (P : Set (bl_Slalom b)) : bl_Pos P ↔ (P ∩ bl_Good b).Nonempty := by
  constructor
  · intro h
    let x (i : Fin B) (n : ℕ) : Fin (b n) :=
      ⟨min i.val (b n - 1), (min_le_right ..).trans_lt (Nat.sub_lt (hb n) Nat.one_pos)⟩
    obtain ⟨S,hS,hcap⟩ := h (range x) (countable_range x)
    have he : ∀ᶠ n in atTop, ∀ i, x i n ∈ S n :=
      eventually_all.mpr fun i => hcap _ (mem_range_self i)
    refine ⟨S,hS,he.mono fun n hn => Finset.eq_univ_of_forall ?_⟩
    intro j
    let i : Fin B := ⟨j.val,j.isLt.trans_le (hB n)⟩
    have hi : x i n = j := Fin.ext (min_eq_left (Nat.le_pred_of_lt j.isLt))
    exact hi ▸ hn i
  · rintro ⟨S,hS,hG⟩ A _
    exact ⟨S,hS,fun x _ => hG.mono fun n hn => hn ▸ Finset.mem_univ _⟩

theorem bl_width_positive (hb : ∀ n, 0 < b n) {B : ℕ} (hB : ∀ n, b n ≤ B)
    {u : ℕ → ℕ} (hu : ∀ᶠ n in atTop, B ≤ u n) : bl_Pos (bl_Width b u) := by
  let S (n : ℕ) : Finset (Fin (b n)) := if b n ≤ u n then Finset.univ else ∅
  refine (bl_positive_iff hb hB _).mpr ⟨S,fun n => ?_, hu.mono fun n hn => ?_⟩
  · dsimp [S]; split_ifs with h
    · simpa using h
    · simp
  · exact ite_eq_left (hB n |>.trans hn)

theorem bl_good_countable (b : ℕ → ℕ) : (bl_Good b).Countable := by
  classical
  let C (N : ℕ) := {S : bl_Slalom b | ∀ n ≥ N, S n = Finset.univ}
  have hC (N : ℕ) : (C N).Countable := by
    let f (S : C N) (i : Fin N) := S.val i.val
    have hf : Function.Injective f := by
      intro S T h
      apply Subtype.ext
      funext n
      by_cases hn : n < N
      · exact congrFun h ⟨n,hn⟩
      · exact (S.property n (le_of_not_gt hn)).trans (T.property n (le_of_not_gt hn)).symm
    exact hf.countable
  have he : bl_Good b = ⋃ N, C N := by
    ext S
    change (∀ᶠ n in atTop, S n = Finset.univ) ↔ S ∈ ⋃ N, C N
    rw [eventually_atTop, mem_iUnion]
    rfl
  rw [he]
  exact countable_iUnion hC

/-- Borel 单点集，使用真实乘积拓扑而非抽象“Borel”占位。 -/
theorem bl_borel_singleton (S : bl_Slalom b) : bl_Borel ({S} : Set (bl_Slalom b)) := by
  let _ : MeasurableSpace (bl_Slalom b) := borel (bl_Slalom b)
  let _ : BorelSpace (bl_Slalom b) := ⟨rfl⟩
  exact isClosed_singleton.measurableSet

theorem bl_borel_countable {A : Set (bl_Slalom b)} (hA : A.Countable) : bl_Borel A := by
  let _ : MeasurableSpace (bl_Slalom b) := borel (bl_Slalom b)
  let _ : BorelSpace (bl_Slalom b) := ⟨rfl⟩
  exact hA.measurableSet

/-- 原 forcing 的条件（Z 可再限制各坐标宽度）；序关系是集合包含。 -/
abbrev bl_Condition (Z : Set (bl_Slalom b)) :=
  {P : Set (bl_Slalom b) // P ⊆ Z ∧ bl_Borel P ∧ bl_Pos P}

theorem bl_atomic (hb : ∀ n, 0 < b n) {B : ℕ} (hB : ∀ n, b n ≤ B)
    {Z : Set (bl_Slalom b)} (P : bl_Condition Z) :
    ∃ Q : bl_Condition Z, Q.val ⊆ P.val ∧ ∀ R : bl_Condition Z, R.val ⊆ Q.val → R = Q := by
  obtain ⟨S,hSP,hS⟩ := (bl_positive_iff hb hB P.val).mp P.property.2.2
  have hP₀ : bl_Pos ({S} : Set (bl_Slalom b)) :=
    (bl_positive_iff hb hB _).mpr ⟨S,mem_singleton _,hS⟩
  refine ⟨⟨{S},singleton_subset_iff.mpr (P.property.1 hSP),bl_borel_singleton S,hP₀⟩,
    singleton_subset_iff.mpr hSP,fun R hR => Subtype.ext ?_⟩
  obtain ⟨T,hTR,_⟩ := (bl_positive_iff hb hB R.val).mp R.property.2.2
  have ht : T = S := hR hTR
  exact hR.antisymm (singleton_subset_iff.mpr (ht ▸ hTR))

/-- 分离序精确地由终尾全字母表的点集包含关系给出。 -/
def bl_Sep {Z : Set (bl_Slalom b)} (P Q : bl_Condition Z) : Prop :=
  ∀ R : bl_Condition Z, R.val ⊆ P.val →
    ∃ T : bl_Condition Z, T.val ⊆ R.val ∧ T.val ⊆ Q.val

theorem bl_sep_iff (hb : ∀ n, 0 < b n) {B : ℕ} (hB : ∀ n, b n ≤ B)
    {Z : Set (bl_Slalom b)} (P Q : bl_Condition Z) :
    bl_Sep P Q ↔ P.val ∩ bl_Good b ⊆ Q.val ∩ bl_Good b := by
  constructor
  · intro h S hS
    let R : bl_Condition Z := ⟨{S},singleton_subset_iff.mpr (P.property.1 hS.1),
      bl_borel_singleton S,(bl_positive_iff hb hB _).mpr ⟨S,mem_singleton _,hS.2⟩⟩
    obtain ⟨T,hTR,hTQ⟩ := h R (singleton_subset_iff.mpr hS.1)
    obtain ⟨x,hx,_⟩ := (bl_positive_iff hb hB T.val).mp T.property.2.2
    have he : x = S := hTR hx
    exact ⟨he ▸ hTQ hx,hS.2⟩
  · intro h R hRP
    obtain ⟨S,hS,hG⟩ := (bl_positive_iff hb hB R.val).mp R.property.2.2
    refine ⟨⟨{S},singleton_subset_iff.mpr (R.property.1 hS),bl_borel_singleton S,
      (bl_positive_iff hb hB _).mpr ⟨S,mem_singleton _,hG⟩⟩,
      singleton_subset_iff.mpr hS,singleton_subset_iff.mpr (h ⟨hRP hS,hG⟩).1⟩

/-- 每个非空迹皆有 Borel 条件代表：故分离商正是一个至多可数点集的非空幂集序。 -/
theorem bl_trace_surj (hb : ∀ n, 0 < b n) {B : ℕ} (hB : ∀ n, b n ≤ B)
    {Z A : Set (bl_Slalom b)} (hAZ : A ⊆ Z ∩ bl_Good b) (hA : A.Nonempty) :
    ∃ P : bl_Condition Z, P.val ∩ bl_Good b = A := by
  have hG : A ⊆ bl_Good b := hAZ.trans inter_subset_right
  have hZ : A ⊆ Z := hAZ.trans inter_subset_left
  refine ⟨⟨A,hZ,bl_borel_countable ((bl_good_countable b).mono hG),
    (bl_positive_iff hb hB _).mpr ?_⟩, inter_eq_left.mpr hG⟩
  obtain ⟨S,hS⟩ := hA
  exact ⟨S,hS,hG hS⟩

/-- 稠密族的定义，使用原包含序。 -/
def bl_Dense {Z : Set (bl_Slalom b)} (D : Set (bl_Condition Z)) : Prop :=
  ∀ P : bl_Condition Z, ∃ Q ∈ D, Q.val ⊆ P.val

/-- 滤子若遇到每个稠密族，则它是唯一一点的主滤子。 -/
theorem bl_principal (hb : ∀ n, 0 < b n) {B : ℕ} (hB : ∀ n, b n ≤ B)
    {Z : Set (bl_Slalom b)} (G : Set (bl_Condition Z))
    (hG : ∀ P ∈ G, ∀ Q : bl_Condition Z, P.val ⊆ Q.val → Q ∈ G)
    (hdir : ∀ P ∈ G, ∀ Q ∈ G, ∃ R ∈ G, R.val ⊆ P.val ∧ R.val ⊆ Q.val)
    (hgeneric : ∀ D, bl_Dense D → (G ∩ D).Nonempty) :
    ∃ S : bl_Slalom b, S ∈ bl_Good b ∧ S ∈ Z ∧
      ∀ P : bl_Condition Z, P ∈ G ↔ S ∈ P.val := by
  obtain ⟨Q,hQ,hA⟩ := hgeneric {Q | ∀ R : bl_Condition Z, R.val ⊆ Q.val → R = Q}
    (fun P => by obtain ⟨Q,hQP,hQ⟩ := bl_atomic hb hB P; exact ⟨Q,hQ,hQP⟩)
  obtain ⟨S,hS,hgood⟩ := (bl_positive_iff hb hB Q.val).mp Q.property.2.2
  let R : bl_Condition Z := ⟨{S}, singleton_subset_iff.mpr (Q.property.1 hS),bl_borel_singleton S,
    (bl_positive_iff hb hB _).mpr ⟨S,mem_singleton _,hgood⟩⟩
  have hRQ : R = Q := hA R (singleton_subset_iff.mpr hS)
  have hR : R ∈ G := hRQ.symm ▸ hQ
  refine ⟨S,hgood,Q.property.1 hS,fun P => ?_⟩
  constructor
  · intro hP
    obtain ⟨T,_,hTR,hTP⟩ := hdir R hR P hP
    have ht : T = R := hA T (hRQ ▸ hTR) |>.trans hRQ.symm
    exact hTP (ht ▸ mem_singleton S)
  · intro hP; exact hG R hR P (singleton_subset_iff.mpr hP)

end Schilhan
