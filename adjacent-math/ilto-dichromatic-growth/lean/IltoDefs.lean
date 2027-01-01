/-
ILTO 二色数整题形式化（adjacent-math/ilto-dichromatic-growth）：
本模块定义有限定向图、二染色（dicoloring）、二色数，以及 ILTO 图的
历史标号刻画。原文规则：顶点标为 (v, b)，v 为初始顶点，b 为
parent(0)/clone(1) 历史；不同初始顶点的后代之间，弧方向在每个
「两端都 clone 的 0 步」反转一次；同一初始顶点的两个历史之间，
首次分歧处 bit-1 指向 bit-0，之后每个「两端都选 1 的 0 步」反转一次。
下面的 `iltoAdj` 正是这组规则的闭式表达；一步递推等价性在
`IltoStep` 中核对。
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Ilto

/-- 有限简单定向图：无环、无双向弧。 -/
structure OGraph where
  V : Type
  [finV : Fintype V]
  [decEqV : DecidableEq V]
  Adj : V → V → Prop
  [decAdj : DecidableRel Adj]
  irrefl : ∀ v, ¬ Adj v v
  asymm : ∀ {u v}, Adj u v → ¬ Adj v u

attribute [instance] OGraph.finV OGraph.decEqV OGraph.decAdj

/-- 二染色：每种颜色类无环，以该类上的拓扑秩函数表达
（有限图无环 ⟺ 存在沿弧严格递增的秩）。 -/
def IsDicoloring (G : OGraph) {n : ℕ} (c : G.V → Fin n) : Prop :=
  ∀ col, ∃ rank : G.V → ℕ, ∀ u v, c u = col → c v = col → G.Adj u v →
    rank u < rank v

/-- 每个有限定向图都有二染色（每点一色）。 -/
theorem exists_dicoloring (G : OGraph) :
    ∃ n, ∃ c : G.V → Fin n, IsDicoloring G c := by
  refine ⟨Fintype.card G.V, Fintype.equivFin G.V, fun _ => ⟨fun _ => 0, ?_⟩⟩
  intro u v hu hv hadj
  have : u = v := (Fintype.equivFin G.V).injective (hu.trans hv.symm)
  subst this
  exact absurd hadj (G.irrefl u)

/-- 二色数 vecχ(G)：最少颜色数。 -/
noncomputable def dichromatic (G : OGraph) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_dicoloring G)

theorem exists_dicoloring_dichromatic (G : OGraph) :
    ∃ c : G.V → Fin (dichromatic G), IsDicoloring G c :=
  @Nat.find_spec _ (Classical.decPred _) (exists_dicoloring G)

theorem dichromatic_le {G : OGraph} {n : ℕ} {c : G.V → Fin n}
    (h : IsDicoloring G c) : dichromatic G ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) _ _ ⟨c, h⟩

theorem le_dichromatic {G : OGraph} {m : ℕ}
    (h : ∀ n, (∃ c : G.V → Fin n, IsDicoloring G c) → m ≤ n) :
    m ≤ dichromatic G :=
  h _ (exists_dicoloring_dichromatic G)

theorem dichromatic_pos (G : OGraph) [Nonempty G.V] : 0 < dichromatic G := by
  obtain ⟨c, _⟩ := exists_dicoloring_dichromatic G
  obtain ⟨v⟩ := ‹Nonempty G.V›
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (c v).isLt

section History

variable {t : ℕ} (s : Fin t → Bool)

/-- 0 步坐标集。 -/
def zeroSet : Finset (Fin t) := Finset.univ.filter (fun i => s i = false)

theorem mem_zeroSet {i : Fin t} : i ∈ zeroSet s ↔ s i = false := by
  simp [zeroSet]

/-- 0 步坐标上的点积奇偶（𝔽₂ 值）：两历史在 0 步处同选 1 的次数 mod 2。 -/
def dotZ (b c : Fin t → Bool) : ZMod 2 :=
  ∑ i ∈ zeroSet s, (if b i ∧ c i then 1 else 0)

/-- 首次分歧位置之后的反转奇偶。 -/
def revZ (b c : Fin t → Bool) (i : Fin t) : ZMod 2 :=
  ∑ j ∈ (zeroSet s).filter (fun j => i < j), (if b j ∧ c j then 1 else 0)

theorem dotZ_comm (b c : Fin t → Bool) : dotZ s b c = dotZ s c b := by
  unfold dotZ
  exact Finset.sum_congr rfl fun i _ => by simp [and_comm]

theorem revZ_comm (b c : Fin t → Bool) (i : Fin t) :
    revZ s b c i = revZ s c b i := by
  unfold revZ
  exact Finset.sum_congr rfl fun j _ => by simp [and_comm]

theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

/-- 同一初始顶点的两个历史之间的弧：首次分歧处 bit-1 指向 bit-0，
被之后的 0 步同选 1 次数奇偶反转。 -/
def ArcHist (b c : Fin t → Bool) : Prop :=
  ∃ i, (∀ j, j < i → b j = c j) ∧ b i ≠ c i ∧
    ((b i = true) ↔ revZ s b c i = 0)

instance : DecidableRel (ArcHist s) := fun b c =>
  inferInstanceAs (Decidable (∃ i, (∀ j, j < i → b j = c j) ∧ b i ≠ c i ∧
    ((b i = true) ↔ revZ s b c i = 0)))

/-- 首次分歧位置唯一。 -/
theorem arcHist_fst_unique {b c : Fin t → Bool} {i i' : Fin t}
    (h : (∀ j, j < i → b j = c j) ∧ b i ≠ c i)
    (h' : (∀ j, j < i' → b j = c j) ∧ b i' ≠ c i') : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (h'.1 i hlt) h.2
  · exact heq
  · exact absurd (h.1 i' hgt) h'.2

theorem not_arcHist_self (b : Fin t → Bool) : ¬ ArcHist s b b := by
  rintro ⟨i, -, hne, -⟩
  exact hne rfl

/-- 历史之间是 tournament：不同历史恰有一向弧。 -/
theorem arcHist_total {b c : Fin t → Bool} (h : b ≠ c) :
    ArcHist s b c ∨ ArcHist s c b := by
  have hne : ∃ i, b i ≠ c i := by
    by_contra hc
    push_neg at hc
    exact h (funext hc)
  set D := Finset.univ.filter (fun i => b i ≠ c i) with hD
  have hDne : D.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [hD, hi]⟩
  set i := D.min' hDne with hi
  have hiD : b i ≠ c i := by
    have := D.min'_mem hDne
    simpa [hD] using this
  have hpre : ∀ j, j < i → b j = c j := by
    intro j hj
    by_contra hne'
    have hjD : j ∈ D := by simp [hD, hne']
    exact absurd (D.min'_le j hjD) (not_le.mpr hj)
  rcases zmod2_eq_zero_or_one (revZ s b c i) with hr | hr
  · by_cases hb : b i = true
    · exact Or.inl ⟨i, hpre, hiD, by simp [hb, hr]⟩
    · have hc : c i = true := by
        cases hbi : b i <;> cases hci : c i <;> simp_all
      refine Or.inr ⟨i, fun j hj => (hpre j hj).symm, fun h => hiD h.symm, ?_⟩
      rw [revZ_comm]
      simp [hc, hr]
  · by_cases hb : b i = true
    · have hc : c i = false := by
        cases hbi : b i <;> cases hci : c i <;> simp_all
      refine Or.inr ⟨i, fun j hj => (hpre j hj).symm, fun h => hiD h.symm, ?_⟩
      rw [revZ_comm, hr]
      simp [hc]
    · refine Or.inl ⟨i, hpre, hiD, ?_⟩
      rw [hr]
      simp [hb]

theorem arcHist_asymm {b c : Fin t → Bool} (h : ArcHist s b c) :
    ¬ ArcHist s c b := by
  obtain ⟨i, hpre, hne, hiff⟩ := h
  rintro ⟨i', hpre', hne', hiff'⟩
  have hii : i = i' :=
    arcHist_fst_unique ⟨hpre, hne⟩
      ⟨fun j hj => (hpre' j hj).symm, fun h => hne' h.symm⟩
  subst hii
  rw [revZ_comm] at hiff'
  cases hbi : b i <;> cases hci : c i <;> simp_all

/-- ILTO 图的弧（历史标号闭式）。 -/
def iltoAdj (G : OGraph) (x y : G.V × (Fin t → Bool)) : Prop :=
  if x.1 = y.1 then ArcHist s x.2 y.2
  else (G.Adj x.1 y.1 ∧ dotZ s x.2 y.2 = 0) ∨
    (G.Adj y.1 x.1 ∧ dotZ s x.2 y.2 = 1)

instance (G : OGraph) : DecidableRel (iltoAdj s G) := fun x y => by
  unfold iltoAdj
  infer_instance

/-- ILTO 图 G_t。 -/
def iltoGraph (G : OGraph) : OGraph where
  V := G.V × (Fin t → Bool)
  Adj := iltoAdj s G
  irrefl := by
    rintro ⟨v, b⟩
    simp [iltoAdj, not_arcHist_self]
  asymm := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    by_cases huv : u = v
    · subst huv
      simp only [iltoAdj, ↓reduceIte] at h ⊢
      exact arcHist_asymm s h
    · have hvu : v ≠ u := fun h => huv h.symm
      simp only [iltoAdj, if_neg huv, if_neg hvu] at h ⊢
      rw [dotZ_comm s c b]
      rcases h with ⟨hadj, hd⟩ | ⟨hadj, hd⟩
      · rintro (⟨hadj', hd'⟩ | ⟨hadj', hd'⟩)
        · exact G.asymm hadj hadj'
        · rw [hd] at hd'; exact one_ne_zero hd'.symm
      · rintro (⟨hadj', hd'⟩ | ⟨hadj', hd'⟩)
        · rw [hd] at hd'; exact one_ne_zero hd'
        · exact G.asymm hadj' hadj

theorem iltoAdj_same (G : OGraph) (v : G.V) (b c : Fin t → Bool) :
    (iltoGraph s G).Adj (v, b) (v, c) ↔ ArcHist s b c := by
  simp [iltoGraph, iltoAdj]

theorem iltoAdj_diff (G : OGraph) {u v : G.V} (huv : u ≠ v)
    (b c : Fin t → Bool) :
    (iltoGraph s G).Adj (u, b) (v, c) ↔
      (G.Adj u v ∧ dotZ s b c = 0) ∨ (G.Adj v u ∧ dotZ s b c = 1) := by
  simp [iltoGraph, iltoAdj, huv]

end History

end Ilto
