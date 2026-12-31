/-
形式化范围：小题狂做 chromatic-tree-ideal-katetov-classification 原文 §2
「两层障碍与包含」，即定理断言 1：G_u ⊆ G_v ⟺ v 在 u 的每个纤维上常值，
及 v 非常值时 G_v 为真理想。完全按原文路线：两层格障碍
（v(r) 色同质集每行至多一点、v(s) 色同质集落在一行、其余色至多一点，
有限并盖不住每行无限多点的无限多行）。

编码说明：原文在可数稠密字典 B ⊆ ω^ω 上工作，格靠稠密性选取；
此处在全 Baire 空间 ℕ → ℕ 上显式构造同一格，首异坐标 Δ 的性质相同。
同质性不经 Δ 函数定义（避免不可计算构造），而以「存在首异坐标 n 且
u n = 色」的谓词编码；首异坐标唯一性单独证明。
u、v 只需是 ℕ → α 的任意函数：原文有限值、非常值假设在 §2 论证中不用，
按最弱强度省略（非常值仅在真理想推论中出现）。

未做：tallness（需无限 Ramsey）、§3 有限高典范化引理、§4–§5 Katětov
分类、§7 随机图比较、§8–§9。
-/
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Card

namespace Ct

variable {α : Type*}

/-- 首异坐标谓词：x、y 在 n 前处处相同、在 n 处不同。 -/
def ct_first (x y : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k, k < n → x k = y k) ∧ x n ≠ y n

/-- 首异坐标唯一。 -/
theorem ct_first_unique {x y : ℕ → ℕ} {m n : ℕ}
    (hm : ct_first x y m) (hn : ct_first x y n) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (hn.1 m h) hm.2
  · exact h
  · exact absurd (hm.1 n h) hn.2

/-- 色 c 的 u-同质集：任意两不同点的首异坐标 n 满足 u n = c。 -/
def ct_hom (u : ℕ → α) (c : α) (A : Set (ℕ → ℕ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ n, u n = c ∧ ct_first x y n

/-- 同质集内一对点的首异坐标决定其色。 -/
theorem ct_hom_color {u : ℕ → α} {c : α} {A : Set (ℕ → ℕ)} {x y : ℕ → ℕ} {n : ℕ}
    (hA : ct_hom u c A) (hx : x ∈ A) (hy : y ∈ A) (hn : ct_first x y n) :
    u n = c := by
  have hxy : x ≠ y := fun h => hn.2 (by rw [h])
  obtain ⟨m, hm, hfm⟩ := hA x hx y hy hxy
  rwa [ct_first_unique hfm hn] at hm

/-- G_u 小集：被有限个 u-同质集覆盖（色作为数据给出，避免选择）。 -/
def ct_small (u : ℕ → α) (A : Set (ℕ → ℕ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → Set (ℕ → ℕ)) (c : ι → α),
    (∀ i, ct_hom u (c i) (S i)) ∧ A ⊆ ⋃ i, S i

/-- 小集对子集封闭。 -/
theorem ct_small_subset {u : ℕ → α} {A B : Set (ℕ → ℕ)}
    (hB : ct_small u B) (h : A ⊆ B) : ct_small u A := by
  obtain ⟨ι, _, S, c, hS, hcov⟩ := hB
  exact ⟨ι, inferInstance, S, c, hS, h.trans hcov⟩

/-- 单个同质集是小集。 -/
theorem ct_small_of_hom {u : ℕ → α} {c : α} {A : Set (ℕ → ℕ)}
    (hA : ct_hom u c A) : ct_small u A :=
  ⟨Unit, inferInstance, fun _ => A, fun _ => c, fun _ => hA,
    Set.subset_iUnion (fun _ => A) ()⟩

/-- 两层格的点：第 i 行第 j 点，r 处取 i、s 处取 j、其余取 0。 -/
def ct_pt (r s i j : ℕ) : ℕ → ℕ :=
  fun k => if k = r then i else if k = s then j else 0

/-- 两层格本身。 -/
def ct_lat (r s : ℕ) : Set (ℕ → ℕ) :=
  {x | ∃ i j, x = ct_pt r s i j}

/-- 不同行的两点首异坐标为 r（r < s）。 -/
theorem ct_first_cross {r s i i' j j' : ℕ} (h : r < s) (hi : i ≠ i') :
    ct_first (ct_pt r s i j) (ct_pt r s i' j') r := by
  constructor
  · intro k hk
    have hkr : k ≠ r := ne_of_lt hk
    have hks : k ≠ s := ne_of_lt (hk.trans h)
    simp [ct_pt, hkr, hks]
  · simp [ct_pt, hi]

/-- 同行不同点的首异坐标为 s（r < s）。 -/
theorem ct_first_row {r s i j j' : ℕ} (h : r < s) (hj : j ≠ j') :
    ct_first (ct_pt r s i j) (ct_pt r s i j') s := by
  constructor
  · intro k hk
    by_cases hkr : k = r
    · simp [ct_pt, hkr]
    · have hks : k ≠ s := ne_of_lt hk
      simp [ct_pt, hkr, hks]
  · simp [ct_pt, (ne_of_lt h).symm, hj]

/-- 两层障碍：r < s 且 v r ≠ v s 时格是 G_v-正的。
原文计数：v(s) 色同质集至多碰一行，故有限个这种集只碰有限多行；
选一行避开它们，该行每点须被某个覆盖集装下，而每个覆盖集在该行
至多装一点（同行两点色为 v s，与覆盖集的色矛盾），
于是 ℕ 单射进有限指标集，矛盾。 -/
theorem ct_lat_not_small {v : ℕ → α} {r s : ℕ} (h : r < s) (hv : v r ≠ v s) :
    ¬ ct_small v (ct_lat r s) := by
  rintro ⟨ι, _, S, c, hS, hcov⟩
  -- v(s) 色覆盖集碰到的行：每集至多一行，有限并有限
  have hfin : (⋃ i, {i₀ | c i = v s ∧ ∃ j, ct_pt r s i₀ j ∈ S i}).Finite := by
    apply Set.finite_iUnion
    intro i
    by_cases hc : c i = v s
    · -- 该集的行集是次单点集：两行 i₀ ≠ i₁ 各有点则首异 r，色 v r ≠ v s
      apply Set.Subsingleton.finite
      rintro i₀ ⟨-, j₀, hj₀⟩ i₁ ⟨-, j₁, hj₁⟩
      by_contra hi
      have := ct_hom_color (hS i) hj₀ hj₁ (ct_first_cross h hi)
      rw [hc] at this
      exact hv this
    · simp [hc]
  obtain ⟨i₀, hi₀⟩ := hfin.exists_notMem
  -- 该行每点被某覆盖集装下，选指标 f : ℕ → ι
  have hcover : ∀ j, ∃ i, ct_pt r s i₀ j ∈ S i := by
    intro j
    have : ct_pt r s i₀ j ∈ ⋃ i, S i := hcov ⟨i₀, j, rfl⟩
    simpa using this
  choose f hf using hcover
  -- f 单射：同集装下同行两点则该集色为 v s 且碰行 i₀，矛盾
  have hinj : Function.Injective f := by
    intro j j' hjj
    by_contra hj
    have hcol : v s = c (f j) :=
      ct_hom_color (hS (f j)) (hf j) (hjj ▸ hf j') (ct_first_row h hj)
    exact hi₀ (Set.mem_iUnion.mpr ⟨f j, hcol.symm, j, hf j⟩)
  -- ℕ 单射进有限集不可能
  have hle := Fintype.card_le_of_injective
    (fun j : Fin (Fintype.card ι + 1) => f j) (fun a b hab => by
      have := hinj hab
      exact Fin.ext this)
  simp at hle
  omega

/-- u r = u s 时格是色 u r 的 u-同质集：跨行色 u r、同行色 u s = u r。 -/
theorem ct_lat_hom {u : ℕ → α} {r s : ℕ} (h : r < s) (hu : u r = u s) :
    ct_hom u (u r) (ct_lat r s) := by
  rintro x ⟨i, j, rfl⟩ y ⟨i', j', rfl⟩ hxy
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun hj => hxy (by rw [hj])
    exact ⟨s, hu.symm, ct_first_row h hj⟩
  · exact ⟨r, rfl, ct_first_cross h hi⟩

/-- v 在 u 纤维上常值时每个 u-同质集是 v-同质集（色由任一对点读出，
次单点集任取色），故 G_u ⊆ G_v。 -/
theorem ct_small_mono {u v : ℕ → α}
    (h : ∀ r s, u r = u s → v r = v s) {A : Set (ℕ → ℕ)}
    (hA : ct_small u A) : ct_small v A := by
  obtain ⟨ι, _, S, c, hS, hcov⟩ := hA
  have key : ∀ i, ∃ d, ct_hom v d (S i) := by
    intro i
    by_cases hpair : ∃ x ∈ S i, ∃ y ∈ S i, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hpair
      obtain ⟨n, -, hfn⟩ := hS i x hx y hy hxy
      refine ⟨v n, ?_⟩
      intro x' hx' y' hy' hxy'
      obtain ⟨m, hm, hfm⟩ := hS i x' hx' y' hy' hxy'
      exact ⟨m, h m n (by rw [hm, ct_hom_color (hS i) hx hy hfn]), hfm⟩
    · push Not at hpair
      refine ⟨v 0, fun x hx y hy hxy => absurd (hpair x hx y hy) hxy⟩
  choose d hd using key
  exact ⟨ι, inferInstance, S, d, hd, hcov⟩

/-- 原文断言 1：G_u ⊆ G_v ⟺ v 在 u 的每个纤维上常值。
正向用两层格：u r = u s 而 v r ≠ v s 时格在 G_u ∖ G_v。 -/
theorem ct_small_subset_iff {u v : ℕ → α} :
    (∀ A, ct_small u A → ct_small v A) ↔ ∀ r s, u r = u s → v r = v s := by
  constructor
  · intro hsub r s hu
    by_contra hv
    have hrs : r ≠ s := fun he => hv (by rw [he])
    rcases lt_or_gt_of_ne hrs with h | h
    · exact ct_lat_not_small h hv
        (hsub _ (ct_small_of_hom (ct_lat_hom h hu)))
    · exact ct_lat_not_small h (Ne.symm hv)
        (hsub _ (ct_small_of_hom (ct_lat_hom h hu.symm)))
  · intro h A hA
    exact ct_small_mono h hA

/-- v 非常值时 G_v 为真理想：全空间不是小集。 -/
theorem ct_univ_not_small {v : ℕ → α} (hv : ∃ r s, v r ≠ v s) :
    ¬ ct_small v Set.univ := by
  obtain ⟨r, s, hrs⟩ := hv
  have hne : r ≠ s := fun he => hrs (by rw [he])
  intro hsmall
  rcases lt_or_gt_of_ne hne with h | h
  · exact ct_lat_not_small h hrs (ct_small_subset hsmall (Set.subset_univ _))
  · exact ct_lat_not_small h (Ne.symm hrs)
      (ct_small_subset hsmall (Set.subset_univ _))

end Ct
