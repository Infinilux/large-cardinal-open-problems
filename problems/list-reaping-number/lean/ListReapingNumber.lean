import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# 列表收割数等于收割数（整题）

原文 `problems/list-reaping-number/paper/ListReapingNumber.md`
（MathOverflow 380336）。整题覆盖：
* §1：非恒定定义与通常分割定义的收割数相等，且不可数；
* §2：`𝔩 = 𝔯`；
* §3：每个有限 `k ≥ 2`，不可 `k`-列表染色的无限边超图最小基数是 `𝔯`；
* §4：固定列表赋值二分法，及文末两个例子。
无 sorry、无自定义公理。
-/

namespace Lr

open Cardinal

/-- `f` 在 `e` 上非恒定：`e` 中两点颜色不同。 -/
def lr_NonconstantOn {γ : Type*} (f : ℕ → γ) (e : Set ℕ) : Prop :=
  ∃ x ∈ e, ∃ y ∈ e, f x ≠ f y

theorem lr_eq_of_not_nonconstantOn {γ : Type*} {f : ℕ → γ} {e : Set ℕ}
    (h : ¬lr_NonconstantOn f e) : ∀ x ∈ e, ∀ y ∈ e, f x = f y :=
  fun x hx y hy => by
    by_contra hne
    exact h ⟨x, hx, y, hy, hne⟩

/-- 无真二染色的无限边族。 -/
def lr_Bad2 (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧
    ∀ h : ℕ → Bool, ∃ e ∈ E, ¬lr_NonconstantOn h e

/-- 被某个二元列表赋值阻碍的无限边族（颜色类型任意）。 -/
def lr_BadList (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧
    ∃ (γ : Type) (a b : ℕ → γ), (∀ n, a n ≠ b n) ∧
      ∀ f : ℕ → γ, (∀ n, f n = a n ∨ f n = b n) →
        ∃ e ∈ E, ¬lr_NonconstantOn f e

/-- 有限个无限边有真二染色；见证集 `W` 保证后续修改不破坏已处理边。 -/
theorem lr_exists_proper_finite (s : Finset (Set ℕ))
    (hs : ∀ e ∈ s, e.Infinite) :
    ∃ h : ℕ → Bool, ∃ W : Finset ℕ, ∀ e ∈ s,
      ∃ x ∈ e, x ∈ W ∧ ∃ y ∈ e, y ∈ W ∧ h x ≠ h y := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => false, ∅, fun e he => absurd he (Finset.notMem_empty e)⟩
  | insert e s he ih =>
    obtain ⟨h, W, ih⟩ := ih (fun e' he' => hs e' (Finset.mem_insert_of_mem he'))
    have heinf : e.Infinite := hs e (Finset.mem_insert_self e s)
    -- 在旧见证集外取 `e` 的两个新点。
    obtain ⟨p, hp⟩ := (heinf.sdiff W.finite_toSet).nonempty
    obtain ⟨q, hq⟩ := (heinf.sdiff (insert p W).finite_toSet).nonempty
    simp only [Set.mem_sdiff, Finset.mem_coe] at hp hq
    obtain ⟨hpe, hpW⟩ := hp
    obtain ⟨hqe, hqW⟩ := hq
    have hpq : p ≠ q := fun h => hqW (h ▸ Finset.mem_insert_self p W)
    refine ⟨Function.update (Function.update h p true) q false,
      insert p (insert q W), ?_⟩
    intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | he'
    · refine ⟨p, hpe, Finset.mem_insert_self p _, q, hqe,
        Finset.mem_insert_of_mem (Finset.mem_insert_self q W), ?_⟩
      rw [Function.update_of_ne hpq, Function.update_self,
        Function.update_self]
      decide
    · obtain ⟨x, hxe, hxW, y, hye, hyW, hxy⟩ := ih e' he'
      have hxp : x ≠ p := fun h => hpW (h ▸ hxW)
      have hxq : x ≠ q := fun h => hqW (h ▸ Finset.mem_insert_of_mem hxW)
      have hyp : y ≠ p := fun h => hpW (h ▸ hyW)
      have hyq : y ≠ q := fun h => hqW (h ▸ Finset.mem_insert_of_mem hyW)
      refine ⟨x, hxe, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxW),
        y, hye, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyW), ?_⟩
      rw [Function.update_of_ne hxq, Function.update_of_ne hxp,
        Function.update_of_ne hyq, Function.update_of_ne hyp]
      exact hxy

theorem lr_not_bad2_of_finite {E : Set (Set ℕ)} (hE : E.Finite) :
    ¬lr_Bad2 E := by
  intro hbad
  obtain ⟨h, W, hh⟩ := lr_exists_proper_finite hE.toFinset
    (fun e he => hbad.1 e (hE.mem_toFinset.mp he))
  obtain ⟨e, he, hconst⟩ := hbad.2 h
  obtain ⟨x, hxe, -, y, hye, -, hxy⟩ :=
    hh e (hE.mem_toFinset.mpr he)
  exact hconst ⟨x, hxe, y, hye, hxy⟩

/-- 全体无限子集族无真二染色：任一 `h` 的某个纤维无限。 -/
theorem lr_bad2_all_infinite : lr_Bad2 {e : Set ℕ | e.Infinite} := by
  refine ⟨fun e he => he, fun h => ?_⟩
  by_cases ht : (h ⁻¹' {true}).Infinite
  · refine ⟨h ⁻¹' {true}, ht, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    exact hxy ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)
  · have hf : (h ⁻¹' {false}).Infinite := by
      by_contra hf
      rw [Set.not_infinite] at ht hf
      have huniv : (Set.univ : Set ℕ).Finite := by
        apply Set.Finite.subset (ht.union hf)
        intro n _
        by_cases hn : h n <;> simp
      exact Set.infinite_univ huniv
    refine ⟨h ⁻¹' {false}, hf, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    exact hxy ((Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp hy).symm)

/-- 收割数 `𝔯`：无真二染色的无限边族的最小基数。 -/
noncomputable def lr_reaping : Cardinal :=
  WellFoundedLT.min
    {κ | ∃ E, lr_Bad2 E ∧ #E = κ}
    ⟨_, {e : Set ℕ | e.Infinite}, lr_bad2_all_infinite, rfl⟩

theorem lr_exists_bad2_reaping :
    ∃ E, lr_Bad2 E ∧ #E = lr_reaping := by
  unfold lr_reaping
  exact wellFounded_lt.min_mem {κ | ∃ E, lr_Bad2 E ∧ #E = κ} _

theorem lr_reaping_le_of_bad2 {E : Set (Set ℕ)} (h : lr_Bad2 E) :
    lr_reaping ≤ #E := by
  unfold lr_reaping
  exact WellFoundedLT.min_le
    (s := {κ | ∃ E, lr_Bad2 E ∧ #E = κ}) ⟨E, h, rfl⟩

/-- `𝔯` 无限：坏族不能有限。 -/
theorem lr_aleph0_le_reaping : ℵ₀ ≤ lr_reaping := by
  obtain ⟨E, hE, hmk⟩ := lr_exists_bad2_reaping
  have hEinf : E.Infinite := by
    by_contra hfin
    exact lr_not_bad2_of_finite (Set.not_infinite.mp hfin) hE
  rw [← hmk]
  exact Cardinal.aleph0_le_mk_set.mpr hEinf

/-- 由 `𝔯` 极小性，小于 `𝔯` 的无限边族有真二染色。 -/
theorem lr_exists_proper2_of_mk_lt {E : Set (Set ℕ)}
    (hinf : ∀ e ∈ E, e.Infinite) (hlt : #E < lr_reaping) :
    ∃ h : ℕ → Bool, ∀ e ∈ E, lr_NonconstantOn h e := by
  by_contra hcon
  push Not at hcon
  exact absurd (lr_reaping_le_of_bad2 ⟨hinf, hcon⟩) (not_le.mpr hlt)

/-- **§2 核心。** 小于 `𝔯` 的无限边族对任意二元列表赋值可列表染色。 -/
theorem lr_exists_proper_list_of_mk_lt {E : Set (Set ℕ)}
    (hinf : ∀ e ∈ E, e.Infinite) (hlt : #E < lr_reaping)
    {γ : Type*} {a b : ℕ → γ} (hab : ∀ n, a n ≠ b n) :
    ∃ f : ℕ → γ, (∀ n, f n = a n ∨ f n = b n) ∧
      ∀ e ∈ E, lr_NonconstantOn f e := by
  classical
  -- 每边固定一点；`e` 上常值必为该点列表两元之一。
  set n₀ : Set ℕ → ℕ := fun e => if h : e.Nonempty then h.some else 0
    with hn₀def
  have hn₀ : ∀ e ∈ E, n₀ e ∈ e := by
    intro e he
    have hne : e.Nonempty := (hinf e he).nonempty
    have h1 : n₀ e = hne.some := by simp [hn₀def, hne]
    rw [h1]
    exact hne.some_mem
  -- `pick false = a`，`pick true = b`。
  set pick : Bool → ℕ → γ := fun u => if u then b else a with hpickdef
  -- 族 `ℱ`：每边至多两个候选值 `c` 对应的无限集 `P_{e,c}, Q_{e,c}`，
  -- 至多 `4|E|` 个。
  set ℱ : Set (Set ℕ) := {s | s.Infinite ∧ ∃ e ∈ E, ∃ u v : Bool,
    s = {n ∈ e | pick u n = pick v (n₀ e)}} with hℱdef
  have hℱinf : ∀ s ∈ ℱ, s.Infinite := fun s hs => hs.1
  have hℱmk : #ℱ < lr_reaping := by
    have hbound : #ℱ ≤ #E * 4 := by
      have hsub : ℱ ⊆ Set.range
          (fun t : E × Bool × Bool =>
            {n ∈ t.1.1 | pick t.2.1 n = pick t.2.2 (n₀ t.1.1)}) := by
        rintro s ⟨-, e, he, u, v, rfl⟩
        exact ⟨⟨⟨e, he⟩, u, v⟩, rfl⟩
      calc #ℱ ≤ #(Set.range
              (fun t : E × Bool × Bool =>
                {n ∈ t.1.1 | pick t.2.1 n = pick t.2.2 (n₀ t.1.1)})) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(E × Bool × Bool) := Cardinal.mk_range_le
        _ = #E * 4 := by simp [Cardinal.mk_prod]
    rcases le_or_gt ℵ₀ #E with hE | hE
    · -- `E` 无限：`4|E| = |E| < 𝔯`。
      have h4 : (4 : Cardinal) ≤ #E :=
        le_trans (by exact_mod_cast Cardinal.natCast_le_aleph0) hE
      have hmul : #E * 4 = #E := by
        rw [Cardinal.mul_eq_max_of_aleph0_le_left hE (by norm_num),
          max_eq_left h4]
      exact hbound.trans_lt (by rw [hmul]; exact hlt)
    · -- `E` 有限：`4|E|` 有限而 `𝔯` 无限。
      have hfin : #E * 4 < ℵ₀ :=
        Cardinal.mul_lt_aleph0 hE Cardinal.natCast_lt_aleph0
      exact hbound.trans_lt (hfin.trans_le lr_aleph0_le_reaping)
  obtain ⟨h, hh⟩ := lr_exists_proper2_of_mk_lt hℱinf hℱmk
  -- 按 `h` 从每列表选元。
  refine ⟨fun n => if h n then b n else a n, fun n => by
    by_cases hn : h n <;> simp [hn], ?_⟩
  intro e he
  by_contra hconst
  have hconst' := lr_eq_of_not_nonconstantOn hconst
  set c := (if h (n₀ e) then b (n₀ e) else a (n₀ e)) with hcdef
  have hc : c = pick (h (n₀ e)) (n₀ e) := by
    by_cases hn : h (n₀ e) <;> simp [hcdef, hpickdef, hn]
  -- `P = {n ∈ e | a n = c}` 与 `Q = {n ∈ e | b n = c}` 覆盖 `e`，
  -- 故其一无限。
  have hcover : e ⊆ {n ∈ e | a n = c} ∪ {n ∈ e | b n = c} := by
    intro n hn
    have hfn : (if h n then b n else a n) = c :=
      hconst' n hn (n₀ e) (hn₀ e he)
    by_cases hn' : h n
    · exact Or.inr ⟨hn, by simp [hn'] at hfn; exact hfn⟩
    · exact Or.inl ⟨hn, by simp [hn'] at hfn; exact hfn⟩
  have hPQ : ({n ∈ e | a n = c}).Infinite ∨
      ({n ∈ e | b n = c}).Infinite := by
    by_contra hboth
    push Not at hboth
    exact hinf e he ((hboth.1.union hboth.2).subset hcover)
  rcases hPQ with hP | hQ
  · -- `P ∈ ℱ`，故 `h` 在 `P` 某点取 `true`；
    -- 该点 `f` 取 `b n ≠ a n = c`，与常值矛盾。
    have hPℱ : {n ∈ e | a n = c} ∈ ℱ :=
      ⟨hP, e, he, false, h (n₀ e), by rw [hc]; rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hh _ hPℱ
    obtain ⟨n, hnP, hntrue⟩ : ∃ n ∈ {n ∈ e | a n = c}, h n = true := by
      by_cases hx' : h x = true
      · exact ⟨x, hx, hx'⟩
      · have hxf : h x = false := by
          cases hxx : h x with
          | false => rfl
          | true => exact absurd hxx hx'
        refine ⟨y, hy, ?_⟩
        cases hyy : h y with
        | false => exact absurd (hxf.trans hyy.symm) hxy
        | true => rfl
    have hfn : (if h n then b n else a n) = c :=
      hconst' n hnP.1 (n₀ e) (hn₀ e he)
    simp [hntrue] at hfn
    exact hab n (hnP.2.trans hfn.symm)
  · -- 对称地，`h` 在 `Q` 某点取 `false`。
    have hQℱ : {n ∈ e | b n = c} ∈ ℱ :=
      ⟨hQ, e, he, true, h (n₀ e), by rw [hc]; rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hh _ hQℱ
    obtain ⟨n, hnQ, hnfalse⟩ : ∃ n ∈ {n ∈ e | b n = c}, h n = false := by
      by_cases hx' : h x = false
      · exact ⟨x, hx, hx'⟩
      · have hxt : h x = true := by
          cases hxx : h x with
          | false => exact absurd hxx hx'
          | true => rfl
        refine ⟨y, hy, ?_⟩
        cases hyy : h y with
        | false => rfl
        | true => exact absurd (hxt.trans hyy.symm) hxy
    have hfn : (if h n then b n else a n) = c :=
      hconst' n hnQ.1 (n₀ e) (hn₀ e he)
    simp [hnfalse] at hfn
    exact hab n (hfn.trans hnQ.2.symm)

/-- 坏二染色族被常值列表 `{false, true}` 阻碍。 -/
theorem lr_badList_of_bad2 {E : Set (Set ℕ)} (h : lr_Bad2 E) : lr_BadList E :=
  ⟨h.1, Bool, fun _ => false, fun _ => true, fun _ => by simp,
    fun f _ => h.2 f⟩

/-- 列表收割数 `𝔩`：被某二元列表赋值阻碍的无限边族最小基数。 -/
noncomputable def lr_listReaping : Cardinal :=
  WellFoundedLT.min
    {κ | ∃ E, lr_BadList E ∧ #E = κ}
    (by
      obtain ⟨E, hE, hmk⟩ := lr_exists_bad2_reaping
      exact ⟨lr_reaping, E, lr_badList_of_bad2 hE, hmk⟩)

theorem lr_exists_badList_listReaping :
    ∃ E, lr_BadList E ∧ #E = lr_listReaping := by
  unfold lr_listReaping
  exact wellFounded_lt.min_mem {κ | ∃ E, lr_BadList E ∧ #E = κ} _

/-- **§2 主定理。** ZFC 中 `𝔩 = 𝔯`。 -/
theorem lr_listReaping_eq_reaping :
    lr_listReaping = lr_reaping := by
  apply le_antisymm
  · -- `𝔩 ≤ 𝔯`：大小 `𝔯` 的不可二染色族配常值列表 `{0,1}`
    -- 即不可二列表染色。
    obtain ⟨E, hE, hmk⟩ := lr_exists_bad2_reaping
    unfold lr_listReaping
    exact WellFoundedLT.min_le
      (s := {κ | ∃ E, lr_BadList E ∧ #E = κ})
      ⟨E, lr_badList_of_bad2 hE, hmk⟩
  · -- `𝔯 ≤ 𝔩`：小于 `𝔯` 的族皆可二列表染色。
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨E, hE, hmk⟩ := lr_exists_badList_listReaping
    obtain ⟨γ, a, b, hab, hbad⟩ := hE.2
    obtain ⟨f, hflist, hfproper⟩ :=
      lr_exists_proper_list_of_mk_lt hE.1 (hmk ▸ hlt) hab
    obtain ⟨e, he, hconst⟩ := hbad f hflist
    exact hconst (hfproper e he)

/-- **§3 下界。** `k ≥ 2` 时小于 `𝔯` 的族可 `k`-列表染色：每列表截取前两元用 §2。 -/
theorem lr_exists_proper_klist_of_mk_lt {k : ℕ} (hk : 2 ≤ k)
    {E : Set (Set ℕ)} (hinf : ∀ e ∈ E, e.Infinite)
    (hlt : #E < lr_reaping)
    {γ : Type*} {L : ℕ → Fin k → γ}
    (hL : ∀ n, Function.Injective (L n)) :
    ∃ f : ℕ → γ, (∀ n, ∃ i, f n = L n i) ∧
      ∀ e ∈ E, lr_NonconstantOn f e := by
  obtain ⟨f, hflist, hfproper⟩ := lr_exists_proper_list_of_mk_lt hinf hlt
    (a := fun n => L n ⟨0, by omega⟩)
    (b := fun n => L n ⟨1, by omega⟩)
    (fun n h => by
      have := hL n h
      simp at this)
  refine ⟨f, fun n => ?_, hfproper⟩
  rcases hflist n with h | h
  · exact ⟨⟨0, by omega⟩, h⟩
  · exact ⟨⟨1, by omega⟩, h⟩

/-! ## §1 分割约定 -/

/-- `S` 分割 `e`：`e ∩ S` 与 `e ∖ S` 皆无限。 -/
def lr_Splits (S e : Set ℕ) : Prop :=
  (e ∩ S).Infinite ∧ (e \ S).Infinite

/-- 无同时分割集的无限边族。 -/
def lr_BadSplit (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧ ∀ S : Set ℕ, ∃ e ∈ E, ¬lr_Splits S e

/-- 可数族可同时分割：枚举时每边无限次出现，逐次取两个新点
一入 `S` 一出 `S`（原文 §1）。 -/
theorem lr_exists_splitter_countable {E : Set (Set ℕ)}
    (hinf : ∀ e ∈ E, e.Infinite) (hc : E.Countable) :
    ∃ S : Set ℕ, ∀ e ∈ E, lr_Splits S e := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun e he => absurd he (Set.notMem_empty e)⟩
  obtain ⟨g₀, hg₀⟩ := hc.exists_surjective hne
  -- 每边无限次出现的枚举。
  set g : ℕ → Set ℕ := fun n => (g₀ (Nat.unpair n).1).1 with hgdef
  have hginf : ∀ n, (g n).Infinite :=
    fun n => hinf _ (g₀ (Nat.unpair n).1).2
  -- 逐阶段在界 `B` 之外取两点。
  have hstep : ∀ n B : ℕ, ∃ p q : ℕ,
      B < p ∧ p < q ∧ p ∈ g n ∧ q ∈ g n := by
    intro n B
    obtain ⟨p, hp⟩ := ((hginf n).exists_gt B)
    obtain ⟨q, hq⟩ := ((hginf n).exists_gt p)
    exact ⟨p, q, hp.2, hq.2, hp.1, hq.1⟩
  choose P Q hP hQ hPg hQg using hstep
  -- 界序列：`B (n+1) = Q n (B n) + 1`。
  set B : ℕ → ℕ := fun n => Nat.rec 0 (fun m b => Q m b + 1) n with hBdef
  have hB : ∀ n, B (n + 1) = Q n (B n) + 1 := fun n => rfl
  set p : ℕ → ℕ := fun n => P n (B n) with hpdef
  set q : ℕ → ℕ := fun n => Q n (B n) with hqdef
  have hpq : ∀ n, p n < q n := fun n => hQ n (B n)
  have hqp : ∀ n, q n < p (n + 1) := by
    intro n
    have h1 : B (n + 1) < p (n + 1) := hP (n + 1) (B (n + 1))
    rw [hB n] at h1
    have hqeq : q n = Q n (B n) := rfl
    omega
  have hpmono : StrictMono p :=
    strictMono_nat_of_lt_succ fun n => (hpq n).trans (hqp n)
  have hqmono : StrictMono q :=
    strictMono_nat_of_lt_succ fun n => (hqp n).trans (hpq (n + 1))
  refine ⟨Set.range p, fun e he => ?_⟩
  obtain ⟨i, hi⟩ := hg₀ ⟨e, he⟩
  have hgi : ∀ j, g (Nat.pair i j) = e := by
    intro j
    have : g₀ i = ⟨e, he⟩ := hi
    simp [hgdef, Nat.unpair_pair, this]
  constructor
  · -- `p (pair i j) ∈ e ∩ range p`，随 `j` 单射。
    apply Set.Infinite.mono (s := Set.range fun j => p (Nat.pair i j))
    · rintro _ ⟨j, rfl⟩
      exact ⟨hgi j ▸ hPg _ _, ⟨Nat.pair i j, rfl⟩⟩
    · exact Set.infinite_range_of_injective
        (hpmono.injective.comp fun a b hab => by
          have := congrArg Nat.unpair hab
          simp [Nat.unpair_pair] at this
          exact this)
  · -- `q (pair i j) ∈ e ∖ range p`：`q n` 严格介于 `p n` 与 `p (n+1)`。
    apply Set.Infinite.mono (s := Set.range fun j => q (Nat.pair i j))
    · rintro _ ⟨j, rfl⟩
      refine ⟨hgi j ▸ hQg _ _, ?_⟩
      rintro ⟨m, hm⟩
      dsimp only at hm
      rcases le_or_gt m (Nat.pair i j) with hle | hgt
      · have hle2 : p m ≤ p (Nat.pair i j) := hpmono.monotone hle
        have hlt2 := hpq (Nat.pair i j)
        omega
      · have hle2 : p (Nat.pair i j + 1) ≤ p m :=
          hpmono.monotone hgt
        have hlt2 := hqp (Nat.pair i j)
        omega
    · exact Set.infinite_range_of_injective
        (hqmono.injective.comp fun a b hab => by
          have := congrArg Nat.unpair hab
          simp [Nat.unpair_pair] at this
          exact this)

/-- 分割版收割数 `r_s`。 -/
noncomputable def lr_reapingSplit : Cardinal :=
  WellFoundedLT.min
    {κ | ∃ E, lr_BadSplit E ∧ #E = κ}
    ⟨_, {e : Set ℕ | e.Infinite}, ⟨fun e he => he, fun S => by
      by_cases h : S.Infinite
      · exact ⟨S, h, fun hs => by
          simp [lr_Splits] at hs⟩
      · refine ⟨Sᶜ, ?_, fun hs => ?_⟩
        · show Sᶜ.Infinite
          rw [Set.not_infinite] at h
          by_contra hfin
          rw [Set.not_infinite] at hfin
          exact Set.infinite_univ ((h.union hfin).subset
            fun n _ => by by_cases hn : n ∈ S <;> simp)
        · have hempty : (Sᶜ ∩ S) = ∅ := by
            ext n; simp
          unfold lr_Splits at hs
          rw [hempty] at hs
          exact hs.1 Set.finite_empty⟩, rfl⟩

theorem lr_exists_badSplit_reapingSplit :
    ∃ E, lr_BadSplit E ∧ #E = lr_reapingSplit := by
  unfold lr_reapingSplit
  exact wellFounded_lt.min_mem {κ | ∃ E, lr_BadSplit E ∧ #E = κ} _

theorem lr_reapingSplit_le_of_badSplit {E : Set (Set ℕ)}
    (h : lr_BadSplit E) : lr_reapingSplit ≤ #E := by
  unfold lr_reapingSplit
  exact WellFoundedLT.min_le
    (s := {κ | ∃ E, lr_BadSplit E ∧ #E = κ}) ⟨E, h, rfl⟩

/-- `r_s` 不可数：可数族可分割。 -/
theorem lr_aleph1_le_reapingSplit : ℵ₁ ≤ lr_reapingSplit := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨E, hE, hmk⟩ := lr_exists_badSplit_reapingSplit
  have hle : #E ≤ ℵ₀ := by
    rw [hmk]
    exact Cardinal.lt_aleph_one_iff.mp hlt
  have hc : E.Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp hle
  obtain ⟨S, hS⟩ := lr_exists_splitter_countable hE.1 hc
  obtain ⟨e, he, hns⟩ := hE.2 S
  exact hns (hS e he)

/-- 坏二染色族亦无分割集（分割集给出非恒定二染色）。 -/
theorem lr_badSplit_of_bad2 {E : Set (Set ℕ)} (h : lr_Bad2 E) :
    lr_BadSplit E := by
  classical
  refine ⟨h.1, fun S => ?_⟩
  obtain ⟨e, he, hconst⟩ := h.2 (fun n => decide (n ∈ S))
  refine ⟨e, he, fun hs => ?_⟩
  obtain ⟨x, hx⟩ := hs.1.nonempty
  obtain ⟨y, hy⟩ := hs.2.nonempty
  exact hconst ⟨x, hx.1, y, hy.1, by
    simp [hx.2, hy.2]⟩

/-- **§1。** 分割版与非恒定版收割数相等，故 `𝔯` 不可数。 -/
theorem lr_reapingSplit_eq_reaping :
    lr_reaping = lr_reapingSplit := by
  apply le_antisymm
  · -- 尾族 `R'`：不可分割族的尾无真二染色，`|R'| ≤ |R|`。
    obtain ⟨R, hR, hmk⟩ := lr_exists_badSplit_reapingSplit
    set R' : Set (Set ℕ) :=
      {t | ∃ e ∈ R, ∃ m : ℕ, t = e \ Set.Iio m} with hR'def
    have hR'bad : lr_Bad2 R' := by
      constructor
      · rintro t ⟨e, he, m, rfl⟩
        exact (hR.1 e he).sdiff (Set.finite_Iio m)
      · intro h
        obtain ⟨e, he, hns⟩ := hR.2 {n | h n = true}
        -- `e` 未被分割：某一侧有限，取尾避开之。
        by_cases hfin : (e ∩ {n | h n = true}).Finite
        · obtain ⟨m, hm⟩ := hfin.bddAbove
          refine ⟨e \ Set.Iio (m + 1), ⟨e, he, m + 1, rfl⟩, ?_⟩
          rintro ⟨x, hx, y, hy, hxy⟩
          have hxf : h x = false := by
            by_contra hxt
            have hxt' : h x = true := by
              cases hxx : h x with
              | false => exact absurd hxx hxt
              | true => rfl
            have := hm ⟨hx.1, hxt'⟩
            simp at hx
            omega
          have hyf : h y = false := by
            by_contra hyt
            have hyt' : h y = true := by
              cases hyy : h y with
              | false => exact absurd hyy hyt
              | true => rfl
            have := hm ⟨hy.1, hyt'⟩
            simp at hy
            omega
          exact hxy (hxf.trans hyf.symm)
        · rw [Set.not_finite] at hfin
          have hfin2 : (e \ {n | h n = true}).Finite := by
            by_contra hf
            rw [Set.not_finite] at hf
            exact hns ⟨hfin, hf⟩
          obtain ⟨m, hm⟩ := hfin2.bddAbove
          refine ⟨e \ Set.Iio (m + 1), ⟨e, he, m + 1, rfl⟩, ?_⟩
          rintro ⟨x, hx, y, hy, hxy⟩
          have hxt : h x = true := by
            by_contra hxf
            have hxf' : h x = false := by
              cases hxx : h x with
              | false => rfl
              | true => exact absurd hxx hxf
            have hmem : x ∈ e \ {n | h n = true} :=
              ⟨hx.1, by simp [hxf']⟩
            have := hm hmem
            simp at hx
            omega
          have hyt : h y = true := by
            by_contra hyf
            have hyf' : h y = false := by
              cases hyy : h y with
              | false => rfl
              | true => exact absurd hyy hyf
            have hmem : y ∈ e \ {n | h n = true} :=
              ⟨hy.1, by simp [hyf']⟩
            have := hm hmem
            simp at hy
            omega
          exact hxy (hxt.trans hyt.symm)
    have hcard : #R' ≤ lr_reapingSplit := by
      have hbound : #R' ≤ #R * ℵ₀ := by
        have hsub : R' ⊆ Set.range
            (fun t : R × ℕ => t.1.1 \ Set.Iio t.2) := by
          rintro t ⟨e, he, m, rfl⟩
          exact ⟨⟨⟨e, he⟩, m⟩, rfl⟩
        calc #R' ≤ #(Set.range
                (fun t : R × ℕ => t.1.1 \ Set.Iio t.2)) :=
              Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #(R × ℕ) := Cardinal.mk_range_le
          _ = #R * ℵ₀ := by simp [Cardinal.mk_prod]
      have hmul : #R * ℵ₀ = #R := by
        rw [hmk]
        have h1 : ℵ₀ ≤ lr_reapingSplit :=
          (Cardinal.aleph0_lt_aleph_one).le.trans lr_aleph1_le_reapingSplit
        rw [Cardinal.mul_eq_max_of_aleph0_le_left h1
          (by simp), max_eq_left h1]
      rw [hmul, hmk] at hbound
      exact hbound
    exact (lr_reaping_le_of_bad2 hR'bad).trans hcard
  · obtain ⟨E, hE, hmk⟩ := lr_exists_bad2_reaping
    rw [← hmk]
    exact lr_reapingSplit_le_of_badSplit (lr_badSplit_of_bad2 hE)

theorem lr_aleph1_le_reaping : ℵ₁ ≤ lr_reaping := by
  rw [lr_reapingSplit_eq_reaping]
  exact lr_aleph1_le_reapingSplit

/-! ## §3 全部有限列表大小 -/

/-- 无限集 `A ⊆ ℕ` 有双射 `ℕ → A`（原文递增双射，只用双射性）。 -/
theorem lr_exists_bijection_infinite {A : Set ℕ} (hA : A.Infinite) :
    ∃ φ : ℕ → ℕ, Function.Injective φ ∧ Set.range φ = A := by
  haveI : Infinite A := Set.infinite_coe_iff.mpr hA
  have hcard : #ℕ = #A := by
    rw [Cardinal.mk_nat, Cardinal.mk_eq_aleph0 A]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  refine ⟨fun n => (e n).1, Subtype.val_injective.comp e.injective, ?_⟩
  have hcomp : (fun n => (e n).1) = Subtype.val ∘ e := rfl
  rw [hcomp, Set.range_comp]
  simp [Equiv.range_eq_univ e]

/-- **§3 上界构造。** `k ≥ 2` 时存在大小至多 `𝔯`、不可 `k`-染色的
无限边族：把坏二染色族沿无限集迭代转移 `k` 次，逐位固定颜色编码。 -/
theorem lr_exists_bad_fin {k : ℕ} (hk : 2 ≤ k) :
    ∃ E : Set (Set ℕ), (∀ e ∈ E, e.Infinite) ∧ #E ≤ lr_reaping ∧
      ∀ c : ℕ → Fin k, ∃ e ∈ E, ¬lr_NonconstantOn c e := by
  classical
  obtain ⟨R, hR, hRcard⟩ := lr_exists_bad2_reaping
  -- 每无限集 `A` 取双射 `φ A : ℕ → A`（原文递增双射，只用双射性）。
  have hφexists : ∀ A : Set ℕ, ∃ φ : ℕ → ℕ,
      A.Infinite → Function.Injective φ ∧ Set.range φ = A := by
    intro A
    by_cases hA : A.Infinite
    · obtain ⟨φ, hφ⟩ := lr_exists_bijection_infinite hA
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨id, fun h => absurd h hA⟩
  choose φ hφ using hφexists
  -- 转移族 `T A` 与迭代 `Rseq`。
  set T : Set ℕ → Set (Set ℕ) := fun A => (φ A '' ·) '' R with hTdef
  set Rseq : ℕ → Set (Set ℕ) := fun j =>
    Nat.rec {Set.univ} (fun _ s => ⋃ A ∈ s, T A) j with hRseqdef
  have hRseq_succ : ∀ j, Rseq (j + 1) = ⋃ A ∈ Rseq j, T A :=
    fun j => rfl
  have hmem_succ : ∀ {j : ℕ} {A e : Set ℕ},
      A ∈ Rseq j → e ∈ R → φ A '' e ∈ Rseq (j + 1) := by
    intro j A e hA he
    rw [hRseq_succ]
    exact Set.mem_biUnion hA ⟨e, he, rfl⟩
  have hinf_seq : ∀ j, ∀ A ∈ Rseq j, A.Infinite := by
    intro j
    induction j with
    | zero =>
      intro A hA
      simp only [hRseqdef, Nat.rec_zero, Set.mem_singleton_iff] at hA
      rw [hA]
      exact Set.infinite_univ
    | succ j ih =>
      intro A hA
      rw [hRseq_succ] at hA
      obtain ⟨A₀, hA₀, e, he, rfl⟩ := Set.mem_iUnion₂.mp hA
      exact (hR.1 e he).image
        ((hφ A₀ (ih A₀ hA₀)).1.injOn)
  have hcard_seq : ∀ j, #(Rseq (j + 1)) ≤ lr_reaping := by
    intro j
    induction j with
    | zero =>
      have hsub : Rseq 1 ⊆ T Set.univ := by
        intro A hA
        have hA' : A ∈ ⋃ A₀ ∈ Rseq 0, T A₀ := hA
        obtain ⟨A₀, hA₀, hAT⟩ := Set.mem_iUnion₂.mp hA'
        simp only [hRseqdef, Nat.rec_zero, Set.mem_singleton_iff] at hA₀
        rwa [hA₀] at hAT
      calc #(Rseq 1) ≤ #(T Set.univ) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #R := Cardinal.mk_image_le
        _ = lr_reaping := hRcard
    | succ j ih =>
      have hsub : Rseq (j + 2) ⊆ Set.range
          (fun t : Rseq (j + 1) × R => φ t.1.1 '' t.2.1) := by
        intro A hA
        have hA' : A ∈ ⋃ A₀ ∈ Rseq (j + 1), T A₀ := hA
        obtain ⟨A₀, hA₀, e, he, rfl⟩ := Set.mem_iUnion₂.mp hA'
        exact ⟨⟨⟨A₀, hA₀⟩, ⟨e, he⟩⟩, rfl⟩
      have hmul : lr_reaping * lr_reaping = lr_reaping := by
        rw [Cardinal.mul_eq_max_of_aleph0_le_left
          lr_aleph0_le_reaping (by
            exact ne_of_gt (lt_of_lt_of_le
              Cardinal.aleph0_pos lr_aleph0_le_reaping)),
          max_self]
      calc #(Rseq (j + 2)) ≤ #(Rseq (j + 1) × R) :=
            (Cardinal.mk_le_mk_of_subset hsub).trans
              Cardinal.mk_range_le
        _ = #(Rseq (j + 1)) * #R := by simp [Cardinal.mk_prod]
        _ ≤ lr_reaping * lr_reaping :=
            mul_le_mul' ih (le_of_eq hRcard)
        _ = lr_reaping := hmul
  -- 逐位固定：任意位族 `bit`，第 `j` 层有集合使前 `j` 位皆常值。
  have hbits : ∀ (bit : ℕ → ℕ → Bool) (j : ℕ),
      ∃ A ∈ Rseq j, ∀ i < j, ∀ x ∈ A, ∀ y ∈ A,
        bit i x = bit i y := by
    intro bit j
    induction j with
    | zero =>
      exact ⟨Set.univ, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ j ih =>
      obtain ⟨A, hA, hconst⟩ := ih
      obtain ⟨e, he, hbad⟩ := hR.2 (fun n => bit j (φ A n))
      refine ⟨φ A '' e, hmem_succ hA he, ?_⟩
      intro i hi x hx y hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hij | rfl
      · have hsubA : φ A '' e ⊆ A :=
          (Set.image_subset_range (φ A) e).trans
            (le_of_eq (hφ A (hinf_seq j A hA)).2)
        exact hconst i hij _ (hsubA ⟨a, ha, rfl⟩)
          _ (hsubA ⟨b, hb, rfl⟩)
      · exact lr_eq_of_not_nonconstantOn hbad a ha b hb
  -- 颜色编码为 `k` 位词，取第 `k` 层。
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hwcard : #(Fin (j + 2)) ≤ #(Fin (j + 2) → Bool) := by
    have hle : ((j + 2 : ℕ) : Cardinal) ≤
        2 ^ ((j + 2 : ℕ) : Cardinal) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    simpa only [Cardinal.mk_fin, Cardinal.mk_arrow, Cardinal.mk_bool,
      Cardinal.lift_id] using hle
  obtain ⟨w⟩ := (Cardinal.le_def _ _).mp hwcard
  have hw : Function.Injective w := w.injective
  refine ⟨Rseq (j + 2), hinf_seq (j + 2), hcard_seq (j + 1), fun c => ?_⟩
  obtain ⟨A, hA, hconst⟩ := hbits
    (fun i n => if h : i < j + 2 then w (c n) ⟨i, h⟩ else false)
    (j + 2)
  refine ⟨A, hA, fun hnc => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  apply hxy
  apply hw
  funext i
  have := hconst i.1 i.2 x hx y hy
  simpa [i.2] using this

/-- 被某个 `k`-元列表赋值阻碍的无限边族。 -/
def lr_BadKList (k : ℕ) (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧
    ∃ (γ : Type) (L : ℕ → Fin k → γ),
      (∀ n, Function.Injective (L n)) ∧
      ∀ f : ℕ → γ, (∀ n, ∃ i, f n = L n i) →
        ∃ e ∈ E, ¬lr_NonconstantOn f e

/-- **§3 主结论。** `k ≥ 2` 时不可 `k`-列表染色族的最小基数是 `𝔯`：
有大小恰 `𝔯` 的阻碍族，且任何阻碍族大小至少 `𝔯`。 -/
theorem lr_kList_min_eq {k : ℕ} (hk : 2 ≤ k) :
    (∃ E, lr_BadKList k E ∧ #E = lr_reaping) ∧
      ∀ E, lr_BadKList k E → lr_reaping ≤ #E := by
  constructor
  · obtain ⟨E, hinf, hcard, hbad⟩ := lr_exists_bad_fin hk
    have hE : lr_BadKList k E :=
      ⟨hinf, Fin k, fun _ => id, fun _ => Function.injective_id,
        fun f _ => hbad f⟩
    refine ⟨E, hE, le_antisymm hcard ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨f, hflist, hfproper⟩ :=
      lr_exists_proper_klist_of_mk_lt hk hinf hlt
        (L := fun _ => id) (fun _ => Function.injective_id)
    obtain ⟨e, he, hconst⟩ := hbad f
    exact hconst (hfproper e he)
  · intro E hE
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨γ, L, hL, hbad⟩ := hE.2
    obtain ⟨f, hflist, hfproper⟩ :=
      lr_exists_proper_klist_of_mk_lt hk hE.1 hlt hL
    obtain ⟨e, he, hconst⟩ := hbad f hflist
    exact hconst (hfproper e he)

/-! ## §4 固定列表赋值 -/

/-- 被固定列表赋值 `L` 阻碍的无限边族。 -/
def lr_BadFixed {k : ℕ} {γ : Type*} (L : ℕ → Fin k → γ)
    (E : Set (Set ℕ)) : Prop :=
  (∀ e ∈ E, e.Infinite) ∧
    ∀ f : ℕ → γ, (∀ n, ∃ i, f n = L n i) →
      ∃ e ∈ E, ¬lr_NonconstantOn f e

/-- §4 下界：固定赋值阻碍族大小至少 `𝔯`（§2/§3 下界）。 -/
theorem lr_reaping_le_of_badFixed {k : ℕ} (hk : 2 ≤ k)
    {γ : Type*} {L : ℕ → Fin k → γ}
    (hL : ∀ n, Function.Injective (L n))
    {E : Set (Set ℕ)} (hE : lr_BadFixed L E) :
    lr_reaping ≤ #E := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨f, hflist, hfproper⟩ :=
    lr_exists_proper_klist_of_mk_lt hk hE.1 hlt hL
  obtain ⟨e, he, hconst⟩ := hE.2 f hflist
  exact hconst (hfproper e he)

/-- §4 第一断言：某列表无限次出现时 `𝔩_L = 𝔯`。 -/
theorem lr_fixed_min_eq_of_repeat {k : ℕ} (hk : 2 ≤ k)
    {γ : Type*} {L : ℕ → Fin k → γ}
    (hL : ∀ n, Function.Injective (L n))
    {S : Set γ} (hS : {n | Set.range (L n) = S}.Infinite) :
    (∃ E, lr_BadFixed L E ∧ #E = lr_reaping) ∧
      ∀ E, lr_BadFixed L E → lr_reaping ≤ #E := by
  classical
  refine ⟨?_, fun E hE => lr_reaping_le_of_badFixed hk hL hE⟩
  set A : Set ℕ := {n | Set.range (L n) = S} with hAdef
  obtain ⟨n₀, hn₀⟩ := hS.nonempty
  -- `S` 与 `Fin k` 等势。
  have hSeq : Nonempty (Fin k ≃ S) := by
    have h1 : Set.range (L n₀) = S := hn₀
    rw [← h1]
    exact ⟨Equiv.ofInjective (L n₀) (hL n₀)⟩
  obtain ⟨σ⟩ := hSeq
  obtain ⟨E₀, hinf₀, hcard₀, hbad₀⟩ := lr_exists_bad_fin hk
  obtain ⟨φ, hφinj, hφrange⟩ := lr_exists_bijection_infinite hS
  have hEbad : lr_BadFixed L ((φ '' ·) '' E₀) := by
    refine ⟨?_, ?_⟩
    · rintro e ⟨e₀, he₀, rfl⟩
      exact (hinf₀ e₀ he₀).image hφinj.injOn
    · intro f hf
      have hfS : ∀ n, f (φ n) ∈ S := by
        intro n
        have hφn : φ n ∈ A := hφrange ▸ ⟨n, rfl⟩
        obtain ⟨i, hi⟩ := hf (φ n)
        rw [hi]
        have : Set.range (L (φ n)) = S := hφn
        rw [← this]
        exact ⟨i, rfl⟩
      obtain ⟨e₀, he₀, hconst⟩ :=
        hbad₀ (fun n => σ.symm ⟨f (φ n), hfS n⟩)
      refine ⟨φ '' e₀, ⟨e₀, he₀, rfl⟩, fun hnc => ?_⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      apply hxy
      have hgab := lr_eq_of_not_nonconstantOn hconst a ha b hb
      have := σ.symm.injective hgab
      exact congrArg Subtype.val this
  exact ⟨(φ '' ·) '' E₀, hEbad, le_antisymm
    (Cardinal.mk_image_le.trans hcard₀)
    (lr_reaping_le_of_badFixed hk hL hEbad)⟩

/-- §4 第二断言：每列表只出现有限次时有有限对一列表染色
（取枚举指标最大的列表元），故无阻碍族。 -/
theorem lr_exists_finite_to_one_of_finite_occ {k : ℕ} (hk : 1 ≤ k)
    {γ : Type*} {L : ℕ → Fin k → γ}
    (hfin : ∀ S : Set γ, {n | Set.range (L n) = S}.Finite) :
    ∃ f : ℕ → γ, (∀ n, ∃ i, f n = L n i) ∧
      ∀ c : γ, (f ⁻¹' {c}).Finite := by
  classical
  -- 全部颜色可数，取单射编码。
  set C : Set γ := ⋃ n, Set.range (L n) with hCdef
  have hCcount : C.Countable :=
    Set.countable_iUnion fun n =>
      (Set.finite_range (L n)).countable
  obtain ⟨code, hcode⟩ :=
    Set.countable_iff_exists_injOn.mp hCcount
  have hmax : ∀ n, ∃ i : Fin k, ∀ j : Fin k,
      code (L n j) ≤ code (L n i) := by
    intro n
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => code (L n i))
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose i hi using hmax
  refine ⟨fun n => L n (i n), fun n => ⟨i n, rfl⟩, fun c => ?_⟩
  -- 纤维中列表的值域含于有限颜色集 `D`，可能的值域只有有限个。
  set D : Set γ := {d ∈ C | code d ≤ code c} with hDdef
  have hDfin : D.Finite := by
    apply Set.Finite.of_finite_image (f := code)
    · apply Set.Finite.subset (Set.finite_le_nat (code c))
      rintro _ ⟨d, hd, rfl⟩
      exact hd.2
    · exact hcode.mono fun d hd => hd.1
  apply Set.Finite.subset
    ((hDfin.powerset).biUnion fun S _ => hfin S)
  intro n hn
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
  refine Set.mem_biUnion (x := Set.range (L n)) ?_ rfl
  · -- `range (L n) ⊆ D`。
    intro d hd
    obtain ⟨j, rfl⟩ := hd
    refine ⟨Set.mem_iUnion.mpr ⟨n, ⟨j, rfl⟩⟩, ?_⟩
    have := hi n j
    rw [hn] at this
    exact this

/-- §4 二分法合并陈述。 -/
theorem lr_fixed_dichotomy {k : ℕ} (hk : 2 ≤ k)
    {γ : Type*} {L : ℕ → Fin k → γ}
    (hL : ∀ n, Function.Injective (L n)) :
    ((∃ S : Set γ, {n | Set.range (L n) = S}.Infinite) →
      (∃ E, lr_BadFixed L E ∧ #E = lr_reaping) ∧
        ∀ E, lr_BadFixed L E → lr_reaping ≤ #E) ∧
    ((∀ S : Set γ, {n | Set.range (L n) = S}.Finite) →
      ∃ f : ℕ → γ, (∀ n, ∃ i, f n = L n i) ∧
        ∀ c : γ, (f ⁻¹' {c}).Finite ∧
        ∀ E, ¬lr_BadFixed L E) := by
  constructor
  · rintro ⟨S, hS⟩
    exact lr_fixed_min_eq_of_repeat hk hL hS
  · intro hfin
    obtain ⟨f, hflist, hfiber⟩ :=
      lr_exists_finite_to_one_of_finite_occ (by omega) hfin
    refine ⟨f, hflist, fun c => ⟨hfiber c, fun E hE => ?_⟩⟩
    obtain ⟨e, he, hconst⟩ := hE.2 f hflist
    obtain ⟨x, hx⟩ := (hE.1 e he).nonempty
    have hsub : e ⊆ f ⁻¹' {f x} := by
      intro y hy
      exact lr_eq_of_not_nonconstantOn hconst y hy x hx
    exact hE.1 e he ((hfiber (f x)).subset hsub)

/-- §4 例一：`L_n = {0, n+1}` 全体交非空，但无阻碍族。 -/
theorem lr_fixed_example_common :
    (0 : ℕ) ∈ ⋂ n, Set.range (![0, n + 1] : Fin 2 → ℕ) ∧
    ∀ E, ¬lr_BadFixed (fun n => ![0, n + 1]) E := by
  have hrange : ∀ n, Set.range (![0, n + 1] : Fin 2 → ℕ)
      = {0, n + 1} := by
    intro n
    ext x
    simp only [Fin.exists_fin_two, Set.mem_range, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  constructor
  · simp [hrange]
  · have hfin : ∀ S : Set ℕ,
        {n | Set.range (![0, n + 1] : Fin 2 → ℕ) = S}.Finite := by
      intro S
      apply Set.Subsingleton.finite
      intro a ha b hb
      simp only [Set.mem_ofPred_eq, hrange] at ha hb
      have hmem : a + 1 ∈ ({0, b + 1} : Set ℕ) := by
        have h1 : a + 1 ∈ ({0, a + 1} : Set ℕ) := by simp
        rw [ha, ← hb] at h1
        exact h1
      simp at hmem
      omega
    obtain ⟨f, hflist, hfiber⟩ :=
      lr_exists_finite_to_one_of_finite_occ (k := 2) (by norm_num)
        hfin
    intro E hE
    obtain ⟨e, he, hconst⟩ := hE.2 f hflist
    obtain ⟨x, hx⟩ := (hE.1 e he).nonempty
    have hsub : e ⊆ f ⁻¹' {f x} := by
      intro y hy
      exact lr_eq_of_not_nonconstantOn hconst y hy x hx
    exact hE.1 e he ((hfiber (f x)).subset hsub)

/-- §4 例二：三列表循环赋值全体交为空，但 `𝔩_L = 𝔯`。 -/
theorem lr_fixed_example_cyclic :
    (⋂ n, Set.range
      (![⟨n % 3, Nat.mod_lt n (by norm_num)⟩,
        ⟨(n + 1) % 3, Nat.mod_lt (n + 1) (by norm_num)⟩] :
        Fin 2 → Fin 3)) = ∅ ∧
    (∃ E, lr_BadFixed
      (fun n => (![⟨n % 3, Nat.mod_lt n (by norm_num)⟩,
        ⟨(n + 1) % 3, Nat.mod_lt (n + 1) (by norm_num)⟩] : Fin 2 → Fin 3)) E ∧
      #E = lr_reaping) ∧
    ∀ E, lr_BadFixed
      (fun n => (![⟨n % 3, Nat.mod_lt n (by norm_num)⟩,
        ⟨(n + 1) % 3, Nat.mod_lt (n + 1) (by norm_num)⟩] : Fin 2 → Fin 3)) E →
      lr_reaping ≤ #E := by
  set L : ℕ → Fin 2 → Fin 3 := fun n =>
    ![⟨n % 3, Nat.mod_lt n (by norm_num)⟩,
      ⟨(n + 1) % 3, Nat.mod_lt (n + 1) (by norm_num)⟩] with hLdef
  have hLinj : ∀ n, Function.Injective (L n) := by
    intro n a b hab
    have hne : (⟨n % 3, Nat.mod_lt n (by norm_num)⟩ : Fin 3) ≠
        ⟨(n + 1) % 3, Nat.mod_lt (n + 1) (by norm_num)⟩ := by
      intro h
      have h1 : n % 3 = (n + 1) % 3 := congrArg Fin.val h
      have h2 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
      have h3 : (n + 1) % 3 = (n % 3 + 1) % 3 := by
        rw [Nat.add_mod]
      omega
    fin_cases a <;> fin_cases b <;>
      simp only [hLdef] at hab
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  have hrange3 : ∀ j, Set.range (L (3 * j)) = {0, 1} := by
    intro j
    ext x
    fin_cases x <;> simp [hLdef]
  have hrepeat : {n | Set.range (L n) = ({0, 1} : Set (Fin 3))}
      |>.Infinite := by
    apply Set.Infinite.mono (s := Set.range fun j => 3 * j)
    · rintro _ ⟨j, rfl⟩
      exact hrange3 j
    · exact Set.infinite_range_of_injective
        (fun a b hab => by omega)
  obtain ⟨h1, h2⟩ := lr_fixed_min_eq_of_repeat (k := 2)
    (by norm_num) hLinj hrepeat
  refine ⟨?_, h1, h2⟩
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  simp only [Set.mem_iInter] at hx
  have h0 := hx 0
  have h1' := hx 1
  have h2' := hx 2
  fin_cases x <;> simp at h0 h1' h2'

end Lr
