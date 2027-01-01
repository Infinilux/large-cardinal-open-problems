import Mathlib.Data.Set.Card
import Mathlib.Tactic
import ReesZeroDominant
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Order.Zorn

/-!
# 极限基数 Rees 零矩阵半群的完全映射（整题补齐之二）

形式化 `paper/LimitCardinalReesZero.md` 全篇：
§1 顶点覆盖基数障碍（有限情形与 `κ ≤ τ⁺` 情形）、
§2 平衡极限基数精确判据（支撑 + 全基数匹配）、
§3 可数无限分类（四行表）及「无有限顶点覆盖」等价条件，
以及任意无限极限总基数的推广分类。
充分方向复用已有的 `balancedWithSupportMatching` 与严格占优判据。
-/

namespace ReesZeroTransversal

universe u
open Cardinal Set
variable {I G L : Type u} [Group G] {P : L → I → Option G}

/-- 完全映射给出的表示：每个符号 `z` 唯一写成 `x · perm x`，
且 `x.row = z.row`、`perm x` 的列为 `z.col`、夹心元非零。 -/
theorem repr (m : CompleteMapping P) (z : Cell I G L) :
    let a := restrictMatching m
    let x := a.symbol.symm z
    (a.perm x).col = z.col ∧ P x.col (a.perm x).row ≠ none ∧ x.row = z.row := by
  intro a x
  have h : prodCell P x (a.perm x) = some z := by
    have := a.admissible x
    rwa [show a.symbol x = z from a.symbol.apply_symm_apply z] at this
  change (P x.col (a.perm x).row).map (fun p => ⟨x.row, x.val * p * (a.perm x).val,
    (a.perm x).col⟩) = some z at h
  cases hp : P x.col (a.perm x).row with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    have hcol := congrArg Cell.col h
    have hrow := congrArg Cell.row h
    exact ⟨hcol, by simp [hp], hrow⟩

/-- §1 有限情形：`G` 与顶点覆盖 `A, B` 都有限、`I, L` 无限时无完全映射。 -/
theorem vertexCover_finite [Infinite I] [Infinite L] (m : CompleteMapping P)
    {A : Set L} {B : Set I} (hA : A.Finite) (hB : B.Finite) (hG : Finite G)
    (cover : ∀ l i, P l i ≠ none → l ∈ A ∨ i ∈ B) : False := by
  classical
  let a := restrictMatching m
  obtain ⟨n, hn⟩ : ∃ n, A.ncard + B.ncard < n ∧ 0 < n :=
    ⟨A.ncard + B.ncard + 1, by omega, by omega⟩
  obtain ⟨I₀, hI₀⟩ := Infinite.exists_subset_card_eq I n
  obtain ⟨L₀, hL₀⟩ := Infinite.exists_subset_card_eq L n
  letI : Fintype G := Fintype.ofFinite G
  let D : Finset (I × L × G) := I₀ ×ˢ L₀ ×ˢ Finset.univ
  let zOf : I × L × G → Cell I G L := fun t => ⟨t.1, t.2.2, t.2.1⟩
  let xOf : I × L × G → Cell I G L := fun t => a.symbol.symm (zOf t)
  have hxrow : ∀ t, (xOf t).row = t.1 := fun t => (repr m (zOf t)).2.2
  have hycol : ∀ t, (a.perm (xOf t)).col = t.2.1 := fun t => (repr m (zOf t)).1
  have hsupp : ∀ t, P (xOf t).col (a.perm (xOf t)).row ≠ none :=
    fun t => (repr m (zOf t)).2.1
  have hz : ∀ t, a.symbol (xOf t) = zOf t :=
    fun t => a.symbol.apply_symm_apply _
  -- 行付费部分注入 I₀ × G × A
  let Dr := D.filter (fun t => (xOf t).col ∈ A)
  let Dc := D.filter (fun t => (xOf t).col ∉ A)
  have hsplit : D.card = Dr.card + Dc.card :=
    (Finset.card_filter_add_card_filter_not (s := D)
      (p := fun t => (xOf t).col ∈ A)).symm
  have hrow : Dr.card ≤ n * (Fintype.card G * A.ncard) := by
    have h := Finset.card_le_card_of_injOn
      (f := fun t : I × L × G => (t.1, (xOf t).val, (xOf t).col))
      (t := I₀ ×ˢ Finset.univ ×ˢ hA.toFinset)
      (by
        intro t ht
        have ht' : t ∈ D ∧ (xOf t).col ∈ A := Finset.mem_filter.mp ht
        have htI : t.1 ∈ I₀ := (Finset.mem_product.mp ht'.1).1
        have htA := ht'.2
        exact Finset.mem_product.mpr ⟨htI, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, hA.mem_toFinset.mpr htA⟩⟩)
      (by
        intro s _ t _ he
        have he : (s.1, (xOf s).val, (xOf s).col) = (t.1, (xOf t).val, (xOf t).col) := he
        have hx : xOf s = xOf t := Cell.ext (by rw [hxrow, hxrow]; exact congrArg (fun q : I × G × L => q.1) he)
          (congrArg (fun q => q.2.1) he) (congrArg (fun q => q.2.2) he)
        have hzz : zOf s = zOf t := by rw [← hz s, ← hz t, hx]
        exact Prod.ext (congrArg Cell.row hzz)
          (Prod.ext (congrArg Cell.col hzz) (congrArg Cell.val hzz)))
    calc Dr.card ≤ (I₀ ×ˢ Finset.univ ×ˢ hA.toFinset).card := h
      _ = n * (Fintype.card G * A.ncard) := by
          rw [Finset.card_product, Finset.card_product, hI₀, Finset.card_univ,
            ← Set.ncard_eq_toFinset_card A hA]
  have hcol : Dc.card ≤ B.ncard * (Fintype.card G * n) := by
    have h := Finset.card_le_card_of_injOn
      (f := fun t : I × L × G => ((a.perm (xOf t)).row, (a.perm (xOf t)).val, t.2.1))
      (t := hB.toFinset ×ˢ Finset.univ ×ˢ L₀)
      (by
        intro t ht
        have ht' : t ∈ D ∧ (xOf t).col ∉ A := Finset.mem_filter.mp ht
        have htL : t.2.1 ∈ L₀ := (Finset.mem_product.mp (Finset.mem_product.mp ht'.1).2).1
        have htA := ht'.2
        refine Finset.mem_product.mpr ⟨hB.mem_toFinset.mpr ?_,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, htL⟩⟩
        rcases cover _ _ (hsupp t) with h | h
        · exact absurd h htA
        · exact h)
      (by
        intro s _ t _ he
        have he : ((a.perm (xOf s)).row, (a.perm (xOf s)).val, s.2.1)
            = ((a.perm (xOf t)).row, (a.perm (xOf t)).val, t.2.1) := he
        have hy : a.perm (xOf s) = a.perm (xOf t) :=
          Cell.ext (congrArg (fun q : I × G × L => q.1) he) (congrArg (fun q => q.2.1) he)
            (by rw [hycol, hycol]; exact congrArg (fun q => q.2.2) he)
        have hx : xOf s = xOf t := a.perm.injective hy
        have hzz : zOf s = zOf t := by rw [← hz s, ← hz t, hx]
        exact Prod.ext (congrArg Cell.row hzz)
          (Prod.ext (congrArg Cell.col hzz) (congrArg Cell.val hzz)))
    calc Dc.card ≤ (hB.toFinset ×ˢ Finset.univ ×ˢ L₀).card := h
      _ = B.ncard * (Fintype.card G * n) := by
          rw [Finset.card_product, Finset.card_product, hL₀, Finset.card_univ,
            ← Set.ncard_eq_toFinset_card B hB]
  have hD : D.card = n * (n * Fintype.card G) := by
    rw [show D = I₀ ×ˢ L₀ ×ˢ Finset.univ from rfl, Finset.card_product,
      Finset.card_product, hI₀, hL₀, Finset.card_univ]
  have hg : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hle : n * (n * Fintype.card G)
      ≤ n * (Fintype.card G * A.ncard) + B.ncard * (Fintype.card G * n) := by
    rw [← hD, hsplit]; exact Nat.add_le_add hrow hcol
  have hle' : n ≤ A.ncard + B.ncard := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hg hn.2)
    calc n * (Fintype.card G * n) = n * (n * Fintype.card G) := by ring
      _ ≤ n * (Fintype.card G * A.ncard) + B.ncard * (Fintype.card G * n) := hle
      _ = (A.ncard + B.ncard) * (Fintype.card G * n) := by ring
  omega

/-- §1 基数情形：`τ ≥ ℵ₀` 界住 `|G|, |A|, |B|` 时 `|I| ≤ τ⁺`（`I, L` 同基数）。 -/
theorem vertexCover_card (m : CompleteMapping P) (same : #I = #L)
    {A : Set L} {B : Set I} (cover : ∀ l i, P l i ≠ none → l ∈ A ∨ i ∈ B)
    {τ : Cardinal} (hτ : ℵ₀ ≤ τ) (hG : #G ≤ τ) (hA : #A ≤ τ) (hB : #B ≤ τ) :
    #I ≤ Order.succ τ := by
  classical
  by_contra hlt
  push_neg at hlt
  let a := restrictMatching m
  obtain ⟨J, -, hJ⟩ := (Cardinal.le_mk_iff_exists_subset
    (s := (Set.univ : Set I)) (c := Order.succ τ)).mp (by simpa [mk_univ] using hlt.le)
  -- 行付费乘积的末指标集 S，|S| ≤ τ⁺
  let T : Set (Cell I G L) := {z | z.row ∈ J ∧ (a.symbol.symm z).col ∈ A}
  let S : Set L := Cell.col '' T
  have hT : #T ≤ Order.succ τ := by
    have hinj : Function.Injective
        (fun z : T => ((⟨z.1.row, z.2.1⟩ : J), (a.symbol.symm z.1).val,
          (⟨(a.symbol.symm z.1).col, z.2.2⟩ : A))) := by
      intro s t he
      have he : ((⟨s.1.row, s.2.1⟩ : J), (a.symbol.symm s.1).val,
            (⟨(a.symbol.symm s.1).col, s.2.2⟩ : A))
          = ((⟨t.1.row, t.2.1⟩ : J), (a.symbol.symm t.1).val,
            (⟨(a.symbol.symm t.1).col, t.2.2⟩ : A)) := he
      apply Subtype.ext
      have hx : a.symbol.symm s.1 = a.symbol.symm t.1 := by
        apply Cell.ext
        · rw [(repr m s.1).2.2, (repr m t.1).2.2]
          exact congrArg (fun q : J => q.1) (congrArg (fun q : J × G × A => q.1) he)
        · exact congrArg (fun q => q.2.1) he
        · exact congrArg (fun q : A => q.1) (congrArg (fun q : J × G × A => q.2.2) he)
      have := congrArg a.symbol hx
      rwa [a.symbol.apply_symm_apply, a.symbol.apply_symm_apply] at this
    calc #T ≤ #(J × G × A) := mk_le_of_injective hinj
      _ = Order.succ τ * (#G * #A) := by simp [mk_prod, hJ]
      _ ≤ Order.succ τ := by
          have hsucc : ℵ₀ ≤ Order.succ τ := hτ.trans (Order.le_succ τ)
          have hGA : #G * #A ≤ Order.succ τ :=
            ((mul_le_mul hG hA zero_le zero_le).trans_eq (Cardinal.mul_eq_self hτ)).trans
              (Order.le_succ τ)
          rcases eq_or_ne (#G * #A) 0 with h | h
          · simp [h]
          · rw [Cardinal.mul_eq_left hsucc hGA h]
  have hS : #S ≤ Order.succ τ := mk_image_le.trans hT
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : L, m₀ ∉ S := by
    by_contra hall
    push_neg at hall
    have : S = Set.univ := Set.eq_univ_of_forall hall
    rw [this, mk_univ, ← same] at hS
    exact absurd (hlt.trans_le hS) (lt_irrefl _)
  -- J 的行在 (i, m₀) 格全为列付费，注入 B × G
  let yOf : J → Cell I G L := fun i => a.perm (a.symbol.symm ⟨i.1, 1, m₀⟩)
  have hyB : ∀ i : J, (yOf i).row ∈ B := by
    intro i
    rcases cover _ _ (repr m ⟨i.1, 1, m₀⟩).2.1 with h | h
    · exfalso
      exact hm₀ ⟨⟨i.1, 1, m₀⟩, ⟨i.2, h⟩, rfl⟩
    · exact h
  have hinj : Function.Injective
      (fun i : J => ((⟨(yOf i).row, hyB i⟩ : B), (yOf i).val)) := by
    intro s t he
    have he : ((⟨(yOf s).row, hyB s⟩ : B), (yOf s).val)
        = ((⟨(yOf t).row, hyB t⟩ : B), (yOf t).val) := he
    apply Subtype.ext
    have hy : yOf s = yOf t := Cell.ext (congrArg (fun q : B => q.1) (congrArg (fun q : B × G => q.1) he))
      (congrArg Prod.snd he) (by rw [(repr m ⟨s.1, 1, m₀⟩).1, (repr m ⟨t.1, 1, m₀⟩).1])
    have hx : a.symbol.symm ⟨s.1, 1, m₀⟩ = a.symbol.symm ⟨t.1, 1, m₀⟩ :=
      a.perm.injective hy
    have hzz := congrArg a.symbol hx
    rw [a.symbol.apply_symm_apply, a.symbol.apply_symm_apply] at hzz
    exact congrArg Cell.row hzz
  have hle : Order.succ τ ≤ τ := by
    calc Order.succ τ = #J := hJ.symm
      _ ≤ #(B × G) := mk_le_of_injective hinj
      _ = #B * #G := by simp [mk_prod]
      _ ≤ τ := (mul_le_mul hB hG zero_le zero_le).trans_eq (Cardinal.mul_eq_self hτ)
  exact absurd hle (not_le_of_gt (Order.lt_succ τ))


/-- 支撑匹配：指标集 `M` 到两侧的单射，逐点夹心元非零。 -/
def SupportMatching (P : L → I → Option G) (M : Type u) : Prop :=
  ∃ l : M ↪ L, ∃ j : M ↪ I, ∀ m, ∃ p, P (l m) (j m) = some p

/-- 极大支撑匹配存在（Zorn），其端点构成顶点覆盖。 -/
theorem exists_maximal_matching :
    ∃ Mset : Set (L × I), Set.InjOn Prod.fst Mset ∧ Set.InjOn Prod.snd Mset
      ∧ (∀ p ∈ Mset, P p.1 p.2 ≠ none)
      ∧ ∀ l i, P l i ≠ none → l ∈ Prod.fst '' Mset ∨ i ∈ Prod.snd '' Mset := by
  classical
  -- Zorn 取极大匹配，其端点构成顶点覆盖
  let Good : Set (Set (L × I)) := {s | Set.InjOn Prod.fst s ∧ Set.InjOn Prod.snd s
    ∧ ∀ p ∈ s, P p.1 p.2 ≠ none}
  obtain ⟨Mset, hMgood, hMmax⟩ := zorn_subset Good (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro p hp q hq he
      obtain ⟨s, hs, hps⟩ := Set.mem_sUnion.mp hp
      obtain ⟨t, ht, hqt⟩ := Set.mem_sUnion.mp hq
      rcases hchain.total hs ht with h | h
      · exact (hc ht).1 (h hps) hqt he
      · exact (hc hs).1 hps (h hqt) he
    · intro p hp q hq he
      obtain ⟨s, hs, hps⟩ := Set.mem_sUnion.mp hp
      obtain ⟨t, ht, hqt⟩ := Set.mem_sUnion.mp hq
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2.1 (h hps) hqt he
      · exact (hc hs).2.1 hps (h hqt) he
    · intro p hp
      obtain ⟨s, hs, hps⟩ := Set.mem_sUnion.mp hp
      exact (hc hs).2.2 p hps)
  obtain ⟨hinjL, hinjI, hsupp⟩ := hMgood
  have cover : ∀ l i, P l i ≠ none → l ∈ Prod.fst '' Mset ∨ i ∈ Prod.snd '' Mset := by
    intro l i hli
    by_contra hcon
    push Not at hcon
    have hsub : Mset ⊆ insert (l, i) Mset := Set.subset_insert _ _
    have hgood : insert (l, i) Mset ∈ Good := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp q hq he
        rcases Set.mem_insert_iff.mp hp with rfl | hp'
        · rcases Set.mem_insert_iff.mp hq with rfl | hq'
          · rfl
          · exact absurd ⟨q, hq', he.symm⟩ hcon.1
        · rcases Set.mem_insert_iff.mp hq with rfl | hq'
          · exact absurd ⟨p, hp', he⟩ hcon.1
          · exact hinjL hp' hq' he
      · intro p hp q hq he
        rcases Set.mem_insert_iff.mp hp with rfl | hp'
        · rcases Set.mem_insert_iff.mp hq with rfl | hq'
          · rfl
          · exact absurd ⟨q, hq', he.symm⟩ hcon.2
        · rcases Set.mem_insert_iff.mp hq with rfl | hq'
          · exact absurd ⟨p, hp', he⟩ hcon.2
          · exact hinjI hp' hq' he
      · intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hp'
        · exact hli
        · exact hsupp p hp'
    have heq := hMmax hgood hsub
    exact hcon.1 ⟨(l, i), heq (Set.mem_insert _ _), rfl⟩
  exact ⟨Mset, hinjL, hinjI, hsupp, cover⟩

/-- §2 平衡极限基数判据：`|I| = |L| = κ` 为无限极限基数、`|G| < κ` 时，
完全映射存在 iff 支撑非空且支撑图有 `κ` 大小的匹配。 -/
theorem limitCardinal [Nonempty I] [Nonempty L] (same : #I = #L)
    (hκ : ℵ₀ ≤ #I) (hlim : Order.IsSuccLimit #I) (hG : #G < #I) :
    Nonempty (CompleteMapping P) ↔ Supported P
      ∧ ∃ M : Type u, #I ≤ #M ∧ SupportMatching P M := by
  classical
  haveI : Infinite I := Cardinal.aleph0_le_mk_iff.mp hκ
  haveI : Infinite L := Cardinal.aleph0_le_mk_iff.mp (same ▸ hκ)
  constructor
  · rintro ⟨m⟩
    refine ⟨supportedNecessary m, ?_⟩
    obtain ⟨Mset, hinjL, hinjI, hsupp, cover⟩ := exists_maximal_matching (P := P)
    -- 极大匹配必有 κ 大小，否则顶点覆盖障碍
    have hMcard : #I ≤ #Mset := by
      by_contra hlt
      push Not at hlt
      have hA : #(Prod.fst '' Mset) < #I := mk_image_le.trans_lt hlt
      have hB : #(Prod.snd '' Mset) < #I := mk_image_le.trans_lt hlt
      by_cases hκ0 : #I = ℵ₀
      · exact vertexCover_finite m
          (Cardinal.lt_aleph0_iff_finite.mp (hκ0 ▸ hA))
          (Cardinal.lt_aleph0_iff_finite.mp (hκ0 ▸ hB))
          (Cardinal.lt_aleph0_iff_finite.mp (hκ0 ▸ hG))
          cover
      · have hκ' : ℵ₀ < #I := hκ.lt_of_ne (Ne.symm hκ0)
        let τ := max ℵ₀ (max #G (max #(Prod.fst '' Mset) #(Prod.snd '' Mset)))
        have hτ : τ < #I := by
          simp only [τ, max_lt_iff]
          exact ⟨hκ', hG, hA, hB⟩
        have hle := vertexCover_card m same cover (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        exact absurd (hlim.succ_lt hτ) (not_lt_of_ge hle)
    refine ⟨Mset, hMcard, ⟨fun p => p.1.1, fun p q he => Subtype.ext
      (hinjL p.2 q.2 he)⟩, ⟨fun p => p.1.2, fun p q he => Subtype.ext
      (hinjI p.2 q.2 he)⟩, fun p => ?_⟩
    have h := hsupp p.1 p.2
    cases hp : P p.1.1 p.1.2 with
    | none => exact absurd hp h
    | some v => exact ⟨v, rfl⟩
  · rintro ⟨reg, M, hM, l, j, hsupp⟩
    exact balancedWithSupportMatching P same hG.le hM l j hsupp reg


/-- 无限匹配 iff 支撑图无有限顶点覆盖（§3 末行等价条件）。 -/
theorem infiniteMatching_iff_no_finite_cover :
    (∃ M : Type u, Infinite M ∧ SupportMatching P M) ↔
    ¬∃ A : Set L, ∃ B : Set I, A.Finite ∧ B.Finite
      ∧ ∀ l i, P l i ≠ none → l ∈ A ∨ i ∈ B := by
  classical
  constructor
  · rintro ⟨M, hM, l, j, hsupp⟩ ⟨A, B, hA, hB, cover⟩
    haveI := hM
    have hchoice : ∀ m : M, l m ∈ A ∨ j m ∈ B := by
      intro m
      obtain ⟨p, hp⟩ := hsupp m
      exact cover _ _ (by rw [hp]; exact Option.some_ne_none p)
    let f : M → A ⊕ B := fun m =>
      if h : l m ∈ A then Sum.inl ⟨l m, h⟩
      else Sum.inr ⟨j m, (hchoice m).resolve_left h⟩
    have hinj : Function.Injective f := by
      intro s t he
      by_cases hs : l s ∈ A <;> by_cases ht : l t ∈ A
      · simp only [f, hs, ht, dif_pos, Sum.inl.injEq] at he
        exact l.injective (Subtype.ext_iff.mp he)
      · simp [f, hs, ht] at he
      · simp [f, hs, ht] at he
      · simp [f, hs, ht] at he
        exact he
    haveI : Finite A := hA
    haveI : Finite B := hB
    haveI := Finite.of_injective f hinj
    exact _root_.not_finite M
  · intro hcover
    obtain ⟨Mset, hinjL, hinjI, hsupp, cover⟩ := exists_maximal_matching (P := P)
    have hinf : Infinite Mset := by
      by_contra hfin
      have hfin : Finite Mset := Finite.of_not_infinite hfin
      exact hcover ⟨Prod.fst '' Mset, Prod.snd '' Mset,
        Set.Finite.image _ (Set.finite_coe_iff.mpr hfin),
        Set.Finite.image _ (Set.finite_coe_iff.mpr hfin), cover⟩
    refine ⟨Mset, hinf, ⟨fun p => p.1.1, fun p q he => Subtype.ext (hinjL p.2 q.2 he)⟩,
      ⟨fun p => p.1.2, fun p q he => Subtype.ext (hinjI p.2 q.2 he)⟩, fun p => ?_⟩
    have h := hsupp p.1 p.2
    cases hp : P p.1.1 p.1.2 with
    | none => exact absurd hp h
    | some v => exact ⟨v, rfl⟩


/-- §3 可数无限分类：`G, I, L` 非空可数、至少一个无限时，
完全映射存在 iff 支撑非空且满足四行表对应行的附加条件。 -/
theorem countableClassification [Nonempty I] [Nonempty L]
    [Countable G] [Countable I] [Countable L]
    (hinf : Infinite G ∨ Infinite I ∨ Infinite L) :
    Nonempty (CompleteMapping P) ↔ Supported P ∧
      (Infinite G
        ∨ (Finite G ∧ Finite I ∧ Infinite L ∧ ∀ j, Infinite (Neighbors P j))
        ∨ (Finite G ∧ Finite L ∧ Infinite I ∧ ∀ l, Infinite (RowNeighbors P l))
        ∨ (Finite G ∧ Infinite I ∧ Infinite L
            ∧ ∃ M : Type u, Infinite M ∧ SupportMatching P M)) := by
  classical
  rcases finite_or_infinite G with hG | hG
  · rcases finite_or_infinite I with hI | hI
    · rcases finite_or_infinite L with hL | hL
      · rcases hinf with h | h | h
        · exact absurd h (Finite.not_infinite hG)
        · exact absurd h (Finite.not_infinite hI)
        · exact absurd h (Finite.not_infinite hL)
      · -- G, I 有限，L 无限：列占优
        have hcardI : #I < #L := by
          rw [Cardinal.mk_eq_aleph0 L]
          exact Cardinal.lt_aleph0_iff_finite.mpr hI
        have hcardG : #G < #L := by
          rw [Cardinal.mk_eq_aleph0 L]
          exact Cardinal.lt_aleph0_iff_finite.mpr hG
        constructor
        · rintro ⟨m⟩
          refine ⟨supportedNecessary m, Or.inr (Or.inl ⟨hG, hI, hL, fun j => ?_⟩)⟩
          have hn := columnNecessity P hcardI hcardG m j
          rw [Cardinal.mk_eq_aleph0 L] at hn
          exact Cardinal.aleph0_le_mk_iff.mp hn.ge
        · rintro ⟨reg, h | ⟨-, -, -, hn⟩ | ⟨-, hL', -⟩ | ⟨-, hI', -⟩⟩
          · exact absurd h (Finite.not_infinite hG)
          · obtain ⟨m⟩ := (strictlyDominantColumn P hcardI hcardG reg.1).mpr
              (fun j => by
                haveI := hn j
                rw [Cardinal.mk_eq_aleph0 (Neighbors P j), Cardinal.mk_eq_aleph0 L])
            exact ⟨m⟩
          · exact absurd hL' (Infinite.not_finite)
          · exact absurd hI' (Finite.not_infinite hI)
    · rcases finite_or_infinite L with hL | hL
      · -- G, L 有限，I 无限：行占优
        have hcardL : #L < #I := by
          rw [Cardinal.mk_eq_aleph0 I]
          exact Cardinal.lt_aleph0_iff_finite.mpr hL
        have hcardG : #G < #I := by
          rw [Cardinal.mk_eq_aleph0 I]
          exact Cardinal.lt_aleph0_iff_finite.mpr hG
        constructor
        · rintro ⟨m⟩
          refine ⟨supportedNecessary m, Or.inr (Or.inr (Or.inl ⟨hG, hL, hI, fun l => ?_⟩))⟩
          have hn := (strictlyDominantRow P hcardL hcardG
            (supportedNecessary m).2).mp ⟨m⟩ l
          rw [Cardinal.mk_eq_aleph0 I] at hn
          exact Cardinal.aleph0_le_mk_iff.mp hn.ge
        · rintro ⟨reg, h | ⟨-, hI', -⟩ | ⟨-, -, -, hn⟩ | ⟨-, -, hL', -⟩⟩
          · exact absurd h (Finite.not_infinite hG)
          · exact absurd hI' (Infinite.not_finite)
          · exact (strictlyDominantRow P hcardL hcardG reg.2).mpr
              (fun l => by
                haveI := hn l
                rw [Cardinal.mk_eq_aleph0 (RowNeighbors P l), Cardinal.mk_eq_aleph0 I])
          · exact absurd hL' (Finite.not_infinite hL)
      · -- G 有限，I, L 无限：平衡极限基数 ℵ₀
        have hsame : #I = #L := by
          rw [Cardinal.mk_eq_aleph0 I, Cardinal.mk_eq_aleph0 L]
        have hlim := limitCardinal (P := P) hsame
          (by rw [Cardinal.mk_eq_aleph0 I])
          (by rw [Cardinal.mk_eq_aleph0 I]; exact Cardinal.isSuccLimit_aleph0)
          (by rw [Cardinal.mk_eq_aleph0 I]
              exact Cardinal.lt_aleph0_iff_finite.mpr hG)
        constructor
        · intro hm
          obtain ⟨reg, M, hM, hmatch⟩ := hlim.mp hm
          refine ⟨reg, Or.inr (Or.inr (Or.inr ⟨hG, hI, hL, M, ?_, hmatch⟩))⟩
          exact Cardinal.aleph0_le_mk_iff.mp
            ((Cardinal.mk_eq_aleph0 I).ge.trans hM)
        · rintro ⟨reg, h | ⟨-, hI', -⟩ | ⟨-, hL', -⟩ | ⟨-, -, -, M, hM, hmatch⟩⟩
          · exact absurd h (Finite.not_infinite hG)
          · exact absurd hI' (Infinite.not_finite)
          · exact absurd hL' (Infinite.not_finite)
          · exact hlim.mpr ⟨reg, M,
              (Cardinal.mk_eq_aleph0 I).le.trans (Cardinal.aleph0_le_mk_iff.mpr hM),
              hmatch⟩
  · -- G 无限：群占优
    have hmax := maximalGroup P
      (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk_iff.mpr hG))
      (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk_iff.mpr hG))
    constructor
    · intro hm
      exact ⟨hmax.mp hm, Or.inl hG⟩
    · rintro ⟨reg, -⟩
      exact hmax.mpr reg

/-- §3 推广：任意无限极限总基数 `κ` 的分类。 -/
theorem limitTotalClassification [Nonempty I] [Nonempty L] {κ : Cardinal}
    (hκ : ℵ₀ ≤ κ) (hlim : Order.IsSuccLimit κ)
    (hG : #G ≤ κ) (hI : #I ≤ κ) (hL : #L ≤ κ)
    (hmax : #G = κ ∨ #I = κ ∨ #L = κ) :
    Nonempty (CompleteMapping P) ↔ Supported P ∧
      (#G = κ
        ∨ (#L = κ ∧ #I < κ ∧ #G < κ ∧ ∀ j, #(Neighbors P j) = κ)
        ∨ (#I = κ ∧ #L < κ ∧ #G < κ ∧ ∀ l, #(RowNeighbors P l) = κ)
        ∨ (#I = κ ∧ #L = κ ∧ #G < κ
            ∧ ∃ M : Type u, κ ≤ #M ∧ SupportMatching P M)) := by
  classical
  by_cases hGκ : #G = κ
  · haveI : Infinite G := Cardinal.aleph0_le_mk_iff.mp (hGκ ▸ hκ)
    have hmax' := maximalGroup P (hGκ ▸ hI) (hGκ ▸ hL)
    constructor
    · intro hm
      exact ⟨hmax'.mp hm, Or.inl hGκ⟩
    · rintro ⟨reg, -⟩
      exact hmax'.mpr reg
  · have hG' : #G < κ := hG.lt_of_ne hGκ
    rcases hmax with h | hIκ | hLκ
    · exact absurd h hGκ
    · by_cases hLκ : #L = κ
      · -- 平衡
        have hlim' := limitCardinal (P := P) (hIκ.trans hLκ.symm)
          (hIκ ▸ hκ) (hIκ ▸ hlim) (hIκ ▸ hG')
        constructor
        · intro hm
          obtain ⟨reg, M, hM, hmatch⟩ := hlim'.mp hm
          exact ⟨reg, Or.inr (Or.inr (Or.inr ⟨hIκ, hLκ, hG', M, hIκ ▸ hM, hmatch⟩))⟩
        · rintro ⟨reg, h | ⟨-, hI', -⟩ | ⟨-, hL', -⟩ | ⟨-, -, -, M, hM, hmatch⟩⟩
          · exact absurd h hGκ
          · exact absurd hIκ (ne_of_lt hI')
          · exact absurd hLκ (ne_of_lt hL')
          · exact hlim'.mpr ⟨reg, M, hIκ.symm ▸ hM, hmatch⟩
      · -- 行占优
        have hL' : #L < κ := hL.lt_of_ne hLκ
        haveI : Infinite I := Cardinal.aleph0_le_mk_iff.mp (hIκ ▸ hκ)
        have hrow := strictlyDominantRow P (hIκ ▸ hL') (hIκ ▸ hG')
        constructor
        · intro hm
          have reg := supportedNecessary (Classical.choice hm)
          refine ⟨reg, Or.inr (Or.inr (Or.inl ⟨hIκ, hL', hG', fun l => ?_⟩))⟩
          have hn := (hrow reg.2).mp hm l
          rwa [hIκ] at hn
        · rintro ⟨reg, h | ⟨hL'', -⟩ | ⟨-, -, -, hn⟩ | ⟨-, hL'', -⟩⟩
          · exact absurd h hGκ
          · exact absurd hL'' hLκ
          · exact (hrow reg.2).mpr (fun l => by rw [hIκ]; exact hn l)
          · exact absurd hL'' hLκ
    · by_cases hIκ : #I = κ
      · -- 平衡（同上）
        have hlim' := limitCardinal (P := P) (hIκ.trans hLκ.symm)
          (hIκ ▸ hκ) (hIκ ▸ hlim) (hIκ ▸ hG')
        constructor
        · intro hm
          obtain ⟨reg, M, hM, hmatch⟩ := hlim'.mp hm
          exact ⟨reg, Or.inr (Or.inr (Or.inr ⟨hIκ, hLκ, hG', M, hIκ ▸ hM, hmatch⟩))⟩
        · rintro ⟨reg, h | ⟨-, hI', -⟩ | ⟨-, hL', -⟩ | ⟨-, -, -, M, hM, hmatch⟩⟩
          · exact absurd h hGκ
          · exact absurd hIκ (ne_of_lt hI')
          · exact absurd hLκ (ne_of_lt hL')
          · exact hlim'.mpr ⟨reg, M, hIκ.symm ▸ hM, hmatch⟩
      · -- 列占优
        have hI' : #I < κ := hI.lt_of_ne hIκ
        haveI : Infinite L := Cardinal.aleph0_le_mk_iff.mp (hLκ ▸ hκ)
        have hcol := strictlyDominantColumn P (hLκ ▸ hI') (hLκ ▸ hG')
        constructor
        · intro hm
          have reg := supportedNecessary (Classical.choice hm)
          refine ⟨reg, Or.inr (Or.inl ⟨hLκ, hI', hG', fun j => ?_⟩)⟩
          have hn := (hcol reg.1).mp hm j
          rwa [hLκ] at hn
        · rintro ⟨reg, h | ⟨-, -, -, hn⟩ | ⟨hI'', -⟩ | ⟨hI'', -⟩⟩
          · exact absurd h hGκ
          · exact (hcol reg.1).mpr (fun j => by rw [hLκ]; exact hn j)
          · exact absurd hI'' hIκ
          · exact absurd hI'' hIκ

#print axioms countableClassification
#print axioms limitTotalClassification
#print axioms infiniteMatching_iff_no_finite_cover

end ReesZeroTransversal
