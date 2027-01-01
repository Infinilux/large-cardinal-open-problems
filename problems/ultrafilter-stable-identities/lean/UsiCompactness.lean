import UsiSupplements
import Mathlib.ModelTheory.Satisfiability

/-!
# 超滤子恒等式补充：§5 有限紧致性判据

原文 §5「Finite compactness criterion even over arbitrary first-order base
theories」：Γ 为任意一阶理论、F 为正无量词公式时，
「每个 Γ 模型 A 的超滤子扩张满足 ∀F」⟺「存在 N 使 Γ 蕴含 ∀Θ_N(F)」，
其中 Θ_N(F) 把每个原子换成其行号 < N 的全部有序对齐的有限析取。
证明按原文：正向用一阶紧致性（新常元 a_i^n 与 ¬Θ_N 句子），
反向用 §5 正公式序列判据。无 sorry。
-/

namespace OrderedLinearization
open FirstOrder Filter Set
open scoped Classical
noncomputable section

variable {L : Language} {X : Type*}

/-- 行号落在 `[lo,N)` 且叶序严格递增的全部变体（附下一可用行号）。 -/
def usi_variantsArgs : (n : ℕ) → (Fin n → ℕ → List (L.Term (X × ℕ) × ℕ)) → ℕ →
    List ((Fin n → L.Term (X × ℕ)) × ℕ)
  | 0, _, lo => [(Fin.elim0, lo)]
  | n+1, g, lo => (g 0 lo).flatMap fun w =>
      (usi_variantsArgs n (fun i => g i.succ) w.2).map fun v =>
        (Fin.cons w.1 v.1, v.2)

def usi_variantsFrom (N : ℕ) : L.Term X → ℕ → List (L.Term (X × ℕ) × ℕ)
  | .var x, lo => ((List.range N).filter (lo ≤ ·)).map fun r => (.var (x, r), r + 1)
  | .func (l := n) f ts, lo =>
    (usi_variantsArgs n (fun i => usi_variantsFrom N (ts i)) lo).map
      fun w => (.func f w.1, w.2)

/-- 行号 `< N` 的全部变体。 -/
def usi_variants (N : ℕ) (t : L.Term X) : List (L.Term (X × ℕ)) :=
  (usi_variantsFrom N t 0).map Prod.fst

/-- concatFin 的每块是整体的子列。 -/
theorem usi_sublist_concatFin {B : Type*} (n : ℕ) (ls : Fin n → List B) (i : Fin n) :
    List.Sublist (ls i) (concatFin n ls) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact List.sublist_append_left _ _
    · exact List.Sublist.trans (ih (fun j => ls j.succ) j) (List.sublist_append_right _ _)

/-- 变体生成的刻画：恰为行号在 `[lo,N)` 的有序变体。 -/
theorem usi_mem_variantsFrom {N lo : ℕ} {t : L.Term X} {s : L.Term (X × ℕ)} {hi : ℕ} :
    (s, hi) ∈ usi_variantsFrom N t lo ↔
      Variant t s ∧ (∀ v ∈ leaves s, lo ≤ v.2 ∧ v.2 < N) ∧ lo ≤ hi ∧
        (∀ v ∈ leaves s, v.2 < hi) ∧ (hi = lo ∨ ∃ v ∈ leaves s, v.2 + 1 = hi) := by
  induction t generalizing lo s hi with
  | var x =>
    simp only [usi_variantsFrom, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨r, ⟨hrN, hrlo⟩, rfl, rfl⟩
      refine ⟨⟨rfl, by simp [leaves]⟩, ?_, by omega, ?_, Or.inr ⟨(x, r), by simp [leaves], rfl⟩⟩
      · intro v hv; simp [leaves] at hv; subst hv; exact ⟨hrlo, by omega⟩
      · intro v hv; simp [leaves] at hv; subst hv; omega
    · rintro ⟨⟨hrel, -⟩, hb, -, hlt, hhi⟩
      cases s with
      | var v =>
        simp only [Language.Term.relabel, Language.Term.var.injEq] at hrel
        obtain ⟨y, r⟩ := v
        dsimp only at hrel
        obtain rfl : y = x := hrel
        obtain ⟨h1, h2⟩ := hb (y, r) (by simp [leaves])
        refine ⟨r, ⟨h2, h1⟩, rfl, ?_⟩
        have hrhi := hlt (y, r) (by simp [leaves])
        rcases hhi with h | ⟨w, hw, hwhi⟩
        · omega
        · simp [leaves] at hw; subst hw; omega
      | func f ts =>
        simp [Language.Term.relabel] at hrel
  | @func n f ts ih =>
    -- 参数表版本
    have hargs : ∀ (m : ℕ) (ss₀ : Fin m → L.Term X)
        (hss : ∀ i lo s hi, (s, hi) ∈ usi_variantsFrom N (ss₀ i) lo ↔
          Variant (ss₀ i) s ∧ (∀ v ∈ leaves s, lo ≤ v.2 ∧ v.2 < N) ∧ lo ≤ hi ∧
            (∀ v ∈ leaves s, v.2 < hi) ∧ (hi = lo ∨ ∃ v ∈ leaves s, v.2 + 1 = hi))
        (lo : ℕ) (ss : Fin m → L.Term (X × ℕ)) (hi : ℕ),
        (ss, hi) ∈ usi_variantsArgs m (fun i => usi_variantsFrom N (ss₀ i)) lo ↔
          (∀ i, Variant (ss₀ i) (ss i)) ∧
            (concatFin m (fun i => (leaves (ss i)).map Prod.snd)).Pairwise (· < ·) ∧
            (∀ v ∈ concatFin m (fun i => leaves (ss i)), lo ≤ v.2 ∧ v.2 < N) ∧
            lo ≤ hi ∧ (∀ v ∈ concatFin m (fun i => leaves (ss i)), v.2 < hi) ∧
            (hi = lo ∨ ∃ v ∈ concatFin m (fun i => leaves (ss i)), v.2 + 1 = hi) := by
      intro m
      induction m with
      | zero =>
        intro ss₀ _ lo ss hi
        simp only [usi_variantsArgs, List.mem_singleton, Prod.mk.injEq, concatFin,
          List.not_mem_nil, false_implies, implies_true, and_true, true_and]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨fun i => i.elim0, List.Pairwise.nil, le_rfl, Or.inl rfl⟩
        · rintro ⟨-, -, hle, hhi⟩
          refine ⟨funext fun i => i.elim0, ?_⟩
          rcases hhi with rfl | ⟨v, hv, -⟩
          · rfl
          · simp at hv
      | succ m ihm =>
        intro ss₀ hss lo ss hi
        simp only [usi_variantsArgs, List.mem_flatMap, List.mem_map,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨s₀, mid⟩, h0, ⟨ss', hi'⟩, hrest, hcons, rfl⟩
          rw [hss 0] at h0
          rw [ihm (fun i => ss₀ i.succ) (fun i => hss i.succ)] at hrest
          obtain ⟨hv0, hb0, hlo_mid, hlt0, hmid⟩ := h0
          obtain ⟨hvr, hpwr, hbr, hmid_hi, hltr, hhi⟩ := hrest
          obtain rfl : ss = Fin.cons s₀ ss' := hcons.symm
          have hconcat : concatFin (m + 1) (fun i => leaves ((Fin.cons s₀ ss' : Fin (m + 1) → L.Term (X × ℕ)) i)) =
              leaves s₀ ++ concatFin m (fun i => leaves (ss' i)) := by simp [concatFin]
          have hrows : concatFin (m + 1)
                (fun i => (leaves ((Fin.cons s₀ ss' : Fin (m + 1) → L.Term (X × ℕ)) i)).map Prod.snd) =
              (leaves s₀).map Prod.snd ++
                concatFin m (fun i => (leaves (ss' i)).map Prod.snd) := by
            simp [concatFin]
          refine ⟨fun i => Fin.cases hv0 (fun j => hvr j) i, ?_, ?_, le_trans hlo_mid hmid_hi,
            ?_, ?_⟩
          · rw [hrows, List.pairwise_append]
            refine ⟨hv0.2, hpwr, ?_⟩
            intro a ha b hb
            obtain ⟨va, hva, rfl⟩ := List.mem_map.mp ha
            obtain ⟨i, hi⟩ := (mem_concatFin_iff m
              (fun i => (leaves (ss' i)).map Prod.snd) b).mp hb
            obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hi
            have hb' : vb ∈ concatFin m (fun i => leaves (ss' i)) :=
              (mem_concatFin_iff m (fun i => leaves (ss' i)) vb).mpr ⟨i, hvb⟩
            exact lt_of_lt_of_le (hlt0 va hva) (hbr vb hb').1
          · rw [hconcat]
            intro v hv
            rcases List.mem_append.mp hv with h | h
            · exact hb0 v h
            · exact ⟨le_trans hlo_mid (hbr v h).1, (hbr v h).2⟩
          · rw [hconcat]
            intro v hv
            rcases List.mem_append.mp hv with h | h
            · exact lt_of_lt_of_le (hlt0 v h) hmid_hi
            · exact hltr v h
          · rcases hhi with rfl | ⟨v, hv, hveq⟩
            · rcases hmid with rfl | ⟨v, hv, hveq⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨v, by rw [hconcat]; exact List.mem_append_left _ hv, hveq⟩
            · exact Or.inr ⟨v, by rw [hconcat]; exact List.mem_append_right _ hv, hveq⟩
        · rintro ⟨hv, hpw, hb, hlo_hi, hlt, hhi⟩
          have hconcat : concatFin (m + 1) (fun i => leaves (ss i)) =
              leaves (ss 0) ++ concatFin m (fun i => leaves (ss i.succ)) := rfl
          have hrows : concatFin (m + 1) (fun i => (leaves (ss i)).map Prod.snd) =
              (leaves (ss 0)).map Prod.snd ++
                concatFin m (fun i => (leaves (ss i.succ)).map Prod.snd) := rfl
          -- 取 mid 为首参数最大行 +1（无叶时 lo）
          obtain ⟨mid, hmid0, hmidr, hmidle⟩ :
              ∃ mid, (∀ v ∈ leaves (ss 0), v.2 < mid) ∧
                (∀ v ∈ concatFin m (fun i => leaves (ss i.succ)), mid ≤ v.2) ∧
                lo ≤ mid ∧ mid ≤ hi ∧ (mid = lo ∨ ∃ v ∈ leaves (ss 0), v.2 + 1 = mid) := by
            by_cases hempty : leaves (ss 0) = []
            · refine ⟨lo, by simp [hempty], fun v hv => (hb v ?_).1, le_rfl, hlo_hi, Or.inl rfl⟩
              rw [hconcat]; exact List.mem_append_right _ hv
            · obtain ⟨v₀, hv₀, hmax⟩ := (leaves (ss 0)).toFinset.exists_max_image Prod.snd
                (by simp [hempty])
              rw [List.mem_toFinset] at hv₀
              have hmax : ∀ v ∈ leaves (ss 0), v.2 ≤ v₀.2 :=
                fun v hv => hmax v (List.mem_toFinset.mpr hv)
              refine ⟨v₀.2 + 1, fun v hv => ?_, fun v hv => ?_,
                Nat.le_succ_of_le (hb v₀ ?_).1, hlt v₀ ?_, Or.inr ⟨v₀, hv₀, rfl⟩⟩
              · exact Nat.lt_succ_of_le (hmax v hv)
              · have hpair := (List.pairwise_append.mp (hrows ▸ hpw)).2.2
                have hb2 : v.2 ∈ concatFin m (fun i => (leaves (ss i.succ)).map Prod.snd) := by
                  obtain ⟨i, hi⟩ := (mem_concatFin_iff m (fun i => leaves (ss i.succ)) v).mp hv
                  exact (mem_concatFin_iff m _ v.2).mpr
                    ⟨i, List.mem_map.mpr ⟨v, hi, rfl⟩⟩
                have := hpair v₀.2 (List.mem_map.mpr ⟨v₀, hv₀, rfl⟩) v.2 hb2
                omega
              · rw [hconcat]; exact List.mem_append_left _ hv₀
              · rw [hconcat]; exact List.mem_append_left _ hv₀
          refine ⟨⟨ss 0, mid⟩, ?_, ⟨fun i => ss i.succ, hi⟩, ?_, ?_, rfl⟩
          · rw [hss 0]
            refine ⟨hv 0, fun v hv => hb v ?_, hmidle.1, hmid0, hmidle.2.2⟩
            rw [hconcat]; exact List.mem_append_left _ hv
          · rw [ihm (fun i => ss₀ i.succ) (fun i => hss i.succ)]
            refine ⟨fun i => hv i.succ, (List.pairwise_append.mp (hrows ▸ hpw)).2.1,
              fun v hv => ⟨hmidr v hv, (hb v ?_).2⟩, hmidle.2.1,
              fun v hv => hlt v ?_, ?_⟩
            · rw [hconcat]; exact List.mem_append_right _ hv
            · rw [hconcat]; exact List.mem_append_right _ hv
            · rcases hhi with rfl | ⟨v, hv, hveq⟩
              · exact Or.inl (le_antisymm hmidle.1 hmidle.2.1)
              · rw [hconcat] at hv
                rcases List.mem_append.mp hv with h | h
                · have := hmid0 v h; exact Or.inl (by omega)
                · exact Or.inr ⟨v, h, hveq⟩
          · funext i
            exact Fin.cases rfl (fun j => rfl) i
    -- 主项组装
    simp only [usi_variantsFrom, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ss, hi'⟩, hmem, rfl, rfl⟩
      rw [hargs n ts ih] at hmem
      obtain ⟨hv, hpw, hb, hlo, hlt, hhi⟩ := hmem
      have hleaves : leaves (Language.Term.func f ss) =
          concatFin n (fun i => leaves (ss i)) := rfl
      have hrows : (leaves (Language.Term.func f ss)).map Prod.snd =
          concatFin n (fun i => (leaves (ss i)).map Prod.snd) := by
        rw [hleaves, concatFin_map]
      refine ⟨⟨?_, hrows ▸ hpw⟩, hleaves ▸ hb, hlo, hleaves ▸ hlt, ?_⟩
      · simp only [Language.Term.relabel]
        congr 1
        funext i
        exact (hv i).1
      · rcases hhi with rfl | ⟨v, hv, hveq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨v, hleaves ▸ hv, hveq⟩
    · rintro ⟨⟨hrel, hpw⟩, hb, hlo, hlt, hhi⟩
      cases s with
      | var v => simp [Language.Term.relabel] at hrel
      | @func n' f' ss =>
        simp only [Language.Term.relabel, Language.Term.func.injEq] at hrel
        obtain ⟨rfl, rfl, hss⟩ := hrel
        refine ⟨⟨ss, hi⟩, ?_, rfl, rfl⟩
        rw [hargs n' ts ih]
        have hleaves : leaves (Language.Term.func f' ss) =
            concatFin n' (fun i => leaves (ss i)) := rfl
        have hrows : (leaves (Language.Term.func f' ss)).map Prod.snd =
            concatFin n' (fun i => (leaves (ss i)).map Prod.snd) := by
          rw [hleaves, concatFin_map]
        have hss' : (fun i => (ss i).relabel Prod.fst) = ts := eq_of_heq hss
        refine ⟨fun i => ⟨congrFun hss' i, ?_⟩, hrows ▸ hpw, hleaves ▸ hb, hlo,
          hleaves ▸ hlt, ?_⟩
        · -- 单参数叶行严格递增：整体 pairwise 的子列
          have hsub : List.Sublist ((leaves (ss i)).map Prod.snd)
              (concatFin n' (fun i => (leaves (ss i)).map Prod.snd)) := by
            rw [← hrows]
            exact List.Sublist.map _ (by
              rw [hleaves]
              exact usi_sublist_concatFin n' (fun i => leaves (ss i)) i)
          exact (hrows ▸ hpw).sublist hsub
        · rcases hhi with rfl | ⟨v, hv, hveq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v, hleaves ▸ hv, hveq⟩

/-- 变体列表刻画。 -/
theorem usi_mem_variants {N : ℕ} {t : L.Term X} {s : L.Term (X × ℕ)} :
    s ∈ usi_variants N t ↔ Variant t s ∧ ∀ v ∈ leaves s, v.2 < N := by
  simp only [usi_variants, List.mem_map]
  constructor
  · rintro ⟨⟨s', hi⟩, hmem, rfl⟩
    obtain ⟨hv, hb, -, -, -⟩ := usi_mem_variantsFrom.mp hmem
    exact ⟨hv, fun v hv' => (hb v hv').2⟩
  · rintro ⟨hv, hb⟩
    -- 取 hi 为最大行 +1（无叶时 0）
    by_cases hempty : leaves s = []
    · exact ⟨⟨s, 0⟩, usi_mem_variantsFrom.mpr
        ⟨hv, by simp [hempty], le_rfl, by simp [hempty], Or.inl rfl⟩, rfl⟩
    · obtain ⟨v₀, hv₀, hmax⟩ := (leaves s).toFinset.exists_max_image Prod.snd
        (by simp [hempty])
      rw [List.mem_toFinset] at hv₀
      refine ⟨⟨s, v₀.2 + 1⟩, usi_mem_variantsFrom.mpr ⟨hv,
        fun v hv' => ⟨Nat.zero_le _, hb v hv'⟩, Nat.zero_le _,
        fun v hv' => Nat.lt_succ_of_le (hmax v (List.mem_toFinset.mpr hv')),
        Or.inr ⟨v₀, hv₀, rfl⟩⟩, rfl⟩

/-- 原子的全部有界对齐（有限列表）。 -/
def usi_alignments (N : ℕ) : Atom L X → List (Atom L (X × ℕ))
  | .eq t s => ((usi_variants N t).product (usi_variants N s)).map
      fun w => .eq w.1 w.2
  | .rel (n := n) R ts =>
      ((Fintype.piFinset fun i => (usi_variants N (ts i)).toFinset).toList).map
        fun ss => .rel R ss

/-- 对齐列表刻画。 -/
theorem usi_mem_alignments {N : ℕ} {φ : Atom L X} {ψ : Atom L (X × ℕ)} :
    ψ ∈ usi_alignments N φ ↔ Atom.Alignment φ ψ ∧
      ∀ x ∈ Atom.allLeaves ψ, x.2 < N := by
  cases φ with
  | eq t s =>
    cases ψ with
    | eq t' s' =>
      simp only [usi_alignments, List.mem_map, Atom.allLeaves, List.mem_append]
      constructor
      · rintro ⟨⟨a, b⟩, hmem, hψ⟩
        cases hψ
        obtain ⟨ha, hb⟩ := List.mem_product.mp hmem
        obtain ⟨hva, hba⟩ := usi_mem_variants.mp ha
        obtain ⟨hvb, hbb⟩ := usi_mem_variants.mp hb
        exact ⟨Atom.Alignment.eq hva hvb, fun x hx => hx.elim (hba x) (hbb x)⟩
      · rintro ⟨h, hb⟩
        cases h with
        | eq ht hs =>
          exact ⟨⟨t', s'⟩, List.mem_product.mpr
            ⟨usi_mem_variants.mpr ⟨ht, fun x hx => hb x (Or.inl hx)⟩,
             usi_mem_variants.mpr ⟨hs, fun x hx => hb x (Or.inr hx)⟩⟩,
            rfl⟩
    | rel R ss =>
      simp only [usi_alignments, List.mem_map]
      constructor
      · rintro ⟨w, -, hψ⟩; cases hψ
      · rintro ⟨h, -⟩; cases h
  | @rel n R ts =>
    cases ψ with
    | eq t' s' =>
      simp only [usi_alignments, List.mem_map]
      constructor
      · rintro ⟨w, -, hψ⟩; cases hψ
      · rintro ⟨h, -⟩; cases h
    | @rel n' R' ss =>
      by_cases hn : n' = n
      · subst hn
        simp only [usi_alignments, List.mem_map, Finset.mem_toList, Fintype.mem_piFinset,
          List.mem_toFinset, Atom.allLeaves]
        constructor
        · rintro ⟨ss', hss, hψ⟩
          cases hψ
          refine ⟨Atom.Alignment.rel fun i => (usi_mem_variants.mp (hss i)).1, ?_⟩
          intro x hx
          obtain ⟨i, hi⟩ := (mem_concatFin_iff n' (fun i => leaves (ss i)) x).mp hx
          exact (usi_mem_variants.mp (hss i)).2 x hi
        · rintro ⟨h, hb⟩
          cases h with
          | rel hs =>
            refine ⟨ss, fun i => usi_mem_variants.mpr ⟨hs i, fun x hx => hb x ?_⟩, rfl⟩
            exact (mem_concatFin_iff n' (fun i => leaves (ss i)) x).mpr ⟨i, hx⟩
      · simp only [usi_alignments, List.mem_map, Finset.mem_toList]
        constructor
        · rintro ⟨ss', -, hψ⟩
          cases hψ
          exact absurd rfl hn
        · rintro ⟨h, -⟩
          cases h
          exact absurd rfl hn

variable {M : Type*} [L.Structure M]

/-- 原子的有限测试：某个有界对齐在赋值下成立。 -/
def usi_atomFin (N : ℕ) (a : X × ℕ → M) (φ : Atom L X) : Prop :=
  ∃ ψ ∈ usi_alignments N φ, Atom.Holds a ψ

theorem usi_atomFin_mono {N N' : ℕ} (h : N ≤ N') (a : X × ℕ → M) (φ : Atom L X) :
    usi_atomFin N a φ → usi_atomFin N' a φ := by
  rintro ⟨ψ, hψ, hholds⟩
  obtain ⟨hal, hb⟩ := usi_mem_alignments.mp hψ
  exact ⟨ψ, usi_mem_alignments.mpr ⟨hal, fun x hx => lt_of_lt_of_le (hb x hx) h⟩, hholds⟩

/-- 有限测试成立 ⟹ 序列判据成立。 -/
theorem usi_atomSeq_of_atomFin {N : ℕ} (a : X × ℕ → M) (φ : Atom L X) :
    usi_atomFin N a φ → usi_atomSeq a φ := by
  rintro ⟨ψ, hψ, hholds⟩
  obtain ⟨hal, -⟩ := usi_mem_alignments.mp hψ
  cases hal with
  | eq ht hs =>
    refine ⟨_, ⟨_, ht, rfl⟩, ?_⟩
    rw [hholds]; exact ⟨_, hs, rfl⟩
  | @rel n R ts ss hs =>
    exact ⟨fun i => (ss i).realize a, fun i => ⟨ss i, hs i, rfl⟩, hholds⟩

/-- 序列判据成立 ⟹ 某个有限测试成立（见证行号有限）。 -/
theorem usi_exists_atomFin_of_atomSeq (a : X × ℕ → M) (φ : Atom L X) :
    usi_atomSeq a φ → ∃ N, usi_atomFin N a φ := by
  intro h
  -- 先取对齐见证 ψ
  obtain ⟨ψ, hal, hholds⟩ : ∃ ψ, Atom.Alignment φ ψ ∧ Atom.Holds a ψ := by
    cases φ with
    | eq t s =>
      obtain ⟨z, ⟨t', ht, rfl⟩, ⟨s', hs, he⟩⟩ := h
      exact ⟨.eq t' s', Atom.Alignment.eq ht hs, he.symm⟩
    | rel R ts =>
      obtain ⟨w, hw, hR⟩ := h
      choose ss hss he using hw
      refine ⟨.rel R ss, Atom.Alignment.rel hss, ?_⟩
      change Language.Structure.RelMap R (fun i => (ss i).realize a)
      rw [funext he]; exact hR
  -- 行号有界
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ Atom.allLeaves ψ, x.2 < N := by
    induction Atom.allLeaves ψ with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨N, hN⟩ := ih
      exact ⟨max N (x.2 + 1), by
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · exact lt_of_lt_of_le (hN y hy) (Nat.le_max_left _ _)⟩
  exact ⟨N, ψ, usi_mem_alignments.mpr ⟨hal, hN⟩, hholds⟩

/-- 原子（变量为行拷贝）的一阶公式。 -/
def usi_atomFormula : Atom L (X × ℕ) → L.Formula (X × ℕ)
  | .eq t s => t.equal s
  | .rel R ts => R.formula ts

theorem usi_realize_atomFormula (a : X × ℕ → M) (ψ : Atom L (X × ℕ)) :
    (usi_atomFormula ψ).Realize a ↔ Atom.Holds a ψ := by
  cases ψ <;> simp [usi_atomFormula, Atom.Holds, Language.Formula.Realize,
    Language.Term.equal, Language.Relations.formula]

/-- Θ_N 的原子部分：全部有界对齐的有限析取。 -/
def usi_thetaAtom (N : ℕ) (φ : Atom L X) : L.Formula (X × ℕ) :=
  ((usi_alignments N φ).map usi_atomFormula).foldr (· ⊔ ·) ⊥

theorem usi_realize_thetaAtom (N : ℕ) (a : X × ℕ → M) (φ : Atom L X) :
    (usi_thetaAtom N φ).Realize a ↔ usi_atomFin N a φ := by
  simp only [usi_thetaAtom, Language.Formula.Realize,
    Language.BoundedFormula.realize_foldr_sup, List.mem_map, usi_atomFin]
  constructor
  · rintro ⟨θ, ⟨ψ, hψ, rfl⟩, hθ⟩
    exact ⟨ψ, hψ, (usi_realize_atomFormula a ψ).mp hθ⟩
  · rintro ⟨ψ, hψ, hh⟩
    exact ⟨usi_atomFormula ψ, ⟨ψ, hψ, rfl⟩, (usi_realize_atomFormula a ψ).mpr hh⟩

/-- Θ_N(F)：正公式的有限对齐测试。 -/
def usi_thetaForm (N : ℕ) : usi_PosForm L X → L.Formula (X × ℕ)
  | .atom φ => usi_thetaAtom N φ
  | .and F G => usi_thetaForm N F ⊓ usi_thetaForm N G
  | .or F G => usi_thetaForm N F ⊔ usi_thetaForm N G

theorem usi_realize_thetaForm (N : ℕ) (a : X × ℕ → M) (F : usi_PosForm L X) :
    (usi_thetaForm N F).Realize a ↔ F.eval (usi_atomFin N a) := by
  induction F with
  | atom φ => exact usi_realize_thetaAtom N a φ
  | and F G ihF ihG =>
    simp only [usi_thetaForm, Language.Formula.Realize,
      Language.BoundedFormula.realize_inf, usi_PosForm.eval, ← ihF, ← ihG]
  | or F G ihF ihG =>
    simp only [usi_thetaForm, Language.Formula.Realize,
      Language.BoundedFormula.realize_sup, usi_PosForm.eval, ← ihF, ← ihG]

universe u v

/-- §5 有限紧致性判据：Γ 任意一阶理论时，超滤子扩张在一切 Γ 模型中
满足正公式 F ⟺ 存在 N 使 Γ 蕴含有限对齐测试 Θ_N(F)（语义形式）。
模型取紧致性模型所在的宇宙 `max u v`。 -/
theorem usi_finite_compactness {L : Language.{u, v}} {X : Type u}
    (Γ : L.Theory) (F : usi_PosForm L X) :
    (∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ Γ →
      ∀ U : X → Ultrafilter M, F.eval (Atom.UltraHolds U)) ↔
    ∃ N, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ Γ →
      ∀ a : X × ℕ → M, F.eval (usi_atomFin N a) := by
  constructor
  · intro hL
    by_contra hR
    -- 每个 N 有反模型
    have key : ∀ N, ∃ (M : Type (max u v)) (_ : L.Structure M)
        (_ : Nonempty M) (_ : M ⊨ Γ) (a : X × ℕ → M),
        ¬ F.eval (usi_atomFin N a) := by
      intro N
      by_contra hc
      apply hR
      refine ⟨N, fun M _ _ hM a => ?_⟩
      by_contra hfin
      exact hc ⟨M, inferInstance, inferInstance, hM, a, hfin⟩
    -- 扩张语言中的理论族
    let negS : ℕ → L[[X × ℕ]].Sentence :=
      fun N => (Language.Formula.equivSentence (usi_thetaForm N F)).not
    let T : ℕ → L[[X × ℕ]].Theory :=
      fun N => (L.lhomWithConstants (X × ℕ)).onTheory Γ ∪ {φ | ∃ k ≤ N, φ = negS k}
    have hdir : Directed (· ⊆ ·) T := by
      intro i j
      refine ⟨max i j, ?_, ?_⟩ <;>
        · intro φ hφ
          rcases hφ with hφ | ⟨k, hk, rfl⟩
          · exact Or.inl hφ
          · exact Or.inr ⟨k, by omega, rfl⟩
    have hsat : ∀ N, (T N).IsSatisfiable := by
      intro N
      obtain ⟨M, instS, instN, hM, a, hfin⟩ := key N
      letI := instS; letI := instN
      letI : (Language.constantsOn (X × ℕ)).Structure M := Language.constantsOn.structure a
      haveI : M ⊨ T N := by
        constructor
        intro φ hφ
        rcases hφ with hφ | ⟨k, hk, rfl⟩
        · exact ((Language.LHom.onTheory_model _ _).mpr hM).realize_of_mem φ hφ
        · -- ¬Θ_k 在常元解释 a 下成立
          haveI : (L.lhomWithConstants (X × ℕ)).IsExpansionOn M :=
            Language.withConstants_expansion _ _
          simp only [negS, Language.Sentence.realize_not,
            Language.Formula.realize_equivSentence]
          intro hreal
          apply hfin
          apply F.eval_mono (fun φ _ hφ => usi_atomFin_mono hk a φ hφ)
          have hcon : (fun v => (L.con v : M)) = a := funext fun v => rfl
          rw [hcon] at hreal
          exact (usi_realize_thetaForm k a F).mp hreal
      exact Language.Theory.Model.isSatisfiable M
    obtain ⟨M'⟩ := (Language.Theory.isSatisfiable_directed_union_iff hdir).mpr hsat
    letI : L.Structure (M' : Type _) := (L.lhomWithConstants (X × ℕ)).reduct _
    -- M' 的约化是 Γ 模型，常元给出序列族
    have hΓ : (M' : Type _) ⊨ Γ := by
      have hsub : (L.lhomWithConstants (X × ℕ)).onTheory Γ ⊆ ⋃ N, T N :=
        fun φ hφ => Set.mem_iUnion.mpr ⟨0, Or.inl hφ⟩
      haveI : (M' : Type _) ⊨ (L.lhomWithConstants (X × ℕ)).onTheory Γ :=
        Language.Theory.Model.mono M'.is_model hsub
      exact (Language.LHom.onTheory_model _ _).mp this
    haveI : Nonempty (M' : Type _) := M'.nonempty'
    -- 序列判据给出某个有限测试，与 ¬Θ_N 矛盾
    have hseq : F.eval (usi_atomSeq (fun v => (L.con v : M'))) :=
      (usi_posForm_iff_sequences F).mp (hL (M' : Type _) hΓ) _
    -- 每个真原子有有限见证，取公共界
    obtain ⟨N, hN⟩ : ∃ N, ∀ φ ∈ F.atoms, usi_atomSeq (fun v => (L.con v : M')) φ →
        usi_atomFin N (fun v => (L.con v : M')) φ := by
      induction F.atoms with
      | nil => exact ⟨0, by simp⟩
      | cons φ l ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases hφ : usi_atomSeq (fun v => (L.con v : M')) φ
        · obtain ⟨N', hN'⟩ := usi_exists_atomFin_of_atomSeq _ φ hφ
          refine ⟨max N N', fun ψ hψ hψseq => ?_⟩
          rcases List.mem_cons.mp hψ with rfl | hψ
          · exact usi_atomFin_mono (Nat.le_max_right _ _) _ _ hN'
          · exact usi_atomFin_mono (Nat.le_max_left _ _) _ _ (hN ψ hψ hψseq)
        · refine ⟨N, fun ψ hψ hψseq => hN ψ ?_ hψseq⟩
          rcases List.mem_cons.mp hψ with he | hψ
          · exact absurd (he ▸ hψseq) hφ
          · exact hψ
    have hfin : F.eval (usi_atomFin N (fun v => (L.con v : M'))) :=
      F.eval_mono hN hseq
    -- 但 ¬Θ_N 在 M' 中成立
    have hneg : (M' : Type _) ⊨ negS N :=
      M'.is_model.realize_of_mem _ (Set.mem_iUnion.mpr ⟨N, Or.inr ⟨N, le_rfl, rfl⟩⟩)
    haveI : (L.lhomWithConstants (X × ℕ)).IsExpansionOn (M' : Type _) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp only [negS, Language.Sentence.realize_not,
      Language.Formula.realize_equivSentence] at hneg
    exact hneg ((usi_realize_thetaForm N _ F).mpr hfin)
  · rintro ⟨N, hN⟩ M _ _ hM U
    apply (usi_posForm_iff_sequences F).mpr
    intro a
    exact F.eval_mono (fun φ _ hφ => usi_atomSeq_of_atomFin a φ hφ) (hN M hM a)
