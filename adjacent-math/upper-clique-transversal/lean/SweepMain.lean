/-
整题补齐 §3 的具体扫描与主定理：
`adjacent-math/upper-clique-transversal/paper/SimultaneousIntervalXP.md`。

事件按坐标排序：引入 v 在 l v（阶段 0），处理极大团 K 在其指派公共
端点（阶段 1），遗忘 v 在 r v（阶段 2）；同坐标先引入、再处理团、
后遗忘，处理闭区间与端点重合。设标签全非空（原文删空标签后），
活跃界 B=2(2^d−1)。主定理：DP 最优值等于 upper clique transversal
数；事件数 ≤ 2n+2n·2^(2^d)，状态数 ≤ Σ_{i≤B} C(n,i)2^i。
-/
import SweepDP
import Mathlib.Data.List.Sort
import Mathlib.Tactic

open Classical

namespace UpperCliqueTransversal

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable (l r : V → ℝ) (L : V → Finset (Fin d))

/-- 活跃界 B = 2(2^d − 1)。 -/
def activeBound (d : ℕ) : ℕ := 2 * (2 ^ d - 1)

/-- 事件坐标。 -/
noncomputable def coord : Event V → ℝ
  | .intro v => l v
  | .clique K => assignPoint l K
  | .forget v => r v

/-- 事件阶段：引入 0、处理团 1、遗忘 2。 -/
def phase : Event V → ℕ
  | .intro _ => 0
  | .clique _ => 1
  | .forget _ => 2

/-- 排序键（坐标，阶段）词典序。 -/
noncomputable def key (e : Event V) : ℝ ×ₗ ℕ := toLex (coord l r e, phase e)

theorem key_le_iff {a b : Event V} :
    key l r a ≤ key l r b ↔
      coord l r a < coord l r b ∨
        (coord l r a = coord l r b ∧ phase a ≤ phase b) :=
  Prod.Lex.le_iff

theorem coord_le_of_key_le {a b : Event V} (h : key l r a ≤ key l r b) :
    coord l r a ≤ coord l r b := by
  rcases (key_le_iff l r).mp h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- 全部事件：每顶点引入/遗忘各一次，每极大团处理一次。 -/
noncomputable def allEvents : List (Event V) :=
  (Finset.univ.toList.map Event.intro) ++
    ((maximalCliques l r L).toList.map Event.clique) ++
    (Finset.univ.toList.map Event.forget)

/-- 按（坐标，阶段）排序的扫描事件列。 -/
noncomputable def sweepEvents : List (Event V) :=
  List.insertionSort (fun a b => key l r a ≤ key l r b) (allEvents l r L)

theorem mem_sweepEvents {e : Event V} :
    e ∈ sweepEvents l r L ↔ e ∈ allEvents l r L :=
  List.mem_insertionSort _

theorem pairwise_sweepEvents :
    List.Pairwise (fun a b => key l r a ≤ key l r b) (sweepEvents l r L) := by
  haveI : Std.Total (fun a b : Event V => key l r a ≤ key l r b) :=
    ⟨fun a b => le_total _ _⟩
  haveI : IsTrans (Event V) (fun a b => key l r a ≤ key l r b) :=
    ⟨fun a b c hab hbc => le_trans hab hbc⟩
  exact List.pairwise_insertionSort _ _

theorem nodup_allEvents : (allEvents l r L).Nodup := by
  rw [allEvents, List.nodup_append]
  refine ⟨?_, (Finset.nodup_toList _).map
    (fun a b h => Event.forget.inj h), ?_⟩
  · rw [List.nodup_append]
    refine ⟨(Finset.nodup_toList _).map
      (fun a b h => Event.intro.inj h),
      (Finset.nodup_toList _).map (fun a b h => Event.clique.inj h), ?_⟩
    rintro e he e' he' rfl
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨K, -, h⟩ := List.mem_map.mp he'
    cases h
  · rintro e he e' he' rfl
    rw [List.mem_append] at he
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp he'
    rcases he with he | he
    · obtain ⟨v, -, h⟩ := List.mem_map.mp he
      cases h
    · obtain ⟨K, -, h⟩ := List.mem_map.mp he
      cases h

theorem nodup_sweepEvents : (sweepEvents l r L).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr (nodup_allEvents l r L)

theorem length_sweepEvents :
    (sweepEvents l r L).length =
      2 * Fintype.card V + (maximalCliques l r L).card := by
  rw [sweepEvents, List.length_insertionSort, allEvents]
  simp [List.length_append, List.length_map, Finset.length_toList]
  ring

theorem intro_mem_sweepEvents (v : V) :
    Event.intro v ∈ sweepEvents l r L := by
  rw [mem_sweepEvents]
  simp [allEvents]

theorem forget_mem_sweepEvents (v : V) :
    Event.forget v ∈ sweepEvents l r L := by
  rw [mem_sweepEvents]
  simp [allEvents]

theorem clique_mem_sweepEvents {K : Finset V} :
    Event.clique K ∈ sweepEvents l r L ↔ IsMaximalClique l r L K := by
  rw [mem_sweepEvents]
  simp only [allEvents, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨v, h⟩ | ⟨K', hK', h⟩) | ⟨v, h⟩)
    · cases h
    · obtain rfl : K' = K := Event.clique.inj h
      exact (mem_maximalCliques l r L).mp hK'
    · cases h
  · intro hK
    exact Or.inl (Or.inr ⟨K, (mem_maximalCliques l r L).mpr hK, rfl⟩)

/-- 事件列中引入过的顶点。 -/
def introSet : List (Event V) → Finset V
  | [] => ∅
  | .intro v :: evs => insert v (introSet evs)
  | _ :: evs => introSet evs

/-- 事件列中遗忘过的顶点。 -/
def forgetSet : List (Event V) → Finset V
  | [] => ∅
  | .forget v :: evs => insert v (forgetSet evs)
  | _ :: evs => forgetSet evs

theorem mem_introSet {v : V} {evs : List (Event V)} :
    v ∈ introSet evs ↔ Event.intro v ∈ evs := by
  induction evs with
  | nil => simp [introSet]
  | cons e evs ih =>
      cases e with
      | intro w =>
          simp only [introSet, Finset.mem_insert, List.mem_cons, ih]
          constructor
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Event.intro.inj h)
            · exact Or.inr h
      | clique K => simp [introSet, ih]
      | forget w => simp [introSet, ih]

theorem mem_forgetSet {v : V} {evs : List (Event V)} :
    v ∈ forgetSet evs ↔ Event.forget v ∈ evs := by
  induction evs with
  | nil => simp [forgetSet]
  | cons e evs ih =>
      cases e with
      | intro w => simp [forgetSet, ih]
      | clique K => simp [forgetSet, ih]
      | forget w =>
          simp only [forgetSet, Finset.mem_insert, List.mem_cons, ih]
          constructor
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Event.forget.inj h)
            · exact Or.inr h

theorem mem_cliqueSet {K : Finset V} {evs : List (Event V)} :
    K ∈ cliqueSet evs ↔ Event.clique K ∈ evs := by
  induction evs with
  | nil => simp [cliqueSet]
  | cons e evs ih =>
      cases e with
      | intro w => simp [cliqueSet, ih]
      | clique K' =>
          simp only [cliqueSet, Finset.mem_insert, List.mem_cons, ih]
          constructor
          · rintro (rfl | h)
            · exact Or.inl rfl
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Event.clique.inj h)
            · exact Or.inr h
      | forget w => simp [cliqueSet, ih]

theorem ctxAfterList_introduced (ctx : Ctx V) (evs : List (Event V)) :
    (ctxAfterList ctx evs).introduced = ctx.introduced ∪ introSet evs := by
  induction evs generalizing ctx with
  | nil => simp [ctxAfterList, introSet]
  | cons e evs ih =>
      rw [show ctxAfterList ctx (e :: evs) =
        ctxAfterList (ctxAfter ctx e) evs from rfl, ih]
      cases e with
      | intro v =>
          show (insert v ctx.introduced) ∪ introSet evs =
            ctx.introduced ∪ insert v (introSet evs)
          rw [Finset.insert_union, Finset.union_insert]
      | clique K => rfl
      | forget v => rfl

theorem ctxAfterList_forgotten (ctx : Ctx V) (evs : List (Event V)) :
    (ctxAfterList ctx evs).forgotten = ctx.forgotten ∪ forgetSet evs := by
  induction evs generalizing ctx with
  | nil => simp [ctxAfterList, forgetSet]
  | cons e evs ih =>
      rw [show ctxAfterList ctx (e :: evs) =
        ctxAfterList (ctxAfter ctx e) evs from rfl, ih]
      cases e with
      | intro v => rfl
      | clique K => rfl
      | forget v =>
          show (insert v ctx.forgotten) ∪ forgetSet evs =
            ctx.forgotten ∪ insert v (forgetSet evs)
          rw [Finset.insert_union, Finset.union_insert]

theorem ctxAfterList_processed (ctx : Ctx V) (evs : List (Event V)) :
    (ctxAfterList ctx evs).processed = ctx.processed ∪ cliqueSet evs := by
  induction evs generalizing ctx with
  | nil => simp [ctxAfterList, cliqueSet]
  | cons e evs ih =>
      rw [show ctxAfterList ctx (e :: evs) =
        ctxAfterList (ctxAfter ctx e) evs from rfl, ih]
      cases e with
      | intro v => rfl
      | clique K =>
          show (insert K ctx.processed) ∪ cliqueSet evs =
            ctx.processed ∪ insert K (cliqueSet evs)
          rw [Finset.insert_union, Finset.union_insert]
      | forget v => rfl

theorem introSet_sweepEvents : introSet (sweepEvents l r L) = Finset.univ := by
  ext v
  simp [mem_introSet, intro_mem_sweepEvents l r L v]

theorem forgetSet_sweepEvents : forgetSet (sweepEvents l r L) = Finset.univ := by
  ext v
  simp [mem_forgetSet, forget_mem_sweepEvents l r L v]

theorem cliqueSet_sweepEvents :
    cliqueSet (sweepEvents l r L) = maximalCliques l r L := by
  ext K
  rw [mem_cliqueSet, clique_mem_sweepEvents, mem_maximalCliques]

theorem ctxAfterList_sweepEvents :
    ctxAfterList ⟨∅, ∅, ∅⟩ (sweepEvents l r L) =
      ⟨Finset.univ, Finset.univ, maximalCliques l r L⟩ := by
  apply Ctx.ext <;>
    simp [ctxAfterList_introduced, ctxAfterList_forgotten,
      ctxAfterList_processed, introSet_sweepEvents l r L,
      forgetSet_sweepEvents l r L, cliqueSet_sweepEvents l r L]


/-- 扫描事件列的合法性、活跃界与私有团先行性（对已处理前缀归纳）。 -/
theorem sweep_aux [Nonempty V] (hlr : ∀ v, l v ≤ r v)
    (hL : ∀ v, (L v).Nonempty) {S : Finset V}
    (hS : IsMinimalTransversal l r L S)
    (P evs : List (Event V)) (hP : P ++ evs = sweepEvents l r L)
    (ctx : Ctx V) (hctx : ctx = ctxAfterList ⟨∅, ∅, ∅⟩ P) :
    SweepFrom ctx evs ∧ BoundAlong S (activeBound d) ctx evs ∧
      PrivBefore S ctx evs := by
  induction evs generalizing P ctx with
  | nil =>
      have hintro : ctx.introduced = introSet P := by
        rw [hctx, ctxAfterList_introduced]; simp
      have hforg : ctx.forgotten = forgetSet P := by
        rw [hctx, ctxAfterList_forgotten]; simp
      have hPsweep : P = sweepEvents l r L := by
        simpa using hP
      refine ⟨trivial, ?_, trivial⟩
      show (S ∩ (ctx.introduced \ ctx.forgotten)).card ≤ activeBound d
      rw [hintro, hforg, hPsweep, introSet_sweepEvents l r L,
        forgetSet_sweepEvents l r L]
      simp
  | cons e tail ih =>
      have hpair : List.Pairwise (fun a b => key l r a ≤ key l r b)
          (P ++ e :: tail) := hP.symm ▸ pairwise_sweepEvents l r L
      have hnodup : (P ++ e :: tail).Nodup :=
        hP.symm ▸ nodup_sweepEvents l r L
      have hintro : ctx.introduced = introSet P := by
        rw [hctx, ctxAfterList_introduced]; simp
      have hforg : ctx.forgotten = forgetSet P := by
        rw [hctx, ctxAfterList_forgotten]; simp
      have hproc : ctx.processed = cliqueSet P := by
        rw [hctx, ctxAfterList_processed]; simp
      have hkeyP : ∀ a ∈ P, key l r a ≤ key l r e :=
        fun a ha => (List.pairwise_append.mp hpair).2.2 a ha e
          (List.mem_cons_self)
      have hkeyTail : ∀ a ∈ tail, key l r e ≤ key l r a := by
        intro a ha
        exact List.rel_of_pairwise_cons
          (List.pairwise_append.mp hpair).2.1 ha
      have hdisj : ∀ a ∈ P, a ∉ e :: tail :=
        fun a ha hmem =>
          (List.nodup_append.mp hnodup).2.2 a ha a hmem rfl
      have hmemSweep : ∀ a ∈ P ++ e :: tail, a ∈ sweepEvents l r L :=
        fun a ha => hP ▸ ha
      -- 头事件前置条件
      have hpre : EventPre ctx e := by
        cases e with
        | intro v =>
            show v ∉ ctx.introduced
            rw [hintro, mem_introSet]
            exact fun h => hdisj _ h (List.mem_cons_self)
        | clique K =>
            have hKmax : IsMaximalClique l r L K := by
              have : Event.clique K ∈ sweepEvents l r L :=
                hmemSweep _ (List.mem_append_right P (List.mem_cons_self))
              exact (clique_mem_sweepEvents l r L).mp this
            refine ⟨?_, ?_⟩
            · intro u hu
              have hassign := assignPoint_mem_Icc l r L hlr hKmax.1
                (maximalClique_nonempty l r L hKmax) u hu
              have hiu : Event.intro u ∈ P := by
                have hmem : Event.intro u ∈ P ++ Event.clique K :: tail :=
                  hP.symm ▸ intro_mem_sweepEvents l r L u
                rcases List.mem_append.mp hmem with h | h
                · exact h
                · rcases List.mem_cons.mp h with h | h
                  · cases h
                  · exfalso
                    have hle := hkeyTail _ h
                    rw [key_le_iff] at hle
                    simp only [coord, phase] at hle
                    rcases hle with hlt | ⟨heq, hph⟩
                    · exact absurd hassign.1 (not_le_of_gt hlt)
                    · omega
              have hfu : Event.forget u ∉ P := by
                intro h
                have hle := hkeyP _ h
                rw [key_le_iff] at hle
                simp only [coord, phase] at hle
                rcases hle with hlt | ⟨heq, hph⟩
                · exact absurd hassign.2 (not_le_of_gt hlt)
                · omega
              exact Finset.mem_sdiff.mpr
                ⟨by rw [hintro, mem_introSet]; exact hiu,
                 by rw [hforg, mem_forgetSet]; exact hfu⟩
            · rw [hproc, mem_cliqueSet]
              exact fun h => hdisj _ h (List.mem_cons_self)
        | forget v =>
            have hiv : Event.intro v ∈ P := by
              have hmem : Event.intro v ∈ P ++ Event.forget v :: tail :=
                hP.symm ▸ intro_mem_sweepEvents l r L v
              rcases List.mem_append.mp hmem with h | h
              · exact h
              · rcases List.mem_cons.mp h with h | h
                · cases h
                · exfalso
                  have hle := hkeyTail _ h
                  rw [key_le_iff] at hle
                  simp only [coord, phase] at hle
                  rcases hle with hlt | ⟨heq, hph⟩
                  · exact absurd (hlr v) (not_le_of_gt hlt)
                  · omega
            exact Finset.mem_sdiff.mpr
              ⟨by rw [hintro, mem_introSet]; exact hiv,
               by rw [hforg, mem_forgetSet]
                  exact fun h => hdisj _ h (List.mem_cons_self)⟩
      -- 活跃界（头上下文）
      have hbound : (S ∩ (ctx.introduced \ ctx.forgotten)).card ≤
          activeBound d := by
        refine le_trans (Finset.card_le_card ?_)
          (card_active_le l r L hlr hS (fun v _ => hL v) (coord l r e))
        intro u hu
        obtain ⟨huS, huact⟩ := Finset.mem_inter.mp hu
        obtain ⟨huI, huf⟩ := Finset.mem_sdiff.mp huact
        have hiu : Event.intro u ∈ P := by
          have : u ∈ introSet P := hintro ▸ huI
          exact mem_introSet.mp this
        have hlu : l u ≤ coord l r e := by
          have hle := hkeyP _ hiu
          have := coord_le_of_key_le l r hle
          simpa [coord] using this
        have hru : coord l r e ≤ r u := by
          have hfu : Event.forget u ∉ P := by
            intro h
            exact huf (hforg.symm ▸ mem_forgetSet.mpr h)
          have hmem : Event.forget u ∈ P ++ e :: tail :=
            hP.symm ▸ forget_mem_sweepEvents l r L u
          rcases List.mem_append.mp hmem with h | h
          · exact absurd h hfu
          · rcases List.mem_cons.mp h with h | h
            · rw [← h]; simp [coord]
            · have hle := hkeyTail _ h
              have := coord_le_of_key_le l r hle
              simpa [coord] using this
        exact Finset.mem_filter.mpr ⟨huS, hlu, hru⟩
      -- 私有团先行（头事件为遗忘时）
      have hprivHead : ∀ v, e = .forget v → v ∈ S →
          ∃ K ∈ ctx.processed, K ∩ S = {v} := by
        intro v rfl hvS
        obtain ⟨K, hKmax, hKS⟩ := exists_private_clique l r L hS hvS
        have hvK : v ∈ K := by
          have : v ∈ K ∩ S := by rw [hKS]; exact Finset.mem_singleton_self v
          exact (Finset.mem_inter.mp this).1
        have hassign := assignPoint_mem_Icc l r L hlr hKmax.1 ⟨v, hvK⟩ v hvK
        have hkeylt : key l r (Event.clique K) ≤
            key l r (Event.forget v) := by
          rw [key_le_iff]
          simp only [coord, phase]
          rcases lt_or_eq_of_le hassign.2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, by norm_num⟩
        have hKP : Event.clique K ∈ P := by
          have hmem : Event.clique K ∈ P ++ Event.forget v :: tail :=
            hP.symm ▸ (clique_mem_sweepEvents l r L).mpr hKmax
          rcases List.mem_append.mp hmem with h | h
          · exact h
          · rcases List.mem_cons.mp h with h | h
            · cases h
            · exfalso
              have hle := hkeyTail _ h
              rw [key_le_iff] at hle hkeylt
              simp only [coord, phase] at hle hkeylt
              rcases hle with hlt | ⟨heq, hph⟩ <;>
                rcases hkeylt with hlt' | ⟨heq', hph'⟩ <;> first | omega | linarith [hassign.2]
        exact ⟨K, by rw [hproc, mem_cliqueSet]; exact hKP, hKS⟩
      have ih' := ih (P ++ [e]) (by
        rw [List.append_assoc]; exact hP) (ctxAfter ctx e) (by
        rw [hctx]
        simp [ctxAfterList, List.foldl_append])
      refine ⟨?_, ⟨hbound, ih'.2.1⟩, ?_⟩
      · cases e with
        | intro v => exact ⟨hpre, ih'.1⟩
        | clique K => exact ⟨hpre.1, hpre.2, ih'.1⟩
        | forget v => exact ⟨hpre, ih'.1⟩
      · cases e with
        | intro v => exact ih'.2.2
        | clique K => exact ih'.2.2
        | forget v => exact ⟨hprivHead v rfl, ih'.2.2⟩

/-- 极小团横截存在（顶点非空时）。 -/
theorem exists_minimalTransversal [Nonempty V] :
    ∃ S : Finset V, IsMinimalTransversal l r L S := by
  have htrans : IsTransversal l r L Finset.univ := by
    intro K hK
    obtain ⟨v, hv⟩ := maximalClique_nonempty l r L hK
    exact ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_univ v⟩⟩
  have hex : ∃ n : ℕ, ∃ S : Finset V,
      IsTransversal l r L S ∧ S.card = n :=
    ⟨Finset.univ.card, Finset.univ, htrans, rfl⟩
  obtain ⟨S, hStrans, hScard⟩ := Nat.find_spec hex
  refine ⟨S, hStrans, ?_⟩
  intro T hTS hTtrans
  have hle : Nat.find hex ≤ T.card :=
    Nat.find_min' hex ⟨T, hTtrans, rfl⟩
  rw [← hScard] at hle
  exact absurd hle (not_le_of_gt (Finset.card_lt_card hTS))

/-- upper clique transversal 数：极小横截的最大基数。 -/
noncomputable def upperNumber [Nonempty V] : ℕ :=
  ((Finset.univ.filter (fun S => IsMinimalTransversal l r L S)).image
    Finset.card).max' (by
    obtain ⟨S, hS⟩ := exists_minimalTransversal l r L
    exact ⟨S.card, Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩⟩)

theorem exists_optimal [Nonempty V] :
    ∃ S : Finset V, IsMinimalTransversal l r L S ∧
      S.card = upperNumber l r L := by
  have hmem := Finset.max'_mem
    ((Finset.univ.filter (fun S => IsMinimalTransversal l r L S)).image
      Finset.card) (by
      obtain ⟨S, hS⟩ := exists_minimalTransversal l r L
      exact ⟨S.card, Finset.mem_image.mpr
        ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩⟩)
  obtain ⟨S, hS, hcard⟩ := Finset.mem_image.mp hmem
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard⟩

theorem card_le_upperNumber [Nonempty V] {S : Finset V}
    (hS : IsMinimalTransversal l r L S) :
    S.card ≤ upperNumber l r L :=
  Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩)

/-- §3 主定理：DP 最优值等于 upper clique transversal 数。 -/
theorem dp_optimum [Nonempty V] (hlr : ∀ v, l v ≤ r v)
    (hL : ∀ v, (L v).Nonempty) :
    (∃ c ∈ dpFrom (activeBound d) {⟨∅, ∅, 0⟩} (sweepEvents l r L),
      c.val = upperNumber l r L) ∧
    (∀ c ∈ dpFrom (activeBound d) {⟨∅, ∅, 0⟩} (sweepEvents l r L),
      c.val ≤ upperNumber l r L) := by
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_optimal l r L
  obtain ⟨hsweep, hbound, hpriv⟩ := sweep_aux l r L hlr hL hS₀ [] _
    (List.nil_append _) ⟨∅, ∅, ∅⟩ rfl
  constructor
  · -- 完备性：最优横截全程存活
    have hmem := dpFrom_complete (B := activeBound d)
      (ctx := ⟨∅, ∅, ∅⟩) (S := S₀) (by simp) hsweep hbound hpriv
      (by
        intro K hK
        rw [cliqueSet_sweepEvents] at hK
        exact hS₀.1 K ((mem_maximalCliques l r L).mp hK))
      (by simp) (by simp)
    have hinit : exactConfig (⟨∅, ∅, ∅⟩ : Ctx V) S₀ = ⟨∅, ∅, 0⟩ :=
      Config.ext (by simp [exactConfig]) (by simp [exactConfig])
        (by simp [exactConfig])
    rw [hinit] at hmem
    refine ⟨exactConfig (ctxAfterList ⟨∅, ∅, ∅⟩ (sweepEvents l r L)) S₀,
      hmem, ?_⟩
    rw [ctxAfterList_sweepEvents]
    show (S₀ ∩ Finset.univ).card = upperNumber l r L
    rw [Finset.inter_univ]
    exact hS₀card
  · -- 可靠性：可达状态对应极小横截
    intro c hc
    obtain ⟨S, hS⟩ := dpFrom_sound (B := activeBound d)
      (ctx := ⟨∅, ∅, ∅⟩) (by simp) hsweep
      (by
        intro c₀ hc₀
        obtain rfl : c₀ = ⟨∅, ∅, 0⟩ := Finset.mem_singleton.mp hc₀
        exact ⟨∅, by simp [Good]⟩) c hc
    rw [ctxAfterList_sweepEvents] at hS
    obtain ⟨hA, hF, hval, hproc, hforg⟩ := hS
    have hSmin : IsMinimalTransversal l r L S := by
      constructor
      · intro K hK
        exact (hproc K ((mem_maximalCliques l r L).mpr hK)).2
      · intro T hTS hTtrans
        obtain ⟨v, hvS, hvT⟩ : ∃ v ∈ S, v ∉ T := by
          by_contra h
          push_neg at h
          exact absurd (Finset.Subset.antisymm h hTS.subset)
            (Ne.symm (Finset.ssubset_iff_subset_ne.mp hTS).2)
        obtain ⟨K, hK, hKS⟩ := hforg v
          (Finset.mem_inter.mpr ⟨hvS, Finset.mem_univ v⟩)
        obtain ⟨x, hx⟩ := hTtrans K ((mem_maximalCliques l r L).mp hK)
        obtain ⟨hxK, hxT⟩ := Finset.mem_inter.mp hx
        have : x ∈ K ∩ S :=
          Finset.mem_inter.mpr ⟨hxK, hTS.subset hxT⟩
        rw [hKS] at this
        exact hvT (Finset.mem_singleton.mp this ▸ hxT)
    have : c.val = S.card := by
      rw [hval, Finset.inter_univ]
    rw [this]
    exact card_le_upperNumber l r L hSmin

/-- 事件数界：至多 2n + 2n·2^(2^d)。 -/
theorem length_sweepEvents_le [Nonempty V] (hlr : ∀ v, l v ≤ r v)
    (hL : ∀ v, (L v).Nonempty) :
    (sweepEvents l r L).length ≤
      2 * Fintype.card V + 2 * Fintype.card V * 2 ^ (2 ^ d) := by
  rw [length_sweepEvents]
  have := card_maximalCliques_le l r L hlr hL
  omega

/-- 可达状态数界：至多 Σ_{i≤B} C(n,i)2^i。 -/
theorem card_reachable_states_le :
    ((dpFrom (activeBound d) {⟨∅, ∅, 0⟩} (sweepEvents l r L)).image
      (fun c => (c.A, c.F))).card ≤
      ∑ i ∈ Finset.range (activeBound d + 1),
        Nat.choose (Fintype.card V) i * 2 ^ i := by
  refine le_trans (Finset.card_le_card ?_) (card_states_le (activeBound d))
  intro p hp
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
  have h := dpFrom_config_bound (B := activeBound d)
    (configs := {⟨∅, ∅, 0⟩}) (by
      intro c₀ hc₀
      obtain rfl : c₀ = ⟨∅, ∅, 0⟩ := Finset.mem_singleton.mp hc₀
      simp) (sweepEvents l r L) c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, h.1⟩

end UpperCliqueTransversal
