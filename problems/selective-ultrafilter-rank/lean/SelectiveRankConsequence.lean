import SelectiveRankSource
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Data.Nat.Pairing

/-! 补齐原文 Consequence 段：非主选择性 p 时每个可数序数都实现为秩，
ρ_p 是到可数序数的满射反同态；秩 ω 与 1 确实出现，两序给出 ω 与 ω+1；
主超滤情形秩恒 0、公式仍成立。构造按原文：取秩 α_n<α 使任一无穷子集上
α_n+1 的上确界为 α，用不交支撑（Nat.pair n 的像）做成单射序列，
p-极限的秩由 limit_rank_injective 给出。 -/
open Set Filter Ordinal
namespace SelectiveRank

/-- 沿 n ↦ pair n · 嵌入不改变秩：逆映射取 unpair 的第二分量。 -/
theorem rank_map_pair {p w : UF} (hw : Generated p w) (n : ℕ) :
    rank p (w.map (Nat.pair n)) = rank p w := by
  refine le_antisymm (rank_map_le hw _) ?_
  have h := rank_map_le (generated_map hw (Nat.pair n)) (fun k => (Nat.unpair k).2)
  rwa [Ultrafilter.map_map,
    show (fun k => (Nat.unpair k).2) ∘ Nat.pair n = id from
      funext fun k => by simp [Nat.unpair_pair],
    Ultrafilter.map_id] at h

/-- 任意秩序列都可实现为两两不交支撑、从而整体单射的生成序列。 -/
theorem exists_injective_of_ranks {p : UF} {a : ℕ → Ordinal.{0}}
    (h : ∀ n, ∃ w, Generated p w ∧ rank p w = a n) :
    ∃ u : ℕ → UF, (∀ n, Generated p (u n)) ∧ (∀ n, rank p (u n) = a n) ∧
      Function.Injective u := by
  choose w hw hr using h
  refine ⟨fun n => (w n).map (Nat.pair n), fun n => generated_map (hw n) _,
    fun n => (rank_map_pair (hw n) n).trans (hr n), ?_⟩
  intro i j hij
  by_contra hne
  have hmem : ∀ n, Set.range (Nat.pair n) ∈ (w n).map (Nat.pair n) := fun n =>
    Ultrafilter.mem_map.mpr
      (Filter.mem_of_superset Filter.univ_mem fun k _ => ⟨k, rfl⟩)
  have hij' : (w i).map (Nat.pair i) = (w j).map (Nat.pair j) := hij
  have hj : Set.range (Nat.pair j) ∈ (w i).map (Nat.pair i) := by
    rw [hij']; exact hmem j
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hmem i) hj)
  obtain ⟨a, rfl⟩ := hx.1
  obtain ⟨b, hb⟩ := hx.2
  exact hne (Nat.pair_eq_pair.mp hb).1.symm

/-- 0<α<ω₁ 时有 α_n<α，使任一无穷子集上 α_n+1 的上确界恰为 α：
后继取常数列，极限取基本列。 -/
theorem exists_rank_seq {α : Ordinal.{0}} (hα : α < ω₁) (hpos : 0 < α) :
    ∃ a : ℕ → Ordinal.{0}, (∀ n, a n < α) ∧
      ∀ X : Set ℕ, X.Infinite → (⨆ n : X, a n.val + 1) = α := by
  rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hlim
  · exact (lt_irrefl 0 hpos).elim
  · rw [← hβ, Order.succ_eq_add_one]
    exact ⟨fun _ => β, fun _ => lt_add_one β, fun X hX =>
      le_antisymm (Ordinal.iSup_le fun _ => le_rfl)
        (Ordinal.le_iSup _ ⟨hX.nonempty.some, hX.nonempty.some_mem⟩)⟩
  · obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := α) (a := ω) (by
      rw [Ordinal.cof_eq_aleph0_of_isSuccLimit hlim hα]
      exact Cardinal.ord_aleph0)
    refine ⟨fun n => (f ⟨n, natCast_lt_omega0 n⟩).1, fun n => (f _).2, ?_⟩
    have hmono : Monotone fun n : ℕ => (f ⟨(n : Ordinal), natCast_lt_omega0 n⟩).1 := by
      apply StrictMono.monotone
      intro i j hij
      exact hf.strictMono (show (⟨(i : Ordinal), natCast_lt_omega0 i⟩ : Iio ω) <
        ⟨j, natCast_lt_omega0 j⟩ from by
          show (i : Ordinal) < (j : Ordinal); exact_mod_cast hij)
    intro X hX
    refine le_antisymm (Ordinal.iSup_add_one_le fun n => (f _).2)
      (le_of_forall_lt fun γ hγ => ?_)
    obtain ⟨y, ⟨i, rfl⟩, hγy⟩ := hf.isCofinal_range ⟨γ, hγ⟩
    obtain ⟨k, hk⟩ := lt_omega0.mp i.2
    obtain ⟨m, hmX, hkm⟩ := hX.exists_gt k
    have hak : (f ⟨(k : Ordinal), natCast_lt_omega0 k⟩).1 = (f i).1 := by
      congr 2
      exact Subtype.ext hk.symm
    calc γ ≤ (f i).1 := hγy
      _ = (f ⟨(k : Ordinal), natCast_lt_omega0 k⟩).1 := hak.symm
      _ ≤ (f ⟨(m : Ordinal), natCast_lt_omega0 m⟩).1 := hmono hkm.le
      _ < (f ⟨(m : Ordinal), natCast_lt_omega0 m⟩).1 + 1 := lt_add_one _
      _ ≤ ⨆ n : X, (f ⟨(n.val : Ordinal), natCast_lt_omega0 n.val⟩).1 + 1 :=
        Ordinal.le_iSup _ (⟨m, hmX⟩ : X)

/-- Consequence 主结论：非主选择性 p 时每个可数序数都实现为秩。 -/
theorem rank_realized {p : UF} (hp : Selective p) (α : Ordinal.{0}) (hα : α < ω₁) :
    ∃ u, Generated p u ∧ rank p u = α := by
  revert hα
  induction α using (wellFounded_lt :
      WellFounded ((· < ·) : Ordinal → Ordinal → Prop)).induction with
  | h α ih =>
    intro hα
    rcases eq_zero_or_pos α with rfl | hpos
    · exact ⟨pure 0, generated_pure p 0, rank_pure p 0⟩
    · obtain ⟨a, ha, hsup⟩ := exists_rank_seq hα hpos
      obtain ⟨u, hu, hr, hinj⟩ := exists_injective_of_ranks
        (fun n => ih (a n) (ha n) ((ha n).trans hα))
      obtain ⟨X, hX, hR⟩ := limit_rank_injective hp hu
        ⟨Set.univ, Filter.univ_mem, hinj.injOn⟩
      have hXinf : X.Infinite := fun hfin => by
        obtain ⟨k, _, e⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hX
        exact hp.1 k e
      refine ⟨p.bind u, generated_limit hu, ?_⟩
      rw [hR]
      simp only [hr]
      exact hsup X hXinf

theorem pure_bind_uf (n : ℕ) (f : ℕ → UF) : (pure n : UF).bind f = f n := by
  apply Ultrafilter.ext
  intro A
  rw [mem_limit]
  simp

attribute [local instance] Ultrafilter.add

/-- ρ_p 是到可数序数（序数加法）的满射反同态，左端为 Mathlib 超滤加法。 -/
theorem rank_surjective_antihom {p : UF} (hp : Selective p) :
    (∀ α < ω₁, ∃ u ∈ Stage p ω₁, rank p u = α) ∧
    ∀ u ∈ Stage p ω₁, ∀ v ∈ Stage p ω₁, rank p (u + v) = rank p v + rank p u :=
  ⟨fun α hα => by
      obtain ⟨u, hu, hr⟩ := rank_realized hp α hα
      exact ⟨u, (generated_iff_omega_one p u).mp hu, hr⟩,
    fun u hu v hv => question3_21_source hp hu hv⟩

/-- 秩 ω 与 1 确实出现，两序分别给出 ω 与 ω+1。 -/
theorem rank_omega_one_orders {p : UF} (hp : Selective p) :
    ∃ u v, Generated p u ∧ Generated p v ∧ rank p u = ω ∧ rank p v = 1 ∧
      rank p (u + v) = ω ∧ rank p (v + u) = ω + 1 := by
  obtain ⟨u, hu, hru⟩ := rank_realized hp ω omega0_lt_omega_one
  obtain ⟨v, hv, hrv⟩ := rank_realized hp 1
    (one_lt_omega0.trans omega0_lt_omega_one)
  have h1 : rank p (u + v) = ω := by
    rw [← ufAdd_eq, question3_21 hp hu hv, hru, hrv]
    simp
  have h2 : rank p (v + u) = ω + 1 := by
    rw [← ufAdd_eq, question3_21 hp hv hu, hru, hrv]
  exact ⟨u, v, hu, hv, hru, hrv, h1, h2⟩

/-- 主超滤情形：生成类只有主超滤，秩恒 0，加法公式仍成立。 -/
theorem principal_generated {n : ℕ} {u : UF} (h : Generated (pure n) u) :
    ∃ k, u = pure k := by
  obtain ⟨t, ht⟩ := h
  have key : ∀ t : Tree, ∃ k, eval (pure n) t = pure k := by
    intro t
    induction t with
    | leaf k => exact ⟨k, rfl⟩
    | node t ih =>
      obtain ⟨k, hk⟩ := ih n
      exact ⟨k, by rw [eval, pure_bind_uf]; exact hk⟩
  obtain ⟨k, hk⟩ := key t
  exact ⟨k, ht.symm.trans hk⟩

theorem principal_rank_formula {n : ℕ} {u v : UF}
    (hu : Generated (pure n) u) (hv : Generated (pure n) v) :
    rank (pure n) u = 0 ∧
    rank (pure n) (ufAdd u v) = rank (pure n) v + rank (pure n) u := by
  obtain ⟨a, rfl⟩ := principal_generated hu
  obtain ⟨b, rfl⟩ := principal_generated hv
  refine ⟨rank_pure _ _, ?_⟩
  rw [ufAdd, pure_bind_uf]
  simp [rank_pure]

#print axioms rank_surjective_antihom
#print axioms rank_omega_one_orders
#print axioms principal_rank_formula
end SelectiveRank
