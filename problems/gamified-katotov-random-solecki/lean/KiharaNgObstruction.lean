import KiharaNgED
import KiharaNgProblem5

/-!
整题补齐（原文 PaperProof.md §2 与主结论）：一般 clopen 测度障碍
（C_n clopen、μ(C_n) ≥ ε > 0、J 含一切点集 {n | x ∈ C_n} ⇒ J ≰° Fin），
以及主结论组装 ℛ ≡° Fin ≡° ED <° 𝒮 与二询问最优性。
已有 KiharaNgSeparation 只做了 𝒮 的 ε = 1/2 特例；此处按同一
well-founded 标记论证推广到任意 ε 与任意 J。
-/
namespace KiharaNg
open Set MeasureTheory
open scoped ENNReal
open Classical
universe u v

/-- 标记：停机节点标 C_{out}，非停机节点标尾并的交（原文 E_s 的
well-founded 版）。 -/
noncomputable def MarkC (Cn : ℕ → Set Cantor) (C : PrefixCode ℕ ℕ)
    (T : BranchTree finiteIdeal) (wf : WellFounded (Down C T)) :
    List ℕ → Set Cantor :=
  wf.fix fun s rec =>
    if s ∈ C.stop then Cn (C.out s)
    else ⋂ m : ℕ, ⋃ n : ℕ,
      if h : m ≤ n ∧ Down C T (s ++ [n]) s then rec (s ++ [n]) h.2 else ∅

noncomputable def TailMarkC (Cn : ℕ → Set Cantor) (C : PrefixCode ℕ ℕ)
    (T : BranchTree finiteIdeal) (wf : WellFounded (Down C T))
    (s : List ℕ) (m : ℕ) : Set Cantor :=
  ⋃ n : ℕ, if m ≤ n ∧ Down C T (s ++ [n]) s then MarkC Cn C T wf (s ++ [n]) else ∅

theorem markC_stop {Cn : ℕ → Set Cantor} {C : PrefixCode ℕ ℕ}
    {T : BranchTree finiteIdeal} {wf : WellFounded (Down C T)}
    {s : List ℕ} (hs : s ∈ C.stop) :
    MarkC Cn C T wf s = Cn (C.out s) := by
  unfold MarkC
  rw [WellFounded.fix_eq, ite_eq_left hs]

theorem markC_nonstop {Cn : ℕ → Set Cantor} {C : PrefixCode ℕ ℕ}
    {T : BranchTree finiteIdeal} {wf : WellFounded (Down C T)}
    {s : List ℕ} (hs : s ∉ C.stop) :
    MarkC Cn C T wf s = ⋂ m, TailMarkC Cn C T wf s m := by
  unfold MarkC
  rw [WellFounded.fix_eq, ite_eq_right hs]
  simp only [TailMarkC, MarkC, dite_eq_ite]

theorem tailC_antitone (Cn : ℕ → Set Cantor) (C : PrefixCode ℕ ℕ)
    (T : BranchTree finiteIdeal) (wf : WellFounded (Down C T)) (s : List ℕ) :
    Antitone (TailMarkC Cn C T wf s) := by
  intro m m' hm x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  by_cases h : m' ≤ n ∧ Down C T (s ++ [n]) s
  · have h' : m ≤ n ∧ Down C T (s ++ [n]) s := ⟨hm.trans h.1, h.2⟩
    exact Set.mem_iUnion.mpr ⟨n, by simpa [h'] using
      (show x ∈ MarkC Cn C T wf (s ++ [n]) from by simpa [h] using hn)⟩
  · simp [h] at hn

/-- 每节点标记测度 ≥ ε：停机由假设，非停机由尾并单调与测度下连续。 -/
theorem markC_meas (Cn : ℕ → Set Cantor) (hcl : ∀ n, IsClopen (Cn n))
    (ε : ℝ≥0∞) (hμ : ∀ n, ε ≤ cantorMeasure (Cn n))
    (C : PrefixCode ℕ ℕ) (T : BranchTree finiteIdeal)
    (wf : WellFounded (Down C T)) (s : List ℕ) (hs : Pruned C T s) :
    MeasurableSet (MarkC Cn C T wf s) ∧ ε ≤ cantorMeasure (MarkC Cn C T wf s) := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hstop : s ∈ C.stop
    · rw [markC_stop hstop]
      exact ⟨(hcl _).isOpen.measurableSet, hμ _⟩
    · have hmeas m : MeasurableSet (TailMarkC Cn C T wf s m) := by
        apply MeasurableSet.iUnion
        intro n
        by_cases h : m ≤ n ∧ Down C T (s ++ [n]) s
        · simpa [h] using (ih _ h.2 h.2.2.1).1
        · simp [h]
      have hε m : ε ≤ cantorMeasure (TailMarkC Cn C T wf s m) := by
        obtain ⟨n, hn, hc⟩ := cofinite_child_tail hs.1 m
        have hdown := (down_iff hs hstop n).mpr hc
        have h : m ≤ n ∧ Down C T (s ++ [n]) s := ⟨hn, hdown⟩
        refine (ih _ hdown hdown.2.1).2.trans (measure_mono ?_)
        intro x hx
        exact Set.mem_iUnion.mpr ⟨n, by simpa [h] using hx⟩
      rw [markC_nonstop hstop]
      refine ⟨MeasurableSet.iInter hmeas, ?_⟩
      rw [Directed.measure_iInter (fun m => (hmeas m).nullMeasurableSet)
        (tailC_antitone Cn C T wf s).directed_ge
        ⟨0, measure_ne_top cantorMeasure _⟩]
      exact le_iInf hε

theorem tailC_point {Cn : ℕ → Set Cantor} {C : PrefixCode ℕ ℕ}
    {T : BranchTree finiteIdeal} {wf : WellFounded (Down C T)}
    {s : List ℕ} {x : Cantor}
    (hstop : s ∉ C.stop) (hx : x ∈ MarkC Cn C T wf s) (m : ℕ) :
    ∃ n ≥ m, Down C T (s ++ [n]) s ∧ x ∈ MarkC Cn C T wf (s ++ [n]) := by
  rw [markC_nonstop hstop] at hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx m)
  by_cases h : m ≤ n ∧ Down C T (s ++ [n]) s
  · exact ⟨n, h.1, h.2, by simpa [h] using hn⟩
  · simp [h] at hn

/-- 标记点在任意余有限响应树中都到达含该点的停机输出。 -/
theorem markC_hits_stop (Cn : ℕ → Set Cantor) (C : PrefixCode ℕ ℕ)
    (T T' : BranchTree finiteIdeal) (wf : WellFounded (Down C T))
    (s : List ℕ) (hs : Pruned C T s) (hs' : s ∈ T'.nodes)
    {x : Cantor} (hx : x ∈ MarkC Cn C T wf s) :
    ∃ d, d ∈ T'.nodes ∧ d ∈ C.stop ∧ x ∈ Cn (C.out d) := by
  induction s using wf.induction with
  | h s ih =>
    by_cases hstop : s ∈ C.stop
    · exact ⟨s, hs', hstop, by rwa [markC_stop hstop] at hx⟩
    · have hfin : {n | s ++ [n] ∉ T'.nodes}.Finite := T'.branching s hs'
      obtain ⟨k, hk⟩ := hfin.bddAbove
      obtain ⟨n, hn, hd, hxn⟩ := tailC_point hstop hx (k + 1)
      have hchild : s ++ [n] ∈ T'.nodes := by
        by_contra hc
        have hh := hk hc
        change n ≤ k at hh
        omega
      exact ih _ hd hd.2.1 hchild hxn

/-- 一般 clopen 测度障碍（原文 §2 定量断言的 ZF 形式）：
C_n clopen、μ(C_n) ≥ ε > 0，J 为含一切点集 {n | x ∈ C_n} 的真理想，
则 J 不能游戏归约到 Fin（任意有限询问都不行）。 -/
theorem clopen_measure_obstruction (Cn : ℕ → Set Cantor)
    (hcl : ∀ n, IsClopen (Cn n)) (ε : ℝ≥0∞) (hε : 0 < ε)
    (hμ : ∀ n, ε ≤ cantorMeasure (Cn n))
    (J : IdealOn ℕ) (hJ : ∀ x : Cantor, J.small {n | x ∈ Cn n}) :
    ¬ GameReduce J finiteIdeal := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hT⟩ := hC univ (big_univ J)
  have wf := pruned_wf (fun x hx => (hT x hx).imp fun _ h => h.1)
  have hs := pruned_root C T
  have hge := (markC_meas Cn hcl ε hμ C T wf [] hs).2
  have hnon : (MarkC Cn C T wf []).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hge
    exact (not_le_of_gt hε) hge
  obtain ⟨x, hx⟩ := hnon
  obtain ⟨T', hT'⟩ := hC {n | x ∈ Cn n}ᶜ (by simpa [Big] using hJ x)
  obtain ⟨d, hd', hdstop, hxd⟩ := markC_hits_stop Cn C T T' wf [] hs T'.root hx
  obtain ⟨y, hy, hpref⟩ := tree_extend T' hd'
  obtain ⟨n, hn, hout⟩ := hT' y hy
  have eq : pref y n = d := by
    rcases le_total n d.length with h | h
    · have hp := prefix_mono y h
      rw [hpref] at hp
      exact C.antichain _ hn _ hdstop hp
    · have hp := prefix_mono y h
      rw [hpref] at hp
      exact (C.antichain _ hdstop _ hn hp).symm
  rw [eq] at hout
  exact hout hxd

/-- 𝒮（ω 上的字面版）满足障碍假设：半测度 clopen 枚举。 -/
theorem soleckiNat_not_game_below_finite :
    ¬ GameReduce soleckiNat finiteIdeal := by
  apply clopen_measure_obstruction
    (fun n => ((omegaCode.symm n).val : Set Cantor))
    (fun n => (omegaCode.symm n).val.2)
    (1 / 2 : ℝ≥0∞) (by simp)
    (fun n => (omega_half (omegaCode.symm n)).ge)
  intro x
  -- soleckiNat.small A = soleckiIdeal.small (omegaCode ⁻¹' A)
  change soleckiIdeal.small (omegaCode ⁻¹' {n | x ∈ ((omegaCode.symm n).val : Set Cantor)})
  have heq : omegaCode ⁻¹' {n | x ∈ ((omegaCode.symm n).val : Set Cantor)}
      = {U : Omega | x ∈ U} := by
    ext U
    simp only [mem_preimage, mem_setOf_eq, Equiv.symm_apply_apply]
    exact Iff.rfl
  rw [heq]
  exact ⟨{x}, fun U hU => ⟨x, Finset.mem_singleton_self _, hU⟩⟩

/-! ## 主结论组装 -/

/-- 原文主结论：ℛ ≡° Fin ≡° ED <° 𝒮，且 ℛ、ED 二询问最优
（一询问 Katětov 到 Fin 不可能），Problem 7 的 ED 版在任意正限制成立。 -/
theorem main_theorem (G : SimpleGraph ℕ) (hG : Rado G) :
    (GameReduce (randomIdeal G hG) finiteIdeal ∧
      GameReduce finiteIdeal (randomIdeal G hG)) ∧
    (GameReduce edIdeal finiteIdeal ∧ GameReduce finiteIdeal edIdeal) ∧
    (GameReduce edIdeal soleckiIdeal ∧ ¬ GameReduce soleckiIdeal edIdeal) ∧
    (GameReduce (randomIdeal G hG) soleckiIdeal ∧
      ¬ GameReduce soleckiIdeal (randomIdeal G hG)) ∧
    ¬ Katetov (randomIdeal G hG) finiteIdeal ∧
    ¬ Katetov edIdeal finiteIdeal := by
  exact ⟨⟨random_game_below_finite G hG, finite_game_below_random G hG⟩,
    ⟨ed_below_finite, finite_below_ed⟩,
    ⟨ed_below_solecki, solecki_not_game_below_ed⟩,
    problem5_strict G hG,
    random_not_katetov_finite G hG,
    ed_not_katetov_finite⟩

/-- ℛ 与 ED 归约到任意可数无穷基上的真理想（含 Fin），
且在任意正限制上仍成立（Problem 5 游戏部分 + Problem 7 ED 版）。 -/
theorem main_general {β : Type v} (I : IdealOn β) (e : β ≃ ℕ)
    (G : SimpleGraph ℕ) (hG : Rado G) :
    GameReduce (randomIdeal G hG) I ∧ GameReduce edIdeal I ∧
    ∀ (X : Set β) (hX : ¬ I.small X),
      GameReduce edIdeal (restrictIdeal I X hX) ∧
      GameReduce (randomIdeal G hG) (restrictIdeal I X hX) := by
  refine ⟨random_below_countable_ideal I e G hG, ed_below_countable_ideal I e,
    fun X hX => ⟨ed_below_restrict I e X hX, random_below_restrict I e X hX G hG⟩⟩

end KiharaNg

#print axioms KiharaNg.clopen_measure_obstruction
#print axioms KiharaNg.main_theorem
#print axioms KiharaNg.main_general
