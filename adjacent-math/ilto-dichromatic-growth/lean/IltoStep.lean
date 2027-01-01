/-
ILTO 一步递推核对：历史标号闭式 `iltoAdj` 与原文的逐步 clone 规则一致。
一步规则：同初始顶点 clone→parent；不同初始顶点保持原弧，
仅当两端都 clone 且该步为 0 步时反转。
-/
import IltoDefs

namespace Ilto

section Step

variable {t : ℕ} (s : Fin t → Bool) (a : Bool) (G : OGraph)

/-- 一步 clone 规则的弧。 -/
def stepAdj (x y : G.V × Bool) : Prop :=
  if x.1 = y.1 then x.2 = true ∧ y.2 = false
  else if x.2 ∧ y.2 ∧ a = false then G.Adj y.1 x.1 else G.Adj x.1 y.1

theorem zeroSet_snoc :
    zeroSet (Fin.snoc s a)
      = (zeroSet s).image Fin.castSucc
        ∪ (if a = false then {Fin.last t} else ∅) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · cases a <;> simp [zeroSet]
  · intro j
    cases a <;> simp [zeroSet, Fin.castSucc_inj, Fin.castSucc_ne_last]

theorem dotZ_snoc (b c : Fin (t + 1) → Bool) :
    dotZ (Fin.snoc s a) b c
      = dotZ s (Fin.init b) (Fin.init c)
        + (if a = false ∧ b (Fin.last t) ∧ c (Fin.last t) then 1 else 0) := by
  unfold dotZ
  rw [zeroSet_snoc, Finset.sum_union]
  · rw [Finset.sum_image (fun i _ j _ h => Fin.castSucc_injective t h)]
    cases a with
    | false =>
      rw [if_pos rfl, Finset.sum_singleton]
      simp only [Fin.cons_succ, Fin.init, eq_self_iff_true, true_and]
      ac_rfl
    | true =>
      simp [Fin.init]
      rfl
  · rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    simp only [Finset.mem_inter, Finset.mem_image] at hi
    obtain ⟨⟨j, -, hj⟩, hi2⟩ := hi
    cases a with
    | false =>
      rw [if_pos rfl] at hi2
      simp only [Finset.mem_singleton] at hi2
      rw [← hj] at hi2
      exact Fin.castSucc_ne_last j hi2
    | true =>
      rw [if_neg (by simp)] at hi2
      simp at hi2

theorem revZ_snoc_castSucc (b c : Fin (t + 1) → Bool) (i : Fin t) :
    revZ (Fin.snoc s a) b c i.castSucc
      = revZ s (Fin.init b) (Fin.init c) i
        + (if a = false ∧ b (Fin.last t) ∧ c (Fin.last t) then 1 else 0) := by
  unfold revZ
  rw [zeroSet_snoc]
  have hfilter : ((zeroSet s).image Fin.castSucc
        ∪ (if a = false then {Fin.last t} else ∅)).filter
        (fun j => i.castSucc < j)
      = ((zeroSet s).filter (fun j => i < j)).image Fin.castSucc
        ∪ (if a = false then {Fin.last t} else ∅) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · cases a <;> simp
    · intro l
      cases a <;>
        simp [Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff,
          Fin.castSucc_ne_last]
  rw [hfilter, Finset.sum_union]
  · rw [Finset.sum_image (fun i _ j _ h => Fin.castSucc_injective t h)]
    cases a with
    | false =>
      rw [if_pos rfl, Finset.sum_singleton]
      simp only [Fin.cons_succ, Fin.init, eq_self_iff_true, true_and]
      ac_rfl
    | true =>
      simp [Fin.init]
      rfl
  · rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    simp only [Finset.mem_inter, Finset.mem_image] at hj
    obtain ⟨⟨l, -, hl⟩, hj2⟩ := hj
    cases a with
    | false =>
      rw [if_pos rfl] at hj2
      simp only [Finset.mem_singleton] at hj2
      rw [← hl] at hj2
      exact Fin.castSucc_ne_last l hj2
    | true =>
      rw [if_neg (by simp)] at hj2
      simp at hj2

theorem revZ_snoc_last (b c : Fin (t + 1) → Bool) :
    revZ (Fin.snoc s a) b c (Fin.last t) = 0 := by
  unfold revZ
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter] at hj
  exact absurd hj.2 (by simp [Fin.le_last])

/-- 闭式与一步递推一致：G_{t+1} 的弧 = 对 G_t 做一步 clone 规则。 -/
theorem iltoAdj_snoc (v u : G.V) (b c : Fin (t + 1) → Bool) :
    iltoAdj (Fin.snoc s a) G (v, b) (u, c)
      ↔ stepAdj a (iltoGraph s G)
          ((v, Fin.init b), b (Fin.last t))
          ((u, Fin.init c), c (Fin.last t)) := by
  by_cases hδ : a = false ∧ b (Fin.last t) ∧ c (Fin.last t)
  · -- 反转情形 δ=1
    have hδ1 : (if a = false ∧ b (Fin.last t) ∧ c (Fin.last t)
        then (1 : ZMod 2) else 0) = 1 := if_pos hδ
    by_cases hvu : v = u
    · subst hvu
      by_cases hinit : Fin.init b = Fin.init c
      · -- 同块同前缀：弧 iff clone→parent
        have hbase : (v, Fin.init b) = (v, Fin.init c) := by rw [hinit]
        unfold stepAdj
        dsimp only
        split_ifs with h1 h2
        · constructor
          · intro har
            obtain ⟨i, hpre, hne, hiff⟩ :=
              (iltoAdj_same (Fin.snoc s a) G v b c).mp har
            have hi : i = Fin.last t := by
              by_contra hi
              obtain ⟨i', rfl⟩ : ∃ i', i = i'.castSucc :=
                ⟨i.castPred hi, by simp [Fin.castSucc_castPred]⟩
              apply hne
              have h := congrFun hinit i'
              simpa [Fin.init] using h
            subst hi
            rw [revZ_snoc_last] at hiff
            refine ⟨hiff.mpr rfl, ?_⟩
            cases hcl : c (Fin.last t) with
            | false => rfl
            | true =>
              exfalso
              apply hne
              rw [hiff.mpr rfl, hcl]
          · rintro ⟨hb, hc⟩
            refine (iltoAdj_same (Fin.snoc s a) G v b c).mpr ?_
            refine ⟨Fin.last t, ?_, by rw [hb, hc]; simp, ?_⟩
            · intro j hj
              obtain ⟨j', rfl⟩ : ∃ j', j = j'.castSucc :=
                ⟨j.castPred (Fin.ne_last_of_lt hj), by
                  simp [Fin.castSucc_castPred]⟩
              have h := congrFun hinit j'
              simpa [Fin.init] using h
            · rw [revZ_snoc_last, hb]
              simp
        · exact absurd hbase h1
        · exact absurd hbase h1
      · -- 同块不同前缀：方向与 G_t 内相反
        have hbase : (v, Fin.init b) ≠ (v, Fin.init c) := by
          intro h
          exact hinit (congrArg Prod.snd h)
        unfold stepAdj
        dsimp only
        split_ifs with h1 h2
        · exact absurd h1 hbase
        · rw [iltoAdj_same]
          constructor
          · intro har
            obtain ⟨i, hpre, hne, hiff⟩ :=
              (iltoAdj_same (Fin.snoc s a) G v b c).mp har
            have hi : i ≠ Fin.last t := by
              intro hi
              subst hi
              apply hinit
              funext j
              have h := hpre j.castSucc (Fin.castSucc_lt_last j)
              simpa [Fin.init] using h
            obtain ⟨i', rfl⟩ : ∃ i', i = i'.castSucc :=
              ⟨i.castPred hi, by simp [Fin.castSucc_castPred]⟩
            refine ⟨i', ?_, ?_, ?_⟩
            · intro j hj
              have h := hpre j.castSucc (by
                simp only [Fin.castSucc_lt_castSucc_iff]; exact hj)
              simpa [Fin.init] using h.symm
            · intro h
              apply hne
              simpa [Fin.init] using h.symm
            · rw [revZ_snoc_castSucc, hδ1] at hiff
              have hpre' : ∀ j, j < i' → Fin.init b j = Fin.init c j := by
                intro j hj
                have h := hpre j.castSucc (by
                  simp only [Fin.castSucc_lt_castSucc_iff]; exact hj)
                simpa [Fin.init] using h
              have hne' : Fin.init b i' ≠ Fin.init c i' := by
                intro h
                apply hne
                simpa [Fin.init] using h
              -- 由 hiff 推出反向弧的 iff
              rcases zmod2_eq_zero_or_one
                  (revZ s (Fin.init b) (Fin.init c) i') with hr | hr
              · have hb : Fin.init b i' = false := by
                  by_contra hb
                  have hbtrue : Fin.init b i' = true := by
                    cases h : Fin.init b i' with
                    | true => rfl
                    | false => exact absurd h hb
                  have hcontra := hiff.mp (by
                    simpa [Fin.init] using hbtrue)
                  rw [hr] at hcontra
                  exact (by decide : ¬ ((0 : ZMod 2) + 1 = 0)) hcontra
                have hc : Fin.init c i' = true := by
                  cases h : Fin.init c i' with
                  | true => rfl
                  | false => exact absurd (hb.trans h.symm) hne'
                rw [revZ_comm, hr]
                exact iff_of_true hc rfl
              · have hb : Fin.init b i' = true := by
                  have h := hiff.mpr (by rw [hr]; decide)
                  simpa [Fin.init] using h
                have hc : Fin.init c i' = false := by
                  cases h : Fin.init c i' with
                  | false => rfl
                  | true => exact absurd (hb.trans h.symm) hne'
                rw [revZ_comm, hr]
                simp [hc]
          · intro har
            obtain ⟨i', hpre, hne, hiff⟩ := har
            refine (iltoAdj_same (Fin.snoc s a) G v b c).mpr ?_
            refine ⟨i'.castSucc, ?_, ?_, ?_⟩
            · intro j hj
              obtain ⟨j', rfl⟩ : ∃ j', j = j'.castSucc :=
                ⟨j.castPred (Fin.ne_last_of_lt
                  (lt_trans hj (Fin.castSucc_lt_last i'))), by
                  simp [Fin.castSucc_castPred]⟩
              have hj' : j' < i' := by
                simpa [Fin.castSucc_lt_castSucc_iff] using hj
              have h := hpre j' hj'
              simpa [Fin.init] using h.symm
            · intro h
              apply hne
              simpa [Fin.init] using h.symm
            · rw [revZ_snoc_castSucc, hδ1]
              have hne' : Fin.init b i' ≠ Fin.init c i' := by
                intro h
                apply hne
                simpa [Fin.init] using h.symm
              rcases zmod2_eq_zero_or_one
                  (revZ s (Fin.init c) (Fin.init b) i') with hr | hr
              · have hc : Fin.init c i' = true := hiff.mpr hr
                have hb : Fin.init b i' = false := by
                  cases h : Fin.init b i' with
                  | false => rfl
                  | true => exact absurd (h.trans hc.symm) hne'
                have hbcast : b i'.castSucc = false := by
                  simpa [Fin.init] using hb
                rw [revZ_comm, hr, hbcast]
                decide
              · have hc : Fin.init c i' = false := by
                  by_contra hc
                  have hctrue : Fin.init c i' = true := by
                    cases h : Fin.init c i' with
                    | true => rfl
                    | false => exact absurd h hc
                  rw [hiff.mp hctrue] at hr
                  exact (by decide : ¬ ((0 : ZMod 2) = 1)) hr
                have hb : Fin.init b i' = true := by
                  cases h : Fin.init b i' with
                  | true => rfl
                  | false => exact absurd (h.trans hc.symm) hne'
                have hbcast : b i'.castSucc = true := by
                  simpa [Fin.init] using hb
                rw [revZ_comm, hr, hbcast]
                decide
        · exact absurd ⟨hδ.2.1, hδ.2.2, hδ.1⟩ h2
    · -- 不同初始顶点，反转
      have hbase : (v, Fin.init b) ≠ (u, Fin.init c) := by
        intro h
        exact hvu (congrArg Prod.fst h)
      unfold stepAdj
      dsimp only
      split_ifs with h1 h2
      · exact absurd h1 hbase
      · rw [iltoAdj_diff s G (fun h => hvu h.symm),
          show iltoAdj (Fin.snoc s a) G (v, b) (u, c) ↔
              (G.Adj v u ∧ dotZ (Fin.snoc s a) b c = 0) ∨
                (G.Adj u v ∧ dotZ (Fin.snoc s a) b c = 1) from
            iltoAdj_diff (Fin.snoc s a) G hvu b c,
          dotZ_snoc, hδ1, dotZ_comm s (Fin.init c) (Fin.init b)]
        rcases zmod2_eq_zero_or_one (dotZ s (Fin.init b) (Fin.init c))
          with hd | hd <;> simp [hd]
        intro _
        decide
      · exact absurd ⟨hδ.2.1, hδ.2.2, hδ.1⟩ h2
  · -- 不反转情形 δ=0
    have hδ0 : (if a = false ∧ b (Fin.last t) ∧ c (Fin.last t)
        then (1 : ZMod 2) else 0) = 0 := if_neg hδ
    by_cases hvu : v = u
    · subst hvu
      by_cases hinit : Fin.init b = Fin.init c
      · have hbase : (v, Fin.init b) = (v, Fin.init c) := by rw [hinit]
        unfold stepAdj
        dsimp only
        split_ifs with h1 h2
        · constructor
          · intro har
            obtain ⟨i, hpre, hne, hiff⟩ :=
              (iltoAdj_same (Fin.snoc s a) G v b c).mp har
            have hi : i = Fin.last t := by
              by_contra hi
              obtain ⟨i', rfl⟩ : ∃ i', i = i'.castSucc :=
                ⟨i.castPred hi, by simp [Fin.castSucc_castPred]⟩
              apply hne
              have h := congrFun hinit i'
              simpa [Fin.init] using h
            subst hi
            rw [revZ_snoc_last] at hiff
            refine ⟨hiff.mpr rfl, ?_⟩
            cases hcl : c (Fin.last t) with
            | false => rfl
            | true =>
              exfalso
              apply hne
              rw [hiff.mpr rfl, hcl]
          · rintro ⟨hb, hc⟩
            refine (iltoAdj_same (Fin.snoc s a) G v b c).mpr ?_
            refine ⟨Fin.last t, ?_, by rw [hb, hc]; simp, ?_⟩
            · intro j hj
              obtain ⟨j', rfl⟩ : ∃ j', j = j'.castSucc :=
                ⟨j.castPred (Fin.ne_last_of_lt hj), by
                  simp [Fin.castSucc_castPred]⟩
              have h := congrFun hinit j'
              simpa [Fin.init] using h
            · rw [revZ_snoc_last, hb]
              simp
        · exact absurd hbase h1
        · exact absurd hbase h1
      · have hbase : (v, Fin.init b) ≠ (v, Fin.init c) := by
          intro h
          exact hinit (congrArg Prod.snd h)
        have hcond : ¬ (b (Fin.last t) ∧ c (Fin.last t) ∧ a = false) := by
          intro h
          exact hδ ⟨h.2.2, h.1, h.2.1⟩
        unfold stepAdj
        dsimp only
        split_ifs with h1 h2
        · exact absurd h1 hbase
        · rw [iltoAdj_same]
          constructor
          · intro har
            obtain ⟨i, hpre, hne, hiff⟩ :=
              (iltoAdj_same (Fin.snoc s a) G v b c).mp har
            have hi : i ≠ Fin.last t := by
              intro hi
              subst hi
              apply hinit
              funext j
              have h := hpre j.castSucc (Fin.castSucc_lt_last j)
              simpa [Fin.init] using h
            obtain ⟨i', rfl⟩ : ∃ i', i = i'.castSucc :=
              ⟨i.castPred hi, by simp [Fin.castSucc_castPred]⟩
            refine ⟨i', ?_, ?_, ?_⟩
            · intro j hj
              have h := hpre j.castSucc (by
                simp only [Fin.castSucc_lt_castSucc_iff]; exact hj)
              simpa [Fin.init] using h
            · intro h
              apply hne
              simpa [Fin.init] using h
            · rw [revZ_snoc_castSucc, hδ0, add_zero] at hiff
              simpa [Fin.init] using hiff
          · intro har
            obtain ⟨i', hpre, hne, hiff⟩ := har
            refine (iltoAdj_same (Fin.snoc s a) G v b c).mpr ?_
            refine ⟨i'.castSucc, ?_, ?_, ?_⟩
            · intro j hj
              obtain ⟨j', rfl⟩ : ∃ j', j = j'.castSucc :=
                ⟨j.castPred (Fin.ne_last_of_lt
                  (lt_trans hj (Fin.castSucc_lt_last i'))), by
                  simp [Fin.castSucc_castPred]⟩
              have hj' : j' < i' := by
                simpa [Fin.castSucc_lt_castSucc_iff] using hj
              have h := hpre j' hj'
              simpa [Fin.init] using h
            · intro h
              apply hne
              simpa [Fin.init] using h
            · rw [revZ_snoc_castSucc, hδ0, add_zero]
              simpa [Fin.init] using hiff
    · have hbase : (v, Fin.init b) ≠ (u, Fin.init c) := by
        intro h
        exact hvu (congrArg Prod.fst h)
      have hcond : ¬ (b (Fin.last t) ∧ c (Fin.last t) ∧ a = false) := by
        intro h
        exact hδ ⟨h.2.2, h.1, h.2.1⟩
      unfold stepAdj
      dsimp only
      split_ifs with h1 h2
      · exact absurd h1 hbase
      · rw [iltoAdj_diff s G hvu,
          show iltoAdj (Fin.snoc s a) G (v, b) (u, c) ↔
              (G.Adj v u ∧ dotZ (Fin.snoc s a) b c = 0) ∨
                (G.Adj u v ∧ dotZ (Fin.snoc s a) b c = 1) from
            iltoAdj_diff (Fin.snoc s a) G hvu b c,
          dotZ_snoc, hδ0, add_zero]

end Step

end Ilto
