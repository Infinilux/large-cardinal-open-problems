import Mathlib.Tactic

/-!
# Finite pinwheel covering: maximum legal word length for `B_m`

Formalization of one lemma from
`adjacent-math/finite-pinwheel-covering/paper/HorizonThreshold.md`
in Infinilux/xiaoti-kuangzuo: for
`B_m = (2, 3, 5, …, 2^{m-1}+1)`, the maximum legal word length is
exactly `2^m - 1`.

Scope: only this lemma is formalized.  The paper's main conclusions
about `D_H → α*` and the length-`kn` variant (König's lemma, tail
estimates, the quoted infinite threshold) are **not** formalized
here.

Encoding: a word of length `H` over the `m` tasks of `B_m` is a
function `Fin H → Fin m`; task `i` has frequency `2^i + 1` (so task
`0` is the frequency-2 task).  Legality is stated as: any two
occurrences of the same task at positions `p < q` satisfy
`q - p ≥ f_i`.  This is equivalent to the paper's condition on
consecutive occurrences (consecutive gaps are a special case, and
any wider gap is a sum of consecutive gaps).

Proof follows the paper: delete the frequency-2 task (its
occurrences are non-adjacent), compress; gaps at least halve, and
`⌈(2^{j+1}+1)/2⌉ = 2^j + 1`, giving a legal `B_m` word of length
at least `⌊H/2⌋`.  For the construction, interleave a maximum
`B_m` word with the frequency-2 task.

No `sorry`, no custom axioms.
-/

namespace Pinwheel

/-- Frequency of task `i` in `B_m`: `2^i + 1`. -/
def freq (i : ℕ) : ℕ := 2 ^ i + 1

/-- A legal word of length `H` for `B_m`: any two occurrences of
the same task are at distance at least that task's frequency. -/
def Legal (m H : ℕ) (w : Fin H → Fin m) : Prop :=
  ∀ p q : Fin H, p < q → w p = w q →
    freq (w p : ℕ) ≤ (q : ℕ) - (p : ℕ)

/-- **Lemma**: a legal word for `B_m` of length `H` exists if and
only if `H ≤ 2^m - 1`; i.e. the maximum legal word length for
`B_m = (2, 3, 5, …, 2^{m-1}+1)` is exactly `2^m - 1`. -/
theorem exists_legal_iff :
    ∀ m H : ℕ, (∃ w : Fin H → Fin m, Legal m H w) ↔ H ≤ 2 ^ m - 1 := by
  intro m
  induction m with
  | zero =>
    intro H
    constructor
    · rintro ⟨w, -⟩
      by_contra h
      exact (w ⟨0, by omega⟩).elim0
    · intro hH
      exact ⟨fun p => absurd p.2 (by omega),
        fun p => absurd p.2 (by omega)⟩
  | succ m ih =>
    intro H
    constructor
    · -- Upper bound: delete the frequency-2 task and compress.
      rintro ⟨w, hw⟩
      -- Extend `w` to all of `ℕ` (value `0` outside the word) so
      -- that position sets are plain finsets of naturals.
      set w' : ℕ → Fin (m + 1) :=
        fun p => if h : p < H then w ⟨p, h⟩ else 0 with hw'
      have hw'_apply : ∀ p (h : p < H), w' p = w ⟨p, h⟩ :=
        fun p h => dite_eq_left h
      -- Retained positions (task ≠ 0) and deleted positions
      -- (frequency-2 task).
      set R : Finset ℕ :=
        (Finset.range H).filter (fun p => w' p ≠ 0) with hR
      set D : Finset ℕ :=
        (Finset.range H).filter (fun p => w' p = 0) with hD
      have memR : ∀ p, p ∈ R ↔ p < H ∧ w' p ≠ 0 := by
        intro p; simp [hR]
      have memD : ∀ p, p ∈ D ↔ p < H ∧ w' p = 0 := by
        intro p; simp [hD]
      -- Frequency-2 occurrences are non-adjacent: the position
      -- after a deleted one (if inside the word) is retained.
      have succ_retained : ∀ d, d < H → w' d = 0 → d + 1 < H →
          w' (d + 1) ≠ 0 := by
        intro d hdH hd hd1H hcontra
        have h1 : w ⟨d, hdH⟩ = 0 := by
          rw [← hw'_apply d hdH]; exact hd
        have h2 : w ⟨d + 1, hd1H⟩ = 0 := by
          rw [← hw'_apply (d + 1) hd1H]; exact hcontra
        have hgap := hw ⟨d, hdH⟩ ⟨d + 1, hd1H⟩ (by simp)
          (by rw [h1, h2])
        simp [freq, h1] at hgap
      -- The compressed word: retained positions in increasing
      -- order, tasks shifted down by one.
      set r := R.card with hr
      set emb := R.orderEmbOfFin (k := r) rfl with hemb
      have emb_mem : ∀ t : Fin r, emb t ∈ R :=
        fun t => Finset.orderEmbOfFin_mem R rfl t
      have emb_lt : ∀ t : Fin r, emb t < H :=
        fun t => (memR _).mp (emb_mem t) |>.1
      have emb_ne : ∀ t : Fin r, w' (emb t) ≠ 0 :=
        fun t => (memR _).mp (emb_mem t) |>.2
      set u : Fin r → Fin m :=
        fun t => (w' (emb t)).pred (emb_ne t) with hu
      have succ_u : ∀ t : Fin r, (u t).succ = w' (emb t) :=
        fun t => Fin.succ_pred _ _
      -- Gap estimate: between two retained positions `p < q`
      -- (compressed indices `s < t`), at most one deleted position
      -- sits between consecutive retained ones, so `q - p ≤ 2(t-s)`.
      have gap_le : ∀ s t : Fin r, s < t →
          emb t - emb s ≤ 2 * ((t : ℕ) - (s : ℕ)) := by
        intro s t hst
        set p := emb s with hp
        set q := emb t with hq
        have hpq : p < q := emb.strictMono hst
        have hqH : q < H := emb_lt t
        -- Retained positions in `[p, q]` are exactly the images of
        -- compressed indices in `[s, t]`: there are `t - s + 1`.
        have hRcard : (R ∩ Finset.Icc p q).card
            = (t : ℕ) - (s : ℕ) + 1 := by
          have hEq : R ∩ Finset.Icc p q
              = (Finset.Icc s t).image emb := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_Icc,
              Finset.mem_image]
            constructor
            · rintro ⟨hxR, hpx, hxq⟩
              have hxrange : x ∈ Set.range emb := by
                rw [hemb, Finset.range_orderEmbOfFin]
                exact hxR
              obtain ⟨i, hi⟩ := hxrange
              refine ⟨i, ⟨?_, ?_⟩, hi⟩
              · exact emb.le_iff_le.mp (by rw [hi]; exact hpx)
              · exact emb.le_iff_le.mp (by rw [hi]; exact hxq)
            · rintro ⟨i, ⟨hsi, hit⟩, rfl⟩
              exact ⟨emb_mem i, emb.monotone hsi, emb.monotone hit⟩
          rw [hEq, Finset.card_image_of_injOn
            (fun a _ b _ hab => emb.injective hab)]
          rw [Fin.card_Icc]
          have hst' : (s : ℕ) < (t : ℕ) := hst
          omega
        -- Deleted positions in `[p, q]` inject into retained
        -- positions in `(p, q]` via `d ↦ d + 1`: at most `t - s`.
        have hDcard : (D ∩ Finset.Icc p q).card
            ≤ (t : ℕ) - (s : ℕ) := by
          have hmaps : ∀ d ∈ D ∩ Finset.Icc p q,
              d + 1 ∈ (R ∩ Finset.Icc p q) \ {p} := by
            intro d hd
            simp only [Finset.mem_inter, Finset.mem_Icc] at hd
            obtain ⟨hdD, hpd, hdq⟩ := hd
            obtain ⟨hdH, hd0⟩ := (memD d).mp hdD
            have hdq' : d < q := by
              rcases lt_or_eq_of_le hdq with h | h
              · exact h
              · exfalso
                apply emb_ne t
                rw [← hq, ← h]; exact hd0
            have hd1H : d + 1 < H := lt_of_le_of_lt hdq' hqH
            have hd1R : d + 1 ∈ R :=
              (memR _).mpr ⟨hd1H, succ_retained d hdH hd0 hd1H⟩
            simp only [Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨Finset.mem_inter.mpr
              ⟨hd1R, Finset.mem_Icc.mpr ⟨by omega, hdq'⟩⟩, by omega⟩
          have hcard := Finset.card_le_card_of_injOn
            (fun d => d + 1) hmaps
            (fun a _ b _ hab => Nat.add_right_cancel hab)
          have hp_mem : p ∈ R ∩ Finset.Icc p q :=
            Finset.mem_inter.mpr
              ⟨emb_mem s, Finset.mem_Icc.mpr ⟨le_rfl, hpq.le⟩⟩
          rw [Finset.card_sdiff,
            Finset.singleton_inter_of_mem hp_mem,
            Finset.card_singleton, hRcard] at hcard
          omega
        -- Partition `[p, q]` into retained and deleted positions.
        have hpart : (R ∩ Finset.Icc p q).card
            + (D ∩ Finset.Icc p q).card = q - p + 1 := by
          have hEqR : R ∩ Finset.Icc p q
              = (Finset.Icc p q).filter (fun x => w' x ≠ 0) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_filter,
              Finset.mem_Icc]
            constructor
            · rintro ⟨hxR, hIcc⟩
              exact ⟨hIcc, (memR x).mp hxR |>.2⟩
            · rintro ⟨hIcc, hxne⟩
              exact ⟨(memR x).mpr
                ⟨lt_of_le_of_lt hIcc.2 hqH, hxne⟩, hIcc⟩
          have hEqD : D ∩ Finset.Icc p q
              = (Finset.Icc p q).filter (fun x => ¬ w' x ≠ 0) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_filter,
              Finset.mem_Icc, not_not]
            constructor
            · rintro ⟨hxD, hIcc⟩
              exact ⟨hIcc, (memD x).mp hxD |>.2⟩
            · rintro ⟨hIcc, hx0⟩
              exact ⟨(memD x).mpr
                ⟨lt_of_le_of_lt hIcc.2 hqH, hx0⟩, hIcc⟩
          rw [hEqR, hEqD,
            Finset.card_filter_add_card_filter_not,
            Nat.card_Icc]
          omega
        omega
      -- The compressed word is legal for `B_m`: gaps at least
      -- halve, and `⌈(2^{j+1}+1)/2⌉ = 2^j + 1`.
      have hu_legal : Legal m r u := by
        intro s t hst hst_eq
        have hpq : emb s < emb t := emb.strictMono hst
        have htask : w' (emb s) = w' (emb t) := by
          rw [← succ_u s, ← succ_u t, hst_eq]
        have hgap := hw ⟨emb s, emb_lt s⟩ ⟨emb t, emb_lt t⟩
          (by exact_mod_cast hpq)
          (by rw [← hw'_apply, ← hw'_apply]; exact htask)
        rw [← hw'_apply] at hgap
        have hfreq : ((w' (emb s) : Fin (m + 1)) : ℕ)
            = (u s : ℕ) + 1 := by
          rw [← succ_u s]; rfl
        rw [hfreq] at hgap
        have hpow : (2 : ℕ) ^ ((u s : ℕ) + 1) = 2 * 2 ^ (u s : ℕ) := by
          rw [pow_succ']
        have hgap2 := gap_le s t hst
        simp only [freq] at hgap ⊢
        omega
      -- Length count: deleted positions are non-adjacent, so
      -- `|D| ≤ r + 1` and `H ≤ 2r + 1`.
      have hD_le : D.card ≤ r + 1 := by
        set D' := D.filter (fun d => d + 1 < H) with hD'
        have hmaps : ∀ d ∈ D', d + 1 ∈ R := by
          intro d hd
          simp only [hD', Finset.mem_filter] at hd
          obtain ⟨hdH, hd0⟩ := (memD d).mp hd.1
          exact (memR _).mpr
            ⟨hd.2, succ_retained d hdH hd0 hd.2⟩
        have hcard' : D'.card ≤ r :=
          Finset.card_le_card_of_injOn (fun d => d + 1) hmaps
            (fun a _ b _ hab => Nat.add_right_cancel hab)
        have hsub : D ⊆ insert (H - 1) D' := by
          intro d hd
          obtain ⟨hdH, -⟩ := (memD d).mp hd
          by_cases h : d + 1 < H
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hd, h⟩)
          · have : d = H - 1 := by omega
            rw [this]; exact Finset.mem_insert_self _ _
        calc D.card ≤ (insert (H - 1) D').card :=
              Finset.card_le_card hsub
          _ ≤ D'.card + 1 := Finset.card_insert_le _ _
          _ ≤ r + 1 := by omega
      have hH_eq : H = R.card + D.card := by
        have hD_eq : D = (Finset.range H).filter
            (fun p => ¬ w' p ≠ 0) := by
          ext x; simp [hD]
        have h : R.card + D.card = H := by
          rw [hR, hD_eq, Finset.card_filter_add_card_filter_not,
            Finset.card_range]
        omega
      have hr_le : r ≤ 2 ^ m - 1 := (ih r).mp ⟨u, hu_legal⟩
      have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by
        rw [pow_succ']
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    · -- Lower bound: interleave a maximum `B_m` word with the
      -- frequency-2 task, then take a prefix.
      intro hH
      obtain ⟨u, hu⟩ := (ih (2 ^ m - 1)).mpr le_rfl
      have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by
        rw [pow_succ']
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      -- Maximum-length word for `B_{m+1}`: task `0` at even
      -- positions, the `B_m` word (shifted up) at odd positions.
      set W : Fin (2 ^ (m + 1) - 1) → Fin (m + 1) := fun p =>
        if h : Even (p : ℕ) then 0
        else (u ⟨(p : ℕ) / 2, by
          have hp := p.isLt
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
          omega⟩).succ with hW
      have hW_even : ∀ p : Fin (2 ^ (m + 1) - 1), Even (p : ℕ) →
          W p = 0 := fun p hp => dite_eq_left hp
      have hW_odd : ∀ p : Fin (2 ^ (m + 1) - 1), ¬ Even (p : ℕ) →
          ∃ j : Fin (2 ^ m - 1), W p = (u j).succ ∧ (j : ℕ) = p / 2 := by
        intro p hp
        rw [hW]
        simp only [dite_eq_right hp]
        exact ⟨_, rfl, rfl⟩
      have hW_legal : Legal (m + 1) (2 ^ (m + 1) - 1) W := by
        intro p q hpq heq
        by_cases hp : Even (p : ℕ) <;> by_cases hq : Even (q : ℕ)
        · rw [hW_even p hp] at heq ⊢
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b, hb⟩ := hq
          simp only [freq, Fin.val_zero, pow_zero]
          omega
        · obtain ⟨j, hj, -⟩ := hW_odd q hq
          rw [hW_even p hp, hj] at heq
          exact absurd heq.symm (Fin.succ_ne_zero _)
        · obtain ⟨j, hj, -⟩ := hW_odd p hp
          rw [hj, hW_even q hq] at heq
          exact absurd heq (Fin.succ_ne_zero _)
        · obtain ⟨j, hj, hj2⟩ := hW_odd p hp
          obtain ⟨k, hk, hk2⟩ := hW_odd q hq
          rw [hj, hk] at heq
          have hujk : u j = u k := Fin.succ_inj.mp heq
          obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hp
          obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hq
          have hjk : j < k := by
            rw [Fin.lt_def, hj2, hk2]; omega
          have hgap := hu j k hjk hujk
          rw [hj]
          have hfreq : (((u j).succ : Fin (m + 1)) : ℕ)
              = (u j : ℕ) + 1 := rfl
          rw [hfreq]
          have hpow2 : (2 : ℕ) ^ ((u j : ℕ) + 1)
              = 2 * 2 ^ (u j : ℕ) := by
            rw [pow_succ']
          simp only [freq] at hgap ⊢
          omega
      -- Restrict to length `H`.
      refine ⟨fun p => W ⟨p, lt_of_lt_of_le p.isLt hH⟩, ?_⟩
      intro p q hpq heq
      exact hW_legal ⟨p, lt_of_lt_of_le p.isLt hH⟩
        ⟨q, lt_of_lt_of_le q.isLt hH⟩ (by exact_mod_cast hpq) heq

/-- The maximum legal word length for `B_m` is exactly
`2^m - 1`: the bound is attained, and no longer legal word
exists. -/
theorem max_length (m : ℕ) :
    (∃ w : Fin (2 ^ m - 1) → Fin m, Legal m (2 ^ m - 1) w)
    ∧ ∀ H, (∃ w : Fin H → Fin m, Legal m H w) → H ≤ 2 ^ m - 1 :=
  ⟨(exists_legal_iff m _).mpr le_rfl,
   fun H h => (exists_legal_iff m H).mp h⟩

end Pinwheel
