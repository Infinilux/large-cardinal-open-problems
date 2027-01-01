module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Filter Finset Set
open scoped Topology Pointwise

namespace Bienvenu
/-- 半开整数区间内 $E$ 的截段。 -/
noncomputable def bsi_cut (E : Set ℤ) (a b : ℤ) : Finset ℤ := by
  classical exact (Finset.Ico a b).filter (· ∈ E)

@[simp] theorem bsi_mem {E : Set ℤ} {a b x : ℤ} :
    x ∈ bsi_cut E a b ↔ a ≤ x ∧ x < b ∧ x ∈ E := by
  classical simp [bsi_cut, and_assoc]

/-- 各平移区间上的密度一致趋于零。 -/
def bsi_null (E : Set ℤ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∀ a : ℤ, ((bsi_cut E a (a + H)).card : ℝ) ≤ δ * H

noncomputable def bsi_rel (E A : Set ℤ) (N : ℕ) : ℝ :=
  ((bsi_cut A 1 (N + 1)).card : ℝ) / (bsi_cut E 1 (N + 1)).card

private noncomputable def bsi_corr (E : Set ℤ) (N : ℕ) (d : ℤ) : ℝ := by
  classical
  let S := bsi_cut E 1 (N + 1)
  exact ((S.filter fun x => x - d ∈ E).card : ℝ) / S.card

private theorem bsi_subseq (E : Set ℤ) :
    ∃ (c : ℤ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ d, Tendsto (fun n => bsi_corr E (φ n) d) atTop (𝓝 (c d)) := by
  classical
  have h : ∀ N, bsi_corr E N ∈ {f : ℤ → ℝ | ∀ d, f d ∈ Set.Icc (0 : ℝ) 1} := by
    intro N d; unfold bsi_corr
    exact ⟨by positivity, div_le_one_of_le₀
      (by exact_mod_cast card_filter_le _ _) (by positivity)⟩
  obtain ⟨c, _, φ, hφ, h⟩ :=
    (isCompact_pi_infinite (s := fun _ : ℤ => Set.Icc (0 : ℝ) 1) fun _ => isCompact_Icc).tendsto_subseq h
  exact ⟨c, φ, hφ, tendsto_pi_nhds.mp h⟩

/-- 交换求和；对每个 $x$，平移量 $d$ 与 $x-d$ 双射。 -/
private theorem bsi_mean {E : Set ℤ} (N : ℕ) (b : ℤ) (H : ℕ) {K : ℝ}
    (h : ∀ a, ((bsi_cut E a (a + H)).card : ℝ) ≤ K) :
    ∑ d ∈ Finset.Ico b (b + H), bsi_corr E N d ≤ K := by
  classical
  let S := bsi_cut E 1 (N + 1)
  change (∑ d ∈ Finset.Ico b (b + H),
    ((S.filter fun x => x - d ∈ E).card : ℝ) / S.card) ≤ K
  rw [← sum_div]
  by_cases hS : S.card = 0
  · simpa [hS] using (show 0 ≤ K from (by positivity : (0 : ℝ) ≤ _).trans (h 0))
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hS)).2
  simp_rw [← sum_boole (R := ℝ)]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ S, ((bsi_cut E (x - b - H + 1) (x - b + 1)).card : ℝ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_boole]
      have hcard : ((Finset.Ico b (b + H)).filter (fun d => x - d ∈ E)).card =
          (bsi_cut E (x - b - H + 1) (x - b + 1)).card := by
        refine card_bij' (fun d _ => x - d) (fun y _ => x - y) ?_ ?_
          (by intros; omega) (by intros; omega)
        · intro d hd; rw [mem_filter, Finset.mem_Ico] at hd
          exact bsi_mem.mpr ⟨by omega, by omega, hd.2⟩
        · intro y hy; obtain ⟨hl, hr, hy⟩ := bsi_mem.mp hy
          exact mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simpa using hy⟩
      exact_mod_cast hcard
    _ ≤ ∑ x ∈ S, K := sum_le_sum fun x _ => by
      simpa only [show x - b - H + 1 + H = x - b + 1 by ring] using h (x - b - H + 1)
    _ = _ := by simp [mul_comm]

/-- 把长区间切成等长块。若每块相关和都大，便违背一致密度界。 -/
private theorem bsi_small {E : Set ℤ} (hE : bsi_null E)
    {c : ℤ → ℝ} {φ : ℕ → ℕ}
    (hc : ∀ d, Tendsto (fun n => bsi_corr E (φ n) d) atTop (𝓝 (c d)))
    (M : ℤ) {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℤ, M < b ∧ ∑ d ∈ Finset.Ico b (b + k), c d < η := by
  let δ := η / (2 * (k : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE δ (by dsimp [δ]; positivity))
  let m := N + 1
  have hH : N ≤ k * m := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hk)
  have hsum : ∑ d ∈ Finset.Ico (M + 1) (M + 1 + ((k * m : ℕ) : ℤ)), c d ≤
      δ * ((k * m : ℕ) : ℝ) := le_of_tendsto
    (tendsto_finsetSum _ fun d _ => hc d) (Eventually.of_forall fun n =>
      bsi_mean (φ n) (M + 1) (k * m) (hN _ hH))
  by_contra! h
  have aux (t : ℕ) : (t : ℝ) * η ≤
      ∑ d ∈ Finset.Ico (M + 1) (M + 1 + (k : ℤ) * t), c d := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht : (0 : ℤ) ≤ (k : ℤ) * t := by positivity
      have h₁ := h (M + 1 + (k : ℤ) * t) (by omega)
      push_cast
      rw [mul_add, mul_one, ← add_assoc,
        ← Finset.Ico_union_Ico_eq_Ico (by omega : M + 1 ≤ M + 1 + (k : ℤ) * t)
          (by omega : M + 1 + (k : ℤ) * t ≤ M + 1 + (k : ℤ) * t + k),
        sum_union (by rw [Finset.disjoint_left]; simp only [Finset.mem_Ico]; omega)]
      linarith
  push_cast at hsum
  have h := (aux m).trans hsum
  have hδ : δ * (k : ℝ) = η / 2 := by dsimp [δ]; field_simp
  rw [← mul_assoc, hδ] at h
  have : (0 : ℝ) < (m : ℝ) * η := mul_pos (by exact_mod_cast Nat.succ_pos N) hη
  nlinarith

/-- 厚集：包含任意有限长度的整数区间。 -/
def bsi_thick (R : Set ℤ) : Prop :=
  ∀ k : ℕ, ∃ b : ℤ, Set.Ico b (b + k) ⊆ R

/-- Q7.5–7.6 的主定理。正整数用其在 整数集 中的像表示。 -/
theorem bsi_obstruction {E : Set ℤ} (h₀ : E ⊆ Set.Ioi 0) (h₁ : E.Infinite)
    (hE : bsi_null E) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ E, ∃ R ⊆ Set.Ioi 0, bsi_thick R ∧
      1 - ε < limsup (bsi_rel E A) atTop ∧
      ∀ x ∈ A, ∀ y ∈ E, x - y ∉ R := by
  classical
  obtain ⟨c, φ, hφ, hc⟩ := bsi_subseq E
  obtain ⟨z, hz⟩ := h₁.nonempty
  have hz₀ : 0 < z := h₀ hz
  -- 第 k 步损失上界为 ε/4 · (1 − 2⁻ᵏ)，新增平移在前一截点右侧。
  let B (k : ℕ) := ε / 4 * (1 - (1 / 2 : ℝ) ^ k)
  let T (k : ℕ) := {s : ℕ × Finset ℤ //
    (∑ d ∈ s.2, c d) ≤ B k ∧ ∀ d ∈ s.2, d ≤ (s.1 : ℤ)}
  have hstep (k : ℕ) (s : T k) : ∃ (t : T (k + 1)) (b : ℤ),
      s.val.1 < t.val.1 ∧ (s.val.1 : ℤ) < b ∧
      t.val.2 = s.val.2 ∪ Finset.Ico b (b + ((k + 1 : ℕ) : ℤ)) ∧
      0 < (bsi_cut E 1 (t.val.1 + 1)).card ∧
      ∑ d ∈ t.val.2, bsi_corr E t.val.1 d < ε / 2 := by
    have hbgt : 0 < ε / 4 * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    obtain ⟨b, hb, hB⟩ := bsi_small hE hc (s.val.1 : ℤ) (Nat.succ_pos k) hbgt
    let C := Finset.Ico b (b + ((k + 1 : ℕ) : ℤ))
    let D := s.val.2 ∪ C
    have hd : Disjoint s.val.2 C := Finset.disjoint_left.mpr fun d hd hC =>
      (hb.trans_le (Finset.mem_Ico.mp hC).1).not_ge (s.property.2 d hd)
    have hD : ∑ d ∈ D, c d ≤ B (k + 1) := by
      rw [show D = s.val.2 ∪ C from rfl, sum_union hd]
      have h := s.property.1
      dsimp [B] at h ⊢
      change ∑ d ∈ C, c d < _ at hB
      rw [pow_succ] at hB ⊢; linarith
    have hD' : ∑ d ∈ D, c d < ε / 2 :=
      hD.trans_lt (by dsimp [B]; nlinarith [show (0 : ℝ) ≤ ε / 4 * (1 / 2) ^ (k+1) by positivity])
    have ht : Tendsto (fun i => ∑ d ∈ D, bsi_corr E (φ i) d) atTop
        (𝓝 (∑ d ∈ D, c d)) := tendsto_finsetSum D fun d _ => hc d
    have hm := hφ.tendsto_atTop
    obtain ⟨i, hzi, hbi, hsi, hlim⟩ := ((hm.eventually_ge_atTop z.toNat).and
      ((hm.eventually_ge_atTop (b.toNat + k + 1)).and
        ((hm.eventually_ge_atTop (s.val.1 + 1)).and (ht.eventually_lt_const hD')))).exists
    have hz' : z ∈ bsi_cut E 1 (φ i + 1) := bsi_mem.mpr ⟨by omega, by omega, hz⟩
    refine ⟨⟨(φ i, D), hD, ?_⟩, b, Nat.lt_of_succ_le hsi, hb, rfl, card_pos.mpr ⟨z, hz'⟩, hlim⟩
    intro d h
    rcases Finset.mem_union.mp h with h | h
    · have := s.property.2 d h; omega
    · have := (Finset.mem_Ico.mp h).2; omega
  choose t b hlt hb hD he hc' using hstep
  let f : (k : ℕ) → T k := fun k => Nat.rec ⟨(0, ∅), by simp [B], by simp⟩
    (fun k s => t k s) k
  let M (k : ℕ) := (f k).val.1
  let D (k : ℕ) := (f k).val.2
  have hM : StrictMono M := strictMono_nat_of_lt_succ fun k => hlt k (f k)
  let C (k : ℕ) := Finset.Ico (b k (f k)) (b k (f k) + (k+1 : ℕ))
  have hD' (k : ℕ) : D (k+1) = D k ∪ C k := hD k (f k)
  have hmono : Monotone D := monotone_nat_of_le_succ fun k => by rw [hD']; exact subset_union_left
  have hC (k : ℕ) (d : ℤ) (hd : d ∈ C k) : (M k : ℤ) < d :=
    (hb k (f k)).trans_le (Finset.mem_Ico.mp hd).1
  let R : Set ℤ := {d | ∃ k, d ∈ C k}
  let A : Set ℤ := {x | x ∈ E ∧ ∀ d ∈ R, x - d ∉ E}
  have hA : A ⊆ E := fun _ hx => hx.1
  refine ⟨A, hA, R, fun d ⟨k, hd⟩ => (Int.natCast_nonneg (M k)).trans_lt (hC k d hd), ?_, ?_, ?_⟩
  · exact fun k => ⟨b k (f k), fun d hd =>
      ⟨k, Finset.mem_Ico.mpr ⟨hd.1, lt_of_lt_of_le hd.2 (by omega)⟩⟩⟩
  · -- 将在截点以前删去的点，按导致删除的有限平移作并集估计。
    have hkeep (k : ℕ) : 1 - ε / 2 ≤ bsi_rel E A (M (k+1)) := by
      let S := bsi_cut E 1 (M (k+1) + 1)
      let U := bsi_cut A 1 (M (k+1) + 1)
      have hSU : S.filter (· ∈ A) = U := Finset.ext fun x => by
        simp only [S, U, mem_filter, bsi_mem]
        exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, hA h.2.2⟩, h.2.2⟩⟩
      have hbad : (S.filter (· ∉ A)).card ≤
          ∑ d ∈ D (k+1), (S.filter fun x => x - d ∈ E).card := by
        refine (card_le_card (t := (D (k+1)).biUnion (fun d => S.filter (fun x => x - d ∈ E))) ?_).trans card_biUnion_le
        intro x hx
        simp only [mem_filter] at hx
        have h := bsi_mem.mp hx.1
        obtain ⟨d, ⟨n, hd⟩, hy⟩ : ∃ d ∈ R, x - d ∈ E := by
          by_contra! h'; exact hx.2 (show x ∈ A from ⟨h.2.2, h'⟩)
        have hd' : d ∈ D (k+1) := by
          by_cases hkn : n ≤ k
          · exact hmono (Nat.succ_le_succ hkn) (by rw [hD']; exact Finset.mem_union_right _ hd)
          · have hMn := hM.monotone (show k+1 ≤ n by omega)
            have hd₀ := hC n d hd
            have : 0 < x - d := h₀ hy
            omega
        exact mem_biUnion.mpr ⟨d, hd', mem_filter.mpr ⟨hx.1, hy⟩⟩
      have hcard : (U.card : ℝ) + (S.filter (· ∉ A)).card = S.card := by
        rw [← hSU]; exact_mod_cast card_filter_add_card_filter_not (s := S) (· ∈ A)
      have hs : (0 : ℝ) < S.card := by exact_mod_cast he k (f k)
      have hbound := hc' k (f k)
      change (∑ d ∈ D (k+1), ((S.filter fun x => x - d ∈ E).card : ℝ) / S.card) < ε/2 at hbound
      rw [← sum_div, div_lt_iff₀ hs] at hbound
      change 1 - ε / 2 ≤ (U.card : ℝ) / S.card
      apply (le_div_iff₀ hs).2
      have hb' : ((S.filter (· ∉ A)).card : ℝ) ≤
          ∑ d ∈ D (k+1), ((S.filter fun x => x - d ∈ E).card : ℝ) := by exact_mod_cast hbad
      nlinarith
    refine (by linarith : 1 - ε < 1 - ε/2).trans_le ?_
    apply le_limsup_of_frequently_le ?_ ?_
    · rw [frequently_atTop]
      exact fun N => ⟨M (N+1), (hM.id_le N).trans (hM.monotone (Nat.le_succ N)), hkeep N⟩
    · refine ⟨1, eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast Finset.card_le_card (show bsi_cut A 1 (n+1) ⊆ bsi_cut E 1 (n+1) from
        fun x hx => let ⟨ha, hb, hc⟩ := bsi_mem.mp hx; bsi_mem.mpr ⟨ha, hb, hA hc⟩)
  · exact fun x hx y hy hd => hx.2 (x-y) hd (by simpa using hy)

/-- 有限平移覆盖整数，等价于有界空档。 -/
def bsi_syndetic (S : Set ℤ) : Prop :=
  ∃ F : Finset ℤ, ∀ z : ℤ, ∃ a ∈ F, z - a ∈ S

/-- 相对于 $E$ 的回归性。 -/
def bsi_intersective (R E : Set ℤ) : Prop :=
  ∀ A ⊆ E, 0 < limsup (bsi_rel E A) atTop → (R ∩ (A - A)).Nonempty

private theorem bsi_span (F : Finset ℤ) :
    ∃ H : ℕ, ∀ a ∈ F, -(H : ℤ) ≤ a ∧ a ≤ H := by
  refine ⟨∑ a ∈ F, a.natAbs, fun a ha => ?_⟩
  have h := single_le_sum (f := Int.natAbs) (fun b _ => Nat.zero_le b.natAbs) ha
  omega

private theorem bsi_meets {R S : Set ℤ} (hR : bsi_thick R) (hS : bsi_syndetic S) :
    (R ∩ S).Nonempty := by
  obtain ⟨F, hF⟩ := hS
  obtain ⟨H, hH⟩ := bsi_span F
  obtain ⟨b, hb⟩ := hR (2*H+1)
  obtain ⟨a, ha, hs⟩ := hF (b+H)
  obtain ⟨hl, hr⟩ := hH a ha
  exact ⟨_, hb ⟨by omega, by omega⟩, hs⟩

/-- 正上密度集合的差集有界空档：互不相交的平移族有统一的大小上界。 -/
private theorem bsi_diff_syndetic {S : Set ℤ}
    (hs : 0 < limsup (bsi_rel (Set.Ioi 0) S) atTop) : bsi_syndetic (S - S) := by
  classical
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hs
  have hsub : ∃ᶠ N in atTop, δ < bsi_rel (Set.Ioi 0) S N :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le _ (.of_forall
      fun n => show 0 ≤ bsi_rel _ S n from by unfold bsi_rel; positivity)) hδ'
  let P (F : Finset ℤ) := (F : Set ℤ).Pairwise fun a b => ∀ x ∈ S, ∀ y ∈ S, a+x ≠ b+y
  obtain ⟨m, hm⟩ := exists_nat_gt (2/δ)
  have hm' : (2 : ℝ) < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  have hbound (F : Finset ℤ) (hF : P F) : F.card ≤ m := by
    obtain ⟨H, hH⟩ := bsi_span F
    obtain ⟨N, hN, hd⟩ := frequently_atTop.mp hsub (2*H+1)
    have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    let X := bsi_cut S 1 (N+1)
    have hlen : (bsi_cut (Set.Ioi 0) 1 (N+1)).card = N := by
      rw [show bsi_cut (Set.Ioi 0) 1 (N+1) = Finset.Ico 1 ((N : ℤ)+1) from
        Finset.ext fun x => by simp only [bsi_mem, Finset.mem_Ico, Set.mem_Ioi]; omega,
        Int.card_Ico]
      omega
    have hc : δ * (N : ℝ) < X.card := by
      unfold bsi_rel at hd
      rw [hlen] at hd
      exact (lt_div_iff₀ hN₀).mp hd
    let I := Finset.Ico (1 - (H : ℤ)) ((N : ℤ) + 1 + H)
    have hp : F.card * X.card ≤ N + 2*H := by
      have hi : (F ×ˢ X).card ≤ I.card := Finset.card_le_card_of_injOn (fun q => q.1 + q.2)
        (by intro p hp; obtain ⟨ha, hx⟩ := Finset.mem_product.mp hp
            obtain ⟨h₁,h₂⟩ := hH p.1 ha
            have ⟨h₃,h₄,_⟩ := bsi_mem.mp hx
            show p.1 + p.2 ∈ I
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (by intro p hp q hq h
            obtain ⟨ha,hx⟩ := Finset.mem_product.mp hp
            obtain ⟨hb,hy⟩ := Finset.mem_product.mp hq
            by_cases hh : p.1 = q.1
            · have h' : p.1 + p.2 = q.1 + q.2 := h
              exact Prod.ext hh (by omega)
            · exact (hF ha hb hh _ (bsi_mem.mp hx).2.2 _ (bsi_mem.mp hy).2.2 h).elim)
      rw [Finset.card_product, show I.card = N+2*H by dsimp [I]; rw [Int.card_Ico]; omega] at hi
      exact hi
    by_contra! hh
    have hx : 2 < (F.card : ℝ) * δ :=
      hm'.trans (mul_lt_mul_of_pos_right (by exact_mod_cast hh) hδ)
    have ht := mul_lt_mul_of_pos_right hx hN₀
    have hu := mul_le_mul_of_nonneg_left hc.le (show 0 ≤ (F.card : ℝ) by positivity)
    have hv : (F.card : ℝ) * X.card ≤ N + 2*(H : ℝ) := by exact_mod_cast hp
    have hw : (2 : ℝ)*H+1 ≤ N := by exact_mod_cast hN
    linarith only [ht, hu, hv, hw, mul_assoc (F.card : ℝ) δ (N : ℝ)]
  let C (n : ℕ) := ∃ F : Finset ℤ, F.card = n ∧ P F
  obtain ⟨F, hF, hp⟩ := Nat.findGreatest_spec (P := C) (Nat.zero_le m)
    ⟨∅, rfl, by simp [P]⟩
  refine ⟨F, fun z => ?_⟩
  by_contra! hz
  have hzi : z ∉ F := by
    intro hz'
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact hz z hz' (Set.mem_sub.mpr ⟨x,hx,x,hx,by simp⟩)
    · obtain ⟨N, hN⟩ := hsub.exists
      simp [Set.not_nonempty_iff_eq_empty.mp hne, bsi_rel, bsi_cut] at hN
      exact hδ.not_gt hN
  have hn (a : ℤ) (ha : a ∈ F) (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) :
      z+x ≠ a+y := fun h => hz a ha (Set.mem_sub.mpr ⟨y,hy,x,hx,by omega⟩)
  have hP : P (insert z F) := by
    dsimp [P]
    rw [Finset.coe_insert, Set.pairwise_insert_of_notMem hzi]
    exact ⟨hp, fun a ha => ⟨hn a ha, fun x hx y hy h => hn a ha y hy x hx h.symm⟩⟩
  have h := Nat.le_findGreatest (P := C) (hbound _ hP) ⟨insert z F, rfl, hP⟩
  rw [card_insert_of_notMem hzi, hF] at h
  omega

/-- 第 7.5 问的否定与第 7.6 问的肯定，共用同一组见证。 -/
theorem bsi_q75_q76 {E : Set ℤ} (hp : E ⊆ Set.Ioi 0) (hi : E.Infinite) (h₀ : bsi_null E)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ A ⊆ E, ∃ R ⊆ Set.Ioi 0, 1 - ε < limsup (bsi_rel E A) atTop ∧
      ¬ bsi_syndetic (A - A) ∧ bsi_intersective R (Set.Ioi 0) ∧ ¬ bsi_intersective R E := by
  obtain ⟨A,hA,R,hR,ht,hd,hn⟩ := bsi_obstruction hp hi h₀ hε
  have h : ¬(R ∩ (A - A)).Nonempty := by
    rintro ⟨d, hd', hmem⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hmem
    exact hn x hx y (hA hy) hd'
  exact ⟨A,hA,R,hR,hd,fun hs => h (bsi_meets ht hs),
    fun S _ hs => bsi_meets ht (bsi_diff_syndetic hs),
    fun hi => h (hi A hA ((by linarith : 0 < 1 - ε).trans hd))⟩

end Bienvenu
