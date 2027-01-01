module

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.List

/-! # Unger–Yung Q7.2：快速增长词序列的定位
有限定义域用严格递增的自然数列表、以及同长度的字母列表表示。 -/

@[expose] public section
namespace LocatedWords

open Set List

abbrev W (A : Type*) := List A
abbrev Seq (A : Type*) := ℕ → W A
abbrev Loc (A : Type*) := List ℕ × List A

def U_ap {A : Type*} (x y : Loc A) : Loc A := (x.1++y.1,x.2++y.2)

def U_pos (d : ℕ) : List ℕ := d.bitIndices.flatMap fun k => List.range' (2^k-1) (2^k)

def U_loc {A : Type*} (w : W A) : Loc A := (U_pos w.length,w)

def U_sep (d e : ℕ) : Prop := ∀ i ∈ d.bitIndices, ∀ j ∈ e.bitIndices, i+1<j

theorem U_pos_len (d : ℕ) : (U_pos d).length = d := by
  simp [U_pos,List.length_flatMap]

theorem U_bits_append {d e : ℕ} (h : U_sep d e) :
    (d+e).bitIndices = d.bitIndices ++ e.bitIndices := by
  have hs : (d.bitIndices ++ e.bitIndices).SortedLT :=
    List.sortedLT_append.mpr ⟨Nat.bitIndices_sorted,Nat.bitIndices_sorted,fun i hi j hj =>
      (Nat.lt_succ_self i).trans (h i hi j hj)⟩
  have he := Nat.bitIndices_sum_map_two_pow hs
  simpa only [List.map_append,List.sum_append,Nat.sum_map_two_pow_bitIndices] using he

theorem U_loc_append {A : Type*} (u v : W A) (h : U_sep u.length v.length) :
    U_loc (u++v) = U_ap (U_loc u) (U_loc v) := by
  simp [U_loc,U_ap,U_pos,U_bits_append h]

theorem U_pos_cross {d e : ℕ} (h : U_sep d e) :
    ∀ i ∈ U_pos d, ∀ j ∈ U_pos e, i<j := by
  intro i hi j hj
  obtain ⟨a,ha,hia⟩ := List.mem_flatMap.mp hi
  obtain ⟨b,hb,hjb⟩ := List.mem_flatMap.mp hj
  have hab : a+1 ≤ b := (h a ha b hb).le
  have hp : 2^(a+1) ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) hab
  simp only [List.mem_range'_1] at hia hjb
  have hpa : 0 < (2:ℕ)^a := by positivity
  have hpb : 0 < (2:ℕ)^b := by positivity
  rw [pow_succ] at hp
  omega

theorem U_pos_sorted (d : ℕ) : (U_pos d).SortedLT := by
  unfold U_pos
  have aux (l : List ℕ) (hs : l.Pairwise (· < ·)) : (l.flatMap fun k => List.range' (2^k-1) (2^k)).SortedLT := by
    induction l with
    | nil => exact List.Pairwise.nil.sortedLT
    | cons a l ih =>
      rw [List.pairwise_cons] at hs
      rw [List.flatMap_cons,List.sortedLT_append]
      refine ⟨?_,ih hs.2,?_⟩
      · simpa [List.sortedLT_iff_pairwise] using (List.pairwise_lt_range' (s := 2^a-1) (n := 2^a))
      · intro i hi j hj
        obtain ⟨b,hb,hj⟩ := List.mem_flatMap.mp hj
        have hp : 2^(a+1) ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (hs.1 b hb)
        simp only [List.mem_range'_1] at hi hj
        have : 0 < (2:ℕ)^a := by positivity
        rw [pow_succ] at hp
        omega
  exact aux _ Nat.bitIndices_sorted.pairwise

/-- 取连续输入词的连接，长度就是相应的部分和。 -/
def U_block {A : Type*} (w : Seq A) (s n : ℕ) : W A := (List.range' s n).flatMap w

theorem U_block_len {A : Type*} (w : Seq A) (s n : ℕ) :
    (U_block w s n).length = ((List.range' s n).map fun i => (w i).length).sum := by
  simp [U_block,List.length_flatMap]

def U_pref {A : Type*} (w : Seq A) (s n : ℕ) : ℕ := (U_block w s n).length

theorem U_pref_add {A : Type*} (w : Seq A) (s i j : ℕ) (h : i≤j) :
    U_pref w s j = U_pref w s i + (U_block w (s+i) (j-i)).length := by
  have he : List.range' s i ++ List.range' (s+i) (j-i) = List.range' s j := by
    rw [List.range'_append_1,Nat.add_sub_of_le h]
  unfold U_pref U_block
  rw [← he,List.flatMap_append,List.length_append]

/-- 最早重复余数的结束位置不超过 2^K。 -/
theorem U_exists {A : Type*} (w : Seq A) (s K : ℕ) :
    ∃ j, j≤2^K ∧ ∃ i<j, U_pref w s i ≡ U_pref w s j [MOD 2^K] := by
  let f : Fin (2^K+1) → Fin (2^K) := fun i => ⟨U_pref w s i % 2^K,Nat.mod_lt _ (by positivity)⟩
  have hn : ¬ Function.Injective f := fun h => by
    have e := Fintype.card_le_of_injective f h
    simp at e
  obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp hn
  have ht : U_pref w s i ≡ U_pref w s j [MOD 2^K] := congrArg Fin.val he
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨j,Nat.le_of_lt_succ j.isLt,i,h,ht⟩
  · exact ⟨i,Nat.le_of_lt_succ i.isLt,j,h,ht.symm⟩

noncomputable def U_end {A : Type*} (w : Seq A) (s K : ℕ) : ℕ := by
  classical exact Nat.find (U_exists w s K)

noncomputable def U_start {A : Type*} (w : Seq A) (s K : ℕ) : ℕ := by
  classical exact Nat.find (Nat.find_spec (U_exists w s K)).2

theorem U_pick {A : Type*} (w : Seq A) (s K : ℕ) :
    U_start w s K < U_end w s K ∧ U_end w s K ≤ 2^K ∧
      2^K ∣ (U_block w (s+U_start w s K) (U_end w s K-U_start w s K)).length := by
  classical
  have hj := Nat.find_spec (U_exists w s K)
  have hi := Nat.find_spec hj.2
  change U_end w s K ≤ 2^K ∧ _ at hj
  change U_start w s K < U_end w s K ∧ U_pref w s (U_start w s K) ≡ U_pref w s (U_end w s K) [MOD 2^K] at hi
  have ht := U_pref_add w s _ _ hi.1.le
  refine ⟨hi.1,hj.1,?_⟩
  have hmod := (Nat.modEq_iff_dvd' (show U_pref w s (U_start w s K) ≤ U_pref w s (U_end w s K) by rw [ht]; omega)).mp hi.2
  rw [ht,Nat.add_sub_cancel_left] at hmod
  exact hmod

theorem U_first {A : Type*} (w : Seq A) (s K : ℕ) (h : 2^K ∣ (w s).length) :
    U_start w s K = 0 ∧ U_end w s K = 1 := by
  classical
  have h₁ : 1 ≤ (2:ℕ)^K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : U_pref w s 0 ≡ U_pref w s 1 [MOD 2^K] := by
    simp [U_pref,U_block,Nat.ModEq, Nat.mod_eq_zero_of_dvd h]
  have hj : U_end w s K ≤ 1 := Nat.find_min' (U_exists w s K) ⟨h₁,0,by decide,he⟩
  have hi := (U_pick w s K).1
  omega

noncomputable def U_state {A : Type*} (w : Seq A) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := U_state w n
    let d := (U_block w (p.1+U_start w p.1 p.2) (U_end w p.1 p.2-U_start w p.1 p.2)).length
    (p.1+U_end w p.1 p.2,d.log2+2)

noncomputable def U_group {A : Type*} (w : Seq A) (n : ℕ) : W A :=
  let p := U_state w n
  U_block w (p.1+U_start w p.1 p.2) (U_end w p.1 p.2-U_start w p.1 p.2)

def U_nonempty {A : Type*} (w : Seq A) : Prop := ∀ n, w n ≠ []

theorem U_group_nonempty {A : Type*} {w : Seq A} (h : U_nonempty w) (n) :
    U_group w n ≠ [] := by
  unfold U_group U_block
  dsimp
  have hpos : 0 < U_end w (U_state w n).1 (U_state w n).2 -
      U_start w (U_state w n).1 (U_state w n).2 := Nat.sub_pos_of_lt (U_pick w _ _).1
  have he : (U_state w n).1 + U_start w (U_state w n).1 (U_state w n).2 ∈
      List.range' ((U_state w n).1 + U_start w (U_state w n).1 (U_state w n).2)
      (U_end w (U_state w n).1 (U_state w n).2-U_start w (U_state w n).1 (U_state w n).2) := by
    simp [List.mem_range'_1,hpos]
  intro hz
  exact h _ (List.flatMap_eq_nil_iff.mp hz _ he)

theorem U_group_dvd {A : Type*} (w : Seq A) (n) :
    2^(U_state w n).2 ∣ (U_group w n).length := (U_pick w _ _).2.2

theorem U_min_bit {d k i : ℕ} (h : 2^k ∣ d) (hi : i∈d.bitIndices) : k ≤ i := by
  obtain ⟨m,rfl⟩ := h
  rw [Nat.bitIndices_two_pow_mul,List.mem_map] at hi
  obtain ⟨j,_,rfl⟩ := hi
  omega

theorem U_max_bit {d i : ℕ} (hi : i∈d.bitIndices) : i≤d.log2 := by
  have hp : 0 < (2:ℕ)^i := by positivity
  exact (Nat.le_log2 (hp.trans_le (Nat.two_pow_le_of_mem_bitIndices hi)).ne').mpr
    (Nat.two_pow_le_of_mem_bitIndices hi)

theorem U_exp_mono {A : Type*} {w : Seq A} (h : U_nonempty w) :
    Monotone (fun n => (U_state w n).2) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hd := U_group_dvd w n
  have hp : 0 < (U_group w n).length := List.length_pos_iff.mpr (U_group_nonempty h n)
  have hle := Nat.le_of_dvd hp hd
  have hl := (Nat.le_log2 hp.ne').mpr hle
  change (U_state w n).2 ≤ (U_group w n).length.log2+2
  omega

theorem U_group_sep {A : Type*} {w : Seq A} (h : U_nonempty w) {i j : ℕ} (hij : i<j) :
    U_sep (U_group w i).length (U_group w j).length := by
  intro a ha b hb
  have ha' := U_max_bit ha
  have hb' := U_min_bit (U_group_dvd w j) hb
  have hK := U_exp_mono h (Nat.succ_le_of_lt hij)
  change (U_group w i).length.log2+2 ≤ (U_state w j).2 at hK
  omega


/-- 首次重复搜索仅依赖长度为 2^K 的当前前缀。 -/
private theorem U_pick_congr {A : Type*} (w v : Seq A) (s K : ℕ)
    (h : ∀ i<s+2^K, w i = v i) :
    U_end w s K = U_end v s K ∧ U_start w s K = U_start v s K := by
  classical
  have hp (j : ℕ) (hj : j≤2^K) : U_pref w s j = U_pref v s j := by
    unfold U_pref U_block
    have e : (List.range' s j).map w = (List.range' s j).map v :=
      List.map_congr_left fun i hi => h i (by simp [List.mem_range'_1] at hi; omega)
    rw [List.flatMap, List.flatMap,e]
  have he : U_end w s K = U_end v s K := Nat.find_congr' fun {j} => by
    by_cases hj : j≤2^K
    · simp only [hj,true_and]
      exact exists_congr fun i => by
        by_cases hi : i<j
        · simp [hi,hp i (hi.le.trans hj),hp j hj]
        · simp [hi]
    · simp [hj]
  refine ⟨he,?_⟩
  apply Nat.find_congr'
  intro i
  have hj := (U_pick w s K).2.1
  change (i<U_end w s K ∧ U_pref w s i ≡ U_pref w s (U_end w s K) [MOD 2^K]) ↔
    (i<U_end v s K ∧ U_pref v s i ≡ U_pref v s (U_end v s K) [MOD 2^K])
  rw [← he]
  by_cases hi : i<U_end w s K
  · simp [hi,hp i (hi.le.trans hj),hp _ hj]
  · simp [hi]

private theorem U_state_prefix {A : Type*} (w : Seq A) (n) :
    ∃ M, ∀ v : Seq A, (∀ i<M, w i=v i) → U_state w n = U_state v n := by
  induction n with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    let p := U_state w n
    refine ⟨max M (p.1+2^p.2),fun v h => ?_⟩
    have he := hM v (fun i hi => h i (hi.trans_le (le_max_left ..)))
    have hp := U_pick_congr w v p.1 p.2 (fun i hi => h i (hi.trans_le (le_max_right ..)))
    have hb :
        U_block w (p.1+U_start w p.1 p.2) (U_end w p.1 p.2-U_start w p.1 p.2) =
        U_block v (p.1+U_start w p.1 p.2) (U_end w p.1 p.2-U_start w p.1 p.2) := by
      unfold U_block List.flatMap
      congr 1
      apply List.map_congr_left
      intro i hi
      have hq := U_pick w p.1 p.2
      apply h
      simp only [List.mem_range'_1] at hi
      omega
    simp only [U_state,← he]
    change (p.1+U_end w p.1 p.2,_) = (p.1+U_end v p.1 p.2,_)
    rw [← hp.1,← hp.2,hb]

private theorem U_group_prefix {A : Type*} (w : Seq A) (n) :
    ∃ M, ∀ v : Seq A, (∀ i<M, w i=v i) → U_group w n = U_group v n := by
  obtain ⟨M,hM⟩ := U_state_prefix w n
  let p := U_state w n
  refine ⟨max M (p.1+2^p.2),fun v h => ?_⟩
  have he := hM v (fun i hi => h i (hi.trans_le (le_max_left ..)))
  have hp := U_pick_congr w v p.1 p.2 (fun i hi => h i (hi.trans_le (le_max_right ..)))
  simp only [U_group,← he]
  change U_block w (p.1+U_start w p.1 p.2) _ = U_block v (p.1+U_start v p.1 p.2) _
  rw [← hp.1,← hp.2]
  unfold U_block List.flatMap
  congr 1
  apply List.map_congr_left
  intro i hi
  have hq := U_pick w p.1 p.2
  have hq' := U_pick v p.1 p.2
  simp only [List.mem_range'_1] at hi
  apply h
  have hlt : i < p.1+2^p.2 := by
    change _ ∧ i < p.1 + U_start w p.1 p.2 + (U_end w p.1 p.2-U_start w p.1 p.2) at hi
    have hp1 := hp.1
    have hp2 := hp.2
    omega
  exact hlt.trans_le (le_max_right ..)

noncomputable def U_F {A : Type*} (w : Seq A) : ℕ → Loc A := fun n => U_loc (U_group w n)

/-- 源和目标均使用离散词空间的积拓扑，这就是有限近似拓扑。 -/
local instance U_word_top (A : Type*) : TopologicalSpace (W A) := ⊥
local instance U_word_disc (A : Type*) : DiscreteTopology (W A) := ⟨rfl⟩
local instance U_loc_top (A : Type*) : TopologicalSpace (Loc A) := ⊥
local instance U_loc_disc (A : Type*) : DiscreteTopology (Loc A) := ⟨rfl⟩
theorem U_continuous {A : Type*} : Continuous (U_F : Seq A → ℕ → Loc A) := by
  apply continuous_pi
  intro n
  apply IsLocallyConstant.continuous
  refine (IsLocallyConstant.iff_exists_open _).mpr fun w => ?_
  obtain ⟨M,hM⟩ := U_group_prefix w n
  exact ⟨PiNat.cylinder w M,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _,
    fun v hv => congrArg U_loc (hM v fun i hi => (PiNat.mem_cylinder_iff.mp hv i hi).symm).symm⟩

def U_gap {A : Type*} (w : Seq A) := ∀ i j, i<j → U_sep (w i).length (w j).length

theorem U_identity {A : Type*} {w : Seq A} (hn : U_nonempty w) (hg : U_gap w) :
    U_group w = w := by
  have hd (n) : 2^(if n=0 then 0 else (w (n-1)).length.log2+2) ∣ (w n).length := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      have hd : 2^((w n).length.log2+2) ∣ ((w (n+1)).length.bitIndices.map (fun i => 2^i)).sum := by
        apply List.dvd_sum
        intro z hz
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        have hm := hg n (n+1) (Nat.lt_succ_self n)
          ((w n).length.log2) (Nat.mem_bitIndices.mpr (Nat.testBit_log2 (List.length_pos_iff.mpr (hn n)).ne'))
          i hi
        exact pow_dvd_pow _ (by omega)
      simpa only [Nat.sum_map_two_pow_bitIndices] using hd
  have hs (n) : U_state w n = (n, if n=0 then 0 else (w (n-1)).length.log2+2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := U_first w n _ (hd n)
      simp [U_state,ih,h.1,h.2,U_block]
  funext n
  have h := U_first w n _ (hd n)
  simp [U_group,hs,h.1,h.2,U_block]

def U_rapid {A : Type*} (w : Seq A) : Prop := ∀ n, U_pref w 0 n < (w n).length

theorem U_rapid_gap {A : Type*} {w : Seq A} (hn : U_nonempty w) (hg : U_gap w) : U_rapid w := by
  intro n
  induction n with
  | zero => exact List.length_pos_iff.mpr (hn 0)
  | succ n ih =>
    have h := hg n (n+1) (Nat.lt_succ_self n)
      ((w n).length.log2) (Nat.mem_bitIndices.mpr (Nat.testBit_log2 (List.length_pos_iff.mpr (hn n)).ne'))
      ((w (n+1)).length.log2) (Nat.mem_bitIndices.mpr (Nat.testBit_log2 (List.length_pos_iff.mpr (hn (n+1))).ne'))
    have hlo : (2:ℕ)^((w n).length.log2+2) ≤ (w (n+1)).length :=
      (Nat.pow_le_pow_right (by decide) (show (w n).length.log2+2≤(w (n+1)).length.log2 by omega)).trans
        (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr (Nat.testBit_log2 (List.length_pos_iff.mpr (hn (n+1))).ne')))
    have hup := Nat.lt_log2_self (n := (w n).length)
    rw [U_pref_add w 0 n (n+1) (Nat.le_succ _)]
    simp [U_block] at *
    rw [pow_succ] at hlo
    omega

/-- 每个 regroup 输出对应一段非空、相继的原词下标。 -/
noncomputable def U_I {A : Type*} (w : Seq A) (n : ℕ) :=
  let p := U_state w n
  List.range' (p.1+U_start w p.1 p.2) (U_end w p.1 p.2-U_start w p.1 p.2)

theorem U_I_nonempty {A : Type*} (w : Seq A) (n) : U_I w n ≠ [] := by
  have h := (U_pick w (U_state w n).1 (U_state w n).2).1
  simp [U_I]; omega

theorem U_state_ge {A : Type*} (w : Seq A) (n) : n ≤ (U_state w n).1 := by
  induction n with
  | zero => simp [U_state]
  | succ n ih =>
    have h := (U_pick w (U_state w n).1 (U_state w n).2).1
    change n+1 ≤ (U_state w n).1+U_end w _ _
    omega

theorem U_I_ge {A : Type*} (w : Seq A) (n i) (h : i∈U_I w n) : n ≤ i := by
  have he := U_state_ge w n
  simp only [U_I,List.mem_range'_1] at h
  omega

theorem U_I_cross {A : Type*} (w : Seq A) {n m} (h : n<m) {i j}
    (hi : i∈U_I w n) (hj : j∈U_I w m) : i < j := by
  have hm : Monotone (fun k => (U_state w k).1) :=
    monotone_nat_of_le_succ fun k => by change _ ≤ (U_state w k).1 + _; omega
  have he := hm (Nat.succ_le_of_lt h)
  change (U_state w n).1 + U_end w _ _ ≤ (U_state w m).1 at he
  have hn := (U_pick w (U_state w n).1 (U_state w n).2).1
  simp only [U_I,List.mem_range'_1] at hi hj
  omega


/-- none 是变量符号，some a 是字母；合法表达式用有序的 (原词下标,代入字母) 列表。 -/
def U_sub {A : Type*} (w : W (Option A)) (a : A) : W A := w.map fun t => t.getD a

def U_valid {A : Type*} (L : ℕ → Set A) (p : List (ℕ × A)) :=
  p ≠ [] ∧ p.Pairwise (fun a b => a.1 < b.1) ∧ ∀ a ∈ p, a.2 ∈ L a.1

def U_eval {A : Type*} (w : Seq (Option A)) (p : List (ℕ × A)) :=
  p.flatMap fun a => U_sub (w a.1) a.2

def U_span {A : Type*} (L : ℕ → Set A) (w : Seq (Option A)) (u : W A) :=
  ∃ p, U_valid L p ∧ U_eval w p = u

def U_cone {A : Type*} (L : ℕ → Set A) (w : Seq (Option A)) (a : Seq A) :=
  U_rapid a ∧ ∀ I : List ℕ, I ≠ [] → I.SortedLT → U_span L w (I.flatMap a)

def U_locseq {A : Type*} (p : ℕ → Loc A) :=
  (∀ i, (p i).1.SortedLT ∧ (p i).1.length=(p i).2.length ∧ (p i).1≠[]) ∧
  ∀ i j, i<j → ∀ a∈(p i).1, ∀ b∈(p j).1, a<b

def U_lspan {A : Type*} (L : ℕ → Set A) (z : ℕ → Loc (Option A)) (v : Loc A) :=
  ∃ p, U_valid L p ∧
    (p.flatMap (fun a => (z a.1).1),p.flatMap (fun a => U_sub (z a.1).2 a.2)) = v

def U_lcone {A : Type*} (L : ℕ → Set A) (z : ℕ → Loc (Option A)) (p : ℕ → Loc A) :=
  U_locseq p ∧ ∀ I : List ℕ, I≠[] → I.SortedLT →
    U_lspan L z (I.flatMap (fun i => (p i).1),I.flatMap (fun i => (p i).2))

theorem U_loc_valid {A : Type*} {w : Seq A} (hn : U_nonempty w) (hg : U_gap w) :
    U_locseq (U_loc ∘ w) := by
  refine ⟨fun i => ⟨U_pos_sorted _,U_pos_len _,?_⟩,fun i j h => U_pos_cross (hg i j h)⟩
  intro he
  have h := U_pos_len (w i).length
  change U_pos (w i).length = [] at he
  rw [he,List.length_nil] at h
  exact hn i (List.length_eq_zero_iff.mp h.symm)

theorem U_F_valid {A : Type*} (w : Seq A) (h : U_nonempty w) : U_locseq (U_F w) :=
  U_loc_valid (U_group_nonempty h) (fun _ _ hij => U_group_sep h hij)

/-- 任意有限个二进制支集相隔的词，其连接无进位。 -/
private theorem U_flat_bits {A B : Type*} (p : List B) (v : B → W A)
    (h : p.Pairwise (fun a b => U_sep (v a).length (v b).length)) :
    (p.flatMap v).length.bitIndices = p.flatMap fun a => (v a).length.bitIndices := by
  induction p with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    have he := ih h.2
    have hs : U_sep (v a).length (l.flatMap v).length := by
      intro i hi j hj
      rw [he,List.mem_flatMap] at hj
      obtain ⟨b,hb,hj⟩ := hj
      exact h.1 b hb i hi j hj
    rw [List.flatMap_cons,List.length_append,U_bits_append hs,he,List.flatMap_cons]

private theorem U_eval_bits {A : Type*} {w : Seq (Option A)} (hg : U_gap w)
    (p : List (ℕ × A)) (hp : p.Pairwise (fun a b => a.1 < b.1)) :
    (U_eval w p).length.bitIndices = p.flatMap fun a => (w a.1).length.bitIndices := by
  simpa [U_eval,U_sub] using U_flat_bits p (fun a => U_sub (w a.1) a.2)
    (hp.imp fun {a b} hab => by simpa [U_sub] using hg a.1 b.1 hab)

private theorem U_eval_loc {A : Type*} {w : Seq (Option A)} (hg : U_gap w)
    (p : List (ℕ × A)) (hp : p.Pairwise (fun a b => a.1 < b.1)) :
    U_loc (U_eval w p) = (p.flatMap (fun a => U_pos (w a.1).length),U_eval w p) := by
  simp [U_loc,U_pos,U_eval_bits hg p hp,List.flatMap_assoc]

/-- 将 regroup 后的下标及代入字母展开成原序列的下标。 -/
private theorem U_expand {A : Type*} {L : ℕ → Set A} (hL : Monotone L)
    (w : Seq (Option A)) (u : W A) :
    U_span L (U_group w) u → U_span L w u := by
  rintro ⟨p,⟨hp,hps,hpa⟩,he⟩
  let P := p.flatMap fun a => (U_I w a.1).map fun i => (i,a.2)
  have hs : P.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a ha => ?_,hps.imp fun {a b} h => ?_⟩
    · simp [List.pairwise_map,U_I,List.pairwise_lt_range']
    · intro i hi j hj
      obtain ⟨i',hi',rfl⟩ := List.mem_map.mp hi
      obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hj
      exact U_I_cross w h hi' hj'
  have hn : P≠[] := by
    intro h
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hp
    exact U_I_nonempty w a.1 (List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h a ha))
  have hv (b : ℕ × A) (hb : b∈P) : b.2∈L b.1 := by
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact hL (U_I_ge w _ _ hi) (hpa a ha)
  refine ⟨P,⟨hn,hs,hv⟩,?_⟩
  rw [← he]
  simp [P,U_eval,U_sub,U_I,U_group,U_block,List.flatMap_assoc,List.map_flatMap,List.flatMap_map]

/-- regroup 的任意有限连接，仍是源锥中的合法跨度词。
只需展开所有输入下标，不需要对长度表示另外证明唯一性。 -/
private theorem U_group_span {A : Type*} {L : ℕ → Set A}
    {w : Seq (Option A)} {a : Seq A} (h : U_cone L w a)
    (I : List ℕ) (hI : I ≠ []) (hs : I.SortedLT) :
    U_span L w (I.flatMap (U_group a)) := by
  let J := I.flatMap (U_I a)
  have hJ : J ≠ [] := by
    intro e
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil I hI
    exact U_I_nonempty a i (List.flatMap_eq_nil_iff.mp e i hi)
  have hJs : J.SortedLT := by
    apply List.Pairwise.sortedLT
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => ?_,hs.pairwise.imp fun {i j} hij b hb c hc => U_I_cross a hij hb hc⟩
    simp [U_I,List.pairwise_lt_range']
  have e : J.flatMap a = I.flatMap (U_group a) := by
    rw [show J = I.flatMap (U_I a) from rfl,List.flatMap_assoc]
    rfl
  rw [← e]
  exact h.2 J hJ hJs

/-- 精确像的反向包含：regroup 完的任意有限连接已有源跨度表示；
由无进位恒等式，整体定位恰等于各组逐个定位再连接。 -/
theorem U_cone_loc {A : Type*} {L : ℕ → Set A}
    {w : Seq (Option A)} (hg : U_gap w) {a : Seq A} (h : U_cone L w a) :
    U_lcone L (U_loc ∘ w) (U_F a) := by
  have ha : U_nonempty a := fun n e => by
    have hn := h.1 n
    rw [e,List.length_nil] at hn
    omega
  have hs : U_gap (U_group a) := fun _ _ hij => U_group_sep ha hij
  refine ⟨U_F_valid a ha,fun I hI hIs => ?_⟩
  obtain ⟨P,hP,hE⟩ := U_group_span h I hI hIs
  refine ⟨P,hP,?_⟩
  have he := U_eval_loc hg P hP.2.1
  rw [hE] at he
  have hb := U_flat_bits I (U_group a) (hIs.pairwise.imp fun {i j} hij => hs i j hij)
  have hl : U_loc (I.flatMap (U_group a)) =
      (I.flatMap (fun i => (U_F a i).1),I.flatMap (fun i => (U_F a i).2)) := by
    simp only [U_F,U_loc,U_pos,hb,List.flatMap_assoc]
  change (P.flatMap (fun c => U_pos (w c.1).length),U_eval w P) = _
  rw [hE]
  exact he.symm.trans hl

/-- Q7.2 的完整强化：每个变量词锥有相继稀疏化的子锥，
其精确像就是变量定位词锥，抹去位置是右逆。 -/
theorem U_q72_exact {A : Type*} (L : ℕ → Set A) (hL : Monotone L)
    (hA : ∃ n a, a ∈ L n) (X : Seq (Option A))
    (hvar : ∀ n, none ∈ X n) :
    let Y := U_group X
    let Z := U_loc ∘ Y
    U_rapid Y ∧ (∀ n, none ∈ Y n) ∧ U_locseq Z ∧
      (∃ p, U_lcone L Z p) ∧
      (∀ a, U_cone L Y a → U_cone L X a) ∧
      U_F '' {a | U_cone L Y a} = {p | U_lcone L Z p} ∧
      ∀ p, U_lcone L Z p → U_cone L Y (fun n => (p n).2) ∧ U_F (fun n => (p n).2) = p := by
  dsimp only
  have hx : U_nonempty X := fun n h => by simpa [h] using hvar n
  let Y := U_group X
  have hy : U_nonempty Y := U_group_nonempty hx
  have hgy : U_gap Y := fun i j hij => U_group_sep hx hij
  let Z := U_loc ∘ Y
  have hsub : ∀ a, U_cone L Y a → U_cone L X a :=
    fun a h => ⟨h.1,fun I hI hIs => U_expand hL X _ (h.2 I hI hIs)⟩
  refine ⟨U_rapid_gap hy hgy,?_,U_loc_valid hy hgy,?_,hsub,?_⟩
  · intro n
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (U_I_nonempty X n)
    change none∈(U_I X n).flatMap X
    exact List.mem_flatMap.mpr ⟨i,hi,hvar i⟩
  · obtain ⟨n,a,ha⟩ := hA
    let v (i : ℕ) := U_sub (Y (n+i)) a
    have hv : U_nonempty v := fun i h => hy _ (List.map_eq_nil_iff.mp h)
    have hs : U_gap v := fun i j h => by simpa [v,U_sub] using hgy (n+i) (n+j) (by omega)
    refine ⟨U_loc ∘ v,U_loc_valid hv hs,fun I hI hIs => ?_⟩
    let P := I.map fun i => (n+i,a)
    have hps : P.Pairwise (fun a b => a.1 < b.1) :=
      List.pairwise_map.mpr (hIs.pairwise.imp fun {i j} h => by dsimp; omega)
    refine ⟨P,⟨fun h => hI (List.map_eq_nil_iff.mp h),hps,?_⟩,?_⟩
    · intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact hL (Nat.le_add_right _ _) ha
    · simp [P,U_loc,v,U_sub,List.flatMap_map,Y]
  · have hinv : ∀ p, U_lcone L Z p →
          U_cone L Y (fun n => (p n).2) ∧ U_F (fun n => (p n).2) = p := by
      intro p ⟨hpl,hpc⟩
      let b (i : ℕ) := (p i).2
      have hb : U_nonempty b := by
        intro i hi
        obtain ⟨_,he,hn⟩ := hpl.1 i
        exact hn (List.length_eq_zero_iff.mp (by simpa [b,hi] using he))
      have hsingle (i) : ∃ P, U_valid L P ∧
          (P.flatMap fun a => U_pos (Y a.1).length) = (p i).1 ∧ U_eval Y P = b i := by
        obtain ⟨P,hP,hE⟩ := hpc [i] (by simp) (List.Pairwise.nil.cons (by simp)).sortedLT
        exact ⟨P,hP,by simpa [Z,U_loc] using congrArg Prod.fst hE,by simpa [Z,U_loc,U_eval,b] using congrArg Prod.snd hE⟩
      choose P hP hd he using hsingle
      have hcross {i j : ℕ} (hij : i<j) {c d : ℕ × A} (hc : c∈P i) (hd' : d∈P j) : c.1<d.1 := by
        have hNc : U_pos (Y c.1).length ≠ [] := by intro h; exact hy _ (List.length_eq_zero_iff.mp (by simpa [h] using (U_pos_len (Y c.1).length).symm))
        have hNd : U_pos (Y d.1).length ≠ [] := by intro h; exact hy _ (List.length_eq_zero_iff.mp (by simpa [h] using (U_pos_len (Y d.1).length).symm))
        obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hNc
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hNd
        have hai : a∈(p i).1 := hd i ▸ List.mem_flatMap.mpr ⟨c,hc,ha⟩
        have hzj : z∈(p j).1 := hd j ▸ List.mem_flatMap.mpr ⟨d,hd',hz⟩
        by_contra! h
        rcases lt_or_eq_of_le h with h | h
        · exact (not_lt_of_ge (U_pos_cross (hgy _ _ h) z hz a ha).le) (hpl.2 i j hij a hai z hzj)
        · have ha' : a∈(p j).1 := hd j ▸ List.mem_flatMap.mpr ⟨d,hd',h ▸ ha⟩
          exact lt_irrefl _ (hpl.2 i j hij a hai a ha')
      have hgb : U_gap b := by
        intro i j hij a ha d hd'
        rw [← he i,U_eval_bits hgy _ (hP i).2.1,List.mem_flatMap] at ha
        rw [← he j,U_eval_bits hgy _ (hP j).2.1,List.mem_flatMap] at hd'
        obtain ⟨c,hc,hac⟩ := ha
        obtain ⟨e,he,hae⟩ := hd'
        exact hgy c.1 e.1 (hcross hij hc he) a hac d hae
      refine ⟨⟨U_rapid_gap hb hgb,fun I hI hIs => ?_⟩,?_⟩
      · obtain ⟨P',hP',hE⟩ := hpc I hI hIs
        exact ⟨P',hP',congrArg Prod.snd hE⟩
      · funext i
        change U_loc (U_group b i) = p i
        rw [congrFun (U_identity hb hgb) i,← he i,U_eval_loc hgy _ (hP i).2.1]
        exact Prod.ext (hd i) (he i)
    refine ⟨?_,hinv⟩
    ext p
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact U_cone_loc hgy ha
    · intro hp
      exact ⟨fun n => (p n).2,(hinv p hp).1,(hinv p hp).2⟩

/-- 原 Q7.2 的准开结论由稀疏化后的精确锥像推出。 -/
theorem U_q72 {A : Type*} (L : ℕ → Set A) (hL : Monotone L)
    (hA : ∃ n a, a ∈ L n) (X : Seq (Option A))
    (hvar : ∀ n, none ∈ X n) :
    ∃ Z : ℕ → Loc (Option A), U_locseq Z ∧ (∀ n, none ∈ (Z n).2) ∧
      (∃ p, U_lcone L Z p) ∧
      ∀ p, U_lcone L Z p → U_cone L X (fun n => (p n).2) ∧ U_F (fun n => (p n).2) = p := by
  obtain ⟨_,hv,hz,hn,hs,_,hi⟩ := U_q72_exact L hL hA X hvar
  exact ⟨U_loc ∘ U_group X,hz,hv,hn,fun p hp => ⟨hs _ (hi p hp).1,(hi p hp).2⟩⟩

/-- 抹去位置的全局映射连续；限制到上面的目标锥即为连续右逆。 -/
theorem U_erase_continuous {A : Type*} : Continuous (fun p : ℕ → Loc A => fun n => (p n).2) :=
  continuous_pi fun n => (continuous_of_discreteTopology (f := (Prod.snd : Loc A → W A))).comp (continuous_apply n)

end LocatedWords
