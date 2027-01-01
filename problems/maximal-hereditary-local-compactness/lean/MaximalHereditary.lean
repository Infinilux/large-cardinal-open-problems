module

public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Choose

@[expose] public section
open Set Filter
open scoped Topology
namespace Amorocho

abbrev mh_Space := ℕ → Bool
def mh_Her (W : Set (Finset ℕ)) : Prop :=
  ∀ ⦃A B : Finset ℕ⦄, A ⊆ B → B ∈ W → A ∈ W
def mh_bits (H : Finset ℕ) : mh_Space := fun n => decide (n ∈ H)
def mh_pfx (a : mh_Space) (m : ℕ) : Finset ℕ := (Finset.range m).filter fun i => a i = true
def mh_Valid (W : Set (Finset ℕ)) (a : mh_Space) : Prop := ∀ m, mh_pfx a m ∈ W
def mh_Max (W : Set (Finset ℕ)) (a : mh_Space) : Prop :=
  mh_Valid W a ∧ ∀ n, a n = false → ∃ m, insert n (mh_pfx a m) ∉ W

theorem mh_mem_pfx (a : mh_Space) (m n : ℕ) : n ∈ mh_pfx a m ↔ n < m ∧ a n = true := by
  simp [mh_pfx]
theorem mh_pfx_mono (a : mh_Space) : Monotone (mh_pfx a) :=
  fun _ _ h _ hn => (mh_mem_pfx _ _ _).mpr ⟨((mh_mem_pfx _ _ _).mp hn).1.trans_le h,((mh_mem_pfx _ _ _).mp hn).2⟩
theorem mh_pfx_eq (a b : mh_Space) (m : ℕ) (h : ∀ n < m, a n = b n) :
    mh_pfx a m = mh_pfx b m := by
  ext n
  simp only [mh_mem_pfx]
  by_cases hn : n < m
  · simp [hn,h n hn]
  · simp [hn]
theorem mh_fin_bounded (F : Finset ℕ) : ∃ m, F ⊆ Finset.range m :=
  ⟨F.sup id + 1,fun _n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))⟩
theorem mh_fin_valid {W : Set (Finset ℕ)} (hW : mh_Her W) {a : mh_Space} (ha : mh_Valid W a)
    {F : Finset ℕ} (hF : ∀ n ∈ F, a n = true) : F ∈ W := by
  obtain ⟨m,hm⟩ := mh_fin_bounded F
  exact hW (fun n hn => (mh_mem_pfx _ _ _).mpr ⟨Finset.mem_range.mp (hm hn),hF n hn⟩) (ha m)

/-- 原闭遗传家族由其有限成员完全决定。 -/
def mh_CHer (G : Set mh_Space) : Prop :=
  ∀ ⦃a b : mh_Space⦄, (∀ n, a n = true → b n = true) → b ∈ G → a ∈ G
def mh_W (G : Set mh_Space) : Set (Finset ℕ) := {H | mh_bits H ∈ G}
theorem mh_W_her {G : Set mh_Space} (hG : mh_CHer G) : mh_Her (mh_W G) := by
  intro A B hAB hB
  exact hG (by intro n hn; simpa [mh_bits] using hAB (by simpa [mh_bits] using hn)) hB

theorem mh_valid_iff {G : Set mh_Space} (hc : IsClosed G) (hh : mh_CHer G) (a : mh_Space) :
    a ∈ G ↔ mh_Valid (mh_W G) a := by
  constructor
  · intro h m
    exact hh (by intro n hn; exact ((mh_mem_pfx a m n).mp (by simpa [mh_bits] using hn)).2) h
  · intro h
    have ht : Tendsto (fun m => mh_bits (mh_pfx a m)) atTop (𝓝 a) := by
      rw [tendsto_pi_nhds]
      intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with m hm
      cases hn : a n <;> simp [mh_bits,mh_mem_pfx,hm,hn]
    exact hc.mem_of_tendsto ht (Eventually.of_forall h)

/-- 有限允许集按自然数次序贪心扩张，不在闭包中偷偷假定极大元。 -/
noncomputable def mh_grow (W : Set (Finset ℕ)) (H : Finset ℕ) : ℕ → Finset ℕ
  | 0 => H
  | n+1 => by
    classical
    exact if insert n (mh_grow W H n) ∈ W then insert n (mh_grow W H n) else mh_grow W H n

theorem mh_grow_mono (W : Set (Finset ℕ)) (H : Finset ℕ) : Monotone (mh_grow W H) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mh_grow.eq_2]
  split
  · exact Finset.subset_insert _ _
  · exact le_rfl

theorem mh_grow_mem {W : Set (Finset ℕ)} {H : Finset ℕ} (h : H ∈ W) (n : ℕ) :
    mh_grow W H n ∈ W := by
  induction n with
  | zero => exact h
  | succ n ih =>
    unfold mh_grow
    split
    · assumption
    · exact ih

theorem mh_extend {W : Set (Finset ℕ)} (hW : mh_Her W) {H : Finset ℕ} (hH : H ∈ W) :
    ∃ a, mh_Max W a ∧ ∀ i ∈ H, a i = true := by
  classical
  let a : mh_Space := fun i => decide (∃ n, i ∈ mh_grow W H n)
  have ha (i : ℕ) : a i = true ↔ ∃ n, i ∈ mh_grow W H n := by simp [a]
  have hstage (n : ℕ) : ∀ i ∈ mh_grow W H n, a i = true := fun i hi => (ha i).mpr ⟨n,hi⟩
  have hv : mh_Valid W a := by
    intro m
    let F := mh_pfx a m
    have he (i : F) : ∃ n, i.val ∈ mh_grow W H n := (ha i.val).mp ((mh_mem_pfx a m i.val).mp i.property).2
    choose q hq using he
    let N := F.attach.sup q
    refine hW ?_ (mh_grow_mem hH N)
    intro i hi
    let j : F := ⟨i,hi⟩
    exact mh_grow_mono W H (Finset.le_sup (f := q) (Finset.mem_attach F j)) (hq j)
  refine ⟨a,⟨hv,?_⟩,hstage 0⟩
  intro i hi
  have hh : insert i (mh_grow W H i) ∉ W := by
    intro h
    have hh : i ∈ mh_grow W H (i+1) := by simp [mh_grow,h]
    exact Bool.false_ne_true (hi.symm.trans (hstage (i+1) i hh))
  obtain ⟨m,hm⟩ := mh_fin_bounded (mh_grow W H i)
  refine ⟨m,fun h => hh (hW ?_ h)⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((mh_mem_pfx a m j).mpr ⟨Finset.mem_range.mp (hm hj),hstage i j hj⟩)

/-- 纸稿引理1：极大元的有限前缀，等价于有限成员对所有遗漏数字的阻塞。 -/
theorem mh_prefix_iff {W : Set (Finset ℕ)} (hW : mh_Her W) (d : ℕ) (F : Finset ℕ) :
    (∃ a, mh_Max W a ∧ mh_pfx a d = F) ↔
      ∃ H ∈ W, H ∩ Finset.range d = F ∧ ∀ e < d, e ∉ F → insert e H ∉ W := by
  classical
  constructor
  · rintro ⟨a,⟨hv,hm⟩,rfl⟩
    have hq (e : ℕ) : ∃ m, a e = false → insert e (mh_pfx a m) ∉ W := by
      cases h : a e
      · obtain ⟨m,hm'⟩ := hm e h
        exact ⟨m,fun _ => hm'⟩
      · exact ⟨0,by simp⟩
    choose q hq using hq
    let N := max d ((Finset.range d).sup q)
    refine ⟨mh_pfx a N,hv N,?_,?_⟩
    · ext n
      simp only [Finset.mem_inter,mh_mem_pfx,Finset.mem_range]
      have hd : d ≤ N := le_max_left _ _
      exact ⟨fun ⟨⟨_,hn⟩,hn'⟩ => ⟨hn',hn⟩,fun ⟨hn,ht⟩ => ⟨⟨hn.trans_le hd,ht⟩,hn⟩⟩
    · intro e he hF h
      have hn : a e = false := by
        cases hn : a e <;> simp_all [mh_mem_pfx]
      have hle : q e ≤ N := (Finset.le_sup (f := q) (Finset.mem_range.mpr he)).trans (le_max_right _ _)
      exact hq e hn (hW (Finset.insert_subset_insert _ (mh_pfx_mono a hle)) h)
  · rintro ⟨H,hH,hF,hblock⟩
    obtain ⟨a,ha,hsub⟩ := mh_extend hW hH
    refine ⟨a,ha,?_⟩
    ext e
    simp only [mh_mem_pfx,← hF,Finset.mem_inter,Finset.mem_range]
    constructor
    · rintro ⟨he,ht⟩
      refine ⟨?_,he⟩
      by_contra hn
      exact hblock e he (by rw [← hF]; simp [hn]) (mh_fin_valid hW ha.1 (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ht
        · exact hsub i hi))
    · rintro ⟨he,hd⟩
      exact ⟨hd,hsub e he⟩

/-- 0 表示成员；正值 m+1 表示最小有限阻塞长度 m。 -/
noncomputable def mh_code (W : Set (Finset ℕ)) (a : {a : mh_Space // mh_Max W a}) (n : ℕ) : ℕ := by
  classical
  exact if h : a.val n = false then Nat.find (a.property.2 n h) + 1 else 0

theorem mh_code_zero (W : Set (Finset ℕ)) (a : {a : mh_Space // mh_Max W a}) (n : ℕ) :
    mh_code W a n = 0 ↔ a.val n = true := by
  cases h : a.val n <;> simp [mh_code,h]

theorem mh_code_pos (W : Set (Finset ℕ)) (a : {a : mh_Space // mh_Max W a}) (n m : ℕ) :
    mh_code W a n = m+1 ↔ a.val n = false ∧ insert n (mh_pfx a.val m) ∉ W ∧
      ∀ k < m, insert n (mh_pfx a.val k) ∈ W := by
  classical
  by_cases h : a.val n = false
  · rw [mh_code,dite_eq_left h, Nat.add_right_cancel_iff]
    exact ⟨fun he => ⟨h,he ▸ Nat.find_spec (a.property.2 n h),fun k hk => by
      by_contra hn; exact (Nat.not_lt_of_ge (Nat.find_min' (a.property.2 n h) hn)) (he.symm ▸ hk)⟩,
      fun ⟨_,hm,hk⟩ => le_antisymm (Nat.find_min' (a.property.2 n h) hm)
        (by by_contra hn; exact Nat.find_spec (a.property.2 n h) (hk _ (Nat.lt_of_not_ge hn)))⟩
  · simp [mh_code,h]

def mh_depth {k : ℕ} (p : Fin k → ℕ) : ℕ := max k (Finset.univ.sup fun i => p i - 1)
theorem mh_depth_ge {k : ℕ} (p : Fin k → ℕ) : k ≤ mh_depth p := le_max_left _ _
theorem mh_depth_wit {k : ℕ} (p : Fin k → ℕ) (i : Fin k) : p i - 1 ≤ mh_depth p :=
  (Finset.le_sup (f := fun i => p i - 1) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- 完全有限的节点检验：前缀见证、遗漏阻塞、最小见证长度。 -/
def mh_T (W : Set (Finset ℕ)) {k : ℕ} (p : Fin k → ℕ) : Prop :=
  ∃ F H : Finset ℕ, H ∈ W ∧ H ∩ Finset.range (mh_depth p) = F ∧
    (∀ e < mh_depth p, e ∉ F → insert e H ∉ W) ∧
    (∀ i : Fin k, p i = 0 ↔ i.val ∈ F) ∧
    (∀ (i : Fin k) (m : ℕ), p i = m+1 →
      insert i.val (F ∩ Finset.range m) ∉ W ∧
      (0 < m → insert i.val (F ∩ Finset.range (m-1)) ∈ W))

theorem mh_pfx_inter (a : mh_Space) {m d : ℕ} (h : m ≤ d) :
    mh_pfx a d ∩ Finset.range m = mh_pfx a m := by
  ext n
  simp only [Finset.mem_inter,mh_mem_pfx,Finset.mem_range]
  exact ⟨fun ⟨⟨_,ht⟩,hn⟩ => ⟨hn,ht⟩,fun ⟨hn,ht⟩ => ⟨⟨hn.trans_le h,ht⟩,hn⟩⟩

/-- 有限检验恰给出全部极大元编码的初段，故该树无死枝。 -/
theorem mh_tree_iff {W : Set (Finset ℕ)} (hW : mh_Her W) {k : ℕ} (p : Fin k → ℕ) :
    mh_T W p ↔ ∃ a : {a : mh_Space // mh_Max W a}, ∀ i : Fin k, mh_code W a i.val = p i := by
  constructor
  · rintro ⟨F,H,hH,hF,hB,h0,hS⟩
    obtain ⟨a,ha,he⟩ := (mh_prefix_iff hW (mh_depth p) F).mpr ⟨H,hH,hF,hB⟩
    refine ⟨⟨a,ha⟩,fun i => ?_⟩
    have hi : i.val < mh_depth p := i.isLt.trans_le (mh_depth_ge p)
    cases hpi : p i with
    | zero =>
      apply (mh_code_zero W ⟨a,ha⟩ i.val).mpr
      exact ((mh_mem_pfx a _ _).mp (he.symm ▸ (h0 i).mp hpi)).2
    | succ m =>
      have hmd : m ≤ mh_depth p := by simpa [hpi] using mh_depth_wit p i
      obtain ⟨hN,hM⟩ := hS i m hpi
      apply (mh_code_pos W ⟨a,ha⟩ i.val m).mpr
      refine ⟨?_,?_,?_⟩
      · cases ht : a i.val
        · exact ht
        · have hh := (h0 i).mpr (he ▸ (mh_mem_pfx a _ _).mpr ⟨hi,ht⟩)
          omega
      · simpa [← he,mh_pfx_inter a hmd] using hN
      · intro j hj
        have hs : F ∩ Finset.range j ⊆ F ∩ Finset.range (m-1) := by
          intro q hq
          obtain ⟨hqF,hqj⟩ := Finset.mem_inter.mp hq
          exact Finset.mem_inter.mpr ⟨hqF,Finset.mem_range.mpr (by have := Finset.mem_range.mp hqj; omega)⟩
        have hJ := hW (Finset.insert_subset_insert _ hs) (hM (by omega))
        simpa [← he,mh_pfx_inter a (hj.le.trans hmd)] using hJ
  · rintro ⟨a,ha⟩
    let F := mh_pfx a.val (mh_depth p)
    obtain ⟨H,hH,hF,hB⟩ := (mh_prefix_iff hW _ F).mp ⟨a.val,a.property,rfl⟩
    refine ⟨F,H,hH,hF,hB,?_,?_⟩
    · intro i
      rw [← ha i,mh_code_zero]
      simp [F,mh_mem_pfx,i.isLt.trans_le (mh_depth_ge p)]
    · intro i m he
      have hmd : m ≤ mh_depth p := by simpa [he] using mh_depth_wit p i
      obtain ⟨_,hN,hM⟩ := (mh_code_pos W a i.val m).mp ((ha i).trans he)
      exact ⟨by simpa [F,mh_pfx_inter a.val hmd] using hN,fun hm => by
        have hj : m-1 < m := by omega
        simpa [F,mh_pfx_inter a.val (hj.le.trans hmd)] using hM (m-1) hj⟩

abbrev mh_Tree := ∀ l : ℕ, (Fin l → ℕ) → Prop
def mh_Path (T : mh_Tree) (c : ℕ → ℕ) : Prop :=
  ∀ l, T l (fun i : Fin l => c i.val)
def mh_Branch (W : Set (Finset ℕ)) (c : ℕ → ℕ) : Prop := mh_Path (fun _ p => mh_T W p) c
def mh_read (c : ℕ → ℕ) : mh_Space := fun n => c n == 0

theorem mh_code_branch {W : Set (Finset ℕ)} (hW : mh_Her W)
    (a : {a : mh_Space // mh_Max W a}) : mh_Branch W (mh_code W a) :=
  fun k => (mh_tree_iff hW (fun i : Fin k => mh_code W a i.val)).mpr ⟨a,fun _ => rfl⟩

theorem mh_read_code (W : Set (Finset ℕ)) (a : {a : mh_Space // mh_Max W a}) :
    mh_read (mh_code W a) = a.val := by
  funext n
  cases h : a.val n <;> simp [mh_read,mh_code_zero,h]

/-- 每一无限枝自身就是极大成员的唯一最小阻塞编码。 -/
theorem mh_branch_read {W : Set (Finset ℕ)} (hW : mh_Her W) {c : ℕ → ℕ} (hc : mh_Branch W c) :
    ∃ a : {a : mh_Space // mh_Max W a}, a.val = mh_read c ∧ mh_code W a = c := by
  have hreal (k : ℕ) : ∃ a : {a : mh_Space // mh_Max W a},
      (∀ n < k, a.val n = mh_read c n) ∧ ∀ n < k, mh_code W a n = c n := by
    obtain ⟨a,ha⟩ := (mh_tree_iff hW (fun i : Fin k => c i.val)).mp (hc k)
    refine ⟨a,?_,fun n hn => ha ⟨n,hn⟩⟩
    intro n hn
    have h := ha ⟨n,hn⟩
    change mh_code W a n = c n at h
    exact (congrFun (mh_read_code W a) n).symm.trans (by simp [mh_read,h])
  have hv : mh_Valid W (mh_read c) := by
    intro k
    obtain ⟨a,ha,_⟩ := hreal k
    exact (mh_pfx_eq a.val _ k ha) ▸ a.property.1 k
  have hcert (n m : ℕ) (he : c n = m+1) :
      insert n (mh_pfx (mh_read c) m) ∉ W ∧
      ∀ j < m, insert n (mh_pfx (mh_read c) j) ∈ W := by
    obtain ⟨a,ha,hc⟩ := hreal (max (n+1) m)
    obtain ⟨_,hN,hM⟩ := (mh_code_pos W a n m).mp ((hc n (by omega)).trans he)
    exact ⟨(mh_pfx_eq a.val _ m (fun j hj => ha j (by omega))) ▸ hN,fun j hj =>
      (mh_pfx_eq a.val _ j (fun i hi => ha i (by omega))) ▸ hM j hj⟩
  have hm : mh_Max W (mh_read c) := by
    refine ⟨hv,fun n hn => ?_⟩
    cases he : c n with
    | zero => simp [mh_read,he] at hn
    | succ m => exact ⟨m,(hcert n m he).1⟩
  refine ⟨⟨mh_read c,hm⟩,rfl,?_⟩
  funext n
  cases he : c n with
  | zero => exact (mh_code_zero W ⟨mh_read c,hm⟩ n).mpr (by simp [mh_read,he])
  | succ m => exact (mh_code_pos W ⟨mh_read c,hm⟩ n m).mpr ⟨by simp [mh_read,he],hcert n m he⟩


/-- 在乘积拓扑下，有限坐标决定的函数局部常值。 -/
private theorem mh_event_prefix {W : Set (Finset ℕ)} (a : {a : mh_Space // mh_Max W a}) (m : ℕ) :
    ∀ᶠ b in 𝓝 a, ∀ j < m, b.val j = a.val j := by
  simp only [← Finset.mem_range, eventually_all_finset]
  intro j _
  exact ((continuous_apply j).comp continuous_subtype_val).continuousAt.eventually
    (IsOpen.mem_nhds (isOpen_discrete ({a.val j} : Set Bool)) (mem_singleton (a.val j)))

theorem mh_code_cont (W : Set (Finset ℕ)) : Continuous (mh_code W) := by
  rw [continuous_pi_iff]
  intro n
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (continuousAt_const (x := a) (y := mh_code W a n)).congr_of_eventuallyEq
  cases h : mh_code W a n with
  | zero =>
    filter_upwards [mh_event_prefix a (n+1)] with b hb
    rw [mh_code_zero]
    rw [hb n (by omega)]
    exact (mh_code_zero W a n).mp h
  | succ m =>
    filter_upwards [mh_event_prefix a (max (n+1) m)] with b hb
    obtain ⟨hn,hN,hM⟩ := (mh_code_pos W a n m).mp h
    rw [mh_code_pos]
    exact ⟨(hb n (by omega)).trans hn,by
      rw [mh_pfx_eq b.val a.val m (fun j hj => hb j (by omega))]; exact hN,
      fun j hj => by rw [mh_pfx_eq b.val a.val j (fun i hi => hb i (by omega))]; exact hM j hj⟩

theorem mh_read_cont : Continuous mh_read :=
  continuous_pi fun n => (continuous_of_discreteTopology (f := fun i : ℕ => i == 0)).comp (continuous_apply n)

theorem mh_read_mem {W : Set (Finset ℕ)} (hW : mh_Her W) {c : ℕ → ℕ} (hc : mh_Branch W c) :
    mh_Max W (mh_read c) := by
  obtain ⟨a,ha,_⟩ := mh_branch_read hW hc
  exact ha ▸ a.property

/-- 纸稿定理2：实际极大成员空间与有限阻塞树的枝空间同胚。 -/
noncomputable def mh_homeomorph (W : Set (Finset ℕ)) (hW : mh_Her W) :
    {a : mh_Space // mh_Max W a} ≃ₜ {c : ℕ → ℕ // mh_Branch W c} where
  toFun a := ⟨mh_code W a,mh_code_branch hW a⟩
  invFun c := ⟨mh_read c.val,mh_read_mem hW c.property⟩
  left_inv a := Subtype.ext (mh_read_code W a)
  right_inv c := by
    obtain ⟨a,ha,hc⟩ := mh_branch_read hW c.property
    exact Subtype.ext (show mh_code W ⟨mh_read c.val,mh_read_mem hW c.property⟩ = c.val from
      (congrArg (mh_code W) (Subtype.ext ha : a = ⟨mh_read c.val,mh_read_mem hW c.property⟩)).symm.trans hc)
  continuous_toFun := (mh_code_cont W).subtype_mk _
  continuous_invFun := (mh_read_cont.comp continuous_subtype_val).subtype_mk _

def mh_Maximal (G : Set mh_Space) (a : mh_Space) : Prop :=
  a ∈ G ∧ ∀ b ∈ G, (∀ n, a n = true → b n = true) → b = a

/-- 有限阻塞定义恰等价于原家族真正的包含极大性。 -/
theorem mh_max_iff {G : Set mh_Space} (hc : IsClosed G) (hh : mh_CHer G) (a : mh_Space) :
    mh_Max (mh_W G) a ↔ mh_Maximal G a := by
  classical
  have hW := mh_W_her hh
  constructor
  · rintro ⟨hv,hm⟩
    refine ⟨(mh_valid_iff hc hh a).mpr hv,fun b hb h => ?_⟩
    have hb' := (mh_valid_iff hc hh b).mp hb
    funext n
    cases ha : a n with
    | true => exact h n ha
    | false =>
      cases hn : b n with
      | false => rfl
      | true =>
        obtain ⟨m,hN⟩ := hm n ha
        exact False.elim (hN (mh_fin_valid hW hb' (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hn
          · exact h j ((mh_mem_pfx a m j).mp hj).2)))
  · rintro ⟨hA,hmax⟩
    refine ⟨(mh_valid_iff hc hh a).mp hA,fun n hn => ?_⟩
    by_contra! h
    let b : mh_Space := Function.update a n true
    have hb : mh_Valid (mh_W G) b := by
      intro m
      refine hW ?_ (h m)
      intro i hi
      by_cases hi' : i = n
      · exact hi' ▸ Finset.mem_insert_self _ _
      · have h₁ := (mh_mem_pfx b m i).mp hi
        exact Finset.mem_insert_of_mem ((mh_mem_pfx a m i).mpr ⟨h₁.1,by simpa [b,Function.update_of_ne hi'] using h₁.2⟩)
    have he := hmax b ((mh_valid_iff hc hh b).mpr hb) (by
      intro i hi; by_cases hi' : i = n
      · subst i; simp [b]
      · simpa [b,Function.update_of_ne hi'] using hi)
    have ht := congrFun he n
    simp [b,hn] at ht

/-- 对原问题任一 Cantor 闭遗传族，有限数据给出枝空间的真正同胚。 -/
noncomputable def mh_closed_max_homeomorph (G : Set mh_Space) (hc : IsClosed G) (hh : mh_CHer G) :
    {a : mh_Space // mh_Maximal G a} ≃ₜ {c : ℕ → ℕ // mh_Branch (mh_W G) c} :=
  (Homeomorph.setCongr (s := {a | mh_Maximal G a}) (t := {a | mh_Max (mh_W G) a})
    (Set.ext fun a => (mh_max_iff hc hh a).symm)).trans
    (mh_homeomorph (mh_W G) (mh_W_her hh))


/-- 树对取初段封闭，而且每一节点确有无限枝。 -/
theorem mh_tree_pruned {W : Set (Finset ℕ)} (hW : mh_Her W) {k : ℕ} {p : Fin k → ℕ} :
    mh_T W p ↔ ∃ c : ℕ → ℕ, mh_Branch W c ∧ ∀ i : Fin k, c i.val = p i := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (mh_tree_iff hW p).mp h
    exact ⟨mh_code W a,mh_code_branch hW a,ha⟩
  · rintro ⟨c,hc,h⟩
    simpa only [show (fun i : Fin k => c i.val) = p from funext h] using hc k

theorem mh_tree_prefix {W : Set (Finset ℕ)} (hW : mh_Her W) {k l : ℕ} (hkl : k ≤ l)
    {p : Fin l → ℕ} (hp : mh_T W p) : mh_T W (fun i : Fin k => p (i.castLE hkl)) := by
  obtain ⟨c,hc,h⟩ := (mh_tree_pruned hW).mp hp
  exact (mh_tree_pruned hW).mpr ⟨c,hc,fun i => h (i.castLE hkl)⟩

/-- 不满足枝条件必有有限反证，故任意树的枝空间在 Baire 空间中为闭集。 -/
theorem mh_path_closed (T : mh_Tree) : IsClosed {c | mh_Path T c} := by
  have he : {c | mh_Path T c} = ⋂ l, (fun c : ℕ → ℕ => fun i : Fin l => c i.val) ⁻¹' {p | T l p} := by
    ext c; simp [mh_Path]
  rw [he]
  exact isClosed_iInter fun l => (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply i.val)

theorem mh_branch_closed (W : Set (Finset ℕ)) : IsClosed {c : ℕ → ℕ | mh_Branch W c} :=
  mh_path_closed (fun _ p => mh_T W p)

end Amorocho
