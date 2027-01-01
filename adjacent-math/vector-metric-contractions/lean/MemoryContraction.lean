/- Çevik, Vector metrics II, Problem 7.2；对应 CoupledMemoryContractions.md。
   证明最大型有限记忆定理、有限元组完整性及向量距离下的链唯一性。 -/
module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Iterate
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

open Function Finset

namespace Vm

variable {E X : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- 向量度量；只使用原文预 Riesz 空间的有序交换加法群结构。 -/
public structure vm_metric (E X : Type*) [AddCommGroup E] [PartialOrder E] where
  d : X → X → E
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- 递减序列的下确界为零。 -/
@[expose] public def vm_null (b : ℕ → E) : Prop :=
  Antitone b ∧ IsGLB (Set.range b) 0

@[expose] public def vm_limit (d : vm_metric E X) (z : ℕ → X) (x : X) : Prop :=
  ∃ b : ℕ → E, vm_null b ∧ ∀ n, d.d (z n) x ≤ b n

@[expose] public def vm_cauchy (d : vm_metric E X) (z : ℕ → X) : Prop :=
  ∃ b : ℕ → E, vm_null b ∧ ∀ n i j, n ≤ i → n ≤ j → d.d (z i) (z j) ≤ b n

@[expose] public def vm_complete (d : vm_metric E X) : Prop :=
  ∀ z, vm_cauchy d z → ∃ x, vm_limit d z x

omit [IsOrderedAddMonoid E] in
private theorem vm_nonneg {b : ℕ → E} (h : vm_null b) (n : ℕ) : 0 ≤ b n :=
  h.2.1 (Set.mem_range_self n)

omit [IsOrderedAddMonoid E] in
private theorem vm_lower {a : E} {b : ℕ → E} (h : vm_null b)
    (ha : ∀ n, a ≤ b n) : a ≤ 0 := h.2.2 (by
  rintro _ ⟨n, rfl⟩; exact ha n)

-- 递减下确界的有限加法交换，不需假设整个有序空间 Dedekind 完备。
private theorem vm_add_null {a b : ℕ → E} (ha : vm_null a) (hb : vm_null b) :
    vm_null (fun n => a n + b n) := by
  refine ⟨fun i j hij => add_le_add (ha.1 hij) (hb.1 hij), ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact add_nonneg (vm_nonneg ha n) (vm_nonneg hb n)
  · intro c hc
    apply vm_lower ha
    intro i
    apply sub_nonpos.mp
    apply vm_lower hb
    intro j
    apply sub_le_iff_le_add.mpr
    calc
      c ≤ a (max i j) + b (max i j) := hc (Set.mem_range_self _)
      _ ≤ b j + a i := by rw [add_comm]; exact add_le_add (hb.1 (le_max_right _ _)) (ha.1 (le_max_left _ _))

omit [IsOrderedAddMonoid E] in
private theorem vm_zero_null : vm_null (fun _ : ℕ => (0 : E)) :=
  ⟨fun _ _ _ => le_rfl, by
    refine ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun x hx => hx (Set.mem_range_self 0)⟩⟩

private theorem vm_smul_null {b : ℕ → E} (h : vm_null b) (p : ℕ) :
    vm_null (fun n => p • b n) := by
  induction p with
  | zero => simpa using (vm_zero_null (E := E))
  | succ p ih => simpa only [succ_nsmul] using vm_add_null ih h

omit [IsOrderedAddMonoid E] in
private theorem vm_comp_null {a : ℕ → E} (ha : vm_null a) {f : ℕ → ℕ}
    (hm : Monotone f) (hu : ∀ n, ∃ m, n ≤ f m) :
    vm_null (a ∘ f) := by
  refine ⟨ha.1.comp_monotone hm, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact vm_nonneg ha _
  · intro c hc
    apply vm_lower ha
    intro n
    obtain ⟨m, hm⟩ := hu n
    exact (hc (Set.mem_range_self m)).trans (ha.1 hm)

private theorem vm_limit_unique (d : vm_metric E X) {z : ℕ → X} {x y : X}
    (hx : vm_limit d z x) (hy : vm_limit d z y) : x = y := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  apply (d.eq_zero x y).mp
  apply le_antisymm _ (d.nonneg x y)
  apply vm_lower (vm_add_null ha hb)
  intro n
  calc
    d.d x y ≤ d.d x (z n) + d.d (z n) y := d.triangle _ _ _
    _ ≤ a n + b n := by rw [d.symm x (z n)]; exact add_le_add (hx n) (hy n)

-- 实际有限记忆轨道：给定最初 p 个点，递归地追加下一点。
@[expose] public def vm_orbit (p : ℕ) (hp : 0 < p) (F : (Fin p → X) → X)
    (a : Fin p → X) (n : ℕ) : X :=
  if h : n < p then a ⟨n, h⟩ else F fun i => vm_orbit p hp F a (n - p + i)
termination_by n
decreasing_by omega

@[simp] public theorem vm_orbit_step (p : ℕ) (hp : 0 < p)
    (F : (Fin p → X) → X) (a : Fin p → X) (n : ℕ) :
    vm_orbit p hp F a (n + p) = F (fun i => vm_orbit p hp F a (n + i)) := by
  rw [vm_orbit]
  simp only [dite_eq_right (by omega : ¬ n + p < p), Nat.add_sub_cancel]

private theorem vm_div_add (n p : ℕ) (hp : 0 < p) : (n + p) / p = n / p + 1 := by
  exact Nat.add_div_right n hp

omit [IsOrderedAddMonoid E] in
private theorem vm_edges (d : vm_metric E X) (R : X → X → Prop)
    (p : ℕ) (hp : 0 < p) (F : (Fin p → X) → X) (φ : E → E) (w : E)
    (hφ : Monotone φ) (hw : φ w ≤ w)
    (hR : ∀ x : Fin (p + 1) → X, (∀ i : Fin p, R (x i.castSucc) (x i.succ)) →
      R (F fun i => x i.castSucc) (F fun i => x i.succ))
    (hF : ∀ (x : Fin (p + 1) → X) (v : E), (∀ i : Fin p, R (x i.castSucc) (x i.succ)) →
      (∀ i : Fin p, d.d (x i.castSucc) (x i.succ) ≤ v) →
      d.d (F fun i => x i.castSucc) (F fun i => x i.succ) ≤ φ v)
    (a : Fin p → X)
    (ha : ∀ n < p, R (vm_orbit p hp F a n) (vm_orbit p hp F a (n+1)) ∧
      d.d (vm_orbit p hp F a n) (vm_orbit p hp F a (n+1)) ≤ w) :
    ∀ n, R (vm_orbit p hp F a n) (vm_orbit p hp F a (n+1)) ∧
      d.d (vm_orbit p hp F a n) (vm_orbit p hp F a (n+1)) ≤ φ^[n/p] w := by
  let z := vm_orbit p hp F a
  have hd : Antitone (fun k => φ^[k] w) := hφ.antitone_iterate_of_map_le hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < p
    · simpa only [Nat.div_eq_of_lt hn, iterate_zero, id_eq] using ha n hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + p := ⟨n-p, by omega⟩
      let x : Fin (p+1) → X := fun i => z (k+i)
      have r (i : Fin p) : R (x i.castSucc) (x i.succ) := by
        simpa [x, Nat.add_assoc, z] using (ih (k+i) (by omega)).1
      have b (i : Fin p) : d.d (x i.castSucc) (x i.succ) ≤ φ^[k/p] w := by
        have hi := (ih (k+i) (by omega)).2
        have hm : k/p ≤ (k+i)/p := Nat.div_le_div_right (Nat.le_add_right k i)
        exact (by simpa [x, Nat.add_assoc, z] using hi : d.d (x i.castSucc) (x i.succ) ≤ φ^[(k+i)/p] w).trans (hd hm)
      have he : z (k+p) = F (fun i => x i.castSucc) := by simp [z, x]
      have he' : z (k+p+1) = F (fun i => x i.succ) := by
        rw [show k+p+1 = (k+1)+p by omega]
        change vm_orbit p hp F a ((k+1)+p) = F (fun i => x i.succ)
        rw [vm_orbit_step]
        congr 1
        funext i
        change z (k+1+i) = z (k+(i+1))
        congr 1
        omega
      change R (z (k+p)) (z (k+p+1)) ∧ d.d (z (k+p)) (z (k+p+1)) ≤ φ^[(k+p)/p] w
      rw [he, he', vm_div_add _ _ hp, iterate_succ_apply']
      exact ⟨hR x r, hF x _ r b⟩


-- 整块 p 项的阶梯和是原前缀和的 p 倍。
omit [PartialOrder E] [IsOrderedAddMonoid E] in
private theorem vm_block_sum (u : ℕ → E) (p : ℕ) (hp : 0 < p) (k : ℕ) :
    ∑ i ∈ range (p*k), u (i/p) = p • ∑ i ∈ range k, u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, nsmul_add]
    congr 1
    calc
      ∑ i ∈ range p, u ((p*k+i)/p) = ∑ _i ∈ range p, u k := by
        apply sum_congr rfl
        intro i hi
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
      _ = p • u k := by simp

private theorem vm_prefix_mono (u : ℕ → E) (hu : ∀ i, 0 ≤ u i) :
    Monotone (fun n => ∑ i ∈ range n, u i) := by
  intro n m h
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) (fun i _ _ => hu i)

private theorem vm_tail_null (u : ℕ → E) (hu : ∀ i, 0 ≤ u i) (S : E)
    (hS : IsLUB (Set.range fun n => ∑ i ∈ range n, u i) S) :
    vm_null (fun n => S - ∑ i ∈ range n, u i) := by
  refine ⟨fun i j hij => sub_le_sub_left (vm_prefix_mono u hu hij) _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact sub_nonneg.mpr (hS.1 (Set.mem_range_self n))
  · intro b hb
    have h : S ≤ S - b := hS.2 (by
      rintro _ ⟨n, rfl⟩
      exact le_sub_comm.mp (hb (Set.mem_range_self n)))
    exact sub_nonneg.mp (by simpa using sub_nonneg.mpr h)

-- 阶梯尾和支配任意两个足够靠后的点之距离。
private theorem vm_tail_bound (d : vm_metric E X) (z : ℕ → X)
    (u : ℕ → E) (hu : ∀ k, 0 ≤ u k) (p : ℕ) (hp : 0 < p)
    (hs : ∀ n, d.d (z n) (z (n+1)) ≤ u (n/p)) (S : E)
    (hS : IsLUB (Set.range fun n => ∑ i ∈ range n, u i) S) :
    ∀ n i j, n ≤ i → n ≤ j → d.d (z i) (z j) ≤ p • (S - ∑ k ∈ range (n/p), u k) := by
  let q : ℕ → E := fun n => ∑ i ∈ range n, u (i/p)
  have hq : Monotone q := vm_prefix_mono _ (fun k => hu (k/p))
  have hqS (j : ℕ) : q j ≤ p • S := by
    have hj : j ≤ p * (j/p+1) := by
      rw [Nat.mul_succ]
      have he := Nat.mod_add_div j p
      have hm := Nat.mod_lt j hp
      omega
    refine (hq hj).trans ?_
    rw [show q (p*(j/p+1)) = p • ∑ i ∈ range (j/p+1), u i from vm_block_sum u p hp _]
    exact nsmul_le_nsmul_right (hS.1 (Set.mem_range_self (j/p+1))) p
  have hdist (i j : ℕ) (hij : i ≤ j) : d.d (z i) (z j) ≤ q j - q i := by
    induction j, hij using Nat.le_induction with
    | base => simp only [sub_self, (d.eq_zero _ _).mpr rfl, le_refl]
    | succ j hij ih =>
      calc
        d.d (z i) (z (j+1)) ≤ d.d (z i) (z j) + d.d (z j) (z (j+1)) := d.triangle _ _ _
        _ ≤ q j - q i + u (j/p) := add_le_add ih (hs j)
        _ = q (j+1) - q i := by dsimp [q]; rw [sum_range_succ]; abel
  intro n i j hni hnj
  have aux (a b : ℕ) (hna : n ≤ a) (hab : a ≤ b) :
      d.d (z a) (z b) ≤ p • (S - ∑ k ∈ range (n/p), u k) := by
    have hpa : p*(n/p) ≤ a := (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n p : p*(n/p) ≤ n).trans hna
    calc
      d.d (z a) (z b) ≤ q b - q a := hdist a b hab
      _ ≤ p • S - q (p*(n/p)) := sub_le_sub (hqS b) (hq hpa)
      _ = _ := by rw [show q (p*(n/p)) = p • ∑ k ∈ range (n/p), u k from vm_block_sum u p hp _, nsmul_sub]
  rcases le_total i j with h | h
  · exact aux i j hni h
  · rw [d.symm]; exact aux j i hnj h

private theorem vm_limit_bound (d : vm_metric E X) {z : ℕ → X} {x : X}
    {b : ℕ → E} (h : ∀ n i j, n ≤ i → n ≤ j → d.d (z i) (z j) ≤ b n)
    (hx : vm_limit d z x) : ∀ n, d.d (z n) x ≤ b n := by
  obtain ⟨c, hc, hc'⟩ := hx
  intro n
  apply sub_nonpos.mp
  apply vm_lower hc
  intro k
  apply sub_le_iff_le_add.mpr
  calc
    d.d (z n) x ≤ d.d (z n) (z (max n k)) + d.d (z (max n k)) x := d.triangle _ _ _
    _ ≤ c k + b n := by
      rw [add_comm]
      exact add_le_add ((hc' _).trans (hc.1 (le_max_right _ _)))
        (h n n (max n k) le_rfl (le_max_left _ _))


/-- 有限元组上的序连续性：坐标分别序收敛即保持极限。 -/
@[expose] public def vm_continuous (d : vm_metric E X) {p : ℕ}
    (F : (Fin p → X) → X) : Prop :=
  ∀ (z : ℕ → Fin p → X) (a : Fin p → X),
    (∀ i, vm_limit d (fun n => z n i) (a i)) → vm_limit d (fun n => F (z n)) (F a)

/-- 逐步移入极限点；每次移动的距离由同一个 φ(v) 控制。 -/
private theorem vm_shift_tail (d : vm_metric E X) (R : X → X → Prop)
    (hr : ∀ x, R x x) (p : ℕ) (hp : 0 < p) (F : (Fin p → X) → X) (φ : E → E)
    (hF : ∀ (x : Fin (p + 1) → X) (v : E), (∀ i : Fin p, R (x i.castSucc) (x i.succ)) →
      (∀ i : Fin p, d.d (x i.castSucc) (x i.succ) ≤ v) →
      d.d (F fun i => x i.castSucc) (F fun i => x i.succ) ≤ φ v)
    (z : ℕ → X) (y : X) (n : ℕ) (v : E) (hv : 0 ≤ v)
    (hn : R (z (n+p-1)) y)
    (hz : ∀ j, R (z j) (z (j+1)))
    (h₁ : ∀ i j, n ≤ i → n ≤ j → d.d (z i) (z j) ≤ v)
    (h₂ : ∀ i, n ≤ i → d.d (z i) y ≤ v) :
    d.d (F fun i => z (n+i)) (F fun _ => y) ≤ p • φ v := by
  let t : ℕ → X := fun i => if i < p then z (n+i) else y
  let T : ℕ → X := fun j => F fun i => t (j+i)
  have ht (i : ℕ) : R (t i) (t (i+1)) ∧ d.d (t i) (t (i+1)) ≤ v := by
    by_cases hi : i < p
    · by_cases hj : i+1 < p
      · simpa only [t, ite_eq_left hi, ite_eq_left hj, ← Nat.add_assoc] using
          ⟨hz (n+i), h₁ (n+i) (n+i+1) (by omega) (by omega)⟩
      · have he : n+i = n+p-1 := by omega
        simp only [t, ite_eq_left hi, ite_eq_right hj]
        exact ⟨he.symm ▸ hn, h₂ (n+i) (by omega)⟩
    · have hj : ¬ i+1 < p := by omega
      simp only [t, ite_eq_right hi, ite_eq_right hj, (d.eq_zero y y).mpr rfl]
      exact ⟨hr y, hv⟩
  have hT (j : ℕ) : d.d (T j) (T (j+1)) ≤ φ v := by
    have h := hF (fun i => t (j+i)) v
      (fun i => by simpa [Nat.add_assoc] using (ht (j+i)).1)
      (fun i => by simpa [Nat.add_assoc] using (ht (j+i)).2)
    simpa [T, Nat.add_assoc, Nat.add_comm 1] using h
  have hb (k : ℕ) : d.d (T 0) (T k) ≤ k • φ v := by
    induction k with
    | zero => simp [(d.eq_zero _ _).mpr rfl]
    | succ k ih =>
      rw [succ_nsmul]
      exact (d.triangle _ _ _).trans (add_le_add ih (hT k))
  have h0 : T 0 = F (fun i => z (n+i)) := by
    simp [T, t]
  have hp' : T p = F (fun _ => y) := by
    dsimp [T, t]
    congr 1
    funext i
    rw [ite_eq_right (by omega)]
  simpa only [h0, hp'] using hb p

/-- 最大型记忆定理：序完整空间中，p 步记忆的控制迭代可求和时，
真实轨道收敛且具有精确尾界；序连续性或与极限无限多次可比均推出对角不动点。 -/
public theorem vm_memory (d : vm_metric E X) (hc : vm_complete d)
    (R : X → X → Prop) (hr : ∀ x, R x x)
    (p : ℕ) (hp : 0 < p) (F : (Fin p → X) → X) (φ : E → E) (w S : E)
    (hφ : Monotone φ) (hφ0 : φ 0 = 0)
    (hφn : ∀ b : ℕ → E, vm_null b → vm_null (φ ∘ b))
    (hw : φ w ≤ w) (hw0 : 0 ≤ w)
    (hS : IsLUB (Set.range fun n => ∑ i ∈ range n, φ^[i] w) S)
    (hR : ∀ x : Fin (p + 1) → X, (∀ i : Fin p, R (x i.castSucc) (x i.succ)) →
      R (F fun i => x i.castSucc) (F fun i => x i.succ))
    (hF : ∀ (x : Fin (p + 1) → X) (v : E), (∀ i : Fin p, R (x i.castSucc) (x i.succ)) →
      (∀ i : Fin p, d.d (x i.castSucc) (x i.succ) ≤ v) →
      d.d (F fun i => x i.castSucc) (F fun i => x i.succ) ≤ φ v)
    (a : Fin p → X)
    (ha : ∀ n < p, R (vm_orbit p hp F a n) (vm_orbit p hp F a (n+1)) ∧
      d.d (vm_orbit p hp F a n) (vm_orbit p hp F a (n+1)) ≤ w) :
    ∃ x : X, (∀ n, d.d (vm_orbit p hp F a n) x ≤
      p • (S - ∑ k ∈ range (n/p), φ^[k] w)) ∧
      vm_limit d (vm_orbit p hp F a) x ∧
      ((vm_continuous d F ∨ (∀ k, ∃ j ≥ k, R (vm_orbit p hp F a j) x)) →
        F (fun _ => x) = x) := by
  let z := vm_orbit p hp F a
  let u : ℕ → E := fun n => φ^[n] w
  let b : ℕ → E := fun n => p • (S - ∑ k ∈ range (n/p), u k)
  have hu (n : ℕ) : 0 ≤ u n := by
    induction n with
    | zero => exact hw0
    | succ n ih =>
      change 0 ≤ φ^[n+1] w
      rw [iterate_succ_apply']
      exact hφ0 ▸ hφ ih
  have hb : vm_null b := vm_smul_null (vm_comp_null (vm_tail_null u hu S hS)
    (fun _ _ h => Nat.div_le_div_right h)
    (fun n => ⟨p*n, by rw [Nat.mul_div_cancel_left _ hp]⟩)) p
  have he := vm_edges d R p hp F φ w hφ hw hR hF a ha
  have hd : ∀ n i j, n ≤ i → n ≤ j → d.d (z i) (z j) ≤ b n :=
    vm_tail_bound d z u hu p hp (fun n => (he n).2) S hS
  obtain ⟨x, hx⟩ := hc z ⟨b, hb, hd⟩
  have hbx := vm_limit_bound d hd hx
  refine ⟨x, hbx, hx, ?_⟩
  intro h
  rcases h with h | h
  · have hz : vm_limit d (fun n => F (fun i => z (n+i))) (F fun _ => x) :=
      h _ _ (fun i => ⟨b, hb, fun n => (hbx _).trans (hb.1 (Nat.le_add_right n i))⟩)
    have hz' : vm_limit d (fun n => F (fun i => z (n+i))) x := by
      refine ⟨b, hb, fun n => ?_⟩
      change d.d (F fun i => vm_orbit p hp F a (n+i)) x ≤ b n
      rw [← vm_orbit_step p hp F a n]
      exact (hbx _).trans (hb.1 (Nat.le_add_right n p))
    exact vm_limit_unique d hz hz'
  · apply (d.eq_zero _ _).mp
    apply le_antisymm _ (d.nonneg _ _)
    apply vm_lower (vm_add_null hb (vm_smul_null (hφn b hb) p))
    intro k
    obtain ⟨j, hj, hrj⟩ := h (k+p)
    let n := j+1-p
    have hn : k ≤ n := by dsimp [n]; omega
    have hn' : n+p-1 = j := by dsimp [n]; omega
    have ht := vm_shift_tail d R hr p hp F φ hF z x n (b n)
      (vm_nonneg hb n) (by rw [hn']; exact hrj) (fun i => (he i).1)
      (hd n) (fun i hi => (hbx i).trans (hb.1 hi))
    have ht' : d.d (z (n+p)) (F fun _ => x) ≤ p • φ (b n) := by
      simpa [z, vm_orbit_step] using ht
    calc
      d.d (F fun _ => x) x ≤ d.d (F fun _ => x) (z (n+p)) + d.d (z (n+p)) x := d.triangle _ _ _
      _ ≤ p • φ (b n) + b n := by
        rw [d.symm (F fun _ => x) (z (n+p))]
        exact add_le_add ht' ((hbx _).trans (hb.1 (Nat.le_add_right n p)))
      _ ≤ b k + p • (φ ∘ b) k := by
        rw [add_comm]
        exact add_le_add (hb.1 hn) (nsmul_le_nsmul_right (hφ (hb.1 hn)) p)


private theorem vm_sum_null {ι : Type*} (s : Finset ι) (b : ι → ℕ → E)
    (hb : ∀ i ∈ s, vm_null (b i)) : vm_null (fun n => ∑ i ∈ s, b i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (vm_zero_null (E := E))
  | insert i s hi ih =>
    simpa only [sum_insert hi] using vm_add_null (hb i (mem_insert_self _ _))
      (ih fun j hj => hb j (mem_insert_of_mem hj))

/-- 有限元组的和度量与原空间序完整性。 -/
@[expose] public def vm_product (d : vm_metric E X) (ι : Type*) [Fintype ι] :
    vm_metric E (ι → X) where
  d x y := ∑ i, d.d (x i) (y i)
  nonneg x y := sum_nonneg fun i _ => d.nonneg _ _
  eq_zero x y := by
    constructor
    · intro h
      funext i
      apply (d.eq_zero _ _).mp
      exact le_antisymm (h ▸ single_le_sum (fun j _ => d.nonneg (x j) (y j)) (mem_univ i))
        (d.nonneg _ _)
    · rintro rfl
      exact sum_eq_zero fun i _ => (d.eq_zero _ _).mpr rfl
  symm x y := sum_congr rfl fun i _ => d.symm _ _
  triangle x y z := (sum_le_sum fun i _ => d.triangle (x i) (y i) (z i)).trans_eq sum_add_distrib

public theorem vm_product_complete (d : vm_metric E X) (hc : vm_complete d)
    (ι : Type*) [Fintype ι] : vm_complete (vm_product d ι) := by
  intro z hz
  obtain ⟨b, hb, hz⟩ := hz
  have h (i : ι) : vm_cauchy d (fun n => z n i) := ⟨b, hb, fun n j k hj hk =>
    (single_le_sum (fun l _ => d.nonneg (z j l) (z k l)) (mem_univ i)).trans (hz n j k hj hk)⟩
  choose x c hc' hx using fun i => hc _ (h i)
  exact ⟨x, fun n => ∑ i, c i n, vm_sum_null univ c (fun i _ => hc' i),
    fun n => sum_le_sum fun i _ => hx i n⟩

/-- 有序向量距离下的唯一性：对角映射收缩且其迭代序零，
则任意有限可比链连接的两个不动点相等。 -/
public theorem vm_fixed_unique (d : vm_metric E X) (R : X → X → Prop) (G : X → X) (χ : E → E)
    (hm : Monotone χ) (hn : ∀ v, 0 ≤ v → vm_null (fun n => χ^[n] v))
    (hR : ∀ x y, R x y → R (G x) (G y))
    (hχ : ∀ x y, R x y → d.d (G x) (G y) ≤ χ (d.d x y))
    (k : ℕ) (a : ℕ → X) (ha : ∀ i < k, R (a i) (a (i+1)))
    (h₀ : G (a 0) = a 0) (hk : G (a k) = a k) : a 0 = a k := by
  have h (i : ℕ) (hi : i < k) (n : ℕ) :
      R (G^[n] (a i)) (G^[n] (a (i+1))) ∧
      d.d (G^[n] (a i)) (G^[n] (a (i+1))) ≤ χ^[n] (d.d (a i) (a (i+1))) := by
    induction n with
    | zero => exact ⟨ha i hi, le_rfl⟩
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact ⟨hR _ _ ih.1, (hχ _ _ ih.1).trans (hm ih.2)⟩
  apply (d.eq_zero _ _).mp
  apply le_antisymm _ (d.nonneg _ _)
  apply vm_lower (vm_sum_null (range k) (fun i n => χ^[n] (d.d (a i) (a (i+1))))
    (fun i _ => hn _ (d.nonneg _ _)))
  intro n
  have hd (j : ℕ) (hj : j ≤ k) :
      d.d (G^[n] (a 0)) (G^[n] (a j)) ≤ ∑ i ∈ range j, χ^[n] (d.d (a i) (a (i+1))) := by
    induction j with
    | zero => simp [(d.eq_zero _ _).mpr rfl]
    | succ j ih =>
      rw [sum_range_succ]
      exact (d.triangle _ _ _).trans (add_le_add (ih (by omega)) (h j (by omega) n).2)
  simpa [Function.iterate_fixed h₀, Function.iterate_fixed hk] using hd k le_rfl

end Vm
