import MathlibEnv.PegBaseCore

/-!
# power-equation-gaps §2（续）：σ 循环置换与 base 组装

σ 循环置换标签 i↦i+1：保 B、固定 z、旋转剩余坐标、σ^[p]=id；
并组装 PegBase 全部字段（幂公式、中心元、metabelian）。
核心构造（单项式模、顶系数、半直积与常数项子类型 B）见 PegBaseCore。
-/

namespace Peg

open Finset
open scoped Nat Polynomial

section PegBaseConstruct

variable {p k : ℕ} [Fact p.Prime] [Fact (2 ≤ k)]

theorem peg_e_shift (i t : ZMod p) :
    peg_e p k (i + 1) t = peg_e p k i (t - 1) := by
  have e1 : (t - 1 = i) ↔ (t = i + 1) := by rw [sub_eq_iff_eq_add]
  have e2 : (t - 1 = i + 1) ↔ (t = i + 1 + 1) := by rw [sub_eq_iff_eq_add]
  simp only [peg_e, e1, e2]

theorem peg_e_unshift (i t : ZMod p) :
    peg_e p k (i - 1) t = peg_e p k i (t + 1) := by
  have e1 : (t + 1 = i) ↔ (t = i - 1) := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  have e2 : (t + 1 = i + 1) ↔ (t = i - 1 + 1) := by
    constructor
    · intro h
      have : t = i := by
        have := congrArg (· - 1) h
        simpa using this
      rw [this]; abel
    · intro h; rw [h]; abel
  simp only [peg_e, e1, e2]

/-- 标签循环置换在单项式上的作用：(i,e)↦(i+1, e∘(·-1))。 -/
def peg_shiftMon (m : PegMon p k) : PegMon p k :=
  peg_mon (peg_idx m + 1) (fun t => peg_exp m (t - 1))
    (by simp [peg_exp_idx])
    (fun t => le_trans (peg_exp_le m (t - 1)) (le_of_eq (peg_e_shift (peg_idx m) t).symm))

/-- 标签循环置换的逆在单项式上的作用。 -/
def peg_unshiftMon (m : PegMon p k) : PegMon p k :=
  peg_mon (peg_idx m - 1) (fun t => peg_exp m (t + 1))
    (by simp [peg_exp_idx])
    (fun t => le_trans (peg_exp_le m (t + 1)) (le_of_eq (peg_e_unshift (peg_idx m) t).symm))

@[simp] theorem peg_idx_shiftMon (m : PegMon p k) :
    peg_idx (peg_shiftMon m) = peg_idx m + 1 := rfl

@[simp] theorem peg_exp_shiftMon (m : PegMon p k) :
    peg_exp (peg_shiftMon m) = fun t => peg_exp m (t - 1) := rfl

@[simp] theorem peg_idx_unshiftMon (m : PegMon p k) :
    peg_idx (peg_unshiftMon m) = peg_idx m - 1 := rfl

@[simp] theorem peg_exp_unshiftMon (m : PegMon p k) :
    peg_exp (peg_unshiftMon m) = fun t => peg_exp m (t + 1) := rfl

theorem peg_shiftMon_zeroMon (i : ZMod p) :
    peg_shiftMon (peg_zeroMon (p := p) (k := k) i) = peg_zeroMon (p := p) (k := k) (i + 1) := by
  refine peg_mon_ext rfl ?_
  funext t
  simp [peg_zeroMon]

theorem peg_unshiftMon_zeroMon (i : ZMod p) :
    peg_unshiftMon (peg_zeroMon (p := p) (k := k) i) = peg_zeroMon (p := p) (k := k) (i - 1) := by
  refine peg_mon_ext rfl ?_
  funext t
  simp [peg_zeroMon]

theorem peg_shiftMon_unshiftMon (m : PegMon p k) :
    peg_shiftMon (peg_unshiftMon m) = m := by
  refine peg_mon_ext (by simp) ?_
  funext t
  simp

theorem peg_unshiftMon_shiftMon (m : PegMon p k) :
    peg_unshiftMon (peg_shiftMon m) = m := by
  refine peg_mon_ext (by simp) ?_
  funext t
  simp

/-- σ 在 V 上的作用。 -/
def peg_σV : Module.End (ZMod p) (PegV p k) where
  toFun v m := v (peg_shiftMon m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- σ⁻¹ 在 V 上的作用。 -/
def peg_τV : Module.End (ZMod p) (PegV p k) where
  toFun v m := v (peg_unshiftMon m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem peg_σV_apply (v : PegV p k) (m : PegMon p k) :
    peg_σV v m = v (peg_shiftMon m) := rfl

theorem peg_τV_apply (v : PegV p k) (m : PegMon p k) :
    peg_τV v m = v (peg_unshiftMon m) := rfl

theorem peg_σV_zv : peg_σV (peg_zv (p := p) (k := k)) = peg_zv := by
  funext m
  rw [peg_σV_apply, peg_zv_apply, peg_zv_apply]
  by_cases h : peg_exp m = peg_e p k (peg_idx m)
  · rw [if_pos h, if_pos]
    funext t
    show peg_exp m (t - 1) = peg_e p k (peg_idx m + 1) t
    rw [peg_e_shift, h]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    funext t
    have ht := congrFun h' (t + 1)
    simp only [peg_exp_shiftMon, peg_idx_shiftMon] at ht
    rw [peg_e_shift] at ht
    simpa using ht

theorem peg_σV_const (v : PegV p k) (i : ZMod p) :
    peg_const (peg_σV v) i = peg_const v (i + 1) := by
  unfold peg_const
  rw [peg_σV_apply, peg_shiftMon_zeroMon]

theorem peg_τV_const (v : PegV p k) (i : ZMod p) :
    peg_const (peg_τV v) i = peg_const v (i - 1) := by
  unfold peg_const
  rw [peg_τV_apply, peg_unshiftMon_zeroMon]

theorem peg_σV_X (j : ZMod p) (v : PegV p k) :
    peg_σV (peg_X (p := p) (k := k) (j + 1) v) =
      peg_X (p := p) (k := k) j (peg_σV v) := by
  funext m
  rw [peg_σV_apply]
  by_cases hexp : peg_exp m j = 0
  · rw [peg_X_apply_of_eq (by simp [hexp]), peg_X_apply_of_eq hexp]
  · have hf : ∀ t, (Pi.single j (1 : ℕ) : ZMod p → ℕ) t ≤ peg_exp m t := fun t => by
      by_cases ht : t = j
      · rw [ht]; simp [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne ht]
    have hf' : ∀ t, (Pi.single (j + 1) (1 : ℕ) : ZMod p → ℕ) t ≤
        peg_exp (peg_shiftMon m) t := fun t => by
      by_cases ht : t = j + 1
      · rw [ht]
        simp [Pi.single_eq_same, hexp]
        omega
      · simp [Pi.single_eq_of_ne ht]
    rw [peg_X_apply_of_ne (by simp [hexp]) hf', peg_X_apply_of_ne hexp hf,
      peg_σV_apply]
    congr 1
    refine peg_mon_ext (by simp) ?_
    funext t
    simp only [peg_exp_subMon, peg_exp_shiftMon, Pi.sub_apply, Pi.single_apply]
    by_cases ht : t = j + 1
    · rw [if_pos ht, if_pos (by rw [ht]; abel : t - 1 = j)]
    · rw [if_neg ht, if_neg (by
        intro hcon
        apply ht
        rw [← hcon]; abel)]

theorem peg_σV_factor (j : ZMod p) (a : ℕ) (v : PegV p k) :
    peg_σV (((1 + peg_X (p := p) (k := k) (j + 1)) ^ a) v) =
      ((1 + peg_X (p := p) (k := k) j) ^ a) (peg_σV v) := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have hstep : ∀ w : PegV p k,
        peg_σV ((1 + peg_X (p := p) (k := k) (j + 1)) w) =
          (1 + peg_X (p := p) (k := k) j) (peg_σV w) := by
      intro w
      simp only [LinearMap.add_apply, Module.End.one_apply, map_add, peg_σV_X]
    rw [hstep, ih]

theorem peg_prod_σV (s : Finset (ZMod p)) (u : ZMod p → ZMod (p ^ (k - 1)))
    (hc : (s : Set (ZMod p)).Pairwise (Function.onFun Commute
      (fun j => (1 + peg_X (p := p) (k := k) (j + 1)) ^ (u (j + 1)).val)))
    (hc' : (s : Set (ZMod p)).Pairwise (Function.onFun Commute
      (fun j => (1 + peg_X (p := p) (k := k) j) ^ (u (j + 1)).val)))
    (v : PegV p k) :
    peg_σV (s.noncommProd
        (fun j => (1 + peg_X (p := p) (k := k) (j + 1)) ^ (u (j + 1)).val) hc v) =
      s.noncommProd (fun j => (1 + peg_X (p := p) (k := k) j) ^ (u (j + 1)).val) hc'
        (peg_σV v) := by
  revert hc hc' v
  induction s using Finset.cons_induction with
  | empty =>
    intro hc hc' v
    simp
  | cons a s ha ih =>
    intro hc hc' v
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons, Module.End.mul_apply,
      Module.End.mul_apply, peg_σV_factor, ih]

theorem peg_noncommProd_shift (F : ZMod p → Module.End (ZMod p) (PegV p k))
    (hc : ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).Pairwise
      (Function.onFun Commute (fun j => F (j + 1))))
    (hc' : ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)).Pairwise
      (Function.onFun Commute F)) :
    Finset.univ.noncommProd (fun j => F (j + 1)) hc =
      Finset.univ.noncommProd F hc' := by
  have h1 : Finset.univ.val.map (fun j : ZMod p => j + 1) = Finset.univ.val := by
    have h := Finset.map_univ_equiv (Equiv.addRight (1 : ZMod p))
    have h2 := congrArg Finset.val h
    rw [Finset.map_val] at h2
    exact h2
  have hmap : Finset.univ.val.map (fun j => F (j + 1)) = Finset.univ.val.map F := by
    calc Finset.univ.val.map (fun j => F (j + 1))
        = (Finset.univ.val.map (fun j : ZMod p => j + 1)).map F := by
          rw [Multiset.map_map]
          rfl
      _ = Finset.univ.val.map F := by rw [h1]
  simp only [Finset.noncommProd, hmap]

theorem peg_σV_A (u : ZMod p → ZMod (p ^ (k - 1))) (v : PegV p k) :
    peg_σV (peg_A u v) = peg_A (fun i => u (i + 1)) (peg_σV v) := by
  unfold peg_A
  rw [← peg_noncommProd_shift
    (fun j => (1 + peg_X (p := p) (k := k) j) ^ (u j).val)
    (by
      intro a _ b _ _
      exact peg_commute_factor _ _ (a + 1) (b + 1))
    (peg_pairwise_factor u)]
  exact peg_prod_σV Finset.univ u _ _ v

/-- σ 在半直积上的作用。 -/
def peg_σG (g : PegG p k) : PegG p k := ⟨peg_σV g.1, fun i => g.2 (i + 1)⟩

/-- σ⁻¹ 在半直积上的作用。 -/
def peg_τG (g : PegG p k) : PegG p k := ⟨peg_τV g.1, fun i => g.2 (i - 1)⟩

theorem peg_σG_mul (g h : PegG p k) : peg_σG (g * h) = peg_σG g * peg_σG h := by
  apply PegG.ext
  · show peg_σV (g.1 + peg_A g.2 h.1) =
      peg_σV g.1 + peg_A (fun i => g.2 (i + 1)) (peg_σV h.1)
    rw [map_add, peg_σV_A]
  · funext i
    rfl

theorem peg_τG_σG (g : PegG p k) : peg_τG (peg_σG g) = g := by
  apply PegG.ext
  · funext m
    show g.1 (peg_shiftMon (peg_unshiftMon m)) = g.1 m
    rw [peg_shiftMon_unshiftMon]
  · funext i
    show g.2 (i - 1 + 1) = g.2 i
    rw [sub_add_cancel]

theorem peg_σG_τG (g : PegG p k) : peg_σG (peg_τG g) = g := by
  apply PegG.ext
  · funext m
    show g.1 (peg_unshiftMon (peg_shiftMon m)) = g.1 m
    rw [peg_unshiftMon_shiftMon]
  · funext i
    show g.2 (i + 1 - 1) = g.2 i
    rw [add_sub_cancel_right]

/-- σ：B 的自同构，循环置换标签。 -/
def peg_σB : PegB p k ≃* PegB p k where
  toFun b := ⟨peg_σG b.1, by
    intro i
    show peg_const (peg_σV b.1.1) i = peg_red (b.1.2 (i + 1))
    rw [peg_σV_const, b.2 (i + 1)]⟩
  invFun b := ⟨peg_τG b.1, by
    intro i
    show peg_const (peg_τV b.1.1) i = peg_red (b.1.2 (i - 1))
    rw [peg_τV_const, b.2 (i - 1)]⟩
  left_inv b := Subtype.ext (peg_τG_σG b.1)
  right_inv b := Subtype.ext (peg_σG_τG b.1)
  map_mul' a b := Subtype.ext (peg_σG_mul a.1 b.1)

theorem peg_σB_val (b : PegB p k) : (peg_σB b).1 = peg_σG b.1 := rfl

theorem peg_e_iterate_le (n : ℕ) (i t : ZMod p) :
    peg_e p k i (t - (n : ZMod p)) ≤ peg_e p k (i + (n : ZMod p)) t := by
  induction n generalizing i t with
  | zero => simp
  | succ n ih =>
    have h1 : peg_e p k (i + ((n + 1 : ℕ) : ZMod p)) t =
        peg_e p k (i + (n : ZMod p)) (t - 1) := by
      have hi : i + ((n + 1 : ℕ) : ZMod p) = (i + (n : ZMod p)) + 1 := by
        push_cast
        abel
      rw [hi, peg_e_shift]
    rw [h1]
    have ht : t - ((n + 1 : ℕ) : ZMod p) = (t - 1) - (n : ZMod p) := by
      push_cast
      abel
    rw [ht]
    exact ih i (t - 1)

theorem peg_shiftMon_iterate (n : ℕ) (m : PegMon p k) :
    peg_shiftMon^[n] m =
      peg_mon (peg_idx m + (n : ZMod p)) (fun t => peg_exp m (t - (n : ZMod p)))
        (by simp [peg_exp_idx])
        (fun t => le_trans (peg_exp_le m (t - (n : ZMod p)))
          (peg_e_iterate_le n (peg_idx m) t)) := by
  induction n generalizing m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine peg_mon_ext (by simp) ?_
    funext t
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    refine peg_mon_ext ?_ ?_
    · simp only [peg_idx_shiftMon, peg_idx_mon]
      show peg_idx m + (n : ZMod p) + 1 = peg_idx m + ((n + 1 : ℕ) : ZMod p)
      push_cast
      abel
    · funext t
      simp only [peg_exp_shiftMon, peg_exp_mon]
      show peg_exp m (t - 1 - (n : ZMod p)) = peg_exp m (t - ((n + 1 : ℕ) : ZMod p))
      congr 1
      push_cast
      abel

theorem peg_σV_iterate_apply (n : ℕ) (v : PegV p k) (m : PegMon p k) :
    (peg_σV^[n] v) m = v (peg_shiftMon^[n] m) := by
  induction n generalizing v m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, peg_σV_apply, ih]

theorem peg_σB_iterate_val (n : ℕ) (b : PegB p k) :
    (peg_σB^[n] b).1 = ⟨peg_σV^[n] b.1.1, fun i => b.1.2 (i + (n : ZMod p))⟩ := by
  induction n generalizing b with
  | zero =>
    apply PegG.ext
    · rfl
    · funext i
      simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', peg_σB_val, ih]
    apply PegG.ext
    · show peg_σV (peg_σV^[n] b.1.1) = peg_σV^[n + 1] b.1.1
      rw [Function.iterate_succ_apply']
    · funext i
      show b.1.2 (i + 1 + (n : ZMod p)) = b.1.2 (i + ((n + 1 : ℕ) : ZMod p))
      congr 1
      push_cast
      abel

/-- σ^[p]=id：标签置换 p 次回到原处。 -/
theorem peg_σB_pow_p (b : PegB p k) : peg_σB^[p] b = b := by
  apply Subtype.ext
  rw [peg_σB_iterate_val]
  apply PegG.ext
  · funext m
    show (peg_σV^[p] b.1.1) m = b.1.1 m
    rw [peg_σV_iterate_apply, peg_shiftMon_iterate]
    have hmon : peg_mon (peg_idx m + (p : ZMod p))
        (fun t => peg_exp m (t - (p : ZMod p)))
        (by simp [peg_exp_idx])
        (fun t => le_trans (peg_exp_le m (t - (p : ZMod p)))
          (peg_e_iterate_le p (peg_idx m) t)) = m := by
      refine peg_mon_ext ?_ ?_
      · simp
      · funext t
        simp
    rw [hmon]
  · funext i
    simp

instance peg_fintypeG : Fintype (PegG p k) :=
  Fintype.ofEquiv _ ⟨fun x => ⟨x.1, x.2⟩, fun g => (g.1, g.2), fun _ => rfl, fun _ => rfl⟩

instance peg_fintypeB : Fintype (PegB p k) := Subtype.fintype _

theorem peg_Lmap_mul (a b : PegB p k) :
    peg_Lmap (a * b) = peg_Lmap a + peg_Lmap b := by
  funext i
  show peg_red ((a.1 * b.1).2 i) = peg_red (a.1.2 i) + peg_red (b.1.2 i)
  rw [peg_mulG_snd, Pi.add_apply, peg_red_add]

theorem peg_Lmap_one : peg_Lmap (1 : PegB p k) = 0 := by
  funext i
  show peg_red ((1 : PegG p k).2 i) = 0
  rw [peg_oneG_snd]
  simp [peg_red_zero]

theorem peg_Lmap_surj : Function.Surjective (peg_Lmap (p := p) (k := k)) := by
  intro w
  refine ⟨⟨⟨fun m => if peg_exp m = 0 then w (peg_idx m) else 0,
    fun i => ((w i).val : ZMod (p ^ (k - 1)))⟩, ?_⟩, ?_⟩
  · intro i
    show peg_const (fun m => if peg_exp m = 0 then w (peg_idx m) else 0) i =
      peg_red (((w i).val : ZMod (p ^ (k - 1))))
    unfold peg_const
    simp only [peg_zeroMon, peg_idx_mon, peg_exp_mon, Pi.zero_apply, if_true]
    rw [peg_red_natCast, ZMod.natCast_zmod_val]
  · funext i
    show peg_red (((w i).val : ZMod (p ^ (k - 1)))) = w i
    rw [peg_red_natCast, ZMod.natCast_zmod_val]

theorem peg_zB_ne : peg_zB (p := p) (k := k) ≠ 1 := by
  intro h
  have h2 := congrArg (fun b : PegB p k => b.1.1 (peg_topMon (p := p) (k := k) 0)) h
  simp only [peg_zB, peg_oneB_val, peg_oneG_fst, Pi.zero_apply] at h2
  rw [peg_zv_topMon] at h2
  exact peg_C_ne h2

theorem peg_pow_zG (n : ℕ) :
    (⟨peg_zv, 0⟩ : PegG p k) ^ n = ⟨n • peg_zv, 0⟩ := by
  rw [peg_powG]
  apply PegG.ext
  · show (∑ s ∈ Finset.range n, peg_A (s • (0 : ZMod p → ZMod (p ^ (k - 1))))
        (peg_zv (p := p) (k := k))) = n • peg_zv
    simp [peg_A_zero]
  · simp

theorem peg_zB_pow : peg_zB (p := p) (k := k) ^ p = 1 := by
  apply Subtype.ext
  rw [peg_val_powB]
  show (⟨peg_zv, 0⟩ : PegG p k) ^ p = 1
  rw [peg_pow_zG]
  apply PegG.ext
  · funext m
    show (p • peg_zv (p := p) (k := k)) m = (0 : PegV p k) m
    simp [nsmul_eq_mul]
  · rfl

theorem peg_zB_central (b : PegB p k) : peg_zB * b = b * peg_zB := by
  apply Subtype.ext
  show (⟨peg_zv, 0⟩ : PegG p k) * b.1 = b.1 * ⟨peg_zv, 0⟩
  apply PegG.ext
  · rw [peg_mulG_fst, peg_mulG_fst, peg_A_zero, peg_A_zv]
    simp [add_comm]
  · rw [peg_mulG_snd, peg_mulG_snd]
    simp [add_comm]

theorem peg_Lmap_zB : peg_Lmap (peg_zB (p := p) (k := k)) = 0 := by
  funext i
  show peg_red ((0 : ZMod p → ZMod (p ^ (k - 1))) i) = 0
  simp [peg_red_zero]

/-- 幂公式：b^q = z^{∏_i L_i(b)}。 -/
theorem peg_pow_formula (b : PegB p k) :
    b ^ (p ^ (k - 1)) = peg_zB ^ (∏ i, peg_Lmap b i).val := by
  apply Subtype.ext
  rw [peg_val_powB, peg_val_powB, peg_powG_q]
  show (⟨((peg_A b.1.2 - 1) ^ (p ^ (k - 1) - 1)) b.1.1, 0⟩ : PegG p k) =
    (⟨peg_zv, 0⟩ : PegG p k) ^ (∏ i, peg_Lmap b i).val
  rw [peg_pow_zG]
  apply PegG.ext
  · funext m
    show (((peg_A b.1.2 - 1) ^ (p ^ (k - 1) - 1)) b.1.1) m =
      ((∏ i, peg_Lmap b i).val • peg_zv (p := p) (k := k)) m
    rw [peg_A_sub_one_pow_apply,
      show ((∏ i, peg_Lmap b i).val • peg_zv (p := p) (k := k)) m =
        (∏ i, peg_Lmap b i).val • peg_zv m from rfl,
      peg_zv_apply]
    by_cases hexp : peg_exp m = peg_e p k (peg_idx m)
    · rw [if_pos hexp, if_pos hexp]
      have hconst : b.1.1 (peg_zeroMon (peg_idx m)) = peg_red (b.1.2 (peg_idx m)) :=
        b.2 (peg_idx m)
      rw [hconst, nsmul_eq_mul, ZMod.natCast_zmod_val]
      have hprod : (∏ j, peg_red (b.1.2 j) ^ (peg_e p k (peg_idx m) j)) *
          peg_red (b.1.2 (peg_idx m)) = ∏ i, peg_Lmap b i :=
        peg_prod_red_e_mul b.1.2 (peg_idx m)
      calc peg_C p k * (∏ j, peg_red (b.1.2 j) ^ (peg_e p k (peg_idx m) j)) *
            peg_red (b.1.2 (peg_idx m))
          = peg_C p k * ((∏ j, peg_red (b.1.2 j) ^ (peg_e p k (peg_idx m) j)) *
              peg_red (b.1.2 (peg_idx m))) := by ring
        _ = (∏ i, peg_Lmap b i) * peg_C p k := by rw [hprod]; ring
    · rw [if_neg hexp, if_neg hexp, smul_zero]
  · rfl

theorem peg_σB_zB : peg_σB (peg_zB (p := p) (k := k)) = peg_zB := by
  apply Subtype.ext
  rw [peg_σB_val]
  show peg_σG (⟨peg_zv, 0⟩ : PegG p k) = ⟨peg_zv, 0⟩
  apply PegG.ext
  · exact peg_σV_zv
  · funext i
    rfl

theorem peg_σB_Lmap (b : PegB p k) :
    peg_Lmap (peg_σB b) = peg_shift (peg_Lmap b) := by
  funext i
  rfl

/-- B metabelian：导出列第二项平凡（换位子落在 V 分量内，该处交换）。 -/
theorem peg_dl_B : peg_dl_le 2 (PegB p k) := by
  let psi : PegB p k →* Multiplicative (ZMod p → ZMod (p ^ (k - 1))) :=
    { toFun := fun b => Multiplicative.ofAdd b.1.2
      map_one' := rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd ((a * b).1.2) =
          Multiplicative.ofAdd a.1.2 * Multiplicative.ofAdd b.1.2
        rw [peg_mulB_val, peg_mulG_snd]
        rfl }
  have hker : ∀ b : PegB p k, b ∈ psi.ker ↔ b.1.2 = 0 := by
    intro b
    rw [MonoidHom.mem_ker]
    show Multiplicative.ofAdd b.1.2 = 1 ↔ b.1.2 = 0
    constructor
    · intro h
      have h2 := congrArg Multiplicative.toAdd h
      simpa using h2
    · intro h
      rw [h]
      rfl
  have hD1 : Subgroup.derivedSeries (PegB p k) 1 ≤ psi.ker := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
    rw [Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
    calc psi x * psi y * (psi x)⁻¹ * (psi y)⁻¹
        = psi y * psi x * (psi x)⁻¹ * (psi y)⁻¹ := by rw [mul_comm (psi x) (psi y)]
      _ = 1 := by group
  unfold peg_dl_le
  apply eq_bot_iff.mpr
  calc Subgroup.derivedSeries (PegB p k) 2
      = ⁅Subgroup.derivedSeries (PegB p k) 1,
          Subgroup.derivedSeries (PegB p k) 1⁆ :=
        Subgroup.derivedSeries_succ _ _
    _ ≤ ⁅psi.ker, psi.ker⁆ := Subgroup.commutator_mono hD1 hD1
    _ ≤ ⊥ := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        rw [Subgroup.mem_bot, commutatorElement_def]
        have hx2 : x.1.2 = 0 := (hker x).mp hx
        have hy2 : y.1.2 = 0 := (hker y).mp hy
        have hcomm : x * y = y * x := by
          apply Subtype.ext
          apply PegG.ext
          · show (x.1 * y.1).1 = (y.1 * x.1).1
            rw [peg_mulG_fst, peg_mulG_fst, hx2, hy2, peg_A_zero]
            simp [add_comm]
          · show (x.1 * y.1).2 = (y.1 * x.1).2
            rw [peg_mulG_snd, peg_mulG_snd, hx2, hy2]

        calc x * y * x⁻¹ * y⁻¹ = y * x * x⁻¹ * y⁻¹ := by rw [hcomm]
          _ = 1 := by group

/-- §2 base 存在（Fact 形式）。 -/
theorem peg_base_exists' :
    ∃ (B : Type) (_ : Group B) (_ : Fintype B), Nonempty (PegBase p k B) :=
  ⟨PegB p k, peg_groupB, peg_fintypeB, ⟨{
    z := peg_zB
    L := peg_Lmap
    hL_mul := peg_Lmap_mul
    hL_one := peg_Lmap_one
    σ := peg_σB
    hz_ne := peg_zB_ne
    hz_pow := peg_zB_pow
    hz_central := peg_zB_central
    hL_surj := peg_Lmap_surj
    hL_z := peg_Lmap_zB
    hpow := peg_pow_formula
    hσ_z := peg_σB_zB
    hσ_L := peg_σB_Lmap
    hσ_pow := peg_σB_pow_p
    hdl := peg_dl_B }⟩⟩

end PegBaseConstruct

/-- §2 metabelian base B 存在：z 中心阶 p、L 满射、b^q=z^{∏L_i(b)}、
σ 旋转剩余坐标、固定 z、σ^[p]=id、dl≤2。 -/
theorem peg_base_exists (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    ∃ (B : Type) (_ : Group B) (_ : Fintype B), Nonempty (@PegBase p k ⟨hp.ne_zero⟩ B _ _) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 ≤ k) := ⟨hk⟩
  exact peg_base_exists'

end Peg
