module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp

@[expose] public section
open scoped BigOperators
open SimpleGraph Polynomial
namespace IndependentDomination

/-- 独立支配集；每个未选顶点都有邻居被选中。 -/
def dr_good {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsIndepSet (s : Set V) ∧ ∀ v, v ∈ s ∨ ∃ w ∈ s, G.Adj v w

instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) : Decidable (dr_good G s) := by
  unfold dr_good; infer_instance

noncomputable def dr_poly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Polynomial ℕ :=
  ∑ s ∈ (Finset.univ : Finset (Finset V)).filter (dr_good G), X ^ s.card

abbrev dr_P (a b : ℕ) := Fin a ⊕ Fin b
def dr_size {a b : ℕ} (n : ℕ) : dr_P a b → ℕ := Sum.elim (fun _ => 1) (fun _ => n+1)
abbrev dr_V (a b n : ℕ) := Σ i : dr_P a b, Fin (dr_size n i)

def dr_graph (a b n : ℕ) : SimpleGraph (dr_V a b n) where
  Adj v w := v.1 ≠ w.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance {a b n : ℕ} : DecidableRel (dr_graph a b n).Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 ≠ w.1))
variable {a b n : ℕ}
private def dr_zero (i : dr_P a b) : dr_V a b n :=
  ⟨i, ⟨0, by cases i <;> simp [dr_size]⟩⟩

private def dr_part (i : dr_P a b) : Finset (dr_V a b n) :=
  Finset.univ.map ⟨Sigma.mk i, fun _ _ h => by simpa using h⟩

@[simp] private theorem dr_mem_part (i : dr_P a b) (v : dr_V a b n) :
    v ∈ dr_part i ↔ v.1 = i := by
  rcases v with ⟨j, v⟩
  constructor
  · intro h
    obtain ⟨w, _, e⟩ := Finset.mem_map.mp h
    exact (congrArg Sigma.fst e).symm
  · intro h
    change j = i at h; subst j
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

private theorem dr_part_inj : Function.Injective (dr_part (a := a) (b := b) (n := n)) := by
  intro i j h
  have hi : dr_zero i ∈ dr_part (n := n) i := by simp [dr_zero]
  rwa [h, dr_mem_part] at hi

/-- 每个独立支配集恰好是完整的一个分部。 -/
private theorem dr_sets (ha : 0 < a) :
    (Finset.univ : Finset (Finset (dr_V a b n))).filter (dr_good (dr_graph a b n)) =
      Finset.univ.image dr_part := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    let u : dr_V a b n := dr_zero (.inl ⟨0, ha⟩)
    obtain ⟨v, hv⟩ : ∃ v, v ∈ s := by
      rcases h.2 u with hu | ⟨w, hw, _⟩
      · exact ⟨u, hu⟩
      · exact ⟨w, hw⟩
    have hall (w : dr_V a b n) (hw : w ∈ s) : w.1 = v.1 := by
      by_contra hn
      exact h.1 hw hv (fun e => hn (congrArg Sigma.fst e)) hn
    refine ⟨v.1, ?_⟩
    ext w
    rw [dr_mem_part]
    refine ⟨fun hw => ?_, hall w⟩
    rcases h.2 w with hw' | ⟨t, ht, hadj⟩
    · exact hw'
    · exact (hadj (hw.trans (hall t ht).symm)).elim
  · rintro ⟨i, rfl⟩
    refine ⟨?_, fun v => ?_⟩
    · intro v hv w hw _
      exact fun h => h (((dr_mem_part i v).mp hv).trans ((dr_mem_part i w).mp hw).symm)
    · by_cases h : v.1 = i
      · exact Or.inl ((dr_mem_part i v).mpr h)
      · exact Or.inr ⟨dr_zero i, by simp [dr_zero], h⟩

@[simp] private theorem dr_card_part (i : dr_P a b) :
    (dr_part (n := n) i).card = dr_size n i := by
  rw [dr_part, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem dr_poly_formula (ha : 0 < a) :
    dr_poly (dr_graph a b n) = X * ((a : Polynomial ℕ) + (b : Polynomial ℕ) * X ^ n) := by
  rw [dr_poly, dr_sets ha, Finset.sum_image]
  · simp [dr_size, Fintype.sum_sum_type, nsmul_eq_mul, pow_succ, mul_add, mul_comm, mul_left_comm]
  · exact fun _ _ _ _ h => dr_part_inj h

private theorem dr_connected (ha : 0 < a) (hb : 0 < b) : (dr_graph a b n).Connected := by
  let i : dr_P a b := .inl ⟨0, ha⟩
  let j : dr_P a b := .inr ⟨0, hb⟩
  let _ : Nonempty (dr_V a b n) := ⟨dr_zero i⟩
  refine ⟨fun v w => ?_⟩
  by_cases h : v.1 = w.1
  · let k := if v.1 = i then j else i
    have hk : v.1 ≠ k := by
      dsimp [k]
      split
      · rename_i e
        rw [e]
        exact Sum.inl_ne_inr
      · assumption
    have hv : (dr_graph a b n).Adj v (dr_zero k) := hk
    have hw : (dr_graph a b n).Adj (dr_zero k) w := fun e => hk (h.trans e.symm)
    exact hv.reachable.trans hw.reachable
  · exact Adj.reachable h

/-- 所有有限连通简单图的非零独立支配多项式之复根。 -/
def dr_roots : Set ℂ := {z | ∃ (V : Type) (fV : Fintype V) (dV : DecidableEq V)
    (G : SimpleGraph V) (dG : DecidableRel G.Adj),
  letI := fV; letI := dV; letI := dG;
  G.Connected ∧ dr_poly G ≠ 0 ∧ (dr_poly G).eval₂ (Nat.castRingHom ℂ) z = 0}

private theorem dr_family_root (ha : 0 < a) (hb : 0 < b) {z : ℂ}
    (h : z * ((a : ℂ) + (b : ℂ) * z ^ n) = 0) : z ∈ dr_roots := by
  refine ⟨dr_V a b n, inferInstance, inferInstance, dr_graph a b n, inferInstance, dr_connected ha hb, ?_, ?_⟩
  · intro e
    rw [dr_poly_formula ha] at e
    have he := congrArg (Polynomial.eval (1 : ℕ)) e
    simp at he
    omega
  · rw [dr_poly_formula ha]; simpa using h

private theorem dr_rational_power (q : ℚ) (hq : 0 < q) {n : ℕ} {z : ℂ}
    (h : z ^ n = -(q : ℂ)) : z ∈ dr_roots := by
  let a := q.num.natAbs
  have ha : 0 < a := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hb := q.den_pos
  have hq' : (q : ℂ) = (a : ℂ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    have he : (a : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    rw [← he]; norm_cast
  apply dr_family_root (n := n) ha hb
  rw [h, hq']
  have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp; ring

/-- 对固定正整数 n，任意正半径可由正有理数的 n 次根任意逼近。 -/
private theorem dr_radius (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ ∃ ρ : ℝ, 0 < ρ ∧ |ρ-r| < δ ∧ ρ ^ n = (q : ℝ) := by
  let l := max (r-δ) 0
  have hl : 0 ≤ l := le_max_right _ _
  have hlr : l < r := max_lt (by linarith) hr
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (pow_lt_pow_left₀ hlr hl hn)
  have hpos : 0 < (q : ℝ) := lt_of_le_of_lt (pow_nonneg hl _) hq
  let ρ := (q : ℝ) ^ ((n : ℝ)⁻¹)
  have hp : 0 < ρ := Real.rpow_pos_of_pos hpos _
  have he : ρ ^ n = (q : ℝ) := Real.rpow_inv_natCast_pow hpos.le hn
  have h₁ : l < ρ := lt_of_pow_lt_pow_left₀ _ hp.le (he ▸ hq)
  have h₂ : ρ < r := lt_of_pow_lt_pow_left₀ _ hr.le (he ▸ hqr)
  exact ⟨q, by exact_mod_cast hpos, ρ, hp, abs_lt.mpr ⟨by linarith [le_max_left (r-δ) 0], by linarith⟩, he⟩

private theorem dr_angles (θ δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ t : ℝ, |t-θ| < δ ∧ Complex.exp ((t : ℂ)*Complex.I)^n = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*Real.pi/δ)
  have hn' : 0 < (n : ℝ) := (div_pos (by positivity) hδ).trans hn
  let c := θ * n / (2*Real.pi)
  let k := ⌊c⌋
  let t := (2*(k : ℝ)+1)*Real.pi/n
  have h₁ := Int.floor_le c
  have h₂ := Int.lt_floor_add_one c
  have hdiff : t-θ = (2*Real.pi/n)*((k : ℝ)+1/2-c) := by dsimp [t,c]; field_simp
  refine ⟨n, by exact_mod_cast hn'.ne', t, ?_, ?_⟩
  · rw [hdiff, abs_mul, abs_of_pos (div_pos (by positivity) hn')]
    have h : |(k : ℝ)+1/2-c| < 1 := abs_lt.mpr ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩
    calc
      _ < (2*Real.pi/n)*1 := mul_lt_mul_of_pos_left h (div_pos (by positivity) hn')
      _ < δ := by rw [mul_one, div_lt_iff₀ hn']; exact (div_lt_iff₀ hδ).mp hn |>.trans_eq (mul_comm _ _)
  · rw [← Complex.exp_nat_mul]
    have h : (n : ℂ)*((t : ℂ)*Complex.I) = (k : ℂ)*(2*Real.pi*Complex.I)+Real.pi*Complex.I := by
      dsimp [t]; push_cast
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hn'.ne')
      field_simp [hn0]
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- 复平面上的根稠密：连续极坐标映射和奇数倍 π 的角格点。 -/
theorem dr_complex_dense : Dense dr_roots := by
  rw [Metric.dense_iff]
  intro z ε hε
  by_cases hz : z = 0
  · subst z
    exact ⟨0, by simpa using hε, dr_family_root (a := 1) (b := 1) (n := 1) (by decide) (by decide) (by simp)⟩
  let p : ℝ × ℝ → ℂ := fun v => (v.1 : ℂ)*Complex.exp ((v.2 : ℂ)*Complex.I)
  have hp : Continuous p := by dsimp [p]; fun_prop
  obtain ⟨δ,hδ,hp⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := (‖z‖,z.arg))) ε hε
  obtain ⟨n,hn,t,ht,ht'⟩ := dr_angles z.arg δ hδ
  obtain ⟨q,hq,ρ,_,hρ,hρ'⟩ := dr_radius ‖z‖ δ (norm_pos_iff.mpr hz) hδ hn
  refine ⟨p (ρ,t), ?_, ?_⟩
  · have h := hp (x := (ρ,t)) (by simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hρ ht)
    simpa [p, Complex.norm_mul_exp_arg_mul_I] using h
  · apply dr_rational_power q hq (n := n)
    dsimp [p]
    rw [mul_pow, ht', ← Complex.ofReal_pow, hρ']
    push_cast; ring

/-- 实根的闭包恰为非正实数半轴；非零多项式的非负系数排除正实根。 -/
theorem dr_real_closure : closure {x : ℝ | (x : ℂ) ∈ dr_roots} = Set.Iic 0 := by
  apply le_antisymm (closure_minimal ?_ isClosed_Iic) ?_
  · rintro x ⟨V, fV, dV, G, dG, _, hP, hx⟩
    let _ := fV; let _ := dV; let _ := dG
    change x ≤ 0
    by_contra! hp
    let S := (Finset.univ : Finset (Finset V)).filter (dr_good G)
    have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => hP (by
      change (∑ s ∈ S, X ^ s.card) = 0
      rw [e, Finset.sum_empty])
    have hpos : 0 < ∑ s ∈ S, x ^ s.card := Finset.sum_pos (fun s _ => pow_pos hp _) hS
    change (Polynomial.eval₂RingHom (Nat.castRingHom ℂ) (x : ℂ)) (dr_poly G) = 0 at hx
    have h0 : ∑ s ∈ S, x ^ s.card = 0 := by
      rw [dr_poly, map_sum] at hx
      simp at hx; exact_mod_cast hx
    linarith
  · intro x hx
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show -x < -x+ε by linarith)
    have hqpos : 0 < q := by have : 0 < (q : ℝ) := lt_of_le_of_lt (neg_nonneg.mpr hx) hq; exact_mod_cast this
    refine ⟨-(q : ℝ), dr_rational_power q hqpos (n := 1) (by push_cast; simp), ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end IndependentDomination
