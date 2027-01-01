module

public import WheelGraph
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

@[expose] public section
open Finset SimpleGraph Polynomial
open scoped BigOperators
namespace WheelDomination

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
local notation "N" => Fintype.card V

/-- 至少 k 点连通：删除少于 k 个顶点仍连通；完全图取 n-1。 -/
def wd_kconn (k : ℕ) : Prop :=
  k < N ∧ ∀ T : Finset V, T.card < k → (G.induce (↑(Tᶜ : Finset V) : Set V)).Connected

instance (k : ℕ) : Decidable (wd_kconn G k) := by unfold wd_kconn; infer_instance

/-- 最大的实际点连通度。 -/
def wd_kappa : ℕ := Nat.findGreatest (wd_kconn G) (N-1)

theorem wd_kappa_max {k : ℕ} (h : wd_kconn G k) : k ≤ wd_kappa G :=
  Nat.le_findGreatest (by have := h.1; omega) h

theorem wd_kappa_spec (hN : 2 ≤ N) (hG : G.Connected) :
    0 < wd_kappa G ∧ wd_kconn G (wd_kappa G) := by
  have h1 : wd_kconn G 1 := by
    refine ⟨by omega,?_⟩
    intro T hT
    have ht : T=∅ := card_eq_zero.mp (by omega)
    subst T
    have he : (↑((∅ : Finset V)ᶜ) : Set V) = Set.univ := by simp
    rw [he]
    exact (G.induceUnivIso.connected_iff).2 hG
  exact ⟨Nat.le_findGreatest (by omega : 1≤N-1) h1,Nat.findGreatest_spec (by omega : 1≤N-1) h1⟩

/-- 小于点连通度的删除集，其补集既连通又支配。 -/
theorem wd_large_good {k : ℕ} (h : wd_kconn G k) (S : Finset V) (hs : Sᶜ.card < k) :
    wd_good G S := by
  have hc := h.2 Sᶜ hs
  have he : (↑((Sᶜ)ᶜ) : Set V) = ↑S := by simp
  have hc' : (G.induce (S : Set V)).Connected := he ▸ hc
  obtain ⟨⟨u,hu⟩⟩ := (show Nonempty (S : Set V) from hc'.nonempty)
  change u∈S at hu
  refine ⟨⟨u,hu⟩,?_,hc'.preconnected⟩
  intro v hv
  by_contra! hd
  let T := Sᶜ.erase v
  have hT : T.card < k := card_erase_le.trans_lt hs
  have hg := (h.2 T hT).preconnected
  have hv' : v ∈ (Tᶜ : Finset V) := by simp [T]
  have hu' : u ∈ (Tᶜ : Finset V) := by simp [T,hu]
  let a : (↑(Tᶜ : Finset V) : Set V) := ⟨v,hv'⟩
  let b : (↑(Tᶜ : Finset V) : Set V) := ⟨u,hu'⟩
  have H := hg a b
  rw [reachable_iff_reflTransGen] at H
  have H' : ∀ w : (↑(Tᶜ : Finset V) : Set V), Relation.ReflTransGen ((G.induce (↑(Tᶜ : Finset V) : Set V)).Adj) a w → w.val=v := by
    intro w hh
    induction hh with
    | refl => rfl
    | @tail y z _ hy ih =>
      have hz : G.Adj v z.val := ih ▸ hy
      have hz' : z.val ∈ S ∨ z.val=v := by
        have := z.property
        change z.val∈Tᶜ at this
        simpa [T,or_comm] using this
      rcases hz' with hz'|hz'
      · exact (hd z.val hz' hz).elim
      · exact hz'
  have E : u=v := H' b H
  exact hv (E ▸ hu)

omit [DecidableEq V] in
/-- 所有子集的权重和；下文用于纸稿的移位与二项式系数计数。 -/
theorem wd_all_weight {R : Type} [CommSemiring R] (z : R) : (∑ S : Finset V, z^S.card) = (1+z)^N := by
  rw [← powerset_univ,sum_powerset_apply_card,add_comm 1 z]
  simpa only [card_univ,one_pow,mul_one,nsmul_eq_mul,mul_comm] using (add_pow z 1 N).symm

def wd_bad {R : Type} [CommRing R] (t : R) : R :=
  ∑ S ∈ (univ : Finset (Finset V)).filter (fun S => ¬wd_good G S), (t-1)^S.card

/-- D_c(t−1)+坏集多项式=t^n。小删除集不会出现于坏集。 -/
theorem wd_shift {R : Type} [CommRing R] (t : R) : wd_gen G (t-1)+wd_bad G t = t^N := by
  unfold wd_gen wd_bad
  rw [sum_filter_add_sum_filter_not,wd_all_weight]
  congr 1; ring

theorem wd_bad_degree {k : ℕ} (h : wd_kconn G k) :
    (wd_bad G (X : ℂ[X])).natDegree ≤ N-k := by
  unfold wd_bad
  apply natDegree_sum_le_of_forall_le
  intro S hS
  have hs := (mem_filter.mp hS).2
  have hbad : k ≤ Sᶜ.card := by
    by_contra! hh
    exact hs (wd_large_good G h S hh)
  have hn : S.card ≤ N-k := by rw [card_compl] at hbad; have := S.card_le_univ; omega
  rw [natDegree_pow,show (X-(1:ℂ[X]))=X-C 1 by rw [C_1],natDegree_X_sub_C,mul_one]
  exact hn

omit [DecidableEq V] in
theorem wd_choose_total (l : ℕ) :
    (∑ S : Finset V, S.card.choose l) = (Nat.choose N l) * 2^(N-l) := by
  have H := wd_all_weight (V := V) (X + (1 : ℕ[X]))
  have E : 1+(X+1 : ℕ[X]) = X+C 2 := by rw [← C_1,show (2:ℕ)=1+1 by decide,map_add]; ac_rfl
  rw [E] at H
  have H' := congrArg (fun p : ℕ[X] => p.coeff l) H
  simpa only [finsetSum_coeff,coeff_X_add_one_pow,coeff_X_add_C_pow,Nat.cast_id,mul_comm] using H'

theorem wd_bad_coeff (l : ℕ) :
    ‖(wd_bad G (X : ℂ[X])).coeff l‖ ≤ (Nat.choose N l : ℝ)*2^(N-l) := by
  let F : Finset (Finset V) := univ.filter (fun S => ¬wd_good G S)
  have HC (S : Finset V) : ‖((X-(1:ℂ[X]))^S.card).coeff l‖ = (S.card.choose l : ℝ) := by
    rw [show (X-(1:ℂ[X])) = X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow,norm_mul,Complex.norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  have H : ‖∑ S ∈ F, ((X-(1:ℂ[X]))^S.card).coeff l‖ ≤ ∑ S ∈ F, (S.card.choose l : ℝ) := by
    have h := norm_sum_le (s:=F) (f:=fun S => ((X-(1:ℂ[X]))^S.card).coeff l)
    simpa only [HC] using h
  have H1 : ∑ S ∈ F, (S.card.choose l : ℝ) ≤ ∑ S : Finset V, (S.card.choose l : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (show F ⊆ univ from filter_subset _ _) (fun S _ _ => Nat.cast_nonneg _)
  have H2 : (∑ S : Finset V, (S.card.choose l : ℝ)) = (Nat.choose N l : ℝ)*2^(N-l) := by
    exact_mod_cast wd_choose_total (V:=V) l
  unfold wd_bad
  rw [finsetSum_coeff]
  exact H.trans (H1.trans_eq H2)

/-- 纸稿使用的标准二项式系数估计，由指数级数的一项推出。 -/
theorem wd_choose_exp (n k : ℕ) (hk : 0<k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n:ℝ)/(k:ℝ))^k := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have h := Real.pow_div_factorial_le_exp (x := (k:ℝ)) hk'.le k
  rw [show (k:ℝ)=(k:ℝ)*1 by ring,Real.exp_nat_mul,mul_one] at h
  calc
    _ ≤ (n:ℝ)^k / (k.factorial:ℝ) := Nat.choose_le_pow_div k n
    _ = ((n:ℝ)/(k:ℝ))^k * ((k:ℝ)^k/(k.factorial:ℝ)) := by rw [div_pow]; field_simp
    _ ≤ ((n:ℝ)/(k:ℝ))^k*(Real.exp 1)^k := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- 有限几何尾严格小于 1。 -/
theorem wd_geom_tail (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    ∑ j ∈ range (n-k+1), (1/2:ℝ)^(n-j) < 1 := by
  have h : (∑ j ∈ range (n-k+1), (1/2:ℝ)^(n-j)) = ∑ l ∈ Icc k n, (1/2:ℝ)^l := by
    apply sum_bij (fun j _ => n-j)
    · intro j hj; rw [mem_range] at hj; exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro a ha b hb e; rw [mem_range] at ha hb; omega
    · intro l hl; rw [mem_Icc] at hl; exact ⟨n-l,mem_range.mpr (by omega),by omega⟩
    · intro j hj; rfl
  rw [h]
  have hsub : Icc k n ⊆ (range (n+1)).erase 0 := by intro x hx; simp at hx ⊢; omega
  have H := sum_le_sum_of_subset_of_nonneg (f := fun l => (1/2:ℝ)^l) hsub (fun i _ _ => by positivity)
  have hg : (∑ j ∈ range (n+1), (1/2:ℝ)^j) < 2 := by
    have he := geom_sum_mul_neg (1/2:ℝ) (n+1)
    have hp : 0 < (1/2:ℝ)^(n+1) := by positivity
    norm_num at he; linarith
  have he := Finset.sum_erase_add (range (n+1)) (fun l => (1/2:ℝ)^l) (mem_range.mpr (show 0<n+1 by omega))
  simp only [pow_zero] at he
  linarith

/-- 原纸稿的根界：真实 k-点连通图，每个连通支配根都在半径 4en/k 内。 -/
theorem wd_connected_root_bound {k : ℕ} (hk : 0<k) (hc : wd_kconn G k)
    (z : ℂ) (hz : wd_gen G z=0) : ‖z+1‖ < 4*Real.exp 1*(N:ℝ)/(k:ℝ) := by
  let t : ℂ := z+1
  let r : ℝ := ‖t‖
  let B := wd_bad G (X : ℂ[X])
  have hkn : k ≤ N := by have := hc.1; omega
  have hdeg : B.natDegree ≤ N-k := wd_bad_degree G hc
  have he : B.eval t = t^N := by
    have H := wd_shift G t
    rw [show t-1=z by dsimp [t]; ring,hz,zero_add] at H
    simpa [B,wd_bad,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_sub] using H
  change r < _
  by_contra! hr
  have hn : 0<N := by omega
  have hr0 : 0<r := lt_of_lt_of_le (by positivity) hr
  have hrN : 0<r^N := by positivity
  have hsum : (∑ l ∈ range (N-k+1), ‖B.coeff l‖*r^l) ≥ r^N := by
    have H := congrArg norm he
    rw [Complex.norm_pow,Polynomial.eval_eq_sum_range' (p:=B) (n:=N-k+1) (by omega) t] at H
    rw [← H]
    exact (norm_sum_le _ _).trans_eq (by simp [r])
  have Hterm (l : ℕ) (hl : l < N-k+1) : ‖B.coeff l‖*r^l/r^N ≤ (1/2:ℝ)^(N-l) := by
    let j := N-l
    have hj : k≤j := by dsimp [j]; omega
    have hj0 : 0<j := hk.trans_le hj
    have hlN : l≤N := by omega
    have heq : l+j=N := by dsimp [j]; omega
    have hj' : 0<(j:ℝ) := by exact_mod_cast hj0
    have hjk : (k:ℝ)≤j := by exact_mod_cast hj
    have hk' : 0<(k:ℝ) := by exact_mod_cast hk
    have hpow : r^N=r^l*r^j := by rw [← pow_add,heq]
    have hcoef : ‖B.coeff l‖ ≤ (Nat.choose N j : ℝ)*2^j := by
      simpa only [B,j,Nat.choose_symm hlN] using wd_bad_coeff G l
    calc
      _ = ‖B.coeff l‖/r^j := by rw [hpow]; field_simp
      _ ≤ ((Nat.choose N j : ℝ)*2^j)/r^j := div_le_div_of_nonneg_right hcoef (by positivity)
      _ ≤ ((Real.exp 1*(N:ℝ)/(j:ℝ))^j*2^j)/r^j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (wd_choose_exp N j hj0) (by positivity)) (by positivity)
      _ = (2*Real.exp 1*(N:ℝ)/((j:ℝ)*r))^j := by rw [← mul_pow,← div_pow]; congr 1; field_simp
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity) _ _
        rw [div_le_iff₀ (by positivity)]
        have H := (div_le_iff₀ hk').mp hr
        nlinarith [mul_le_mul_of_nonneg_right hjk hr0.le]
  have H1 : 1 ≤ (∑ l ∈ range (N-k+1), ‖B.coeff l‖*r^l)/r^N := by rw [le_div_iff₀ hrN,one_mul]; exact hsum
  rw [Finset.sum_div] at H1
  have H2 := sum_le_sum (fun l hl => Hterm l (mem_range.mp hl))
  exact (not_lt_of_ge (H1.trans H2)) (wd_geom_tail N k hk hkn)

theorem wd_gen_eval_poly (z : ℂ) :
    (wd_gen G (X : ℕ[X])).eval₂ (Nat.castRingHom ℂ) z = wd_gen G z := by
  change (eval₂RingHom (Nat.castRingHom ℂ) z) _ = _
  simp [wd_gen,map_sum,map_pow]

/-- 以真正顶点连通度与实际连通支配多项式的根表述最终命题。 -/
theorem wd_vertex_connectivity_root_bound (hN : 2≤N) (hG : G.Connected) (z : ℂ)
    (hz : (wd_gen G (X : ℕ[X])).eval₂ (Nat.castRingHom ℂ) z=0) :
    ‖z+1‖ < 4*Real.exp 1*(N:ℝ)/(wd_kappa G:ℝ) :=
  wd_connected_root_bound G (wd_kappa_spec G hN hG).1 (wd_kappa_spec G hN hG).2 z ((wd_gen_eval_poly G z) ▸ hz)

end WheelDomination
