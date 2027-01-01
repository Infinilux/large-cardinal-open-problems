module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # 总支配多项式根的稠密性
对应 `research-audits/DominationRootDensity.md` 的 Open Problem 2。先证关联图覆盖因子和
独立吹胀，再由内外实种子、对数半径取整及角格点取得复根与实根闭包。 -/

@[expose] public section
open scoped BigOperators
open SimpleGraph
namespace TotalDomination

variable {V E : Type}

/-- 总支配：每个顶点（包括入选者）必须有入选的邻居。 -/
def td_good (G : SimpleGraph V) (s : V → Bool) : Prop :=
  ∀ v, ∃ w, G.Adj v w ∧ s w = true

instance [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) :
    Decidable (td_good G s) := by unfold td_good; infer_instance

def td_weight {R : Type*} [CommMonoid R] [Fintype V] (z : R) (s : V → Bool) : R :=
  ∏ v, if s v then z else 1

def td_eval [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℂ) : ℂ :=
  ∑ s : V → Bool, if td_good G s then td_weight z s else 0

noncomputable def td_poly [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℕ :=
  ∑ s : V → Bool, if td_good G s then td_weight Polynomial.X s else 0

theorem td_eval_poly [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℂ) :
    (td_poly G).eval₂ (Nat.castRingHom ℂ) z = td_eval G z := by
  change (Polynomial.eval₂RingHom (Nat.castRingHom ℂ) z) (td_poly G) = _
  rw [td_poly,map_sum,td_eval]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with h <;> simp [td_weight,map_prod]
  exact Finset.prod_congr rfl fun v _ ↦ by cases s v <;> simp

def td_roots : Set ℂ := {z | ∃ (V : Type) (fV : Fintype V) (dV : DecidableEq V)
    (G : SimpleGraph V) (dG : DecidableRel G.Adj),
  letI := fV; letI := dV; letI := dG;
  G.Connected ∧ G.IsBipartite ∧ td_poly G ≠ 0 ∧ td_eval G z = 0}

def td_bipartite (R : V → E → Prop) : SimpleGraph (V ⊕ E) where
  Adj := fun a b ↦ match a,b with
    | .inl v, .inr e => R v e
    | .inr e, .inl v => R v e
    | _,_ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

instance (R : V → E → Prop) [DecidableRel R] : DecidableRel (td_bipartite R).Adj :=
  fun a b ↦ match a,b with
    | .inl v,.inr e => inferInstanceAs (Decidable (R v e))
    | .inr e,.inl v => inferInstanceAs (Decidable (R v e))
    | .inl _,.inl _ => isFalse id
    | .inr _,.inr _ => isFalse id

def td_cover (R : V → E → Prop) (s : V → Bool) : Prop :=
  ∀ e, ∃ v, R v e ∧ s v = true

instance [Fintype V] [Fintype E] (R : V → E → Prop) [DecidableRel R] (s : V → Bool) :
    Decidable (td_cover R s) := by unfold td_cover; infer_instance

def td_cover_eval [Fintype V] [Fintype E] [DecidableEq V] (R : V → E → Prop)
    [DecidableRel R] (z : ℂ) : ℂ :=
  ∑ s : V → Bool, if td_cover R s then td_weight z s else 0

theorem td_inc_factor [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (R : V → E → Prop) [DecidableRel R] (z : ℂ) :
    td_eval (td_bipartite R) z = td_cover_eval R z * td_cover_eval (fun e v ↦ R v e) z := by
  unfold td_eval td_cover_eval
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun s t : _ ↦ (if td_cover R s then td_weight z s else 0) * (if td_cover (fun e v ↦ R v e) t then td_weight z t else 0))]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V E Bool)
  intro s
  change (if td_good (td_bipartite R) s then td_weight z s else 0) =
    (if td_cover R (s ∘ Sum.inl) then td_weight z (s ∘ Sum.inl) else 0) *
    (if td_cover (fun e v ↦ R v e) (s ∘ Sum.inr) then td_weight z (s ∘ Sum.inr) else 0)
  have h : td_good (td_bipartite R) s ↔ td_cover R (s ∘ Sum.inl) ∧ td_cover (fun e v ↦ R v e) (s ∘ Sum.inr) := by
    constructor
    · intro h; constructor
      · intro e; obtain ⟨v,hv,hs⟩ := h (.inr e)
        cases v with
        | inl v => exact ⟨v,hv,hs⟩
        | inr e' => exact hv.elim
      · intro v; obtain ⟨e,he,hs⟩ := h (.inl v)
        cases e with
        | inl v' => exact he.elim
        | inr e => exact ⟨e,he,hs⟩
    · rintro ⟨hv,he⟩ (v|e)
      · obtain ⟨e,hr,hs⟩ := he v; exact ⟨.inr e,hr,hs⟩
      · obtain ⟨v,hr,hs⟩ := hv e; exact ⟨.inl v,hr,hs⟩
  by_cases h₁ : td_cover R (s ∘ Sum.inl) <;> by_cases h₂ : td_cover (fun e v ↦ R v e) (s ∘ Sum.inr) <;>
    simp [h,h₁,h₂,td_weight,Fintype.prod_sum_type,Function.comp_apply]

/-- 关联图的右侧确是 H 的无向边（以二元集合表达）。 -/
abbrev td_Edge [DecidableEq V] (H : SimpleGraph V) := {s : Finset V // ∃ v w, H.Adj v w ∧ s = {v,w}}
def td_inc [DecidableEq V] (H : SimpleGraph V) (v : V) (e : td_Edge H) : Prop := v ∈ e.1

instance [DecidableEq V] (H : SimpleGraph V) : DecidableRel (td_inc H) :=
  fun v e ↦ inferInstanceAs (Decidable (v ∈ e.1))

instance [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fintype (td_Edge H) := inferInstanceAs (Fintype {s : Finset V // ∃ v w, H.Adj v w ∧ s = {v,w}})

def td_indep (H : SimpleGraph V) (s : V → Bool) : Prop :=
  ∀ v w, H.Adj v w → ¬ (s v = true ∧ s w = true)

instance [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (s : V → Bool) :
    Decidable (td_indep H s) := by unfold td_indep; infer_instance

def td_indep_eval [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (z : ℂ) : ℂ :=
  ∑ s : V → Bool, if td_indep H s then td_weight z s else 0

theorem td_cover_compl (H : SimpleGraph V) [DecidableEq V] (s : V → Bool) :
    td_cover (td_inc H) (fun v ↦ !(s v)) ↔ td_indep H s := by
  constructor
  · intro h v w hv ⟨hs,ht⟩
    obtain ⟨u,hu,hb⟩ := h ⟨{v,w},v,w,hv,rfl⟩
    change u ∈ ({v,w}:Finset V) at hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp_all
  · intro h e
    obtain ⟨v,w,hvw,he⟩ := e.2
    have hh := h v w hvw
    by_cases hs : s v = true
    · have ht : s w = false := by cases e : s w <;> simp_all
      exact ⟨w,by change w ∈ e.1; rw [he]; simp,by simp [ht]⟩
    · have ht : s v = false := by cases e : s v <;> simp_all
      exact ⟨v,by change v ∈ e.1; rw [he]; simp,by simp [ht]⟩

theorem td_cover_recip [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (z : ℂ) (hz : z ≠ 0) :
    td_cover_eval (td_inc H) z = z ^ Fintype.card V * td_indep_eval H z⁻¹ := by
  unfold td_indep_eval td_cover_eval
  rw [Finset.mul_sum]
  let e : (V → Bool) ≃ (V → Bool) :=
    ⟨fun s v ↦ !s v,fun s v ↦ !s v,fun s ↦ funext fun v ↦ by simp,
      fun s ↦ funext fun v ↦ by simp⟩
  apply Fintype.sum_equiv e
  intro s
  have h := td_cover_compl H (fun v ↦ !s v)
  have he : td_cover (td_inc H) s ↔ td_indep H (e s) := by
    simpa [e] using h
  by_cases hs : td_cover (td_inc H) s
  · simp only [hs,ite_eq_left,he.mp hs]
    change td_weight z s = _ * td_weight z⁻¹ (e s)
    unfold td_weight
    have hpow : (∏ _ : V, z) = z ^ Fintype.card V := by simp
    rw [← hpow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    change _ = z * (if !(s v) then z⁻¹ else 1)
    cases s v <;> simp [hz]
  · simp [hs,not_congr he |>.mp hs]

private theorem td_bipartite_bip (R : V → E → Prop) : (td_bipartite R).IsBipartite := by
  apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨Set.range Sum.inl,Set.range Sum.inr,?_⟩
  exact ⟨by simp [Set.disjoint_left],by intro a b h; cases a <;> cases b <;> simp_all [td_bipartite]⟩

private theorem td_inc_connected [DecidableEq V] (H : SimpleGraph V) (hc : H.Connected) :
    (td_bipartite (td_inc H)).Connected := by
  have h (v w : V) : (td_bipartite (td_inc H)).Reachable (.inl v) (.inl w) := by
    obtain ⟨p⟩ := hc.preconnected v w
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons v w u hvw p ih =>
      let e : td_Edge H := ⟨{v,w},v,w,hvw,rfl⟩
      have h₁ : (td_bipartite (td_inc H)).Adj (.inl v) (.inr e) := by change v ∈ ({v,w}:Finset V); simp
      have h₂ : (td_bipartite (td_inc H)).Adj (.inr e) (.inl w) := by change w ∈ ({v,w}:Finset V); simp
      exact h₁.reachable.trans (h₂.reachable.trans ih)
  have h' (e : td_Edge H) : ∃ v, (td_bipartite (td_inc H)).Reachable (.inl v) (.inr e) := by
    obtain ⟨v,w,hvw,he⟩ := e.2
    exact ⟨v,SimpleGraph.Adj.reachable (show (td_bipartite (td_inc H)).Adj (.inl v) (.inr e) from by
      change v ∈ e.1; rw [he]; simp)⟩
  have : Nonempty (V ⊕ td_Edge H) := hc.nonempty.map Sum.inl
  refine ⟨fun a b ↦ ?_⟩
  cases a with
  | inl v =>
    cases b with
    | inl w => exact h v w
    | inr e => obtain ⟨w,hw⟩ := h' e; exact (h v w).trans hw
  | inr e =>
    obtain ⟨v,hv⟩ := h' e
    cases b with
    | inl w => exact hv.symm.trans (h v w)
    | inr e' => obtain ⟨w,hw⟩ := h' e'; exact hv.symm.trans ((h v w).trans hw)

private theorem td_nonzero [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, ∃ w, G.Adj v w) : td_poly G ≠ 0 := by
  intro e
  have he := td_eval_poly G 1
  rw [e] at he
  simp only [Polynomial.eval₂_zero,td_eval,td_weight,ite_self,Finset.prod_const_one] at he
  have hp : 0 < ∑ s : V → Bool, if td_good G s then (1:ℝ) else 0 := by
    apply Finset.sum_pos' <;> simp only [Finset.mem_univ,true_and]
    · intro s; split_ifs <;> norm_num
    · refine ⟨fun _ ↦ true,?_⟩
      have hgood : td_good G (fun _ ↦ true) := fun v ↦ (h v).imp fun _ h' ↦ ⟨h',rfl⟩
      simp [hgood]
  have hz : (∑ s : V → Bool, if td_good G s then (1:ℝ) else 0) = 0 := by
    exact_mod_cast he.symm
  linarith

theorem td_inc_roots [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc : H.Connected) (hn : ∀ v, ∃ w, H.Adj v w)
    {z : ℂ} (hz : z ≠ 0) (h : td_indep_eval H z⁻¹ = 0) : z ∈ td_roots := by
  let G := td_bipartite (td_inc H)
  have he : ∀ a, ∃ b, G.Adj a b := by
    rintro (v|e)
    · obtain ⟨w,hw⟩ := hn v
      exact ⟨.inr ⟨{v,w},v,w,hw,rfl⟩,by change v ∈ ({v,w}:Finset V); simp⟩
    · obtain ⟨v,w,hw,he⟩ := e.2
      exact ⟨.inl v,by change v ∈ e.1; rw [he]; simp⟩
  refine ⟨_,inferInstance,inferInstance,G,inferInstance,td_inc_connected H hc,td_bipartite_bip _,td_nonzero G he,?_⟩
  change td_eval (td_bipartite (td_inc H)) z = 0
  rw [td_inc_factor,td_cover_recip H z hz,h,mul_zero,zero_mul]

/-- 独立吹胀：每个顶点换成 N 个互不相邻的顶点。 -/
def td_blow (G : SimpleGraph V) (N : ℕ) : SimpleGraph (V × Fin N) where
  Adj v w := G.Adj v.1 w.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.irrefl h⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) :
    DecidableRel (td_blow G N).Adj := fun v w ↦ inferInstanceAs (Decidable (G.Adj v.1 w.1))

def td_occup {N : ℕ} (s : Fin N → Bool) : Bool :=
  decide (∃ i, s i = true)

private theorem td_occup_true {N : ℕ} (s : Fin N → Bool) :
    td_occup s = true ↔ ∃ i, s i = true := by simp [td_occup]

private theorem td_occup_false {N : ℕ} (s : Fin N → Bool) :
    td_occup s = false ↔ s = fun _ ↦ false := by
  simp [td_occup,funext_iff,Bool.not_eq_true]

private theorem td_weight_sum [Fintype V] [DecidableEq V] (z : ℂ) :
    ∑ s : V → Bool, td_weight z s = (1+z) ^ Fintype.card V := by
  unfold td_weight
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) ↦ if b then z else 1)]
  simp [add_comm]

private theorem td_occup_sum (N : ℕ) (z : ℂ) (b : Bool) :
    (∑ s : Fin N → Bool, if td_occup s = b then td_weight z s else 0) =
      if b then (1+z)^N-1 else 1 := by
  have h : (∑ s : Fin N → Bool, if td_occup s = false then td_weight z s else 0) = 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [td_occup_false,td_weight]
    · intro s hs hn; simp [td_occup_false,hn]
    · simp
  cases b
  · simpa using h
  · calc
      _ = (∑ s : Fin N → Bool, td_weight z s) -
          (∑ s : Fin N → Bool, if td_occup s = false then td_weight z s else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by cases td_occup s <;> simp
      _ = _ := by rw [td_weight_sum,h,Fintype.card_fin]; rfl

/-- 每个非空纤维贡献 (1+z)^N-1；空纤维贡献 1。 -/
theorem td_blow_formula [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : ℕ} (hN : 0 < N) (z : ℂ) :
    td_eval (td_blow G N) z = td_eval G ((1+z)^N-1) := by
  let occ (s : V → Fin N → Bool) : V → Bool := fun v ↦ td_occup (s v)
  have hg (s : V × Fin N → Bool) :
      td_good (td_blow G N) s ↔ td_good G (occ (Equiv.curry V (Fin N) Bool s)) := by
    constructor
    · intro h v
      obtain ⟨⟨w,i⟩,ha,hs⟩ := h (v,⟨0,hN⟩)
      exact ⟨w,ha,(td_occup_true _).mpr ⟨i,hs⟩⟩
    · intro h ⟨v,j⟩
      obtain ⟨w,ha,hw⟩ := h v
      obtain ⟨i,hi⟩ := (td_occup_true _).mp hw
      exact ⟨(w,i),ha,hi⟩
  calc
    td_eval (td_blow G N) z =
        ∑ s : V → Fin N → Bool, if td_good G (occ s) then ∏ v, td_weight z (s v) else 0 := by
      unfold td_eval
      apply Fintype.sum_equiv (Equiv.curry V (Fin N) Bool)
      intro s; by_cases h : td_good (td_blow G N) s
      · simp only [h,(hg s).mp h,ite_eq_left]
        unfold td_weight
        rw [Fintype.prod_prod_type]
        rfl
      · have hn := (not_congr (hg s)).mp h
        rw [ite_eq_right h,ite_eq_right hn]
    _ = ∑ s : V → Bool, if td_good G s then
        ∏ v, (∑ t : Fin N → Bool, if td_occup t = s v then td_weight z t else 0) else 0 := by
      have H (s : V → Bool) :
          (if td_good G s then ∏ v, ∑ t : Fin N → Bool,
            if td_occup t = s v then td_weight z t else 0 else 0) =
          ∑ t : V → Fin N → Bool, if td_good G s then
            ∏ v, if td_occup (t v) = s v then td_weight z (t v) else 0 else 0 := by
        by_cases h : td_good G s
        · simp only [h,ite_eq_left]
          exact Fintype.prod_sum _
        · simp [h]
      simp_rw [H]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single (occ t)]
      · rw [show (∏ v, if td_occup (t v) = occ t v then td_weight z (t v) else 0) =
            ∏ v, td_weight z (t v) from Finset.prod_congr rfl fun v _ ↦ by simp [occ]]
      · intro s _ hn
        have hne : ∃ v, td_occup (t v) ≠ s v := by
          by_contra! h; exact hn (funext fun v ↦ (h v).symm)
        obtain ⟨v,hv⟩ := hne
        have hp : (∏ u, if td_occup (t u) = s u then td_weight z (t u) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
        simp [hp]
      · simp
    _ = td_eval G ((1+z)^N-1) := by
      simp_rw [td_occup_sum]; rfl

private theorem td_blow_connected (G : SimpleGraph V) (hc : G.Connected)
    (hn : ∀ v, ∃ w, G.Adj v w) {N : ℕ} (hN : 0 < N) : (td_blow G N).Connected := by
  let i : Fin N := ⟨0,hN⟩
  have : Nonempty (V × Fin N) := hc.nonempty.map fun v ↦ (v,i)
  have H (v w : V) : (td_blow G N).Reachable (v,i) (w,i) := by
    obtain ⟨p⟩ := hc.preconnected v w
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons v w u h p ih => exact (SimpleGraph.Adj.reachable
        (show (td_blow G N).Adj (v,i) (w,i) from h)).trans ih
  have H' (v : V) (j : Fin N) : (td_blow G N).Reachable (v,j) (v,i) := by
    obtain ⟨w,hw⟩ := hn v
    exact (SimpleGraph.Adj.reachable (show (td_blow G N).Adj (v,j) (w,i) from hw)).trans
      (SimpleGraph.Adj.reachable (show (td_blow G N).Adj (w,i) (v,i) from hw.symm))
  exact ⟨fun a b ↦ (H' a.1 a.2).trans ((H a.1 b.1).trans (H' b.1 b.2).symm)⟩

theorem td_root_blow {w z : ℂ} (hw : w ∈ td_roots) {N : ℕ} (hN : 0 < N)
    (h : (1+z)^N = 1+w) : z ∈ td_roots := by
  obtain ⟨V,fV,dV,G,dG,hc,hb,hP,hw⟩ := hw
  let _ := fV; let _ := dV; let _ := dG
  have hn : ∀ v, ∃ w, G.Adj v w := by
    by_contra! H
    obtain ⟨v,hv⟩ := H
    apply hP
    rw [td_poly]
    apply Finset.sum_eq_zero
    intro s _
    have hs : ¬td_good G s := fun h ↦ by obtain ⟨w,hw,_⟩ := h v; exact hv w hw
    simp [hs]
  refine ⟨V × Fin N,inferInstance,inferInstance,td_blow G N,inferInstance,
    td_blow_connected G hc hn hN,?_,td_nonzero _ (fun v ↦ by obtain ⟨w,hw⟩ := hn v.1; exact ⟨(w,v.2),hw⟩),?_⟩
  · obtain ⟨s,t,ht⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hb
    apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    exact ⟨Prod.fst ⁻¹' s,Prod.fst ⁻¹' t,⟨ht.disjoint.preimage _,fun v w h ↦ ht.mem_of_adj h⟩⟩
  · rw [td_blow_formula G hN,h]
    simpa using hw

private def td_one [DecidableEq V] (v : V) : V → Bool := fun w ↦ decide (w = v)
private abbrev td_empty : V → Bool := fun _ ↦ false

private theorem td_one_weight [Fintype V] [DecidableEq V] (z : ℂ) (v : V) :
    td_weight z (td_one v) = z := by simp [td_weight,td_one,Finset.prod_ite_eq']

private theorem td_clique_eval [Fintype V] [DecidableEq V] (z : ℂ) :
    td_indep_eval (⊤ : SimpleGraph V) z = 1 + (Fintype.card V) * z := by
  have H (s : V → Bool) :
      (if td_indep (⊤ : SimpleGraph V) s then td_weight z s else 0) =
        (if s = td_empty then 1 else 0) + ∑ v, if s = td_one v then z else 0 := by
    by_cases h : td_indep (⊤ : SimpleGraph V) s
    · by_cases h' : ∃ v, s v = true
      · obtain ⟨v,hv⟩ := h'
        have he : s = td_one v := funext fun w ↦ by
          by_cases hw : w = v
          · subst w; simp [td_one,hv]
          · have hh := h w v hw
            cases e : s w <;> simp_all [td_one]
        subst s
        have h0 : td_one v ≠ td_empty := fun e ↦ by simpa [td_one] using congrFun e v
        rw [ite_eq_left h,ite_eq_right h0,td_one_weight,zero_add,Finset.sum_eq_single v]
        · simp
        · intro w _ hne
          have hh : td_one v ≠ td_one w := fun e ↦ by simpa [td_one,hne.symm] using congrFun e v
          simp [hh]
        · simp
      · have he : s = td_empty := funext fun v ↦ by cases e : s v <;> simp_all
        subst s
        have hh (v : V) : td_empty ≠ td_one v := fun e ↦ by simpa [td_one] using congrFun e v
        simp [h,td_weight,td_empty,hh]
    · have h₁ : s ≠ td_empty := fun e ↦ h (by rw [e]; simp [td_indep])
      have h₂ (v : V) : s ≠ td_one v := fun e ↦ h (by
        rw [e]; intro a b hab h; simp [td_one] at h; exact hab (h.1.trans h.2.symm))
      simp [h,h₁,h₂]
  unfold td_indep_eval
  simp_rw [H]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp

/-- m 条分离边的独立集生成函数是 (1+2z)^m。 -/
def td_pairs (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj a b := a.1 = b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

instance (m : ℕ) : DecidableRel (td_pairs m).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a.1=b.1 ∧ a.2≠b.2))

private theorem td_pairs_eval (m : ℕ) (z : ℂ) :
    td_indep_eval (td_pairs m) z = (1+2*z)^m := by
  have h (s : Fin m × Bool → Bool) :
      td_indep (td_pairs m) s ↔ ∀ i : Fin m, td_indep (⊤ : SimpleGraph Bool) (fun b ↦ s (i,b)) := by
    constructor
    · exact fun h i a b hab ↦ h (i,a) (i,b) ⟨rfl,hab⟩
    · intro h ⟨i,a⟩ ⟨j,b⟩ ⟨e,hab⟩; change i = j at e; subst j; exact h i a b hab
  calc
    _ = ∑ s : Fin m → Bool → Bool, ∏ i, if td_indep (⊤ : SimpleGraph Bool) (s i) then td_weight z (s i) else 0 := by
      unfold td_indep_eval
      apply Fintype.sum_equiv (Equiv.curry (Fin m) Bool Bool)
      intro s; unfold td_weight
      rw [Fintype.prod_ite_zero,Fintype.prod_prod_type]
      have H : (∀ (i : Fin m), td_indep ⊤ ((Equiv.curry (Fin m) Bool Bool) s i)) ↔
          ∀ i, td_indep ⊤ (fun b ↦ s (i,b)) := Iff.rfl
      simp only [h,H]
      congr 1
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (s : Bool → Bool) ↦
        if td_indep (⊤ : SimpleGraph Bool) s then td_weight z s else 0)]
      change (∏ _ : Fin m, td_indep_eval (⊤ : SimpleGraph Bool) z) = _
      rw [td_clique_eval]
      simp

/-- 图的 join：两侧内部结构不变，跨侧全部相连。 -/
def td_join (G : SimpleGraph V) (H : SimpleGraph E) : SimpleGraph (V ⊕ E) where
  Adj a b := match a,b with
    | .inl v,.inl w => G.Adj v w
    | .inr v,.inr w => H.Adj v w
    | _,_ => True
  symm := ⟨by intro a b; cases a <;> cases b; exact fun h ↦ G.adj_symm h; exact id; exact id; exact fun h ↦ H.adj_symm h⟩
  loopless := ⟨by intro a; cases a; exact G.irrefl; exact H.irrefl⟩

instance (G : SimpleGraph V) (H : SimpleGraph E) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (td_join G H).Adj := fun a b ↦ match a,b with
  | .inl v,.inl w => inferInstanceAs (Decidable (G.Adj v w))
  | .inr v,.inr w => inferInstanceAs (Decidable (H.Adj v w))
  | .inl _,.inr _ => isTrue trivial
  | .inr _,.inl _ => isTrue trivial

private theorem td_join_eval [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SimpleGraph V) (H : SimpleGraph E) [DecidableRel G.Adj] [DecidableRel H.Adj] (z : ℂ) :
    td_indep_eval (td_join G H) z = td_indep_eval G z + td_indep_eval H z - 1 := by
  have K (s : V ⊕ E → Bool) :
      td_indep (td_join G H) s ↔ td_indep G (s ∘ Sum.inl) ∧ td_indep H (s ∘ Sum.inr) ∧
        ((s ∘ Sum.inl) = td_empty ∨ (s ∘ Sum.inr) = td_empty) := by
    constructor
    · intro h
      refine ⟨fun v w hv ↦ h (.inl v) (.inl w) hv,fun v w hv ↦ h (.inr v) (.inr w) hv,?_⟩
      by_cases h₀ : ∃ v : V, s (.inl v) = true
      · obtain ⟨v,hv⟩ := h₀; right; funext e
        have he := h (.inl v) (.inr e) trivial
        cases h' : s (.inr e) <;> simp_all
      · left; funext v; cases h' : s (.inl v) <;> simp_all
    · rintro ⟨hg,hh,he⟩ (v|e) (w|f) h
      · exact hg _ _ h
      · rcases he with he|he
        · exact fun ⟨hv,hf⟩ ↦ by simpa using (congrFun he v).symm.trans hv
        · exact fun ⟨hv,hf⟩ ↦ by simpa using (congrFun he f).symm.trans hf
      · rcases he with he|he
        · exact fun ⟨hv,hw⟩ ↦ by simpa using (congrFun he w).symm.trans hw
        · exact fun ⟨hv,hw⟩ ↦ by simpa using (congrFun he e).symm.trans hv
      · exact hh _ _ h
  calc
    _ = ∑ st : (V→Bool) × (E→Bool),
        ((if td_indep G st.1 ∧ st.2 = td_empty then td_weight z st.1 else 0) +
        (if td_indep H st.2 ∧ st.1 = td_empty then td_weight z st.2 else 0) -
        (if st.1 = td_empty ∧ st.2 = td_empty then 1 else 0)) := by
      unfold td_indep_eval
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V E Bool)
      intro s
      change (if td_indep (td_join G H) s then td_weight z s else 0) =
        (if td_indep G (s ∘ Sum.inl) ∧ (s ∘ Sum.inr) = td_empty then td_weight z (s ∘ Sum.inl) else 0) +
        (if td_indep H (s ∘ Sum.inr) ∧ (s ∘ Sum.inl) = td_empty then td_weight z (s ∘ Sum.inr) else 0) -
        (if (s ∘ Sum.inl) = td_empty ∧ (s ∘ Sum.inr) = td_empty then 1 else 0)
      have hG : td_indep G (td_empty : V→Bool) := by simp [td_indep]
      have hH : td_indep H (td_empty : E→Bool) := by simp [td_indep]
      have hh : td_weight z s = td_weight z (s ∘ Sum.inl) * td_weight z (s ∘ Sum.inr) := by
        unfold td_weight; rw [Fintype.prod_sum_type]; rfl
      rw [hh]
      by_cases h₁ : (s ∘ Sum.inl) = td_empty <;> by_cases h₂ : (s ∘ Sum.inr) = td_empty <;>
        by_cases h₃ : td_indep G (s ∘ Sum.inl) <;> by_cases h₄ : td_indep H (s ∘ Sum.inr) <;>
        simp_all <;> simp [td_weight,td_empty]
    _ = _ := by
      have h₁ : (∑ st : (V→Bool)×(E→Bool), if td_indep G st.1 ∧ st.2=td_empty then td_weight z st.1 else 0)=td_indep_eval G z := by
        rw [Fintype.sum_prod_type]; unfold td_indep_eval
        apply Finset.sum_congr rfl; intro s _
        by_cases h : td_indep G s <;> simp [h]
      have h₂ : (∑ st : (V→Bool)×(E→Bool), if td_indep H st.2 ∧ st.1=td_empty then td_weight z st.2 else 0)=td_indep_eval H z := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]; unfold td_indep_eval
        apply Finset.sum_congr rfl; intro s _
        by_cases h : td_indep H s <;> simp [h]
      have h₀ : (∑ st : (V→Bool)×(E→Bool), if st.1=td_empty ∧ st.2=td_empty then (1:ℂ) else 0)=1 := by
        rw [Finset.sum_eq_single (td_empty,td_empty)]
        · simp
        · intro b _ h
          have hn : ¬(b.1=td_empty ∧ b.2=td_empty) := fun e ↦ h (Prod.ext e.1 e.2)
          simp [hn]
        · simp
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,h₁,h₂,h₀]

/-- 关联完全图给出任意整数外端种子 -m。 -/
theorem td_outer (m : ℕ) (hm : 2 ≤ m) : -(m : ℂ) ∈ td_roots := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have : Nontrivial (Fin m) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply td_inc_roots (⊤ : SimpleGraph (Fin m)) connected_top
    (fun v ↦ preconnected_top.exists_adj_of_nontrivial v) (neg_ne_zero.mpr hn)
  rw [td_clique_eval,Fintype.card_fin]
  field_simp; norm_num

private theorem td_join_connected [Nonempty V] [Nonempty E] (G : SimpleGraph V) (H : SimpleGraph E) :
    (td_join G H).Connected := by
  refine ⟨fun a b ↦ ?_⟩
  cases a <;> cases b
  · obtain ⟨e⟩ := (inferInstance : Nonempty E)
    exact (SimpleGraph.Adj.reachable (show (td_join G H).Adj (.inl _) (.inr e) from trivial)).trans
      (SimpleGraph.Adj.reachable (show (td_join G H).Adj (.inr e) (.inl _) from trivial))
  · exact SimpleGraph.Adj.reachable (show (td_join G H).Adj (.inl _) (.inr _) from trivial)
  · exact SimpleGraph.Adj.reachable (show (td_join G H).Adj (.inr _) (.inl _) from trivial)
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact (SimpleGraph.Adj.reachable (show (td_join G H).Adj (.inr _) (.inl v) from trivial)).trans
      (SimpleGraph.Adj.reachable (show (td_join G H).Adj (.inl v) (.inr _) from trivial))

/-- 偶数 m≥4 时，m 条独立边与 K₂ 的 join 的独立集多项式有靠近 -1 的实根，
其倒数由关联图给出 0<1+w<1/m 的总支配种子。 -/
theorem td_inner (m : ℕ) (hm : 4 ≤ m) (he : Even m) :
    ∃ w : ℝ, (w : ℂ) ∈ td_roots ∧ 0 < 1+w ∧ 1+w < 1/m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let f : ℝ → ℝ := fun t ↦ (1+2*t)^m+2*t
  have h₁ : f (-1-1/m) > 0 := by
    have hb : 3 ≤ (1+2/(m:ℝ))^m := by
      calc
        _ = 1 + (m:ℝ)*(2/m) := by field_simp; norm_num
        _ ≤ _ := one_add_le_pow_of_two_add_nonneg (by positivity) _
    have hh : 2/(m:ℝ) < 1 := (div_lt_one hmp).mpr (by exact_mod_cast (show 2 < m by omega))
    change 0 < (1+2*(-1-1/(m:ℝ)))^m+2*(-1-1/m)
    rw [show 1+2*(-1-1/(m:ℝ))= -(1+2/m) by ring,he.neg_pow]
    linarith [show 2*(-1-1/(m:ℝ)) = -2-2/m by ring]
  have h₂ : f (-1) = -1 := by change (1+2*(-1))^m+2*(-1) = (-1 : ℝ); norm_num [he.neg_one_pow]
  obtain ⟨t,ht,ht₀⟩ := intermediate_value_Icc' (show -1 - 1/(m:ℝ) ≤ -1 by linarith [show 0 ≤ 1/(m:ℝ) by positivity])
    (show ContinuousOn f (Set.Icc (-1-1/(m:ℝ)) (-1)) from (by fun_prop : Continuous f).continuousOn)
    (show (0:ℝ) ∈ Set.Icc (f (-1)) (f (-1-1/m)) from ⟨by linarith, h₁.le⟩)
  have ht' : t < -1 := lt_of_le_of_ne ht.2 (fun e ↦ by rw [e,h₂] at ht₀; norm_num at ht₀)
  have htn : t ≠ 0 := by linarith
  have htneg : t < 0 := by linarith
  have : Nonempty (Fin m × Bool) := ⟨⟨0,by omega⟩,false⟩
  let G := td_join (td_pairs m) (⊤ : SimpleGraph Bool)
  refine ⟨t⁻¹,?_ , ?_, ?_⟩
  · push_cast
    apply td_inc_roots G (td_join_connected ..) (fun v ↦ by cases v with
      | inl v => exact ⟨.inr false,trivial⟩
      | inr v => exact ⟨.inl (⟨0,by omega⟩,false),trivial⟩) (inv_ne_zero (by exact_mod_cast htn))
    rw [inv_inv]
    change td_indep_eval (td_join (td_pairs m) (⊤ : SimpleGraph Bool)) (t:ℂ) = 0
    rw [td_join_eval,td_pairs_eval,td_clique_eval]
    norm_num
    have h : ((1+2*t)^m+2*t : ℝ)=0 := ht₀
    have h' : (1+2*(t:ℂ))^m+2*(t:ℂ)=0 := by exact_mod_cast h
    linear_combination h'
  · apply lt_of_sub_pos
    rw [sub_zero]
    have h := (lt_div_iff_of_neg htneg).mpr (show (1:ℝ) < -1*t by linarith)
    have : -1 < t⁻¹ := by simpa [one_div] using h
    linarith
  · have h := (div_lt_iff_of_neg htneg).mpr (show 1 > (1/(m:ℝ)-1)*t from by
      have hm' : 1/(m:ℝ)-1 < 0 := by rw [sub_lt_zero]; exact (div_lt_one hmp).mpr (by exact_mod_cast (show 1 < m by omega))
      calc
        _ ≤ (1/(m:ℝ)-1)*(-1-1/(m:ℝ)) := mul_le_mul_of_nonpos_left ht.1 hm'.le
        _ < 1 := by field_simp; nlinarith [sq_pos_of_ne_zero hmp.ne'])
    simp only [one_div] at h ⊢
    linarith

private theorem td_zero_root : 0 ∈ td_roots := by
  obtain ⟨V,fV,dV,G,dG,hc,hb,hP,_⟩ := td_outer 2 (by decide)
  let _ := fV; let _ := dV; let _ := dG
  refine ⟨V,fV,dV,G,dG,hc,hb,hP,?_⟩
  unfold td_eval
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : td_good G s
  · rw [ite_eq_left h]
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨w,_,hw⟩ := h v
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])
  · simp [h]

/-- 外端种子具有无界正对数，内端种子具有无界负对数，且符号已固定。 -/
private theorem td_large_log (ρ B : ℝ) (hρ : ρ ≠ 0) :
    ∃ a : ℝ, ((a-1:ℝ):ℂ) ∈ td_roots ∧
      ((0<ρ ∧ a<0 ∧ B < Real.log |a|) ∨ (ρ<0 ∧ 0<a ∧ Real.log |a| < -B)) := by
  by_cases hp : 0 < ρ
  · obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp B+2)
    have h₂ : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith [Real.exp_pos B])
    let a : ℝ := 1-m
    have ha : a < 0 := by dsimp [a]; linarith [Real.exp_pos B]
    refine ⟨a,?_,Or.inl ⟨hp,ha,?_⟩⟩
    · convert td_outer m h₂ using 1
      dsimp [a]; push_cast; ring
    · rw [abs_of_neg ha]
      exact (Real.lt_log_iff_exp_lt (neg_pos.mpr ha)).mpr (by dsimp [a]; linarith)
  · obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp B)
    let m := 2*(k+2)
    have hm : 4 ≤ m := by dsimp [m]; omega
    obtain ⟨w,hw,ha,hlt⟩ := td_inner m hm ⟨k+2,by dsimp [m]; omega⟩
    have hme : Real.exp B < (m:ℝ) := by dsimp [m]; push_cast; linarith [show 0≤(k:ℝ) by positivity]
    refine ⟨1+w,by simpa using hw,Or.inr ⟨lt_of_le_of_ne (le_of_not_gt hp) hρ,ha,?_⟩⟩
    rw [abs_of_pos ha]
    apply (Real.log_lt_iff_lt_exp ha).mpr
    rw [Real.exp_neg,← one_div]
    exact hlt.trans (one_div_lt_one_div_of_lt (Real.exp_pos B) hme)

/-- 对数半径取整到指定奇偶的次数：误差可任意小，次数可任意大。 -/
private theorem td_radial (ρ δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    ∃ (a : ℝ) (n : ℕ), ((a-1:ℝ):ℂ) ∈ td_roots ∧ M<n ∧
      |Real.log |a| / n - ρ| < δ ∧
      ((a<0 ∧ Odd n ∧ 0≤ρ) ∨ (0<a ∧ Even n ∧ ρ<0)) := by
  by_cases hz : ρ = 0
  · refine ⟨-1,2*M+1,?_,by omega,?_,Or.inl ⟨by norm_num,⟨M,rfl⟩,by simp [hz]⟩⟩
    · norm_num; exact td_outer 2 (by decide)
    · simp [hz,hδ]
  obtain ⟨k,hk⟩ := exists_nat_gt ((M:ℝ)+2 * |ρ| / δ+4)
  obtain ⟨a,ha,hs⟩ := td_large_log ρ (|ρ| * k) hz
  let q := Real.log |a| / ρ
  have hq : (k:ℝ) < q := by
    rcases hs with hs|hs
    · rw [abs_of_pos hs.1] at hs
      exact (lt_div_iff₀ hs.1).mpr (by linarith [hs.2.2])
    · rw [abs_of_neg hs.1] at hs
      exact (lt_div_iff_of_neg hs.1).mpr (by nlinarith [hs.2.2])
  let j := ⌊q/2⌋₊
  let c : ℕ := if 0<ρ then 1 else 0
  let n := 2*j+c
  have hqpos : 0 < q := (Nat.cast_nonneg k).trans_lt hq
  have hj := Nat.floor_le (show 0 ≤ q/2 by positivity)
  have hj' := Nat.lt_floor_add_one (q/2)
  have hc : (c:ℝ) ≤ 1 := by dsimp [c]; split_ifs <;> norm_num
  have hnq : |q-(n:ℝ)| < 2 := by
    dsimp [n,j]; push_cast
    exact abs_lt.mpr ⟨by linarith,by linarith [show (0:ℝ)≤c by positivity]⟩
  have hnn : (0:ℝ) ≤ 2 * |ρ| / δ := by positivity
  have hNM : (M:ℝ) < n := by linarith [(abs_lt.mp hnq).2,hnn]
  have hn : (0:ℝ) < n := (Nat.cast_nonneg M).trans_lt hNM
  have hM0 : (0:ℝ) ≤ M := by positivity
  have hNr : 2 * |ρ| / δ < (n:ℝ) := by linarith [(abs_lt.mp hnq).2,hM0]
  refine ⟨a,n,ha,by exact_mod_cast hNM,?_,?_⟩
  · have H : Real.log |a| / n - ρ = ρ * (q-n)/n := by
      dsimp [q]; field_simp [hz,hn.ne']
    rw [H,abs_div,abs_mul,abs_of_pos hn]
    apply (div_lt_iff₀ hn).mpr
    have H₁ := mul_lt_mul_of_pos_left hnq (abs_pos.mpr hz)
    have H₂ := (div_lt_iff₀ hδ).mp hNr
    linarith
  · rcases hs with h|h
    · refine Or.inl ⟨h.2.1,⟨j,?_⟩,h.1.le⟩
      simp [n,c,h.1]
    · refine Or.inr ⟨h.2.1,⟨j,?_⟩,h.1⟩
      simp [n,c,h.1.not_gt,two_mul]

private theorem td_exp_pow {n : ℕ} (hn : n ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    Real.exp (Real.log |a| / n)^n = |a| := by
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn),Real.exp_log (abs_pos.mpr ha)]

/-- 任意相位的角格点：负实种子用奇数倍 π，正实种子用偶数倍 π。 -/
private theorem td_phase (θ : ℝ) (n : ℕ) (hn : 0<n) (a : ℝ) :
    ∃ t : ℝ, |t-θ| < 2*Real.pi/n ∧
      Complex.exp ((t:ℂ)*Complex.I)^n = if a<0 then -1 else 1 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let q := θ*n/(2*Real.pi)
  let k := ⌊q⌋
  let c : ℝ := if a<0 then 1 else 0
  let t := (2*(k:ℝ)+c)*Real.pi/n
  have hk := Int.floor_le q
  have hk' := Int.lt_floor_add_one q
  have hc : 0≤c ∧ c≤1 := by dsimp [c]; split_ifs <;> norm_num
  have hdiff : t-θ = (2*Real.pi/n)*((k:ℝ)+c/2-q) := by dsimp [t,q]; field_simp
  refine ⟨t,?_,?_⟩
  · rw [hdiff,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi/(n:ℝ))]
    exact (mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith,by linarith [hc.1,hc.2]⟩)
      (by positivity : 0<2*Real.pi/(n:ℝ))).trans_eq (mul_one _)
  · rw [← Complex.exp_nat_mul]
    have H : (n:ℂ)*((t:ℂ)*Complex.I) = (k:ℂ)*(2*Real.pi*Complex.I)+(c:ℂ)*(Real.pi*Complex.I) := by
      dsimp [t]; push_cast; field_simp [show (n:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne']
    rw [H,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
    by_cases h : a<0 <;> simp [c,h,Complex.exp_pi_mul_I]

private theorem td_polar_root {a : ℝ} {n : ℕ} (ha : a ≠ 0) (hn : 0<n)
    (hroot : ((a-1:ℝ):ℂ) ∈ td_roots) {t : ℝ}
    (hp : Complex.exp ((t:ℂ)*Complex.I)^n = if a<0 then -1 else 1) :
    ((Real.exp (Real.log |a| / n):ℝ):ℂ)*Complex.exp ((t:ℂ)*Complex.I)-1 ∈ td_roots := by
  apply td_root_blow hroot hn
  -- 先消去坐标平移，再对乘积取幂。
  have H : (1:ℂ) + (((Real.exp (Real.log |a| / n):ℝ):ℂ)*Complex.exp ((t:ℂ)*Complex.I)-1) =
      ((Real.exp (Real.log |a| / n):ℝ):ℂ)*Complex.exp ((t:ℂ)*Complex.I) := by ring
  rw [H,mul_pow,← Complex.ofReal_pow,td_exp_pow hn.ne' ha,hp]
  by_cases h : a<0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

private theorem td_near_minus_one (ε : ℝ) (hε : 0<ε) :
    ∃ w : ℝ, (w:ℂ) ∈ td_roots ∧ dist w (-1) < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  let m := 2*(k+2)
  have hm : 4≤m := by dsimp [m]; omega
  obtain ⟨w,hw,ha,hlt⟩ := td_inner m hm ⟨k+2,by dsimp [m]; omega⟩
  have H : 1/ε < (m:ℝ) := by dsimp [m]; push_cast; linarith [show (0:ℝ)≤k by positivity]
  refine ⟨w,hw,?_⟩
  rw [Real.dist_eq,sub_neg_eq_add,abs_of_pos (by linarith [ha])]
  simpa [add_comm] using hlt.trans ((one_div_lt_one_div_of_lt (one_div_pos.mpr hε) H).trans_eq (one_div_one_div _))

/-- 总支配多项式的复根在整个复平面稠密，且构造的图连通二分。 -/
theorem td_complex_dense : Dense td_roots := by
  rw [Metric.dense_iff]
  intro z ε hε
  by_cases hz : z = -1
  · obtain ⟨w,hw,h⟩ := td_near_minus_one ε hε
    refine ⟨(w:ℂ),?_,hw⟩
    change dist (w:ℂ) z < ε
    rw [hz,show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num,Complex.isometry_ofReal.dist_eq]
    exact h
  let p : ℝ × ℝ → ℂ := fun v ↦ (Real.exp v.1 : ℂ)*Complex.exp ((v.2:ℂ)*Complex.I)-1
  let ρ := Real.log ‖z+1‖
  let θ := (z+1).arg
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hzn : z+1 ≠ 0 := by intro h; apply hz; linear_combination h
  have hP : p (ρ,θ) = z := by
    dsimp [p,ρ,θ]
    rw [Real.exp_log (norm_pos_iff.mpr hzn),Complex.norm_mul_exp_arg_mul_I]
    ring
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := (ρ,θ))) ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (2*Real.pi/δ)
  obtain ⟨a,n,ha,hn,hr,hs⟩ := td_radial ρ δ hδ M
  have hn' : 0<n := by omega
  have han : a ≠ 0 := by rcases hs with h|h <;> linarith [h.1]
  obtain ⟨t,ht,hphase⟩ := td_phase θ n hn' a
  have hθ : |t-θ| < δ := ht.trans ((div_lt_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn')).mpr
    ((div_lt_iff₀ hδ).mp (hM.trans (by exact_mod_cast hn)) |>.trans_eq (mul_comm _ _)))
  refine ⟨p (Real.log |a| / n,t),?_,td_polar_root han hn' ha hphase⟩
  simpa [hP] using h (x := (Real.log |a| / n,t)) (by simpa [Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro hr hθ)

/-- 不会出现正实根，且每个非正实数由实际连通二分图的总支配实根逼近。 -/
theorem td_real_closure : closure {x : ℝ | (x:ℂ) ∈ td_roots} = Set.Iic 0 := by
  apply le_antisymm (closure_minimal ?_ isClosed_Iic) ?_
  · rintro x ⟨V,fV,dV,G,dG,_,_,hP,hx⟩
    let _ := fV; let _ := dV; let _ := dG
    change x≤0
    by_contra! hp
    have hS : ∃ s, td_good G s := by
      by_contra! hn; exact hP (Finset.sum_eq_zero fun s _ ↦ by simp [hn s])
    have H : 0<∑ s : V→Bool, if td_good G s then td_weight x s else 0 := by
      apply Finset.sum_pos'
      · intro s _; split_ifs
        · exact Finset.prod_nonneg fun v _ ↦ by split_ifs <;> positivity
        · exact le_rfl
      · obtain ⟨s,hs⟩ := hS
        refine ⟨s,Finset.mem_univ _,?_⟩
        rw [ite_eq_left hs]
        exact Finset.prod_pos fun v _ ↦ by split_ifs <;> positivity
    have h0 : (∑ s : V→Bool, if td_good G s then td_weight x s else 0)=0 := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum,Complex.ofReal_zero]
      convert hx using 1
      unfold td_eval
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp [td_weight,Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun v _ ↦ by cases s v <;> simp
    linarith
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases h0 : x=0
    · exact ⟨0,td_zero_root,by simpa [h0] using hε⟩
    by_cases h1 : x= -1
    · obtain ⟨w,hw,hd⟩ := td_near_minus_one ε hε
      exact ⟨w,hw,by simpa [h1,dist_comm] using hd⟩
    let b := 1+x
    let ρ := Real.log |b|
    let p : ℝ → ℝ := fun r ↦ (if 0<b then 1 else -1)*Real.exp r-1
    have hb : b ≠ 0 := by dsimp [b]; intro h; apply h1; linarith
    have hP : p ρ = x := by
      dsimp [p,ρ]; rw [Real.exp_log (abs_pos.mpr hb)]
      by_cases h : 0<b <;> simp [h,abs_of_pos,abs_of_nonpos (le_of_not_gt h),b]
    have hp : Continuous p := by dsimp [p]; fun_prop
    obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := ρ)) ε hε
    obtain ⟨a,n,ha,hn,hr,hs⟩ := td_radial ρ δ hδ 0
    have han : a ≠ 0 := by rcases hs with h|h <;> linarith [h.1]
    refine ⟨p (Real.log |a|/n),?_,by simpa [hP,dist_comm] using H (x := Real.log |a|/n) (by simpa [Real.dist_eq] using hr)⟩
    apply td_root_blow ha hn
    have he : (1+p (Real.log |a|/n))^n = a := by
      dsimp [p]
      rw [show (1:ℝ)+((if 0<b then 1 else -1)*Real.exp (Real.log |a| / n)-1) =
          (if 0<b then 1 else -1)*Real.exp (Real.log |a| / n) by ring,mul_pow,td_exp_pow hn.ne' han]
      by_cases hbp : 0<b
      · have hb1 : b<1 := by dsimp [b]; linarith [lt_of_le_of_ne (show x≤0 from hx) h0]
        have hrn : ρ<0 := by dsimp [ρ]; rw [abs_of_pos hbp]; exact Real.log_neg hbp hb1
        rcases hs with h|h
        · linarith [h.2.2]
        · simp [hbp,abs_of_pos h.1]
      · rcases hs with h|h
        · simp [hbp,h.2.1.neg_one_pow,abs_of_neg h.1]
        · simp [hbp,h.2.1.neg_one_pow,abs_of_pos h.1]
    exact_mod_cast (show (1+p (Real.log |a|/n))^n = 1+(a-1) by rw [he]; ring)

end TotalDomination
