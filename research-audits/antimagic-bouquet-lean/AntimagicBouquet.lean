module

public import LocalAntimagic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sigma.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open SimpleGraph LocalAntimagic
open scoped BigOperators
namespace AntimagicBouquet

/-- 论文的两类环：第 i 个中心有 L i 个长环、S i 个短环。 -/
abbrev ab_C {d : ℕ} (L S : Fin d → ℕ) := (Σ i, Fin (L i)) ⊕ (Σ i, Fin (S i))
def ab_hub {d : ℕ} {L S : Fin d → ℕ} : ab_C L S → Fin d :=
  Sum.elim Sigma.fst Sigma.fst
variable {d : ℕ} {L S : Fin d → ℕ}
def ab_len (p : ℕ) : ab_C L S → ℕ := Sum.elim (fun _ => p) (fun _ => p-1)

abbrev ab_X (p : ℕ) (L S : Fin d → ℕ) := Σ c : ab_C L S, Fin (ab_len p c + 1)
abbrev ab_Y (p : ℕ) (L S : Fin d → ℕ) := Fin d ⊕ (Σ c : ab_C L S, Fin (ab_len p c))
abbrev ab_V (p : ℕ) (L S : Fin d → ℕ) := ab_X p L S ⊕ ab_Y p L S
instance : DecidableEq (ab_C L S) := instDecidableEqSum
instance (p : ℕ) : DecidableEq (ab_X p L S) := Sigma.instDecidableEqSigma
instance (p : ℕ) : DecidableEq (ab_Y p L S) := instDecidableEqSum
instance (p : ℕ) : DecidableEq (ab_V p L S) := instDecidableEqSum

/-- 每个 X 顶点的两个邻居依次为环内 Y 顶点，首尾连接同一个中心。 -/
def ab_end (p : ℕ) (u : ab_X p L S) (b : Bool) : ab_Y p L S :=
  if b then
    if h : u.2.val < ab_len p u.1 then .inr ⟨u.1, ⟨u.2.val,h⟩⟩ else .inl (ab_hub u.1)
  else
    if h : u.2.val = 0 then .inl (ab_hub u.1) else .inr ⟨u.1, ⟨u.2.val-1,by have := u.2.isLt; omega⟩⟩

def ab_graph (p : ℕ) (L S : Fin d → ℕ) : SimpleGraph (ab_V p L S) where
  Adj := fun v w => match v,w with
    | .inl u,.inr v | .inr v,.inl u => v = ab_end p u false ∨ v = ab_end p u true
    | _,_ => False
  symm := ⟨by intro v w h; cases v <;> cases w <;> exact h⟩
  loopless := ⟨by intro v; cases v <;> exact id⟩

instance (p : ℕ) : DecidableRel (ab_graph p L S).Adj := by
  intro v w
  cases v <;> cases w <;> simp only [ab_graph] <;> infer_instance

private theorem ab_end_ne (p : ℕ) (hp : 2 ≤ p) (u : ab_X p L S) :
    ab_end p u false ≠ ab_end p u true := by
  rcases u with ⟨c,j⟩
  have hl : 0 < ab_len p c := by cases c <;> simp [ab_len] <;> omega
  by_cases hf : j.val = 0
  · have ht : j.val < ab_len p c := by omega
    simp [ab_end, hf, hl.ne']
  · by_cases ht : j.val < ab_len p c
    · intro he
      have h : j.val - 1 = j.val := by simpa [ab_end, hf, ht, Fin.ext_iff] using he
      omega
    · simp [ab_end, hf, ht]

private def ab_edge (p : ℕ) (e : ab_X p L S × Bool) : (ab_graph p L S).edgeSet :=
  ⟨s(Sum.inl e.1, Sum.inr (ab_end p e.1 e.2)), by cases e.2 <;> first | exact Or.inl rfl | exact Or.inr rfl⟩

private theorem ab_edge_inj (p : ℕ) (hp : 2 ≤ p) : Function.Injective (ab_edge p (L := L) (S := S)) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ h
  have he := congrArg Subtype.val h
  simp [ab_edge] at he
  obtain ⟨rfl,h⟩ := he
  cases b <;> cases c <;> simp_all [ab_end_ne p hp u, Ne.symm (ab_end_ne p hp u)]

private theorem ab_edge_surj (p : ℕ) : Function.Surjective (ab_edge p (L := L) (S := S)) := by
  rintro ⟨e,he⟩
  obtain ⟨⟨v,w⟩,h⟩ := Sym2.mk_surjective e
  change s(v,w) = e at h
  subst e
  rw [mem_edgeSet] at he
  cases v <;> cases w
  · exact False.elim he
  · rcases he with rfl | rfl
    · exact ⟨(_,false),rfl⟩
    · exact ⟨(_,true),rfl⟩
  · rcases he with rfl | rfl
    · exact ⟨(_,false),Subtype.ext Sym2.eq_swap⟩
    · exact ⟨(_,true),Subtype.ext Sym2.eq_swap⟩
  · exact False.elim he

private theorem ab_end_y (p : ℕ) (c : ab_C L S) (j : Fin (ab_len p c))
    (u : ab_X p L S) :
    (ab_end p u false = .inr ⟨c,j⟩ ↔ u = ⟨c,j.succ⟩) ∧
    (ab_end p u true = .inr ⟨c,j⟩ ↔ u = ⟨c,j.castSucc⟩) := by
  rcases u with ⟨w,k⟩
  by_cases h : w = c
  · subst w
    constructor
    · by_cases hk : k.val = 0
      · simp [ab_end, hk, Fin.ext_iff]
      · simp [ab_end, hk, Fin.ext_iff]
        omega
    · by_cases hk : k.val < ab_len p c
      · simp [ab_end, hk, Fin.ext_iff]
      · simp [ab_end, hk, Fin.ext_iff]
        omega
  · constructor <;> simp [ab_end, h] <;> split <;> simp_all

private theorem ab_end_hub (p : ℕ) (i : Fin d) (u : ab_X p L S) :
    (ab_end p u false = .inl i ↔ ab_hub u.1 = i ∧ u.2 = 0) ∧
    (ab_end p u true = .inl i ↔ ab_hub u.1 = i ∧ u.2 = Fin.last (ab_len p u.1)) := by
  constructor
  · by_cases hz : u.2.val = 0 <;> simp [ab_end, hz, Fin.ext_iff]
  · have hu := u.2.isLt
    by_cases ht : u.2.val < ab_len p u.1 <;> simp [ab_end, ht, Fin.ext_iff] <;> omega

section
variable (p : ℕ) (hp : 2 ≤ p)
variable (f : ag_Label (ab_graph p L S))

private def ab_lab (u : ab_X p L S) (b : Bool) := (f (ab_edge p (u,b))).val+1

include hp in
private theorem ab_weight (v : ab_V p L S) :
    ag_weight (G := ab_graph p L S) f v = ∑ u : ab_X p L S, ∑ b : Bool,
      if v = Sum.inl u ∨ v = Sum.inr (ab_end p u b) then ab_lab p f u b else 0 := by
  rw [ag_weight, ← Fintype.sum_prod_type']
  let e := Equiv.ofBijective (ab_edge p (L := L) (S := S)) ⟨ab_edge_inj p hp, ab_edge_surj p⟩
  apply (Fintype.sum_equiv e _ _ ?_).symm
  intro u
  change _ = if v ∈ (ab_edge p u : Sym2 (ab_V p L S)) then (f (ab_edge p u)).val+1 else 0
  change _ = if v ∈ s(Sum.inl u.1, Sum.inr (ab_end p u.1 u.2)) then (f (ab_edge p u)).val+1 else 0
  by_cases h : v = Sum.inl u.1 ∨ v = Sum.inr (ab_end p u.1 u.2) <;> simp [h, ab_lab, Sym2.mem_iff]

include hp in
private theorem ab_WX (u : ab_X p L S) :
    ag_weight (G := ab_graph p L S) f (.inl u) = ab_lab p f u false + ab_lab p f u true := by
  rw [ab_weight p hp]
  simp [add_comm]

include hp in
private theorem ab_WY (c : ab_C L S) (j : Fin (ab_len p c)) :
    ag_weight (G := ab_graph p L S) f (.inr (.inr ⟨c,j⟩)) =
      ab_lab p f ⟨c,j.succ⟩ false + ab_lab p f ⟨c,j.castSucc⟩ true := by
  rw [ab_weight p hp]
  simp only [Fintype.sum_bool, reduceCtorEq, false_or, Sum.inr.injEq]
  have h₁ (u) := (ab_end_y p c j u).1
  have h₂ (u) := (ab_end_y p c j u).2
  simp_rw [show ∀ u, Sum.inr ⟨c,j⟩ = ab_end p u false ↔ u = ⟨c,j.succ⟩ from fun u => eq_comm.trans (h₁ u),
    show ∀ u, Sum.inr ⟨c,j⟩ = ab_end p u true ↔ u = ⟨c,j.castSucc⟩ from fun u => eq_comm.trans (h₂ u)]
  simp [Finset.sum_add_distrib, add_comm]

include hp in
private theorem ab_WH (i : Fin d) :
    ag_weight (G := ab_graph p L S) f (.inr (.inl i)) =
      ∑ c : ab_C L S, if ab_hub c = i then
        ab_lab p f ⟨c,0⟩ false + ab_lab p f ⟨c,Fin.last _⟩ true else 0 := by
  rw [ab_weight p hp]
  simp only [Fintype.sum_bool, reduceCtorEq, false_or, Sum.inr.injEq]
  simp_rw [show ∀ u : ab_X p L S, Sum.inl i = ab_end p u false ↔ ab_hub u.1 = i ∧ u.2 = 0 from
      fun u => eq_comm.trans (ab_end_hub p i u).1,
    show ∀ u : ab_X p L S, Sum.inl i = ab_end p u true ↔ ab_hub u.1 = i ∧ u.2 = Fin.last _ from
      fun u => eq_comm.trans (ab_end_hub p i u).2]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : ab_hub c = i
  · simp [h, Finset.sum_add_distrib, add_comm]
    exact Fintype.sum_ite_eq' (0 : Fin (ab_len p c+1)) (fun j => ab_lab p f ⟨c,j⟩ false)
  · simp [h]

end

-- 长环和短环分别由自然数编号，双射在存在性证明中选取。
section
variable {u q h x m : ℕ}
variable (eL : (Σ i, Fin (L i)) ≃ Fin u)
variable (eS : (Σ i, Fin (S i)) ≃ Fin (d*q-u))
def ab_seed : ab_C L S → ℕ :=
  Sum.elim (fun i => (eL i).val+1) (fun i => q+(eS i).val)

private theorem ab_seed_inj (hq : q = 2*u+1) : Function.Injective (ab_seed eL eS) := by
  intro c w e
  rcases c with c|c <;> rcases w with w|w <;> simp [ab_seed] at e ⊢
  · exact eL.injective (Fin.ext e)
  · have := (eL c).isLt; omega
  · have := (eL w).isLt; omega
  · exact eS.injective (Fin.ext e)

end

/-- 长环与短环的起始标签区间，保证两类标签不会发生镜像碰撞。 -/
private theorem ab_seed_bounds {u q h : ℕ} (hq : q = 2*u+1) (hh : h = 2*(d*q))
    (hhq : q < h) (_hu : u ≤ d*q) (eL : (Σ i, Fin (L i)) ≃ Fin u)
    (eS : (Σ i, Fin (S i)) ≃ Fin (d*q-u)) (c : ab_C L S) :
    0 < ab_seed eL eS c ∧ ab_seed eL eS c < h ∧ 2*ab_seed eL eS c < h+q ∧
      (2*ab_seed eL eS c < q ∨ q ≤ ab_seed eL eS c) := by
  cases c with
  | inl c =>
    have := (eL c).isLt
    simp [ab_seed]
    omega
  | inr c =>
    have := (eS c).isLt
    simp [ab_seed]
    omega

/-- 任意按纸面总数与中心方程分配的长短环，均具有局部反魔色数二。 -/
theorem ab_two_family (hd : 2 ≤ d) {t : ℕ} (ht : 0 < t)
    (hL : ∑ i, L i = d*t) (hS : ∑ i, S i = d*(2*(d*t)+1)-d*t)
    (hcenter : ∀ i, L i + (2*d+1)*S i = 2*(d*(2*(d*t)+1))+1) :
    ag_number (ab_graph (2*(d*t)) L S) = 2 := by
  let u := d*t
  let p := 2*u
  let q := p+1
  let h := 2*(d*q)
  let x := p*h+q
  let m := x-1
  let y := x+h
  have hu : 0 < u := Nat.mul_pos (by omega) ht
  have hp : 2 ≤ p := by unfold p; omega
  have hu' : u ≤ d*q := by
    have hq : u ≤ q := by unfold q p; omega
    exact hq.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hhq : q < h := by unfold h; nlinarith [show 0 < q by unfold q; omega]
  have hh : 0 < h := by omega
  let eL : (Σ i, Fin (L i)) ≃ Fin u := Fintype.equivFinOfCardEq (by simpa [u] using hL)
  let eS : (Σ i, Fin (S i)) ≃ Fin (d*q-u) := Fintype.equivFinOfCardEq (by simpa [u,p,q] using hS)
  let a := ab_seed eL eS
  have ha (c : ab_C L S) : 0 < a c ∧ a c < h ∧ 2*a c < h+q ∧ (2*a c < q ∨ q ≤ a c) := ab_seed_bounds (show q=2*u+1 by rfl) (show h=2*(d*q) by rfl) hhq hu' eL eS c
  let base (v : ab_X p L S) := a v.1 + h*v.2.val
  have hbase (v : ab_X p L S) : 0 < base v ∧ base v < x := by
    rcases v with ⟨c,j⟩
    have ha' := ha c
    constructor
    · change 0 < a c + h*j.val; omega
    · rcases c with c|c
      · have hj : j.val ≤ p := by simpa [ab_len] using Nat.le_of_lt_succ j.isLt
        have hmul := Nat.mul_le_mul_left h hj
        change a (.inl c)+h*j.val < p*h+q
        have hsmall : a (.inl c) < q := by change (eL c).val+1 < q; have := (eL c).isLt; unfold q p; omega
        rw [Nat.mul_comm p h]
        omega
      · have hj : j.val+1 ≤ p := by
          have := j.isLt
          simp [ab_len] at this; omega
        have hmul := Nat.mul_le_mul_left h hj
        change a (.inr c)+h*j.val < p*h+q
        rw [Nat.mul_add, Nat.mul_one] at hmul
        rw [Nat.mul_comm p h]
        omega
  have hbase_inj : Function.Injective base := by
    intro v w e
    have hmod := congrArg (· % h) e
    change (a v.1+h*v.2.val)%h = (a w.1+h*w.2.val)%h at hmod
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha v.1).2.1, Nat.mod_eq_of_lt (ha w.1).2.1] at hmod
    rcases v with ⟨c,j⟩
    rcases w with ⟨c',k⟩
    have hc := ab_seed_inj eL eS (show q=2*u+1 by rfl) hmod
    change c = c' at hc
    subst c'
    congr 1
    apply Fin.ext
    apply Nat.mul_left_cancel hh
    change a c+h*j.val = a c+h*k.val at e
    omega
  have hmirror (v w : ab_X p L S) : base v + base w ≠ x := by
    intro e
    have he : (a v.1+a w.1) + h*(v.2.val+w.2.val) = q+h*p := by
      dsimp [base,x] at e
      rw [Nat.mul_add, Nat.mul_comm h p]
      omega
    have hm := congrArg (· % h) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhq] at hm
    have hv := ha v.1
    have hw := ha w.1
    by_cases hsmall : a v.1+a w.1 < h
    · rw [Nat.mod_eq_of_lt hsmall] at hm
      rcases hv.2.2.2 with hv'|hv' <;> rcases hw.2.2.2 with hw'|hw' <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : h ≤ a v.1+a w.1),
        Nat.mod_eq_of_lt (by omega : a v.1+a w.1-h < h)] at hm
      omega
  let raw (v : ab_X p L S × Bool) := if v.2 then x-base v.1 else base v.1
  have hraw (v : ab_X p L S × Bool) : 1 ≤ raw v ∧ raw v ≤ m := by
    rcases v with ⟨v,b⟩
    have hb := hbase v
    cases b
    · change 1 ≤ base v ∧ base v ≤ x-1; omega
    · change 1 ≤ x-base v ∧ x-base v ≤ x-1; omega
  let rank (v : ab_X p L S × Bool) : Fin m := ⟨raw v-1, by have := hraw v; omega⟩
  have hinj : Function.Injective rank := by
    rintro ⟨v,b⟩ ⟨w,c⟩ he
    have he' : raw (v,b) = raw (w,c) := by
      have h₁ := hraw (v,b)
      have h₂ := hraw (w,c)
      have := congrArg Fin.val he
      change raw (v,b)-1 = raw (w,c)-1 at this
      omega
    have hv := hbase v
    have hw := hbase w
    cases b <;> cases c <;> simp [raw] at he' ⊢
    · exact hbase_inj he'
    · exact (hmirror v w (by omega)).elim
    · exact (hmirror v w (by omega)).elim
    · exact hbase_inj (by omega)
  have hc : Fintype.card (ab_X p L S × Bool) = m := by
    have huq : d*q-u+u = d*q := Nat.sub_add_cancel hu'
    have hS' : ∑ i, S i = d*q-u := hS
    change Fintype.card ((Σ c : ab_C L S, Fin (ab_len p c + 1)) × Bool) = m
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool]
    have hcard (c : ab_C L S) : Fintype.card (Fin (ab_len p c + 1)) = ab_len p c+1 := Fintype.card_fin _
    simp_rw [hcard]
    rw [Fintype.sum_sum_type]
    have hl : (∑ c : (Σ i, Fin (L i)), (ab_len p (L := L) (S := S) (.inl c)+1)) =
        ∑ _ : (Σ i, Fin (L i)), (p+1) := by apply Finset.sum_congr rfl; intro c _; rfl
    have hr : (∑ c : (Σ i, Fin (S i)), (ab_len p (L := L) (S := S) (.inr c)+1)) =
        ∑ _ : (Σ i, Fin (S i)), (p-1+1) := by apply Finset.sum_congr rfl; intro c _; rfl
    rw [hl, hr]
    rw [Nat.sub_add_cancel (show 1≤p by omega)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_sigma, Fintype.card_fin, hL, hS']
    change (u*(p+1)+(d*q-u)*p)*2 = p*h+q-1
    rw [show q=p+1 from rfl, Nat.add_sub_assoc (by omega : 1≤p+1), Nat.add_sub_cancel]
    calc
      _ = (d*q-u+u)*p*2+2*u := by ring
      _ = p*h+p := by rw [huq]; dsimp [h,p]; ring
  let e := Equiv.ofBijective (ab_edge p (L := L) (S := S)) ⟨ab_edge_inj p hp,ab_edge_surj p⟩
  let g := Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,by simpa using hc⟩)
  have hec := (Fintype.card_congr e).symm.trans hc
  let f : ag_Label (ab_graph p L S) := e.symm.trans (g.trans (finCongr hec.symm))
  have hf (v : ab_X p L S) (b : Bool) : ab_lab p f v b = raw (v,b) := by
    have hh := hraw (v,b)
    change ((f (e (v,b))).val + 1) = _
    simp [f,g,rank]
    omega
  have WX (v : ab_X p L S) : ag_weight (G := ab_graph p L S) f (.inl v) = x := by
    rw [ab_WX p hp f, hf, hf]
    have hb := hbase v
    simp [raw]
    omega
  have WY (c : ab_C L S) (j : Fin (ab_len p c)) :
      ag_weight (G := ab_graph p L S) f (.inr (.inr ⟨c,j⟩)) = y := by
    rw [ab_WY p hp f, hf, hf]
    have hb := hbase ⟨c,j.castSucc⟩
    simp [raw, base, y, Nat.mul_add]
    dsimp [base] at hb
    omega
  have Hend (c : ab_C L S) :
      raw (⟨c,0⟩,false) + raw (⟨c,Fin.last _⟩,true) =
        Sum.elim (fun _ => q) (fun _ => h+q) c := by
    have hb := hbase ⟨c,Fin.last _⟩
    change _ + _ = _
    rw [show raw (⟨c,0⟩,false) = a c by simp [raw,base]]
    change a c + (x - (a c+h*ab_len p c)) = _
    have hb' : a c+h*ab_len p c < x := hb.2
    rw [show a c + (x-(a c+h*ab_len p c)) = x-h*ab_len p c by omega]
    cases c with
    | inl c => simp [ab_len,x,Nat.mul_comm p h]
    | inr c =>
      change x-h*(p-1) = h+q
      rw [Nat.mul_sub, Nat.mul_one]
      change p*h+q-(h*p-h) = h+q
      rw [Nat.mul_comm p h]
      have hh' : h ≤ h*p := by exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  have WH (i : Fin d) : ag_weight (G := ab_graph p L S) f (.inr (.inl i)) = y := by
    rw [ab_WH p hp f]
    simp_rw [hf, Hend]
    rw [Fintype.sum_sum_type]
    change ((∑ c : (Σ i, Fin (L i)), if c.1=i then q else 0) +
      ∑ c : (Σ i, Fin (S i)), if c.1=i then h+q else 0) = y
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    have hl (j : Fin d) : (∑ _ : Fin (L j), if j=i then q else 0) =
        if j=i then L j*q else 0 := by by_cases e : j=i <;> simp [e]
    have hs (j : Fin d) : (∑ _ : Fin (S j), if j=i then h+q else 0) =
        if j=i then S j*(h+q) else 0 := by by_cases e : j=i <;> simp [e]
    simp_rw [hl, hs]
    rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
    change L i*q+S i*(h+q) = y
    calc
      _ = q*(L i+(2*d+1)*S i) := by dsimp [h]; ring
      _ = q*(h+1) := by rw [hcenter]
      _ = y := by dsimp [y,x,q]; ring
  have W (v : ab_V p L S) :
      ag_weight (G := ab_graph p L S) f v = if v.isLeft then x else y := by
    rcases v with v | (i|⟨c,j⟩)
    · simpa using WX v
    · simpa using WH i
    · simpa using WY c j
  have hgood : ag_proper f := by
    intro v w hvw
    rw [W,W]
    cases v <;> cases w <;> simp_all [ab_graph,y,hh.ne']
  have hcol : ag_colorable (ab_graph p L S) 2 := by
    refine ⟨f,hgood,?_⟩
    have hsub : Finset.univ.image (ag_weight (G := ab_graph p L S) f) ⊆ {x,y} := by
      rintro z hz
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
      rw [W]
      split <;> simp
    exact (Finset.card_le_card hsub).trans (by by_cases h : x=y <;> simp [h])
  refine le_antisymm (iInf_le_of_le 2 (iInf_le _ hcol)) ?_
  apply le_iInf
  intro k
  apply le_iInf
  rintro ⟨l,hl,hk⟩
  let c : ab_C L S := .inl (eL.symm ⟨0,hu⟩)
  let v : ab_X p L S := ⟨c,0⟩
  let w := ab_end p v false
  have hn := hl (.inl v) (.inr w) (.inl rfl)
  have hsub : ({ag_weight (G := ab_graph p L S) l (.inl v),ag_weight (G := ab_graph p L S) l (.inr w)} : Finset ℕ) ⊆
      Finset.univ.image (ag_weight (G := ab_graph p L S) l) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · rw [Finset.mem_singleton] at h
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h.symm⟩
  have hcard := Finset.card_le_card hsub
  simp [hn] at hcard
  exact_mod_cast hcard.trans hk

/-- 论文的任意零和整数偏移族，包括全同构分量的零向量。 -/
theorem ab_offset_family (hd : 2 ≤ d) {t : ℕ} (ht : 0 < t) (v : Fin d → ℤ)
    (hv : ∑ i, v i = 0)
    (hL : ∀ i, 0 ≤ (t : ℤ)+(2*(d : ℤ)+1)*v i)
    (hS : ∀ i, 0 ≤ ((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i) :
    ag_number (ab_graph (2*(d*t))
      (fun i => ((t : ℤ)+(2*(d : ℤ)+1)*v i).toNat)
      (fun i => (((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i).toNat)) = 2 := by
  apply ab_two_family hd ht
  · have h : (∑ i : Fin d, ((t : ℤ)+(2*(d : ℤ)+1)*v i)) = d*t := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv]
    have hs : (∑ i : Fin d, (((t : ℤ)+(2*(d : ℤ)+1)*v i).toNat : ℤ)) = d*t := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hL i)
    exact_mod_cast hs
  · have h : (∑ i : Fin d, (((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i)) =
        (d : ℤ)*((2*(d*t)+1 : ℕ) : ℤ)-d*t := by
      simp [Finset.sum_sub_distrib, hv]
    have hle : d*t ≤ d*(2*(d*t)+1) := Nat.mul_le_mul_left _ (by nlinarith)
    have hz : ((d*(2*(d*t)+1)-d*t : ℕ) : ℤ) = (d : ℤ)*((2*(d*t)+1 : ℕ) : ℤ)-d*t := by
      rw [Int.ofNat_sub hle]; push_cast; rfl
    rw [← hz] at h
    have hs : (∑ i : Fin d, ((((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i).toNat : ℤ)) =
        ((d*(2*(d*t)+1)-d*t : ℕ) : ℤ) := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hS i)
    exact_mod_cast hs
  · intro i
    have h := hL i
    have h' := hS i
    exact_mod_cast (show (((t : ℤ)+(2*(d : ℤ)+1)*v i).toNat : ℤ) +
        (2*(d : ℤ)+1)*((((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i).toNat : ℤ) =
        ((2*(d*(2*(d*t)+1))+1 : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg h, Int.toNat_of_nonneg h']; push_cast; ring)

def ab_long (t : ℕ) (v : Fin d → ℤ) (i : Fin d) : ℕ :=
  ((t : ℤ)+(2*(d : ℤ)+1)*v i).toNat
def ab_short (t : ℕ) (v : Fin d → ℤ) (i : Fin d) : ℕ :=
  (((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i).toNat

/-- 每个零和偏移向量都产生一整条无界的正环数参数族。 -/
theorem ab_offset_eventually (hd : 2 ≤ d) (v : Fin d → ℤ) (hv : ∑ i, v i = 0) :
    ∃ N : ℕ, ∀ t ≥ N, ag_number (ab_graph (2*(d*t)) (ab_long t v) (ab_short t v)) = 2 ∧
        ∀ i, 0 < ab_long t v i ∧ 0 < ab_short t v i := by
  let M := ∑ i, (v i).natAbs
  refine ⟨(2*d+1)*M+1, fun t ht => ?_⟩
  have ht0 : 0 < t := by omega
  have hM : (2*(d : ℤ)+1)*(M : ℤ) < t := by
    exact_mod_cast (show (2*d+1)*M < t by omega)
  have hMv (i : Fin d) : |v i| ≤ (M : ℤ) := by
    have h : (v i).natAbs ≤ M := Finset.single_le_sum (f := fun j : Fin d => (v j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hL (i : Fin d) : 0 < (t : ℤ)+(2*(d : ℤ)+1)*v i := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hMv i)).1 (show 0 ≤ 2*(d : ℤ)+1 by linarith)
    linarith
  have hS (i : Fin d) : 0 < ((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i := by
    have h := (abs_le.mp (hMv i)).2
    have hm : (M : ℤ) < t := by nlinarith [show 0 ≤ (M : ℤ) by positivity]
    have ht' : 0 < (t : ℤ) := by exact_mod_cast ht0
    push_cast
    nlinarith
  exact ⟨ab_offset_family hd ht0 v hv (fun i => (hL i).le) (fun i => (hS i).le),
    fun i => ⟨Int.pos_iff_toNat_pos.mp (hL i), Int.pos_iff_toNat_pos.mp (hS i)⟩⟩

/-- 每个顶点所属的中心编号。 -/
def ab_comp (p : ℕ) : ab_V p L S → Fin d :=
  Sum.elim (fun u => ab_hub u.1) (Sum.elim id (fun u => ab_hub u.1))

private theorem ab_end_comp (p : ℕ) (u : ab_X p L S) (b : Bool) :
    ab_comp p (.inr (ab_end p u b)) = ab_hub u.1 := by
  cases b <;> simp only [ab_end, Bool.false_eq_true, ite_false, ite_true] <;> split <;> rfl

private theorem ab_adj_comp (p : ℕ) {v w : ab_V p L S} (h : (ab_graph p L S).Adj v w) :
    ab_comp p v = ab_comp p w := by
  rcases v with v|v <;> rcases w with w|w
  · exact False.elim h
  · rcases h with rfl|rfl <;> exact (ab_end_comp p v _).symm
  · rcases h with rfl|rfl <;> exact ab_end_comp p w _
  · exact False.elim h

private theorem ab_X_reach (p : ℕ) (c : ab_C L S) (j : Fin (ab_len p c+1)) :
    (ab_graph p L S).Reachable (.inl ⟨c,j⟩) (.inr (.inl (ab_hub c))) := by
  by_cases hz : j.val=0
  · exact Adj.reachable (.inl (by simp [ab_end,hz]))
  · let r : Fin (ab_len p c) := ⟨j.val-1,by have := j.isLt; omega⟩
    have hj : j = r.succ := Fin.ext (by dsimp [r]; omega)
    have h₁ : (ab_graph p L S).Adj (.inl ⟨c,j⟩) (.inr (.inr ⟨c,r⟩)) :=
      .inl (((ab_end_y p c r ⟨c,j⟩).1.mpr (congrArg (Sigma.mk c) hj)).symm)
    have h₂ : (ab_graph p L S).Adj (.inr (.inr ⟨c,r⟩)) (.inl ⟨c,r.castSucc⟩) :=
      .inr (((ab_end_y p c r ⟨c,r.castSucc⟩).2.mpr rfl).symm)
    exact h₁.reachable.trans (h₂.reachable.trans (ab_X_reach p c r.castSucc))
termination_by j.val
decreasing_by
  simp only [Fin.val_castSucc]
  omega

private theorem ab_reach_hub (p : ℕ) (v : ab_V p L S) :
    (ab_graph p L S).Reachable v (.inr (.inl (ab_comp p v))) := by
  rcases v with ⟨c,j⟩ | (i|⟨c,j⟩)
  · exact ab_X_reach p c j
  · exact SimpleGraph.Reachable.rfl
  · have h : (ab_graph p L S).Adj (.inr (.inr ⟨c,j⟩)) (.inl ⟨c,j.castSucc⟩) :=
      .inr (((ab_end_y p c j ⟨c,j.castSucc⟩).2.mpr rfl).symm)
    exact h.reachable.trans (ab_X_reach p c j.castSucc)

/-- 图的连通分量恰是各个独立花束，不会遗漏或增加分量。 -/
theorem ab_reachable_iff (p : ℕ) (v w : ab_V p L S) :
    (ab_graph p L S).Reachable v w ↔ ab_comp p v = ab_comp p w := by
  constructor
  · rintro ⟨a⟩
    induction a with
    | nil => rfl
    | cons h _ ih => exact (ab_adj_comp p h).trans ih
  · intro h
    exact (ab_reach_hub p v).trans (h ▸ (ab_reach_hub p w).symm)

theorem ab_components (p : ℕ) : Nonempty ((ab_graph p L S).ConnectedComponent ≃ Fin d) := by
  refine ⟨⟨Quot.lift (ab_comp p) (fun v w h => (ab_reachable_iff p v w).mp h),
    fun i => Quot.mk _ (Sum.inr (Sum.inl i)), ?_, fun _ => rfl⟩⟩
  intro q
  induction q using Quot.inductionOn with
  | h v => exact Quot.sound ((ab_reachable_iff p _ _).mpr rfl)

/-- 非中心点度数为二，中心度数恰为其环数量的两倍。 -/
theorem ab_degree_X (p : ℕ) (hp : 2 ≤ p) (u : ab_X p L S) :
    (ab_graph p L S).degree (.inl u) = 2 := by
  have h : (ab_graph p L S).neighborFinset (.inl u) =
      {Sum.inr (ab_end p u false),Sum.inr (ab_end p u true)} := by
    ext v
    rw [mem_neighborFinset]
    cases v <;> simp [ab_graph]
  rw [degree,h]
  simp [ab_end_ne p hp u]

theorem ab_degree_Y (p : ℕ) (c : ab_C L S) (j : Fin (ab_len p c)) :
    (ab_graph p L S).degree (.inr (.inr ⟨c,j⟩)) = 2 := by
  have h : (ab_graph p L S).neighborFinset (.inr (.inr ⟨c,j⟩)) =
      {Sum.inl ⟨c,j.succ⟩,Sum.inl ⟨c,j.castSucc⟩} := by
    ext v
    rw [mem_neighborFinset]
    cases v with
    | inl u =>
      change (Sum.inr ⟨c,j⟩ = ab_end p u false ∨ Sum.inr ⟨c,j⟩ = ab_end p u true) ↔ _
      rw [show Sum.inr ⟨c,j⟩ = ab_end p u false ↔ u=⟨c,j.succ⟩ from eq_comm.trans (ab_end_y p c j u).1,
        show Sum.inr ⟨c,j⟩ = ab_end p u true ↔ u=⟨c,j.castSucc⟩ from eq_comm.trans (ab_end_y p c j u).2]
      simp
    | inr w => simp [ab_graph]
  rw [degree,h]
  have hn : j.succ ≠ j.castSucc := by intro e; have := congrArg Fin.val e; simp at this
  simp [hn]

private def ab_hub_neighbor (p : ℕ) (c : ab_C L S × Bool) : ab_V p L S :=
  .inl ⟨c.1, if c.2 then Fin.last _ else 0⟩

theorem ab_degree_hub (p : ℕ) (hp : 2 ≤ p) (i : Fin d) :
    (ab_graph p L S).degree (.inr (.inl i)) = 2*(L i+S i) := by
  have hinj : Function.Injective (ab_hub_neighbor p (L := L) (S := S)) := by
    rintro ⟨c,b⟩ ⟨w,a⟩ e
    have he := Sum.inl.inj e
    have hw := congrArg Sigma.fst he
    change c=w at hw
    subst w
    have hl : 0 < ab_len p c := by cases c <;> simp [ab_len] <;> omega
    have hval := congrArg (fun u : ab_X p L S => u.2.val) he
    cases b <;> cases a <;> simp [hl.ne'] at hval ⊢
    omega
  let U := (Finset.univ : Finset (ab_C L S)).filter (fun c => ab_hub c=i)
  let e : (ab_C L S × Bool) ↪ ab_V p L S := ⟨ab_hub_neighbor p,hinj⟩
  have h : (ab_graph p L S).neighborFinset (.inr (.inl i)) = (U.product Finset.univ).map e := by
    ext v
    rw [mem_neighborFinset]
    cases v with
    | inl u =>
      change (Sum.inl i = ab_end p u false ∨ Sum.inl i = ab_end p u true) ↔ _
      rw [eq_comm, eq_comm (a := Sum.inl i), (ab_end_hub p i u).1, (ab_end_hub p i u).2]
      constructor
      · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
        · exact Finset.mem_map.mpr ⟨(u.1,false), by simp [U,h₁], by cases u; simp_all [e,ab_hub_neighbor]⟩
        · exact Finset.mem_map.mpr ⟨(u.1,true), by simp [U,h₁], by cases u; simp_all [e,ab_hub_neighbor]⟩
      · rintro h
        obtain ⟨⟨c,b⟩,hc,he⟩ := Finset.mem_map.mp h
        have hc' : ab_hub c=i := by simpa [U] using hc
        change Sum.inl ⟨c, if b then Fin.last _ else 0⟩ = Sum.inl u at he
        have he' := Sum.inl.inj he
        subst u
        cases b <;> simp [hc']
    | inr v => simp [ab_graph, e, ab_hub_neighbor, U]
  rw [degree,h,Finset.card_map]
  have hc : (U.product (Finset.univ : Finset Bool)).card = U.card*2 := by
    simp
  rw [hc, Nat.mul_comm U.card 2]
  congr 1
  change (Finset.univ.filter (fun c : ab_C L S => ab_hub c=i)).card = _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  change ((∑ c : (Σ j, Fin (L j)), if c.1=i then (1:ℕ) else 0)+
    ∑ c : (Σ j, Fin (S j)), if c.1=i then (1:ℕ) else 0) = _
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  have hL (j : Fin d) : (∑ _ : Fin (L j), if j=i then (1:ℕ) else 0) =
      if j=i then L j else 0 := by by_cases h : j=i <;> simp [h]
  have hS (j : Fin d) : (∑ _ : Fin (S j), if j=i then (1:ℕ) else 0) =
      if j=i then S j else 0 := by by_cases h : j=i <;> simp [h]
  simp_rw [hL,hS]
  rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']

/-- 偏移参数由中心度数恢复：不同偏移的正环数花束分量不可能同构。 -/
theorem ab_offset_degree (hd : 2 ≤ d) {t : ℕ} (ht : 0 < t) (v : Fin d → ℤ)
    (i : Fin d) (hL : 0 ≤ (t : ℤ)+(2*(d : ℤ)+1)*v i)
    (hS : 0 ≤ ((2*(d*t)+1 : ℕ) : ℤ)-(t : ℤ)-v i) :
    ((ab_graph (2*(d*t)) (ab_long t v) (ab_short t v)).degree (.inr (.inl i)) : ℤ) =
      2*((2*(d*t)+1 : ℕ) + 2*(d : ℤ)*v i) := by
  rw [ab_degree_hub _ (by nlinarith)]
  push_cast
  rw [ab_long, ab_short, Int.toNat_of_nonneg hL, Int.toNat_of_nonneg hS]
  push_cast; ring

end AntimagicBouquet
