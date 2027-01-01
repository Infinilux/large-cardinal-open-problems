module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FinCases

@[expose] public section
open scoped BigOperators
open Finset SimpleGraph

namespace KromaticCertificates

abbrev kc_V := Fin 8
abbrev kc_S := Finset kc_V
abbrev kc_P := ℕ × ℕ
abbrev kc_Data := Finset kc_S × Finset kc_S

/-- 补图由其边集定义；团是原图中的独立载色集。 -/
def kc_graph (E : Finset kc_S) : SimpleGraph kc_V where
  Adj u v := u ≠ v ∧ {u, v} ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (E : Finset kc_S) : DecidableRel (kc_graph E).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ {u,v} ∈ E))

def kc_cliques (E : Finset kc_S) (k : ℕ) : Finset kc_S :=
  ((univ : kc_S).powersetCard k).filter fun S => (kc_graph E).IsClique (S : Set kc_V)

def kc_prof (D : kc_Data) (S : kc_S) : kc_P :=
  ((D.1.filter (· ⊆ S)).card, (D.2.filter (· ⊆ S)).card)

/-- 论文式 (4)：按 x 的次数分层，记录每个 y,z 单项式的重数。 -/
def kc_M (D : kc_Data) (A : kc_S) (s : ℕ) : Multiset kc_P :=
  (((univ : kc_S).powersetCard s).filter (A ⊆ ·)).val.map (kc_prof D)

def kc_shift (a b : ℕ) : Multiset kc_P → Multiset kc_P :=
  Multiset.map fun p => (p.1+a,p.2+b)

section
variable {R : Type*} [CommRing R] {C : Type*} [Fintype C] [DecidableEq C]

/-- 每个颜色选一个补图中的团（或空集），要求这些载色集覆盖全部顶点。 -/
def kc_K (E : Finset kc_S) (x : C → R) : R :=
  ∑ f : C → kc_S, if (univ.biUnion f = univ) ∧
    (∀ c, (kc_graph E).IsClique (f c : Set kc_V)) then ∏ c, x c ^ (f c).card else 0

omit [DecidableEq C] in
/-- 载色集条件恰为原图每点非空着色且相邻点没有公共颜色。 -/
theorem kc_carriers_legal (E : Finset kc_S) (f : C → kc_S) :
    ((univ.biUnion f = univ) ∧ (∀ c, (kc_graph E).IsClique (f c : Set kc_V))) ↔
      (∀ v : kc_V, ∃ c, v ∈ f c) ∧
      (∀ v w, (kc_graph E)ᶜ.Adj v w → ∀ c, ¬(v ∈ f c ∧ w ∈ f c)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun v => ?_, fun v w h c hm => ?_⟩
    · have hv : v ∈ univ.biUnion f := by rw [h₁]; exact mem_univ _
      simpa using hv
    · exact h.2 (h₂ c hm.1 hm.2 h.1)
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, fun c v hv w hw hne => ?_⟩
    · ext v
      simp [h₁ v]
    · by_contra h
      exact h₂ v w ⟨hne,h⟩ c ⟨hv,hw⟩

omit [DecidableEq C] in
private theorem kc_cover_ie (f : C → kc_S) :
    (∑ D : kc_S, if ∀ c, f c ⊆ Dᶜ then (-1 : R) ^ D.card else 0) =
      if univ.biUnion f = (univ : kc_S) then 1 else 0 := by
  let U := univ.biUnion f
  have h (D : kc_S) : (∀ c, f c ⊆ Dᶜ) ↔ D ⊆ Uᶜ := by
    rw [← compl_subset_compl, compl_compl]
    simp [U]
  simp_rw [h, ← sum_filter]
  have e : (univ : Finset kc_S).filter (· ⊆ Uᶜ) = Uᶜ.powerset := by ext D; simp
  rw [e]
  have hz := Finset.sum_powerset_neg_one_pow_card (x := Uᶜ)
  have he := congrArg (Int.castRingHom R) hz
  simpa [U, apply_ite] using he

/-- 容斥消去未被颜色覆盖的顶点。 -/
private theorem kc_exclusion (E : Finset kc_S) (x : C → R) :
    kc_K E x = ∑ D : kc_S, (-1 : R)^D.card *
      ∏ c, ∑ T : kc_S, if T ⊆ Dᶜ ∧ (kc_graph E).IsClique (T : Set kc_V)
        then x c ^ T.card else 0 := by
  unfold kc_K
  simp_rw [Fintype.prod_sum, Fintype.prod_ite_zero, mul_sum, Finset.sum_comm (s := (univ : Finset kc_S))]
  apply sum_congr rfl
  intro f _
  simp only [forall_and]
  by_cases h : ∀ c, (kc_graph E).IsClique (f c : Set kc_V)
  · simp [h]
    have e (D : kc_S) :
        (if ∀ c, f c ⊆ Dᶜ then (-1 : R)^D.card * ∏ c, x c ^ (f c).card else 0) =
        (if ∀ c, f c ⊆ Dᶜ then (-1 : R)^D.card else 0) * ∏ c, x c ^ (f c).card := by
      split <;> simp_all
    simp_rw [e]
    rw [← sum_mul, kc_cover_ie]
    split <;> simp_all
  · simp [h]

private theorem kc_clique_count (E : Finset kc_S) (S : kc_S) (d : ℕ) :
    ((S.powersetCard d).filter fun T : kc_S => (kc_graph E).IsClique (T : Set kc_V)) =
      (kc_cliques E d).filter (· ⊆ S) := by
  ext T
  simp [kc_cliques, Finset.mem_powersetCard, and_left_comm, and_assoc, and_comm]

/-- 每色的载色集团大小至多三，故贡献只依赖点、边、三角形数目。 -/
private theorem kc_eval_cliques (E : Finset kc_S) (D : kc_Data)
    (he : kc_cliques E 2 = D.1) (ht : kc_cliques E 3 = D.2)
    (h4 : ∀ S : kc_S, (kc_graph E).IsClique (S : Set kc_V) → S.card ≤ 3)
    (S : kc_S) (x : R) :
    (∑ T : kc_S, if T ⊆ S ∧ (kc_graph E).IsClique (T : Set kc_V) then x ^ T.card else 0) =
      1 + S.card * x + (kc_prof D S).1 * x^2 + (kc_prof D S).2 * x^3 := by
  rw [← sum_filter]
  let L := (univ : Finset kc_S).filter fun T => T ⊆ S ∧ (kc_graph E).IsClique (T : Set kc_V)
  change (∑ T ∈ L, x ^ T.card) = _
  rw [← sum_fiberwise_of_maps_to (t := Finset.range 4) (g := Finset.card)
    (fun T h => mem_range.mpr (Nat.lt_succ_of_le (h4 T (mem_filter.mp h).2.2))) (fun T => x^T.card)]
  have hf (d : ℕ) : L.filter (fun T => T.card = d) =
      (S.powersetCard d).filter fun T : kc_S => (kc_graph E).IsClique (T : Set kc_V) := by
    ext T
    simp [L, mem_powersetCard, and_assoc, and_comm]
  simp only [hf]
  have hs (d : ℕ) : (∑ T ∈ (S.powersetCard d).filter (fun T : kc_S => (kc_graph E).IsClique (T : Set kc_V)), x^T.card) =
      (((S.powersetCard d).filter fun T : kc_S => (kc_graph E).IsClique (T : Set kc_V)).card : R) * x^d := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro T hT
    rw [(mem_powersetCard.mp (mem_filter.mp hT).1).2]
  simp only [hs]
  have h1 : (S.powersetCard 1).filter (fun T : kc_S => (kc_graph E).IsClique (T : Set kc_V)) = S.powersetCard 1 := by
    apply filter_eq_self.mpr
    intro T h
    obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp h).2
    simp
  simp [sum_range_succ, powersetCard_zero, h1, card_powersetCard, kc_clique_count E S 2,
    kc_clique_count E S 3, kc_prof, he, ht, filter_singleton]

/-- 对应纸面的从团覆盖多项式到 KSF 的线性传递，直接按有限色集作容斥。 -/
private theorem kc_same_profile (E F : Finset kc_S) (D D' : kc_Data)
    (he : kc_cliques E 2 = D.1) (ht : kc_cliques E 3 = D.2)
    (he' : kc_cliques F 2 = D'.1) (ht' : kc_cliques F 3 = D'.2)
    (h4 : ∀ S : kc_S, (kc_graph E).IsClique (S : Set kc_V) → S.card ≤ 3)
    (h4' : ∀ S : kc_S, (kc_graph F).IsClique (S : Set kc_V) → S.card ≤ 3)
    (hM : ∀ s, kc_M D ∅ s = kc_M D' ∅ s) (x : C → R) :
    kc_K E x = kc_K F x := by
  rw [kc_exclusion, kc_exclusion]
  simp_rw [kc_eval_cliques E D he ht h4, kc_eval_cliques F D' he' ht' h4']
  rw [← sum_fiberwise_of_maps_to (t := range 9) (g := fun D : kc_S => Dᶜ.card)
      (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ Sᶜ))) _,
    ← sum_fiberwise_of_maps_to (t := range 9) (g := fun D : kc_S => Dᶜ.card)
      (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ Sᶜ))) _]
  apply sum_congr rfl
  intro s _
  let g (p : kc_P) : R := (-1 : R)^(8-s) * ∏ c, (1 + s*x c + p.1*x c^2 + p.2*x c^3)
  have hconv (B : kc_Data) :
      (∑ T : kc_S with Tᶜ.card = s, (-1 : R)^T.card *
        ∏ c, (1 + Tᶜ.card*x c + (kc_prof B Tᶜ).1*x c^2 + (kc_prof B Tᶜ).2*x c^3)) =
        ((kc_M B ∅ s).map g).sum := by
    rw [kc_M, Multiset.map_map]
    change _ = ∑ T ∈ ((univ : kc_S).powersetCard s).filter (∅ ⊆ ·), g (kc_prof B T)
    simp only [empty_subset, filter_true]
    apply sum_bij (fun T _ => Tᶜ)
    · intro T hT
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hT).2⟩
    · intro T _ U _ h
      exact compl_injective h
    · intro T hT
      exact ⟨Tᶜ, by simp [(mem_powersetCard.mp hT).2], by simp⟩
    · intro T hT
      have h := (mem_filter.mp hT).2
      have h' : T.card = 8-s := by
        have := card_add_card_compl T
        simp only [Fintype.card_fin, h] at this
        omega
      simp [g, h, h']
  rw [hconv D, hconv D', hM s]

end

/-! 删除收缩在每一层中的正重数形式。 -/
def kc_addE (D : kc_Data) (e : kc_S) : kc_Data := (insert e D.1, D.2)
def kc_addT (D : kc_Data) (t : kc_S) : kc_Data := (D.1, insert t D.2)

private theorem kc_prof_E {D : kc_Data} {e : kc_S} (he : e ∉ D.1) (S : kc_S) :
    kc_prof (kc_addE D e) S =
      if e ⊆ S then ((kc_prof D S).1+1,(kc_prof D S).2) else kc_prof D S := by
  by_cases h : e ⊆ S
  · have hn : e ∉ D.1.filter (· ⊆ S) := fun h => he (mem_filter.mp h).1
    simp [kc_prof, kc_addE, filter_insert, h, card_insert_of_notMem hn]
  · simp [kc_prof, kc_addE, filter_insert, h]

private theorem kc_prof_T {D : kc_Data} {t : kc_S} (ht : t ∉ D.2) (S : kc_S) :
    kc_prof (kc_addT D t) S =
      if t ⊆ S then ((kc_prof D S).1,(kc_prof D S).2+1) else kc_prof D S := by
  by_cases h : t ⊆ S
  · have hn : t ∉ D.2.filter (· ⊆ S) := fun h => ht (mem_filter.mp h).1
    simp [kc_prof, kc_addT, filter_insert, h, card_insert_of_notMem hn]
  · simp [kc_prof, kc_addT, filter_insert, h]

/-- 对包含指定新增团的子集平移一次，其余子集不变。 -/
private theorem kc_change {D D' : kc_Data} (A B : kc_S) (s : ℕ) (f : kc_P → kc_P)
    (h : ∀ S, kc_prof D' S = if B ⊆ S then f (kc_prof D S) else kc_prof D S) :
    kc_M D' A s + kc_M D (A ∪ B) s =
      kc_M D A s + Multiset.map f (kc_M D (A ∪ B) s) := by
  let U := ((univ : kc_S).powersetCard s).filter (A ⊆ ·)
  let P := U.val.filter (B ⊆ ·)
  let Q := U.val.filter (fun S => ¬B ⊆ S)
  have hPQ : P + Q = U.val := Multiset.filter_add_not _ _
  have hP : P = (((univ : kc_S).powersetCard s).filter (A ∪ B ⊆ ·)).val := by
    change (U.filter (B ⊆ ·)).val = _
    congr 1
    ext S
    simp [U, union_subset_iff, and_assoc]
  have hp : P.map (kc_prof D') = (P.map (kc_prof D)).map f := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun S hS => ?_
    have hb := (Multiset.mem_filter.mp hS).2
    simp [h, hb]
  have hq : Q.map (kc_prof D') = Q.map (kc_prof D) := by
    refine Multiset.map_congr rfl fun S hS => ?_
    have hb := (Multiset.mem_filter.mp hS).2
    simp [h, hb]
  change U.val.map (kc_prof D') + _ = U.val.map (kc_prof D) + _
  rw [← hPQ, Multiset.map_add, Multiset.map_add, hp, hq]
  simp only [kc_M, ← hP]
  change (P.map (kc_prof D)).map f + Q.map (kc_prof D) + P.map (kc_prof D) =
    P.map (kc_prof D) + Q.map (kc_prof D) + (P.map (kc_prof D)).map f
  ac_rfl

private def kc_eval (f : kc_P → ℤ) (m : Multiset kc_P) := (m.map f).sum
private def kc_dy (f : kc_P → ℤ) (p : kc_P) := f (p.1+1,p.2)-f p
private def kc_dz (f : kc_P → ℤ) (p : kc_P) := f (p.1,p.2+1)-f p

private theorem kc_eval_sub (m : Multiset kc_P) (f g : kc_P → ℤ) :
    kc_eval (fun p => f p - g p) m = kc_eval f m - kc_eval g m := by
  induction m using Multiset.induction with
  | empty => simp [kc_eval]
  | cons p m ih => simp [kc_eval] at ih ⊢; omega

private theorem kc_eval_e {D : kc_Data} {e : kc_S} (he : e ∉ D.1) (A : kc_S) (s : ℕ) (f : kc_P → ℤ) :
    kc_eval f (kc_M (kc_addE D e) A s) =
      kc_eval f (kc_M D A s) + kc_eval (kc_dy f) (kc_M D (A ∪ e) s) := by
  have h := congrArg (kc_eval f) (kc_change A e s (fun p => (p.1+1,p.2)) (kc_prof_E he))
  simp [kc_eval, Multiset.map_add, Multiset.map_map] at h
  change _ = _ + kc_eval (fun p => f (p.1+1,p.2) - f p) _
  rw [kc_eval_sub]
  unfold kc_eval
  omega

private theorem kc_eval_t {D : kc_Data} {t : kc_S} (ht : t ∉ D.2) (A : kc_S) (s : ℕ) (f : kc_P → ℤ) :
    kc_eval f (kc_M (kc_addT D t) A s) =
      kc_eval f (kc_M D A s) + kc_eval (kc_dz f) (kc_M D (A ∪ t) s) := by
  have h := congrArg (kc_eval f) (kc_change A t s (fun p => (p.1,p.2+1)) (kc_prof_T ht))
  simp [kc_eval, Multiset.map_add, Multiset.map_map] at h
  change _ = _ + kc_eval (fun p => f (p.1,p.2+1) - f p) _
  rw [kc_eval_sub]
  unfold kc_eval
  omega

/-- 新增一条边和唯一新三角形的式 (2)。 -/
private theorem kc_dc_one {D : kc_Data} {e t : kc_S} (he : e ∉ D.1) (ht : t ∉ D.2) (hb : e ⊆ t)
    (s : ℕ) (f : kc_P → ℤ) :
    kc_eval f (kc_M (kc_addT (kc_addE D e) t) ∅ s) =
      kc_eval f (kc_M D ∅ s) + kc_eval (kc_dy f) (kc_M D e s) +
        kc_eval (fun p => kc_dz f (p.1+1,p.2)) (kc_M D t s) := by
  have ht' : t ∉ (kc_addE D e).2 := ht
  rw [kc_eval_t ht', kc_eval_e he, empty_union, empty_union, kc_eval_e he,
    union_eq_left.mpr hb]
  have h := kc_eval_sub (kc_M D t s) (fun p => kc_dz f (p.1+1,p.2)) (kc_dz f)
  change kc_eval (kc_dy (kc_dz f)) (kc_M D t s) = _ at h
  omega

/-- 不新增三角形的两次删缩式 (3)，可共享端点。 -/
private theorem kc_dc_two {D : kc_Data} {e t : kc_S} (he : e ∉ D.1)
    (ht : t ∉ (kc_addE D e).1) (s : ℕ) (f : kc_P → ℤ) :
    kc_eval f (kc_M (kc_addE (kc_addE D e) t) ∅ s) =
      kc_eval f (kc_M D ∅ s) + kc_eval (kc_dy f) (kc_M D e s) +
        kc_eval (kc_dy f) (kc_M D t s) + kc_eval (kc_dy (kc_dy f)) (kc_M D (e∪t) s) := by
  rw [kc_eval_e ht, kc_eval_e he, empty_union, empty_union, kc_eval_e he, union_comm t e]
  omega

private theorem kc_eval_add (f : kc_P → ℤ) (m n : Multiset kc_P) :
    kc_eval f (m+n) = kc_eval f m + kc_eval f n := by simp [kc_eval, Multiset.map_add]

private theorem kc_eval_shift (f : kc_P → ℤ) (m : Multiset kc_P) (a b : ℕ) :
    kc_eval f (kc_shift a b m) = kc_eval (fun p => f (p.1+a,p.2+b)) m := by
  simp [kc_eval, kc_shift, Multiset.map_map]

private theorem kc_eval_inj {m n : Multiset kc_P} (h : ∀ f : kc_P → ℤ, kc_eval f m = kc_eval f n) :
    m = n := by
  ext p
  have hc (m : Multiset kc_P) : kc_eval (fun q => if q = p then 1 else 0) m = (m.count p : ℤ) := by
    induction m using Multiset.induction with
    | empty => simp [kc_eval]
    | cons q m ih =>
      by_cases e : q = p <;> simp_all [kc_eval, eq_comm, add_comm]
  exact_mod_cast (show (m.count p : ℤ) = n.count p by simpa only [hc] using h (fun q => if q = p then 1 else 0))

/-- 第一行证书 (y−1)P+y(z−1)Q=0：将两侧展开成正单项式多重集。 -/
def kc_cert_one (D : kc_Data) (e t a b : kc_S) (s : ℕ) : Prop :=
  kc_shift 1 0 (kc_M D e s) + kc_M D a s + kc_shift 1 1 (kc_M D t s) + kc_shift 1 0 (kc_M D b s) =
    kc_shift 1 0 (kc_M D a s) + kc_M D e s + kc_shift 1 1 (kc_M D b s) + kc_shift 1 0 (kc_M D t s)

/-- 其余三行证书 P+(y−1)Q=0。 -/
def kc_cert_two (D : kc_Data) (e t a b : kc_S) (s : ℕ) : Prop :=
  kc_M D e s + kc_M D t s + kc_shift 1 0 (kc_M D (e∪t) s) + kc_M D (a∪b) s =
    kc_M D a s + kc_M D b s + kc_shift 1 0 (kc_M D (a∪b) s) + kc_M D (e∪t) s

instance (D : kc_Data) (e t a b : kc_S) (s : ℕ) : Decidable (kc_cert_one D e t a b s) := by
  unfold kc_cert_one; infer_instance
instance (D : kc_Data) (e t a b : kc_S) (s : ℕ) : Decidable (kc_cert_two D e t a b s) := by
  unfold kc_cert_two; infer_instance

private theorem kc_equal_one (D : kc_Data) (e t a b : kc_S) (s : ℕ) (he : e ∉ D.1) (ht : t ∉ D.2)
    (ha : a ∉ D.1) (hb : b ∉ D.2) (het : e ⊆ t) (hab : a ⊆ b)
    (hc : kc_cert_one D e t a b s) :
    kc_M (kc_addT (kc_addE D e) t) ∅ s = kc_M (kc_addT (kc_addE D a) b) ∅ s := by
  apply kc_eval_inj
  intro f
  rw [kc_dc_one he ht het, kc_dc_one ha hb hab]
  have h := congrArg (kc_eval f) hc
  simp only [kc_eval_add, kc_eval_shift] at h
  have hdy (m : Multiset kc_P) :
      kc_eval (kc_dy f) m = kc_eval (fun p => f (p.1+1,p.2)) m - kc_eval f m := kc_eval_sub m _ _
  have hdz (m : Multiset kc_P) :
      kc_eval (fun p => kc_dz f (p.1+1,p.2)) m =
        kc_eval (fun p => f (p.1+1,p.2+1)) m - kc_eval (fun p => f (p.1+1,p.2)) m :=
    kc_eval_sub m _ _
  simp only [Nat.add_zero] at h
  rw [hdy, hdy, hdz, hdz]
  omega

private theorem kc_equal_two (D : kc_Data) (e t a b : kc_S) (s : ℕ) (he : e ∉ D.1)
    (ht : t ∉ (kc_addE D e).1) (ha : a ∉ D.1) (hb : b ∉ (kc_addE D a).1)
    (hc : kc_cert_two D e t a b s) :
    kc_M (kc_addE (kc_addE D e) t) ∅ s = kc_M (kc_addE (kc_addE D a) b) ∅ s := by
  apply kc_eval_inj
  intro f
  rw [kc_dc_two he ht, kc_dc_two ha hb]
  have h := congrArg (kc_eval (kc_dy f)) hc
  simp only [kc_eval_add, kc_eval_shift, Nat.add_zero] at h
  have hdy (m : Multiset kc_P) :
      kc_eval (kc_dy (kc_dy f)) m =
        kc_eval (fun p => kc_dy f (p.1+1,p.2)) m - kc_eval (kc_dy f) m := kc_eval_sub m _ _
  rw [hdy, hdy]
  omega

structure kc_Row where
  H : kc_Data
  e : kc_S
  t : kc_S
  a : kc_S
  b : kc_S

/-- 纸面四个补图的边表；Lean 顶点从 0 而非 1 编号。 -/
def kc_row (i : Fin 4) : kc_Row :=
  match i.val with
  | 0 => ⟨({{0,4},{0,6},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{2,7},{3,5},{3,6},{4,7},{5,6}},
           {{1,2,7},{1,3,6},{2,4,7},{3,5,6}}), {0,7}, {0,4,7}, {0,5}, {0,5,6}⟩
  | 1 => ⟨({{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,5},{2,7},{3,5},{5,6}}, {{1,2,7}}),
          {0,4}, {2,4}, {3,4}, {4,7}⟩
  | 2 => ⟨({{0,6},{0,7},{1,3},{1,5},{2,7},{3,4},{3,6},{4,5}}, ∅),
          {2,6}, {1,7}, {1,2}, {5,7}⟩
  | _ => ⟨({{0,7},{1,2},{1,6},{1,7},{2,4},{2,5},{5,6}}, ∅),
          {0,3}, {3,5}, {0,4}, {3,4}⟩

def kc_left (i : Fin 4) : kc_Data :=
  let r := kc_row i
  if i = 0 then kc_addT (kc_addE r.H r.e) r.t else kc_addE (kc_addE r.H r.e) r.t

def kc_right (i : Fin 4) : kc_Data :=
  let r := kc_row i
  if i = 0 then kc_addT (kc_addE r.H r.a) r.b else kc_addE (kc_addE r.H r.a) r.b

private theorem kc_check (i : Fin 4) (s : Fin 9) :
    let r := kc_row i
    if i = 0 then kc_cert_one r.H r.e r.t r.a r.b s.val
    else kc_cert_two r.H r.e r.t r.a r.b s.val := by
  fin_cases i <;> fin_cases s <;> decide +kernel

private theorem kc_layer_equal (i : Fin 4) (s : ℕ) : kc_M (kc_left i) ∅ s = kc_M (kc_right i) ∅ s := by
  by_cases hs : s < 9
  · have h := kc_check i ⟨s, hs⟩
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at h ⊢
      exact kc_equal_one _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h
    · fin_cases i
      · exact (hi rfl).elim
      all_goals
        simp only [kc_left, kc_right, kc_row, Fin.reduceFinMk] at *
        exact kc_equal_two _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) h
  · have h : ((univ : kc_S).powersetCard s) = ∅ := by
      rw [powersetCard_eq_empty]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    simp [kc_M, h]

private theorem kc_no_four (E : Finset kc_S) (h : kc_cliques E 4 = ∅) (S : kc_S)
    (hc : (kc_graph E).IsClique (S : Set kc_V)) : S.card ≤ 3 := by
  by_contra! hn
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have ht : T ∈ kc_cliques E 4 := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, fun _ hu _ hv hn => hc (hT hu) (hT hv) hn⟩
  rw [h] at ht
  exact notMem_empty _ ht

private theorem kc_graph_data (i : Fin 4) (b : Bool) :
    let D := if b then kc_left i else kc_right i
    kc_cliques D.1 2 = D.1 ∧ kc_cliques D.1 3 = D.2 ∧ kc_cliques D.1 4 = ∅ := by
  fin_cases i <;> cases b <;> decide +kernel

/-- 四对图的完整 Kromatic 对称函数相等：任意有限颜色变量上的真实载色集多项式。 -/
theorem kc_four_pairs {C : Type*} [Fintype C] [DecidableEq C] (i : Fin 4) :
    kc_K (kc_left i).1 (MvPolynomial.X : C → MvPolynomial C ℤ) =
      kc_K (kc_right i).1 (MvPolynomial.X : C → MvPolynomial C ℤ) := by
  have h := kc_graph_data i true
  have h' := kc_graph_data i false
  exact kc_same_profile _ _ _ _ h.1 h.2.1 h'.1 h'.2.1
    (kc_no_four _ h.2.2) (kc_no_four _ h'.2.2) (kc_layer_equal i) _

end KromaticCertificates
