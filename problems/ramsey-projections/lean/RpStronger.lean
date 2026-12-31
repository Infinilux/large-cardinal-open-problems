import MathlibEnv.RpWeakNotStrong

/-!
Unger–Yung Q5.24 加强例子（原文 §3）：目标空间 S={t,u,v}，
u、v 为 t 下 incomparable 原子。编码 Fin 3：0=u，1=v，2=t；
leS x y ↔ x=y ∨ y=t。有限逼近 s₀=∅，sₙ(x)=(x,n)（n≥1），
≤fin 即 leS 且指标不增；前缀关系 a⊑b 指同一对象的逼近。
奇偶映射 f 是普通投影（从而弱投影），但不存在强投影，
也不存在连续单调共尾映射。强投影不存在的证明按 α 路线：
α(a) 是每个以 a 为前缀的对象的像的前缀，取像为 u、v 的
对象逼出 α 在一列前缀上为 ∅，与 induces 矛盾。
-/

open Set
open scoped Classical

namespace UngerYung

/-- S 上的序：u、v 为原子，t 为最大元。 -/
def leS (x y : Fin 3) : Prop := x = y ∨ y = 2

lemma leS_refl (x : Fin 3) : leS x x := Or.inl rfl

lemma leS_trans {x y z : Fin 3} (h : leS x y) (h' : leS y z) : leS x z := by
  rcases h with rfl | rfl
  · exact h'
  · rcases h' with h' | h'
    · exact Or.inr h'.symm
    · exact Or.inr h'

lemma leS_atom {x y : Fin 3} (hy : y ≠ 2) (h : leS x y) : x = y :=
  h.resolve_right hy

/-- S 的有限逼近：∅ 或 (x,n)，n≥1。 -/
structure ApS where
  val : Option (Fin 3 × ℕ)
  pos : ∀ p, val = some p → 1 ≤ p.2

lemma ApS.ext' {a b : ApS} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

def nilS : ApS := ⟨none, by simp⟩

def mkS (x : Fin 3) (n : ℕ) (h : 1 ≤ n) : ApS := ⟨some (x, n), by simp [h]⟩

@[simp] lemma mkS_val (x : Fin 3) (n : ℕ) (h : 1 ≤ n) :
    (mkS x n h).val = some (x, n) := rfl

@[simp] lemma nilS_val : nilS.val = none := rfl

/-- sₙ(x)。 -/
def rS (x : Fin 3) : ℕ → ApS
  | 0 => nilS
  | n + 1 => mkS x (n + 1) (Nat.succ_pos n)

@[simp] lemma rS_zero (x : Fin 3) : rS x 0 = nilS := rfl

lemma rS_succ_val (x : Fin 3) (n : ℕ) : (rS x (n + 1)).val = some (x, n + 1) := rfl

lemma rS_val_none {x : Fin 3} {n : ℕ} : (rS x n).val = none ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ n => simp [rS_succ_val]

def lenS (a : ApS) : ℕ := match a.val with | none => 0 | some p => p.2

lemma lenS_none {a : ApS} (h : a.val = none) : lenS a = 0 := by simp [lenS, h]

lemma lenS_some {a : ApS} {x : Fin 3} {n : ℕ} (h : a.val = some (x, n)) :
    lenS a = n := by simp [lenS, h]

/-- 有限逼近拟序 ≤fin。 -/
def fleS (a b : ApS) : Prop :=
  a.val = none ∨ ∃ x n y m, a.val = some (x, n) ∧ b.val = some (y, m) ∧
    leS x y ∧ n ≤ m

/-- 前缀关系：同一对象的逼近。 -/
def aPrefixS (a b : ApS) : Prop :=
  a.val = none ∨ ∃ x n m, a.val = some (x, n) ∧ b.val = some (x, m) ∧ n ≤ m

/-- a 是对象 x 的前缀。 -/
def oPrefixS (a : ApS) (x : Fin 3) : Prop :=
  a.val = none ∨ ∃ n, a.val = some (x, n)

def nbhdS (a : ApS) (x : Fin 3) : Set (Fin 3) := {y | oPrefixS a y ∧ leS y x}

def depthS (a : ApS) (x : Fin 3) (d : ℕ) : Prop :=
  fleS a (rS x d) ∧ ∀ n < d, ¬ fleS a (rS x n)

lemma fleS_refl (a : ApS) : fleS a a := by
  cases h : a.val with
  | none => exact Or.inl h
  | some p => exact Or.inr ⟨p.1, p.2, p.1, p.2, h, h, leS_refl _, le_refl _⟩

lemma fleS_trans {a b c : ApS} (h : fleS a b) (h' : fleS b c) : fleS a c := by
  rcases h with hn | ⟨x, n, y, m, ha, hb, hxy, hnm⟩
  · exact Or.inl hn
  · rcases h' with hn | ⟨y', m', z, k, hb', hc, hyz, hmk⟩
    · rw [hb] at hn; cases hn
    · rw [hb] at hb'; injection hb' with hb1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb1
      exact Or.inr ⟨x, n, z, k, ha, hc, leS_trans hxy hyz, hnm.trans hmk⟩

lemma aPrefixS_refl (a : ApS) : aPrefixS a a := by
  cases h : a.val with
  | none => exact Or.inl h
  | some p => exact Or.inr ⟨p.1, p.2, p.2, h, h, le_refl _⟩

lemma aPrefixS_fleS {a b : ApS} (h : aPrefixS a b) : fleS a b := by
  rcases h with hn | ⟨x, n, m, ha, hb, hnm⟩
  · exact Or.inl hn
  · exact Or.inr ⟨x, n, x, m, ha, hb, leS_refl _, hnm⟩

lemma oPrefixS_rS (x : Fin 3) (n : ℕ) : oPrefixS (rS x n) x := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨n + 1, rS_succ_val x n⟩

/-- S 的 A1–A3 公理核查（与 A2Verified 同一清单）。 -/
structure SVerified : Prop where
  objNonempty : Nonempty (Fin 3)
  surjective : ∀ a : ApS, ∃ x : Fin 3, ∃ n, rS x n = a
  orderRefl : ∀ x : Fin 3, leS x x
  orderTrans : ∀ {x y z : Fin 3}, leS x y → leS y z → leS x z
  finRefl : ∀ a : ApS, fleS a a
  finTrans : ∀ {a b c : ApS}, fleS a b → fleS b c → fleS a c
  closed : ∀ s : ℕ → ApS, (∀ n, ∃ x : Fin 3, ∀ k ≤ n, rS x k = s k) →
    ∃ x : Fin 3, ∀ n, rS x n = s n
  A1zero : ∀ x : Fin 3, rS x 0 = nilS
  A1sep : ∀ x y : Fin 3, (∀ n, rS x n = rS y n) → x = y
  A1coh : ∀ {x y : Fin 3} {n m}, rS x n = rS y m → n = m ∧ ∀ k < n, rS x k = rS y k
  prefixFin : ∀ a b : ApS, aPrefixS a b ↔
    ∃ x : Fin 3, ∃ n m, n ≤ m ∧ rS x n = a ∧ rS x m = b
  prefixObj : ∀ a : ApS, ∀ x : Fin 3, oPrefixS a x ↔ rS x (lenS a) = a
  A2finite : ∀ b : ApS, {a : ApS | fleS a b}.Finite
  A2order : ∀ x y : Fin 3, leS x y ↔ ∀ n, ∃ m, fleS (rS x n) (rS y m)
  A2prefix : ∀ {a b c : ApS}, aPrefixS a b → fleS b c →
    ∃ d, aPrefixS d c ∧ fleS a d
  A2strict : ∀ {a b c : ApS}, aPrefixS a b → a ≠ b → fleS b c →
    ∃ d, aPrefixS d c ∧ d ≠ c ∧ fleS a d
  A3one : ∀ {a : ApS} {x y : Fin 3} {d}, depthS a x d →
    y ∈ nbhdS (rS x d) x → (nbhdS a y).Nonempty
  A3two : ∀ {a : ApS} {x y : Fin 3} {d}, depthS a x d →
    leS y x → (∃ n, fleS a (rS y n)) →
    ∃ y', y' ∈ nbhdS (rS x d) x ∧
      (nbhdS a y').Nonempty ∧ nbhdS a y' ⊆ nbhdS a y

lemma rS_surj (a : ApS) : ∃ x : Fin 3, ∃ n, rS x n = a := by
  cases h : a.val with
  | none => exact ⟨0, 0, ApS.ext' h.symm⟩
  | some p =>
    obtain ⟨x, n⟩ := p
    have hn := a.pos (x, n) h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨x, k + 1, ApS.ext' (by rw [rS_succ_val, h])⟩

lemma s_closed (s : ℕ → ApS) (hs : ∀ n, ∃ x : Fin 3, ∀ k ≤ n, rS x k = s k) :
    ∃ x : Fin 3, ∀ n, rS x n = s n := by
  obtain ⟨x, hx⟩ := hs 1
  refine ⟨x, fun n => ?_⟩
  obtain ⟨y, hy⟩ := hs (max n 1)
  have h1 : rS y 1 = rS x 1 := by
    rw [hy 1 (le_max_right n 1), hx 1 le_rfl]
  have hxy : y = x := by
    have := congrArg ApS.val h1
    rw [rS_succ_val, rS_succ_val] at this
    injection this with h2
    exact (Prod.mk.inj h2).1
  rw [← hy n (le_max_left n 1), hxy]

lemma s_prefixFin (a b : ApS) : aPrefixS a b ↔
    ∃ x : Fin 3, ∃ n m, n ≤ m ∧ rS x n = a ∧ rS x m = b := by
  constructor
  · intro h
    rcases h with hn | ⟨x, n, m, ha, hb, hnm⟩
    · obtain ⟨y, m, hm⟩ := rS_surj b
      exact ⟨y, 0, m, Nat.zero_le _, ApS.ext' hn.symm, hm⟩
    · have hn1 := a.pos (x, n) ha
      have hm1 := b.pos (x, m) hb
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact ⟨x, k + 1, j + 1, hnm, ApS.ext' (by rw [rS_succ_val, ha]),
        ApS.ext' (by rw [rS_succ_val, hb])⟩
  · rintro ⟨x, n, m, hnm, rfl, rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact Or.inr ⟨x, n + 1, j + 1, rS_succ_val x n, rS_succ_val x j, hnm⟩

lemma s_prefixObj (a : ApS) (x : Fin 3) : oPrefixS a x ↔ rS x (lenS a) = a := by
  constructor
  · intro h
    rcases h with hn | ⟨n, ha⟩
    · rw [lenS_none hn]; exact ApS.ext' hn.symm
    · have hn1 := a.pos (x, n) ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [lenS_some ha]
      exact ApS.ext' (by rw [rS_succ_val, ha])
  · intro h
    cases ha : a.val with
    | none => exact Or.inl ha
    | some p =>
      obtain ⟨y, m⟩ := p
      have hm1 := a.pos (y, m) ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [lenS_some ha] at h
      have hv := congrArg ApS.val h
      rw [rS_succ_val, ha] at hv
      injection hv with hv1
      obtain ⟨rfl, -⟩ := Prod.mk.inj hv1
      exact Or.inr ⟨k + 1, ha⟩

lemma s_finite_lower (b : ApS) : {a : ApS | fleS a b}.Finite := by
  classical
  apply (insert none ((Finset.univ ×ˢ Finset.range (lenS b + 1)).image
      fun p : Fin 3 × ℕ => some p)).finite_toSet.of_injOn (f := ApS.val)
  · intro a ha
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_product,
      Finset.coe_univ, Finset.coe_range, Set.mem_insert_iff, Set.mem_image,
      Set.mem_prod, Set.mem_univ, Set.mem_Iio, true_and]
    rcases ha with hn | ⟨x, n, y, m, ha, hb, -, hnm⟩
    · exact Or.inl hn
    · right
      refine ⟨(x, n), ?_, ha.symm⟩
      have hlen : lenS b = m := lenS_some hb
      omega
  · intro a _ c _ he
    exact ApS.ext' he

lemma s_order (x y : Fin 3) : leS x y ↔ ∀ n, ∃ m, fleS (rS x n) (rS y m) := by
  constructor
  · intro h n
    refine ⟨n, ?_⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      exact Or.inr ⟨x, n + 1, y, n + 1, rS_succ_val x n, rS_succ_val y n, h, le_refl _⟩
  · intro h
    obtain ⟨m, hm⟩ := h 1
    rcases hm with hn | ⟨x', n, y', m', ha, hb, hxy, -⟩
    · rw [rS_succ_val] at hn; cases hn
    · injection ha with ha1
      obtain ⟨rfl, -⟩ := Prod.mk.inj ha1
      cases m with
      | zero => cases hb
      | succ m =>
        rw [rS_succ_val] at hb
        injection hb with hb1
        obtain ⟨rfl, -⟩ := Prod.mk.inj hb1
        exact hxy

lemma s_strict {a b c : ApS} (hab : aPrefixS a b) (hne : a ≠ b)
    (hbc : fleS b c) : ∃ d, aPrefixS d c ∧ d ≠ c ∧ fleS a d := by
  rcases ha : a.val with _ | ⟨x, n⟩
  · refine ⟨nilS, Or.inl rfl, fun h => ?_, Or.inl ha⟩
    rcases hbc with hn | ⟨y, m, z, k, hb, hc, -, -⟩
    · exact hne (ApS.ext' (ha.trans hn.symm))
    · have hv := congrArg ApS.val h
      rw [hc] at hv; cases hv
  · have hn1 := a.pos (x, n) ha
    rcases hab with hn | ⟨x', n', m, ha', hb, hnm⟩
    · rw [ha] at hn; cases hn
    · rw [ha] at ha'; injection ha' with ha1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha1
      have hlt : n < m := by
        rcases eq_or_lt_of_le hnm with h | h
        · exact absurd (ApS.ext' (ha.trans (by rw [hb, h]))) hne
        · exact h
      rcases hbc with hn | ⟨x'', m', z, k, hb', hc, hxz, hmk⟩
      · rw [hb] at hn; cases hn
      · rw [hb] at hb'; injection hb' with hb1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        refine ⟨mkS z (j + 1) (Nat.succ_pos j), Or.inr ⟨z, j + 1, k, rfl, hc, by omega⟩,
          fun h => ?_, Or.inr ⟨x, j + 1, z, j + 1, ha, rfl, hxz, le_refl _⟩⟩
        have hv := congrArg ApS.val h
        rw [hc] at hv
        injection hv with hv1
        have := (Prod.mk.inj hv1).2
        omega

lemma s_A3one {a : ApS} {x y : Fin 3} {d : ℕ} (hd : depthS a x d)
    (hy : y ∈ nbhdS (rS x d) x) : (nbhdS a y).Nonempty := by
  cases ha : a.val with
  | none => exact ⟨y, Or.inl ha, leS_refl y⟩
  | some p =>
    obtain ⟨q, n⟩ := p
    rcases hd.1 with hn | ⟨q', n', x', d', ha', hr, hqx, -⟩
    · rw [ha] at hn; cases hn
    · rw [ha] at ha'; injection ha' with ha1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha1
      have hd0 : d ≠ 0 := by
        rintro rfl; rw [rS_zero] at hr; cases hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      rw [rS_succ_val] at hr
      injection hr with hr1
      obtain ⟨rfl, -⟩ := Prod.mk.inj hr1
      have hyx : y = x := by
        rcases hy.1 with hn | ⟨m, hm⟩
        · rw [rS_succ_val] at hn; cases hn
        · rw [rS_succ_val] at hm
          injection hm with hm1
          exact (Prod.mk.inj hm1).1.symm
      exact ⟨q, Or.inr ⟨n, ha⟩, hyx ▸ hqx⟩

lemma s_A3two {a : ApS} {x y : Fin 3} {d : ℕ} (hd : depthS a x d)
    (hyx : leS y x) (ha : ∃ n, fleS a (rS y n)) :
    ∃ y', y' ∈ nbhdS (rS x d) x ∧ (nbhdS a y').Nonempty ∧ nbhdS a y' ⊆ nbhdS a y := by
  cases ha' : a.val with
  | none =>
    have hd0 : d = 0 := by
      by_contra h
      exact hd.2 0 (Nat.pos_of_ne_zero h) (Or.inl ha')
    subst hd0
    exact ⟨y, ⟨Or.inl rfl, hyx⟩, ⟨y, Or.inl ha', leS_refl y⟩, subset_rfl⟩
  | some p =>
    obtain ⟨q, n⟩ := p
    have hn1 := a.pos (q, n) ha'
    obtain ⟨k, ha2⟩ := ha
    have hqy : leS q y := by
      rcases ha2 with hn | ⟨q', n', y', k', h1, h2, hqy, -⟩
      · rw [ha'] at hn; cases hn
      · rw [ha'] at h1; injection h1 with h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        have hk0 : k ≠ 0 := by
          rintro rfl; rw [rS_zero] at h2; cases h2
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [rS_succ_val] at h2
        injection h2 with h4
        obtain ⟨rfl, -⟩ := Prod.mk.inj h4
        exact hqy
    refine ⟨x, ⟨oPrefixS_rS x d, leS_refl x⟩, s_A3one hd ⟨oPrefixS_rS x d, leS_refl x⟩,
      fun z hz => ⟨hz.1, ?_⟩⟩
    rcases hz.1 with hn | ⟨m, hm⟩
    · rw [ha'] at hn; cases hn
    · rw [ha'] at hm
      injection hm with hm1
      obtain ⟨rfl, -⟩ := Prod.mk.inj hm1
      exact hqy

theorem s_verified : SVerified := by
  refine ⟨⟨0⟩, rS_surj, leS_refl, fun h h' => leS_trans h h', fleS_refl,
    fun h h' => fleS_trans h h', s_closed, rS_zero, ?_, ?_, s_prefixFin,
    s_prefixObj, s_finite_lower, s_order, ?_, fun h1 h2 h3 => s_strict h1 h2 h3,
    fun hd hy => s_A3one hd hy, fun hd hyx ha => s_A3two hd hyx ha⟩
  · intro x y h
    have hv := congrArg ApS.val (h 1)
    rw [rS_succ_val, rS_succ_val] at hv
    injection hv with hv1
    exact (Prod.mk.inj hv1).1
  · intro x y n m h
    cases n with
    | zero =>
      have hm : m = 0 := by
        by_contra hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        have hv := congrArg ApS.val h
        rw [rS_succ_val] at hv; cases hv
      exact ⟨hm.symm, fun k hk => by omega⟩
    | succ n =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by
        intro hm; subst hm
        have hv := congrArg ApS.val h
        rw [rS_succ_val] at hv; cases hv)
      have hv := congrArg ApS.val h
      rw [rS_succ_val, rS_succ_val] at hv
      injection hv with hv1
      obtain ⟨rfl, hnm⟩ := Prod.mk.inj hv1
      refine ⟨by omega, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => rfl
  · intro a b c h1 h2
    exact ⟨c, aPrefixS_refl c, fleS_trans (aPrefixS_fleS h1) h2⟩

/-- 奇偶映射：偶、奇均无穷 ↦ t；仅偶无穷 ↦ u；仅奇无穷 ↦ v。 -/
noncomputable def parityMap (A : Obj Unit) : Fin 3 :=
  if {n ∈ A.2.1 | Even n}.Infinite ∧ {n ∈ A.2.1 | Odd n}.Infinite then 2
  else if {n ∈ A.2.1 | Even n}.Infinite then 0 else 1

lemma parity_not_both_finite (A : Obj Unit) :
    {n ∈ A.2.1 | Even n}.Infinite ∨ {n ∈ A.2.1 | Odd n}.Infinite := by
  by_contra h
  push Not at h
  apply A.2.2
  have hsub : A.2.1 ⊆ {n ∈ A.2.1 | Even n} ∪ {n ∈ A.2.1 | Odd n} := by
    intro n hn
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl ⟨hn, he⟩
    · exact Or.inr ⟨hn, ho⟩
  exact (h.1.union h.2).subset hsub

lemma parity_eq_two {A : Obj Unit} (he : {n ∈ A.2.1 | Even n}.Infinite)
    (ho : {n ∈ A.2.1 | Odd n}.Infinite) : parityMap A = 2 := by
  simp [parityMap, he, ho]

lemma parity_eq_zero {A : Obj Unit} (he : {n ∈ A.2.1 | Even n}.Infinite)
    (ho : ¬ {n ∈ A.2.1 | Odd n}.Infinite) : parityMap A = 0 := by
  simp [parityMap, he, ho]

lemma parity_eq_one {A : Obj Unit} (he : ¬ {n ∈ A.2.1 | Even n}.Infinite)
    (ho : {n ∈ A.2.1 | Odd n}.Infinite) : parityMap A = 1 := by
  simp [parityMap, he, ho]

lemma even_infinite_mono {B A : Obj Unit} (h : tle B A)
    (he : {n ∈ B.2.1 | Even n}.Infinite) : {n ∈ A.2.1 | Even n}.Infinite :=
  Set.Infinite.mono (fun n (hn : n ∈ {n ∈ B.2.1 | Even n}) => ⟨h.2 hn.1, hn.2⟩) he

lemma odd_infinite_mono {B A : Obj Unit} (h : tle B A)
    (ho : {n ∈ B.2.1 | Odd n}.Infinite) : {n ∈ A.2.1 | Odd n}.Infinite :=
  Set.Infinite.mono (fun n (hn : n ∈ {n ∈ B.2.1 | Odd n}) => ⟨h.2 hn.1, hn.2⟩) ho

lemma parity_monotone : ∀ A B : Obj Unit, tle A B → leS (parityMap A) (parityMap B) := by
  intro A B h
  rcases parity_not_both_finite A with he | ho
  · by_cases ho' : {n ∈ A.2.1 | Odd n}.Infinite
    · rw [parity_eq_two he ho',
        parity_eq_two (even_infinite_mono h he) (odd_infinite_mono h ho')]
      exact Or.inl rfl
    · rw [parity_eq_zero he ho']
      by_cases hoB : {n ∈ B.2.1 | Odd n}.Infinite
      · rw [parity_eq_two (even_infinite_mono h he) hoB]; exact Or.inr rfl
      · rw [parity_eq_zero (even_infinite_mono h he) hoB]; exact Or.inl rfl
  · by_cases he' : {n ∈ A.2.1 | Even n}.Infinite
    · rw [parity_eq_two he' ho,
        parity_eq_two (even_infinite_mono h he') (odd_infinite_mono h ho)]
      exact Or.inl rfl
    · rw [parity_eq_one he' ho]
      by_cases heB : {n ∈ B.2.1 | Even n}.Infinite
      · rw [parity_eq_two heB (odd_infinite_mono h ho)]; exact Or.inr rfl
      · rw [parity_eq_one heB (odd_infinite_mono h ho)]; exact Or.inl rfl

def evensInf : InfNat := ⟨{n | Even n}, by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
  · intro a b h; simp only [] at h; omega
  · intro n; exact ⟨n, by ring⟩⟩

def oddsInf : InfNat := ⟨{n | Odd n}, by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
  · intro a b h; simp only [] at h; omega
  · intro n; exact ⟨n, by ring⟩⟩

/-- 普通投影（Def 3.23）到 S。 -/
def ProjectionOnS (f : Obj Unit → Fin 3) (P : Set (Obj Unit)) (Q : Set (Fin 3)) :
    Prop :=
  MapsTo f P Q ∧
  (∀ A ∈ P, ∀ B ∈ P, tle A B → leS (f A) (f B)) ∧
  (∀ y ∈ Q, ∃ x ∈ P, leS (f x) y) ∧
  (∀ x ∈ P, ∀ y ∈ Q, leS y (f x) →
    ∃ x' ∈ P, tle x' x ∧ leS (f x') y)

lemma parity_projection : ProjectionOnS parityMap Set.univ Set.univ := by
  refine ⟨fun _ _ => trivial, fun A _ B _ h => parity_monotone A B h, ?_, ?_⟩
  · intro y _
    fin_cases y
    · exact ⟨((), evensInf), trivial, by
        have he : {n ∈ evensInf.1 | Even n}.Infinite := by
          simpa [evensInf] using evensInf.2
        have ho : ¬ {n ∈ evensInf.1 | Odd n}.Infinite := by
          intro h
          obtain ⟨n, hn⟩ := h.nonempty
          exact Nat.not_even_iff_odd.mpr hn.2 hn.1
        rw [parity_eq_zero he ho]; exact Or.inl rfl⟩
    · exact ⟨((), oddsInf), trivial, by
        have ho : {n ∈ oddsInf.1 | Odd n}.Infinite := by
          simpa [oddsInf] using oddsInf.2
        have he : ¬ {n ∈ oddsInf.1 | Even n}.Infinite := by
          intro h
          obtain ⟨n, hn⟩ := h.nonempty
          exact Nat.not_even_iff_odd.mpr hn.1 hn.2
        rw [parity_eq_one he ho]; exact Or.inl rfl⟩
    · exact ⟨((), full), trivial, by
        have he : {n ∈ full.1 | Even n}.Infinite := by
          convert evensInf.2 using 1; ext n; simp [full, evensInf]
        have ho : {n ∈ full.1 | Odd n}.Infinite := by
          convert oddsInf.2 using 1; ext n; simp [full, oddsInf]
        rw [parity_eq_two he ho]; exact Or.inl rfl⟩
  · intro x _ y _ hy
    by_cases h0 : y = 0 ∧ parityMap x = 2
    · have he : {n ∈ x.2.1 | Even n}.Infinite := by
        by_contra h
        rcases parity_not_both_finite x with he | ho
        · exact h he
        · rw [parity_eq_one h ho] at h0; cases h0.2
      let x' : Obj Unit := ((), ⟨{n ∈ x.2.1 | Even n}, he⟩)
      refine ⟨x', trivial, ⟨rfl, fun n hn => hn.1⟩, ?_⟩
      have he' : {n ∈ x'.2.1 | Even n}.Infinite := by simpa [x'] using he
      have ho' : ¬ {n ∈ x'.2.1 | Odd n}.Infinite := by
        intro h
        obtain ⟨n, hn⟩ := h.nonempty
        exact Nat.not_even_iff_odd.mpr hn.2 hn.1.2
      rw [h0.1, parity_eq_zero he' ho']; exact Or.inl rfl
    · by_cases h1 : y = 1 ∧ parityMap x = 2
      · have ho : {n ∈ x.2.1 | Odd n}.Infinite := by
          by_contra h
          rcases parity_not_both_finite x with he | ho
          · rw [parity_eq_zero he h] at h1; cases h1.2
          · exact h ho
        let x' : Obj Unit := ((), ⟨{n ∈ x.2.1 | Odd n}, ho⟩)
        refine ⟨x', trivial, ⟨rfl, fun n hn => hn.1⟩, ?_⟩
        have ho' : {n ∈ x'.2.1 | Odd n}.Infinite := by simpa [x'] using ho
        have he' : ¬ {n ∈ x'.2.1 | Even n}.Infinite := by
          intro h
          obtain ⟨n, hn⟩ := h.nonempty
          exact Nat.not_even_iff_odd.mpr hn.1.2 hn.2
        rw [h1.1, parity_eq_one he' ho']; exact Or.inl rfl
      · refine ⟨x, trivial, tle_refl x, ?_⟩
        rcases hy with rfl | hy2
        · exact Or.inl rfl
        · fin_cases y <;> simp_all [leS]

/-- S 上的稠密开与弱投影（Def 3.19）。 -/
def DenseOpenS (D : Set (Fin 3)) : Prop :=
  (∀ x, ∃ y ∈ D, leS y x) ∧ (∀ x ∈ D, ∀ y, leS y x → y ∈ D)

def WeakS (f : Obj Unit → Fin 3) : Prop :=
  (∀ A B, tle A B → leS (f A) (f B)) ∧ ∀ D : Set (Fin 3), DenseOpenS D →
    ∃ E : Set (Obj Unit), DenseOpen E ∧ E ⊆ f ⁻¹' D

lemma parity_weak : WeakS parityMap := by
  refine ⟨parity_monotone, fun D hD => ⟨parityMap ⁻¹' D, ⟨?_, ?_⟩, subset_rfl⟩⟩
  · intro A
    rcases parity_not_both_finite A with he | ho
    · let B : Obj Unit := ((), ⟨{n ∈ A.2.1 | Even n}, he⟩)
      have hB : parityMap B = 0 := by
        have he' : {n ∈ B.2.1 | Even n}.Infinite := by simpa [B] using he
        have ho' : ¬ {n ∈ B.2.1 | Odd n}.Infinite := by
          intro h
          obtain ⟨n, hn⟩ := h.nonempty
          exact Nat.not_even_iff_odd.mpr hn.2 hn.1.2
        exact parity_eq_zero he' ho'
      obtain ⟨y, hyD, hy0⟩ := hD.1 0
      have : y = 0 := leS_atom (by decide) hy0
      exact ⟨B, by show parityMap B ∈ D; rw [hB, ← this]; exact hyD, ⟨rfl, fun n hn => hn.1⟩⟩
    · let B : Obj Unit := ((), ⟨{n ∈ A.2.1 | Odd n}, ho⟩)
      have hB : parityMap B = 1 := by
        have ho' : {n ∈ B.2.1 | Odd n}.Infinite := by simpa [B] using ho
        have he' : ¬ {n ∈ B.2.1 | Even n}.Infinite := by
          intro h
          obtain ⟨n, hn⟩ := h.nonempty
          exact Nat.not_even_iff_odd.mpr hn.1.2 hn.2
        exact parity_eq_one he' ho'
      obtain ⟨y, hyD, hy1⟩ := hD.1 1
      have : y = 1 := leS_atom (by decide) hy1
      exact ⟨B, by show parityMap B ∈ D; rw [hB, ← this]; exact hyD, ⟨rfl, fun n hn => hn.1⟩⟩
  · intro A hA B hBA
    exact hD.2 (parityMap A) hA (parityMap B) (parity_monotone B A hBA)

/-- 强投影到 S（Def 5.3）。 -/
def HomS (α : Ap Unit → ApS) : Prop :=
  α (nil Unit) = nilS ∧
  (∀ a b, aPrefix a b → aPrefixS (α a) (α b)) ∧
  (∀ a b, fle a b → fleS (α a) (α b))

def InducesS (α : Ap Unit → ApS) (f : Obj Unit → Fin 3) : Prop :=
  ∀ A k, ∃ N, ∀ n ≥ N, aPrefixS (rS (f A) k) (α (r A n))

def StrongS (f : Obj Unit → Fin 3) : Prop :=
  ∃ α : Ap Unit → ApS, HomS α ∧ InducesS α f ∧
    (∀ a, ProjectionOnS f (RestrictPrefix a) {x | oPrefixS (α a) x}) ∧
    (∀ A a, (∃ n, fle a (r A n)) →
      ProjectionOnS f (neighborhood a A) (nbhdS (α a) (f A)))

/-- α(a) 是每个以 a 为前缀的对象的像的前缀。 -/
lemma induced_prefixS {α : Ap Unit → ApS} {f : Obj Unit → Fin 3}
    (hh : HomS α) (hi : InducesS α f) (A : Obj Unit) (a : Ap Unit)
    (ha : oPrefix a A) : oPrefixS (α a) (f A) := by
  obtain ⟨N, hN⟩ := hi A 1
  let n := max a.vals.card N
  have hα : aPrefixS (α a) (α (r A n)) := by
    apply hh.2.1
    have hra : r A a.vals.card = a := (prefix_iff_r a A).mp ha
    rw [← hra]
    exact r_mono_prefix A (le_max_left _ _)
  have hr := hN n (le_max_right _ _)
  cases hq : (α (r A n)).val with
  | none =>
    rcases hr with hn | ⟨x, k, m, h1, h2, -⟩
    · rw [rS_succ_val] at hn; cases hn
    · rw [hq] at h2; cases h2
  | some p =>
    obtain ⟨z, m⟩ := p
    have hzf : z = f A := by
      rcases hr with hn | ⟨x, k, m', h1, h2, -⟩
      · rw [rS_succ_val] at hn; cases hn
      · rw [rS_succ_val] at h1; rw [hq] at h2
        injection h1 with h3; injection h2 with h4
        obtain ⟨rfl, -⟩ := Prod.mk.inj h3
        exact (Prod.mk.inj h4).1
    rcases hα with hn | ⟨x, k, m', h1, h2, -⟩
    · exact Or.inl hn
    · rw [hq] at h2
      injection h2 with h3
      obtain ⟨rfl, -⟩ := Prod.mk.inj h3
      exact Or.inr ⟨k, hzf ▸ h1⟩

lemma strongS_monotone_cofinal {f : Obj Unit → Fin 3} (h : StrongS f) :
    (∀ A B, tle A B → leS (f A) (f B)) ∧ ∀ y, ∃ x, leS (f x) y := by
  obtain ⟨α, hh, -, hp, -⟩ := h
  have h0 := hp (nil Unit)
  rw [hh.1] at h0
  refine ⟨fun A B hAB => h0.2.1 A (nil_prefix A) B (nil_prefix B) hAB, fun y => ?_⟩
  obtain ⟨x, -, hx⟩ := h0.2.2.1 y (Or.inl rfl)
  exact ⟨x, hx⟩

/-- 不存在强投影 R→S：α 在像为 u 的对象的前缀上恒为 ∅，
与 induces 矛盾。 -/
theorem no_strongS (f : Obj Unit → Fin 3) : ¬ StrongS f := by
  intro h
  obtain ⟨hm, hc⟩ := strongS_monotone_cofinal h
  obtain ⟨α, hh, hi, -, -⟩ := h
  obtain ⟨A, hA⟩ := hc 0
  have hfA : f A = 0 := leS_atom (by decide) hA
  obtain ⟨C, hC⟩ := hc 1
  have hfC : f C = 1 := leS_atom (by decide) hC
  have hαnil : ∀ n, α (r A n) = nilS := by
    intro n
    let a := r A n
    let B := attach () a.vals C.2
    have haB : oPrefix a B := attach_prefix a () C.2 (by
      rcases a.tag with _ | u
      · exact Or.inl rfl
      · exact Or.inr (by simp))
    have h1 : oPrefixS (α a) (f A) :=
      induced_prefixS hh hi A a (r_prefix A n)
    have h2 : oPrefixS (α a) (f B) := induced_prefixS hh hi B a haB
    -- C 的尾 C' ⊆ B 且 f C' = 1，故 f B ∈ {1,2}
    let C' : Obj Unit := ((), ⟨{y | y ∈ C.2.1 ∧ ∀ x ∈ a.vals, x < y},
      tail_infinite C.2 a.vals⟩)
    have hfC' : f C' = 1 :=
      leS_atom (by decide) (hfC ▸ hm C' C ⟨rfl, fun y hy => hy.1⟩)
    have hfB : f B = 1 ∨ f B = 2 := by
      have hle := hm C' B ⟨rfl, fun y hy => Or.inr hy⟩
      rw [hfC'] at hle
      rcases hle with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    apply ApS.ext'
    cases hv : (α a).val with
    | none => rfl
    | some p =>
      obtain ⟨z, k⟩ := p
      have hz0 : z = 0 := by
        rcases h1 with hn | ⟨m, hm'⟩
        · rw [hv] at hn; cases hn
        · rw [hv, hfA] at hm'
          injection hm' with hm1
          exact (Prod.mk.inj hm1).1
      have hzB : z = f B := by
        rcases h2 with hn | ⟨m, hm'⟩
        · rw [hv] at hn; cases hn
        · rw [hv] at hm'
          injection hm' with hm1
          exact (Prod.mk.inj hm1).1
      rw [hz0] at hzB
      rcases hfB with h | h <;> rw [h] at hzB <;> cases hzB
  obtain ⟨N, hN⟩ := hi A 1
  have hr := hN N le_rfl
  rw [hαnil N] at hr
  rcases hr with hn | ⟨x, k, m, h1, h2, -⟩
  · rw [rS_succ_val] at hn; cases hn
  · cases h2

/-- 逼近拓扑连续（原文 §3 形式）：每点有有限前缀，
所有以之为前缀的对象映到同一点。 -/
def ContS (f : Obj Unit → Fin 3) : Prop :=
  ∀ A, ∃ a, oPrefix a A ∧ ∀ B, oPrefix a B → f B = f A

theorem no_cont_monotone_cofinal (f : Obj Unit → Fin 3) :
    ¬ (ContS f ∧ (∀ A B, tle A B → leS (f A) (f B)) ∧ ∀ y, ∃ x, leS (f x) y) := by
  rintro ⟨hcont, hm, hc⟩
  obtain ⟨A, hA⟩ := hc 0
  have hfA : f A = 0 := leS_atom (by decide) hA
  obtain ⟨C, hC⟩ := hc 1
  have hfC : f C = 1 := leS_atom (by decide) hC
  obtain ⟨a, -, ha⟩ := hcont A
  let B := attach () a.vals C.2
  have haB : oPrefix a B := attach_prefix a () C.2 (by
    rcases a.tag with _ | u
    · exact Or.inl rfl
    · exact Or.inr (by simp))
  have hfB : f B = 0 := by rw [ha B haB, hfA]
  let C' : Obj Unit := ((), ⟨{y | y ∈ C.2.1 ∧ ∀ x ∈ a.vals, x < y},
    tail_infinite C.2 a.vals⟩)
  have hfC' : f C' = 1 :=
    leS_atom (by decide) (hfC ▸ hm C' C ⟨rfl, fun y hy => hy.1⟩)
  have hle := hm C' B ⟨rfl, fun y hy => Or.inr hy⟩
  rw [hfC', hfB] at hle
  rcases hle with h | h <;> cases h

/-- Q5.24 加强版：两空间均有最大元、普通投影存在，
但无强投影、无连续单调共尾映射。 -/
theorem question_5_24_stronger :
    A2Verified Unit ∧ SVerified ∧
    (∃ f : Obj Unit → Fin 3, ProjectionOnS f Set.univ Set.univ ∧ WeakS f) ∧
    (¬ ∃ g : Obj Unit → Fin 3, StrongS g) ∧
    (¬ ∃ g : Obj Unit → Fin 3, ContS g ∧
      (∀ A B, tle A B → leS (g A) (g B)) ∧ ∀ y, ∃ x, leS (g x) y) :=
  ⟨actual_A2 Unit, s_verified, ⟨parityMap, parity_projection, parity_weak⟩,
    fun ⟨g, hg⟩ => no_strongS g hg,
    fun ⟨g, hg⟩ => no_cont_monotone_cofinal g hg⟩

end UngerYung
