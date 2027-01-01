/-
形式化原文 §4（显式一元运算代数）：载体、运算表、ρ_x、同余性、
(4) 的等价、最少色数下界公式、x ↦ ρ_x 连续性。
§1 内核在 PcKernel.lean（namespace ParafiniteCongruence），本文件不改它。
-/
import SyntacticKernel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Constructions

namespace ParafiniteCongruence

/-- 载体：⊥、⊤、根 r_{n,s,i}、终端 t_{n,j,i}（i : Fin (n+2)）、
控制集 K = h / q_{n,j} / p_k / d^R_{n,s} / d^T_{n,j}。 -/
inductive pc_A where
  | bot : pc_A
  | top : pc_A
  | root (n s : Nat) (i : Fin (n + 2)) : pc_A
  | term (n j : Nat) (i : Fin (n + 2)) : pc_A
  | h : pc_A
  | q (n j : Nat) : pc_A
  | p (k : Nat) : pc_A
  | dR (n s : Nat) : pc_A
  | dT (n j : Nat) : pc_A
deriving DecidableEq

/-- 是否控制元。 -/
def pc_isK : pc_A → Bool
  | .h => true
  | .q _ _ => true
  | .p _ => true
  | .dR _ _ => true
  | .dT _ _ => true
  | _ => false

/-- 单二元运算 *，按原文表；未列出的乘积为 ⊥。 -/
def pc_mul : pc_A → pc_A → pc_A
  | .root n s i, .q n' j => if n = n' ∧ s ≤ j then .term n j i else .bot
  | .root n s i, .dR n' s' => if n = n' ∧ s = s' then .top else .bot
  | .term n j i, .p k =>
      .term n j ⟨(i.val + k) % (n + 2), Nat.mod_lt _ (by omega)⟩
  | .term n j i, .dT n' j' => if n = n' ∧ j = j' then .top else .bot
  | u, v => if pc_isK u ∧ pc_isK v ∧ (v = .h ∨ v = u) then .top else .bot

/-- 签名 Op = Unit、arity ≡ 2 的解释。 -/
def pc_interp : ∀ _ : Unit, (Fin ((fun _ => 2) ()) → pc_A) → pc_A :=
  fun _ a => pc_mul (a 0) (a 1)

/-- 第二参数非控制元时乘积为 ⊥（原文表注）。 -/
theorem pc_mul_of_notK_right {u v : pc_A} (h : pc_isK v = false) :
    pc_mul u v = .bot := by
  cases u <;> cases v <;> simp_all [pc_mul, pc_isK]

/-- 控制元 * h = ⊤；非控制元 * h = ⊥。 -/
theorem pc_mul_h_of_K {u : pc_A} (h : pc_isK u = true) :
    pc_mul u .h = .top := by
  cases u <;> simp_all [pc_mul, pc_isK]

theorem pc_mul_h_of_notK {u : pc_A} (h : pc_isK u = false) :
    pc_mul u .h = .bot := by
  cases u <;> simp_all [pc_mul, pc_isK]

/-- 两控制元相乘：第二元为 h 或与第一元相等时 ⊤，否则 ⊥。 -/
theorem pc_mul_K_K {u v : pc_A} (hu : pc_isK u = true) (hv : pc_isK v = true) :
    pc_mul u v = if v = .h ∨ v = u then .top else .bot := by
  cases u <;> cases v <;> simp_all [pc_mul, pc_isK]

/-- 终端组编号（非终端为 none）。 -/
def pc_tid : pc_A → Option (Nat × Nat)
  | .term n j _ => some (n, j)
  | _ => none

theorem pc_tid_eq_some {u : pc_A} {n j : Nat} (h : pc_tid u = some (n, j)) :
    ∃ i, u = .term n j i := by
  cases u <;> simp [pc_tid] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- ρ_x：同终端组 T_{n,j} 内 x(n,j)=false 时全等同，=true 时各自单点；
其余元素互不等同。 -/
def pc_rho (x : Nat × Nat → Bool) (u v : pc_A) : Prop :=
  u = v ∨ ∃ n j, pc_tid u = some (n, j) ∧ pc_tid v = some (n, j) ∧
    x (n, j) = false

theorem pc_rho_refl (x : Nat × Nat → Bool) (u : pc_A) : pc_rho x u u :=
  Or.inl rfl

theorem pc_rho_term {x : Nat × Nat → Bool} {n j : Nat}
    (i i' : Fin (n + 2)) (h : x (n, j) = false) :
    pc_rho x (.term n j i) (.term n j i') :=
  Or.inr ⟨n, j, rfl, rfl, h⟩

theorem pc_rho_equiv (x : Nat × Nat → Bool) : Equivalence (pc_rho x) := by
  refine ⟨pc_rho_refl x, ?_, ?_⟩
  · rintro u v (rfl | ⟨n, j, hu, hv, hx⟩)
    · exact pc_rho_refl x _
    · exact Or.inr ⟨n, j, hv, hu, hx⟩
  · rintro u v w (rfl | ⟨n, j, hu, hv, hx⟩) h2
    · exact h2
    · rcases h2 with rfl | ⟨n', j', hv', hw, hx'⟩
      · exact Or.inr ⟨n, j, hu, hv, hx⟩
      · rw [hv] at hv'
        obtain ⟨rfl, rfl⟩ := Option.some.inj hv'
        exact Or.inr ⟨n, j, hu, hw, hx⟩

/-- ρ_x 与 * 相容：只须查终端组内换元（原文同余性论证）。 -/
theorem pc_rho_mul {x : Nat × Nat → Bool} {a a' b b' : pc_A}
    (ha : pc_rho x a a') (hb : pc_rho x b b') :
    pc_rho x (pc_mul a b) (pc_mul a' b') := by
  refine (pc_rho_equiv x).trans (y := pc_mul a' b) ?_ ?_
  · -- 第一参数换元：a,a' 同一非活跃终端组或相等
    rcases ha with rfl | ⟨n, j, ha1, ha2, hx⟩
    · exact pc_rho_refl x _
    · obtain ⟨i, rfl⟩ := pc_tid_eq_some ha1
      obtain ⟨i', rfl⟩ := pc_tid_eq_some ha2
      cases b <;> simp [pc_mul, pc_isK, pc_rho_term _ _ hx] <;> exact pc_rho_refl x _
  · -- 第二参数换元：终端非控制元，两乘积皆 ⊥
    rcases hb with rfl | ⟨n, j, hb1, hb2, -⟩
    · exact pc_rho_refl x _
    · obtain ⟨i, rfl⟩ := pc_tid_eq_some hb1
      obtain ⟨i', rfl⟩ := pc_tid_eq_some hb2
      rw [pc_mul_of_notK_right rfl, pc_mul_of_notK_right rfl]
      exact pc_rho_refl x _

/-- ρ_x 是同余。 -/
theorem pc_rho_congr (x : Nat × Nat → Bool) :
    IsCongruence pc_interp (pc_rho x) := by
  refine ⟨pc_rho_equiv x, ?_⟩
  intro f u v h
  exact pc_rho_mul (h 0) (h 1)

/-- 本代数的一元多项式类型。 -/
abbrev pc_Term := Term pc_A Unit (fun _ => 2)

/-- 平移多项式 z ↦ z * b。 -/
def pc_mulR (b : pc_A) : pc_Term := .app () ![.var, .const b]

theorem pc_ev_mulR (b u : pc_A) :
    (pc_mulR b).eval pc_interp u = pc_mul u b := rfl

theorem pc_ev_app (a : Fin 2 → pc_Term) (u : pc_A) :
    (Term.app () a).eval pc_interp u =
      pc_mul ((a 0).eval pc_interp u) ((a 1).eval pc_interp u) := rfl

/-- A 上的 k 色染色：尊重 ρ_x 且分离每对非 ρ_x 相关元（§1 染色版）。 -/
def pc_Coloring (x : Nat × Nat → Bool) (k : Nat) (c : pc_A → Fin k) : Prop :=
  (∀ u v, pc_rho x u v → c u = c v) ∧
  ∀ u v, ¬ pc_rho x u v →
    ∃ p : pc_Term, c (p.eval pc_interp u) ≠ c (p.eval pc_interp v)

/-- 由 §1 商染色刻画推出 A 上染色刻画。 -/
theorem pc_parafinite_iff_coloring (x : Nat × Nat → Bool) :
    Parafinite pc_interp (pc_rho x) ↔
    ∃ k, 0 < k ∧ ∃ c : pc_A → Fin k, pc_Coloring x k c := by
  rw [parafinite_iff_exists_coloring pc_interp (pc_rho_congr x)]
  constructor
  · rintro ⟨k, hk, c, hc⟩
    refine ⟨k, hk,
      fun u => c (Quotient.mk (⟨pc_rho x, pc_rho_equiv x⟩ : Setoid pc_A) u),
      fun u v huv => ?_, ?_⟩
    · show c _ = c _
      congr 1
      exact Quotient.sound huv
    · intro u v huv
      have hne : Quotient.mk (⟨pc_rho x, pc_rho_equiv x⟩ : Setoid pc_A) u ≠
          Quotient.mk (⟨pc_rho x, pc_rho_equiv x⟩ : Setoid pc_A) v :=
        fun h => huv (Quotient.exact h)
      obtain ⟨p, hp⟩ := hc _ _ hne
      obtain ⟨q, hq⟩ := exists_lift_eval pc_interp (pc_rho_congr x) p
      exact ⟨q, by show c _ ≠ c _; rw [hq u, hq v]; exact hp⟩
  · rintro ⟨k, hk, c, hresp, hsep⟩
    refine ⟨k, hk, Quotient.lift c (fun u v huv => hresp u v huv), ?_⟩
    intro u v huv
    obtain ⟨a, rfl⟩ := Quotient.exists_rep u
    obtain ⟨b, rfl⟩ := Quotient.exists_rep v
    have hnab : ¬ pc_rho x a b := fun h => huv (Quotient.sound h)
    obtain ⟨p, hp⟩ := hsep a b hnab
    refine ⟨p.mapConst (Quotient.mk _), ?_⟩
    rw [← quotient_mk_eval pc_interp (pc_rho_congr x) p a,
      ← quotient_mk_eval pc_interp (pc_rho_congr x) p b]
    exact hp

/-- 行 n 只有有限个 true。 -/
def pc_rowFin (x : Nat × Nat → Bool) (n : Nat) : Prop :=
  {j | x (n, j) = true}.Finite

/-- §4.1 关键平移事实：s 之后无活跃列时，同组两根对任一第二参数
的乘积 ρ_x 相关（选择子落入已塌缩终端组，其余皆同）。 -/
theorem pc_root_mul_rho {x : Nat × Nat → Bool} {n s : Nat}
    (hx : ∀ j, s ≤ j → x (n, j) = false) (i i' : Fin (n + 2)) (b : pc_A) :
    pc_rho x (pc_mul (.root n s i) b) (pc_mul (.root n s i') b) := by
  cases b with
  | q n' j =>
    by_cases h : n = n' ∧ s ≤ j
    · simp only [pc_mul, h, ite_true]
      exact pc_rho_term i i' (hx j h.2)
    · simp [pc_mul, h, pc_rho]
  | dR n' s' =>
    by_cases h : n = n' ∧ s = s' <;> simp [pc_mul, h, pc_rho]
  | bot => exact pc_rho_refl x _
  | top => exact pc_rho_refl x _
  | root n' s' i'' => exact pc_rho_refl x _
  | term n' j i'' => exact pc_rho_refl x _
  | h => exact pc_rho_refl x _
  | p k => exact pc_rho_refl x _
  | dT n' j => exact pc_rho_refl x _

/-- 第二参数只差 ρ_x 时同组两根乘积仍 ρ_x 相关。 -/
theorem pc_root_mul_rho' {x : Nat × Nat → Bool} {n s : Nat}
    (hx : ∀ j, s ≤ j → x (n, j) = false) (i i' : Fin (n + 2))
    {b b' : pc_A} (hb : pc_rho x b b') :
    pc_rho x (pc_mul (.root n s i) b) (pc_mul (.root n s i') b') := by
  rcases hb with rfl | ⟨m, j, hb1, hb2, -⟩
  · exact pc_root_mul_rho hx i i' b
  · obtain ⟨t, rfl⟩ := pc_tid_eq_some hb1
    obtain ⟨t', rfl⟩ := pc_tid_eq_some hb2
    rw [pc_mul_of_notK_right rfl, pc_mul_of_notK_right rfl]
    exact pc_rho_refl x _

/-- §4.1 重复变量归纳：非裸变量一元多项式在同组两根上取值 ρ_x 相关。
原文情形：第二子项为变量时两输出皆 ⊥；第一子项为变量时用平移事实；
其余两输入皆相关。 -/
theorem pc_root_eval_rho {x : Nat × Nat → Bool} {n s : Nat}
    (hx : ∀ j, s ≤ j → x (n, j) = false) (p : pc_Term) (i i' : Fin (n + 2)) :
    p = .var ∨
    pc_rho x (p.eval pc_interp (.root n s i)) (p.eval pc_interp (.root n s i')) := by
  induction p with
  | var => exact Or.inl rfl
  | const b => exact Or.inr (pc_rho_refl x _)
  | app f a ih =>
    cases f
    right
    rw [pc_ev_app a (.root n s i), pc_ev_app a (.root n s i')]
    rcases ih 0 with h0 | h0 <;> rcases ih 1 with h1 | h1
    · rw [h0, h1]; exact pc_rho_refl x _
    · rw [h0]; exact pc_root_mul_rho' hx i i' h1
    · rw [h1, pc_mul_of_notK_right rfl, pc_mul_of_notK_right rfl]
      exact pc_rho_refl x _
    · exact pc_rho_mul h0 h1

/-- §4.1 下界：任一染色至少 2 色，且有限行 n 迫使 n+2 ≤ k
（m_n 个根两两异色）。 -/
theorem pc_coloring_lower {x : Nat × Nat → Bool} {k : Nat} {c : pc_A → Fin k}
    (hc : pc_Coloring x k c) :
    2 ≤ k ∧ ∀ n, pc_rowFin x n → n + 2 ≤ k := by
  constructor
  · obtain ⟨p, hp⟩ := hc.2 .bot .top (by
      rintro (h | ⟨n, j, hu, -, -⟩)
      · exact pc_A.noConfusion h
      · simp [pc_tid] at hu)
    by_contra hk
    have hk : k < 2 := by omega
    apply hp
    apply Fin.ext
    have h1 := (c (p.eval pc_interp .bot)).isLt
    have h2 := (c (p.eval pc_interp .top)).isLt
    omega
  · intro n hn
    obtain ⟨s0, hs0⟩ := hn.bddAbove
    have hx : ∀ j, s0 + 1 ≤ j → x (n, j) = false := by
      intro j hj
      cases h' : x (n, j) with
      | false => rfl
      | true =>
        exfalso
        have := hs0 h'
        omega
    have hinj : Function.Injective (fun i : Fin (n + 2) => c (.root n (s0 + 1) i)) := by
      intro i i' hii
      by_contra hne
      have hnr : ¬ pc_rho x (.root n (s0 + 1) i) (.root n (s0 + 1) i') := by
        rintro (h | ⟨m, j, hu, -, -⟩)
        · exact hne (eq_of_heq (pc_A.root.inj h).2.2)
        · simp [pc_tid] at hu
      obtain ⟨p, hp⟩ := hc.2 _ _ hnr
      rcases pc_root_eval_rho hx p i i' with rfl | hr
      · exact hp hii
      · exact hp (hc.1 _ _ hr)
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa using hcard

/-- §4.2 显式染色：⊥ 0、⊤ 1、控制元 0；有限行根按指标 i、无限行根 0；
活跃终端组指标 0 为 1、其余终端 0。 -/
def pc_color (x : Nat × Nat → Bool) (k : Nat) (hk : 2 ≤ k)
    (hb : ∀ n, pc_rowFin x n → n + 2 ≤ k)
    [∀ n, Decidable (pc_rowFin x n)] : pc_A → Fin k
  | .bot => ⟨0, by omega⟩
  | .top => ⟨1, by omega⟩
  | .root n _ i => if h : pc_rowFin x n then ⟨i.val, by
      have := hb n h; have := i.isLt; omega⟩ else ⟨0, by omega⟩
  | .term n j i => if x (n, j) = true ∧ i = 0 then ⟨1, by omega⟩
      else ⟨0, by omega⟩
  | .h => ⟨0, by omega⟩
  | .q _ _ => ⟨0, by omega⟩
  | .p _ => ⟨0, by omega⟩
  | .dR _ _ => ⟨0, by omega⟩
  | .dT _ _ => ⟨0, by omega⟩

/-- 根/终端组编号（其余 none）。 -/
def pc_gid : pc_A → Option (Bool × Nat × Nat)
  | .root n s _ => some (false, n, s)
  | .term n j _ => some (true, n, j)
  | _ => none

/-- 组测试键：根组 d^R、终端组 d^T（其余 dummy h）。 -/
def pc_tkey : pc_A → pc_A
  | .root n s _ => .dR n s
  | .term n j _ => .dT n j
  | _ => .h

theorem pc_mul_tkey_self {u : pc_A} (h : pc_gid u ≠ none) :
    pc_mul u (pc_tkey u) = .top := by
  cases u <;> simp_all [pc_gid, pc_tkey, pc_mul]

/-- 异组非控制元乘 u 的测试键为 ⊥（§4.2 异组组测试键情形）。 -/
theorem pc_mul_tkey_of_ne {u v : pc_A} (hu : pc_gid u ≠ none)
    (hv : pc_gid v ≠ pc_gid u) (hvk : pc_isK v = false) :
    pc_mul v (pc_tkey u) = .bot := by
  cases u <;> cases v <;> simp_all [pc_gid, pc_tkey, pc_mul, pc_isK]

/-- 同组两元同为根组或同为终端组。 -/
theorem pc_gid_eq_cases {u v : pc_A} (hu : pc_gid u ≠ none)
    (h : pc_gid u = pc_gid v) :
    (∃ n s i i', u = .root n s i ∧ v = .root n s i') ∨
    (∃ n j i i', u = .term n j i ∧ v = .term n j i') := by
  cases u <;> cases v <;> simp_all [pc_gid] <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, HEq.rfl⟩

/-- 无限行在任意 s 之后有活跃列。 -/
theorem pc_exists_active {x : Nat × Nat → Bool} {n : Nat}
    (h : ¬ pc_rowFin x n) (s : Nat) : ∃ j, s ≤ j ∧ x (n, j) = true := by
  by_contra hcon
  apply h
  apply Set.Finite.subset (Set.finite_lt_nat s)
  intro j hj
  simp only [Set.mem_ofPred_eq] at hj ⊢
  by_contra hjs
  exact hcon ⟨j, by omega, hj⟩

/-- §4.2 上界：k ≥ 2 且每个有限行 n 有 n+2 ≤ k 时，显式染色满足 (1)。 -/
theorem pc_coloring_of_bound {x : Nat × Nat → Bool} {k : Nat} (hk : 2 ≤ k)
    (hb : ∀ n, pc_rowFin x n → n + 2 ≤ k) :
    ∃ c : pc_A → Fin k, pc_Coloring x k c := by
  letI : ∀ n, Decidable (pc_rowFin x n) := fun n => Classical.propDecidable _
  set c := pc_color x k hk hb with hc
  have hbot : (c .bot).val = 0 := rfl
  have htop : (c .top).val = 1 := rfl
  have hroot : ∀ n s (i : Fin (n + 2)),
      (c (.root n s i)).val = if pc_rowFin x n then i.val else 0 := by
    intro n s i
    by_cases h : pc_rowFin x n <;> simp [hc, pc_color, h]
  have hterm : ∀ n j (i : Fin (n + 2)),
      (c (.term n j i)).val = if x (n, j) = true ∧ i = 0 then 1 else 0 := by
    intro n j i
    by_cases h : x (n, j) = true ∧ i = 0 <;> simp [hc, pc_color, h]
  -- 移位引理：活跃终端组中 shift 把指标 i 送到 0（色 1），其余非 0（色 0）
  have hshift : ∀ (n j : Nat) (t i : Fin (n + 2)), x (n, j) = true →
      (c (pc_mul (.term n j t) (.p (n + 2 - i.val)))).val = if t = i then 1 else 0 := by
    intro n j t i hxj
    have hidx : (⟨(t.val + (n + 2 - i.val)) % (n + 2),
        Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = 0 ↔ t = i := by
      have hi := i.isLt
      have ht := t.isLt
      rw [Fin.ext_iff]
      show (t.val + (n + 2 - i.val)) % (n + 2) = 0 ↔ t = i
      constructor
      · intro h
        by_cases hle : i.val ≤ t.val
        · have heq : t.val + (n + 2 - i.val) = (n + 2) + (t.val - i.val) := by
            omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
          apply Fin.ext
          omega
        · have hlt : t.val + (n + 2 - i.val) < n + 2 := by omega
          rw [Nat.mod_eq_of_lt hlt] at h
          omega
      · intro h
        rw [h]
        have heq : i.val + (n + 2 - i.val) = n + 2 := by omega
        rw [heq]
        exact Nat.mod_self _
    have hmul : pc_mul (.term n j t) (.p (n + 2 - i.val)) =
        .term n j ⟨(t.val + (n + 2 - i.val)) % (n + 2),
          Nat.mod_lt _ (by omega)⟩ := rfl
    rw [hmul, hterm]
    by_cases ht : t = i <;> simp [hxj, ht, hidx]
  refine ⟨c, ?_, ?_⟩
  · -- 尊重 ρ_x：非活跃终端组全色 0
    intro u v huv
    rcases huv with rfl | ⟨n, j, hu, hv, hx⟩
    · rfl
    · obtain ⟨i, rfl⟩ := pc_tid_eq_some hu
      obtain ⟨i', rfl⟩ := pc_tid_eq_some hv
      apply Fin.ext
      rw [hterm, hterm]
      simp [hx]
  · intro u v hnr
    have hne : u ≠ v := fun h => hnr (by rw [h]; exact pc_rho_refl x v)
    have sep_of_val_ne : ∀ {u v : pc_A} {p : pc_Term},
        (c (p.eval pc_interp u)).val ≠ (c (p.eval pc_interp v)).val →
        ∃ p : pc_Term, c (p.eval pc_interp u) ≠ c (p.eval pc_interp v) :=
      fun h => ⟨_, fun he => h (by rw [he])⟩
    have sep_val : ∀ {u v : pc_A}, (c u).val ≠ (c v).val →
        ∃ p : pc_Term, c (p.eval pc_interp u) ≠ c (p.eval pc_interp v) :=
      fun h => sep_of_val_ne (p := .var) h
    have sep_mul : ∀ (b : pc_A) {u v : pc_A},
        (c (pc_mul u b)).val ≠ (c (pc_mul v b)).val →
        ∃ p : pc_Term, c (p.eval pc_interp u) ≠ c (p.eval pc_interp v) := by
      intro b u v h
      exact sep_of_val_ne (p := pc_mulR b) (by
        rwa [pc_ev_mulR, pc_ev_mulR])
    by_cases huK : pc_isK u = true <;> by_cases hvK : pc_isK v = true
    · -- 两控制元：用非 h 的那个作第二参数
      by_cases huh : u = .h
      · apply sep_mul v
        have hvh : v ≠ .h := fun h => hne (huh.trans h.symm)
        rw [pc_mul_K_K huK hvK, pc_mul_K_K hvK hvK]
        simp [hvh, Ne.symm hne, hbot, htop]
      · apply sep_mul u
        rw [pc_mul_K_K huK huK, pc_mul_K_K hvK huK]
        simp [huh, hne, hbot, htop]
    · -- 控制 vs 非控制：z * h
      have hvK' : pc_isK v = false := by
        cases h : pc_isK v with
        | false => rfl
        | true => exact absurd h hvK
      apply sep_mul .h
      rw [pc_mul_h_of_K huK, pc_mul_h_of_notK hvK', htop, hbot]
      exact one_ne_zero
    · have huK' : pc_isK u = false := by
        cases h : pc_isK u with
        | false => rfl
        | true => exact absurd h huK
      apply sep_mul .h
      rw [pc_mul_h_of_notK huK', pc_mul_h_of_K hvK, hbot, htop]
      exact zero_ne_one
    · -- 两非控制元
      have huK' : pc_isK u = false := by
        cases h : pc_isK u with
        | false => rfl
        | true => exact absurd h huK
      have hvK' : pc_isK v = false := by
        cases h : pc_isK v with
        | false => rfl
        | true => exact absurd h hvK
      by_cases huG : pc_gid u = none <;> by_cases hvG : pc_gid v = none
      · -- ⊥ vs ⊤
        have hclass : ∀ w : pc_A, pc_isK w = false → pc_gid w = none →
            w = .bot ∨ w = .top := by
          intro w hw1 hw2
          cases w <;> simp_all [pc_isK, pc_gid]
        rcases hclass u huK' huG with rfl | rfl <;>
          rcases hclass v hvK' hvG with rfl | rfl
        · exact absurd rfl hne
        · exact sep_val (by simp [hbot, htop])
        · exact sep_val (by simp [hbot, htop])
        · exact absurd rfl hne
      · -- 组元 vs  distinguished：组测试键
        apply sep_mul (pc_tkey v)
        rw [pc_mul_tkey_of_ne hvG (by rw [huG]; exact Ne.symm hvG) huK',
          pc_mul_tkey_self hvG, hbot, htop]
        exact zero_ne_one
      · apply sep_mul (pc_tkey u)
        rw [pc_mul_tkey_self huG,
          pc_mul_tkey_of_ne huG (by rw [hvG]; exact Ne.symm huG) hvK',
          htop, hbot]
        exact one_ne_zero
      · by_cases hgid : pc_gid u = pc_gid v
        · rcases pc_gid_eq_cases huG hgid with
            ⟨n, s, i, i', rfl, rfl⟩ | ⟨n, j, i, i', rfl, rfl⟩
          · -- 同组根
            have hii : i ≠ i' := fun h => hne (by rw [h])
            by_cases hfin : pc_rowFin x n
            · -- 有限行：指标色已不同
              apply sep_val
              rw [hroot, hroot]
              simp only [hfin, ite_true]
              exact fun h => hii (Fin.ext h)
            · -- 无限行：活跃选择子 + 移位
              obtain ⟨j, hjs, hxj⟩ := pc_exists_active hfin s
              refine sep_of_val_ne
                (p := (pc_mulR (.p (n + 2 - i.val))).subst (pc_mulR (.q n j))) ?_
              have hev : ∀ t : Fin (n + 2),
                  (c (((pc_mulR (.p (n + 2 - i.val))).subst (pc_mulR (.q n j))).eval
                    pc_interp (.root n s t))).val = if t = i then 1 else 0 := by
                intro t
                rw [Term.eval_subst, pc_ev_mulR, pc_ev_mulR]
                have h1 : pc_mul (.root n s t) (.q n j) = .term n j t := by
                  simp [pc_mul, hjs]
                rw [h1]
                exact hshift n j t i hxj
              rw [hev i, hev i']
              simp [Ne.symm hii]
          · -- 同终端组（必活跃）：移位
            have hii : i ≠ i' := fun h => hne (by rw [h])
            have hxj : x (n, j) = true := by
              cases h : x (n, j) with
              | true => rfl
              | false => exact absurd (pc_rho_term i i' h) hnr
            apply sep_mul (.p (n + 2 - i.val))
            rw [hshift n j i i hxj, hshift n j i' i hxj]
            simp [Ne.symm hii]
        · -- 异组：组测试键
          apply sep_mul (pc_tkey u)
          rw [pc_mul_tkey_self huG, pc_mul_tkey_of_ne huG (Ne.symm hgid) hvK',
            htop, hbot]
          exact one_ne_zero

/-- 最少色数公式内容：k 色染色存在（k > 0）↔ 2 ≤ k 且每个有限行
n 满足 n+2 ≤ k（原文 §4.2 末段 max 公式）。 -/
theorem pc_coloring_exists_iff {x : Nat × Nat → Bool} {k : Nat} (_hk : 0 < k) :
    (∃ c : pc_A → Fin k, pc_Coloring x k c) ↔
    2 ≤ k ∧ ∀ n, pc_rowFin x n → n + 2 ≤ k := by
  constructor
  · rintro ⟨c, hc⟩
    exact pc_coloring_lower hc
  · rintro ⟨hk2, hb⟩
    exact pc_coloring_of_bound hk2 hb

/-- 原文 (4)：ρ_x parafinite ↔ 有限行集合有限。 -/
theorem pc_parafinite_iff (x : Nat × Nat → Bool) :
    Parafinite pc_interp (pc_rho x) ↔
    {n | {j | x (n, j) = true}.Finite}.Finite := by
  rw [pc_parafinite_iff_coloring]
  constructor
  · rintro ⟨k, hk, c, hc⟩
    obtain ⟨-, hb⟩ := pc_coloring_lower hc
    apply Set.Finite.subset (Set.finite_lt_nat (k + 1))
    intro n hn
    simp only [Set.mem_ofPred_eq]
    have := hb n hn
    omega
  · intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨c, hc⟩ := pc_coloring_of_bound (k := max 2 (B + 2))
      (le_max_left _ _) (fun n hn => by
        have h1 := hB hn
        have h2 := le_max_right 2 (B + 2)
        omega)
    exact ⟨max 2 (B + 2), by have := le_max_left 2 (B + 2); omega, c, hc⟩

open Classical in
/-- x ↦ ρ_x 连续（乘积拓扑）：每坐标或常值、或单个坐标的否定。 -/
theorem pc_continuous :
    Continuous (fun x : Nat × Nat → Bool =>
      fun uv : pc_A × pc_A => decide (pc_rho x uv.1 uv.2)) := by
  rw [continuous_pi_iff]
  rintro ⟨u, v⟩
  show Continuous fun x : Nat × Nat → Bool => decide (pc_rho x u v)
  by_cases huv : u = v
  · subst huv
    have heq : (fun x : Nat × Nat → Bool => decide (pc_rho x u u)) =
        fun _ => true :=
      funext fun x => by simp [pc_rho]
    rw [heq]
    exact continuous_const
  · by_cases hterm : ∃ n j, ∃ i i' : Fin (n + 2),
        u = .term n j i ∧ v = .term n j i' ∧ i ≠ i'
    · obtain ⟨n, j, i, i', rfl, rfl, hii⟩ := hterm
      have heq : (fun x : Nat × Nat → Bool =>
            decide (pc_rho x (.term n j i) (.term n j i'))) =
          fun x => !(x (n, j)) := by
        funext x
        cases hx : x (n, j) with
        | false => simp [pc_rho_term i i' hx]
        | true =>
          have hnr : ¬ pc_rho x (.term n j i) (.term n j i') := by
            rintro (h | ⟨m, j', hu, hv, hx'⟩)
            · exact hii (eq_of_heq (pc_A.term.inj h).2.2)
            · simp [pc_tid] at hu
              obtain ⟨rfl, rfl⟩ := hu
              rw [hx] at hx'
              exact Bool.noConfusion hx'
          simp [hnr]
      rw [heq]
      exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp
        (continuous_apply (n, j))
    · have heq : (fun x : Nat × Nat → Bool => decide (pc_rho x u v)) =
          fun _ => false := by
        funext x
        rw [decide_eq_false_iff_not]
        intro hr
        apply hterm
        rcases hr with h | ⟨n, j, hu, hv, -⟩
        · exact absurd h huv
        · obtain ⟨i, rfl⟩ := pc_tid_eq_some hu
          obtain ⟨i', rfl⟩ := pc_tid_eq_some hv
          exact ⟨n, j, i, i', rfl, rfl, fun h => huv (by rw [h])⟩
      rw [heq]
      exact continuous_const

end ParafiniteCongruence
