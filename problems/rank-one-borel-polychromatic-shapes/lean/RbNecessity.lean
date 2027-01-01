/-
§2 判据必要性：同态 h 存在 ⇒ 按周期分划。
轨道行程 h(S^n x) 在 SCC 间只能有限次穿越（势函数
φ(w)=|{u | Reach E w u}| 沿行程单调不增、穿越时严格减）。
恒定轨道按其 SCC 周期入片、相位由圈分解坐标给出；
穿越轨道用 f 取最小穿越点为代表元，统一并入任一固定周期片。
-/
import RbPeriod
import RbStatement
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Common

namespace Rb

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable

variable {X V : Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V]
variable {E : V → V → Prop} {A : Action X} {h : X → V}

/-! ## SCC 等价与轨道步行 -/

theorem rb_reach_refl (v : V) : Reach E v v := ⟨0, Walk.nil v⟩

theorem rb_reach_trans {a b c : V} (h₁ : Reach E a b) (h₂ : Reach E b c) :
    Reach E a c := by
  obtain ⟨m, hm⟩ := h₁; obtain ⟨n, hn⟩ := h₂
  exact ⟨m + n, hm.append hn⟩

theorem rb_scc_refl (v : V) : SccEq E v v := ⟨rb_reach_refl v, rb_reach_refl v⟩

theorem rb_scc_symm {a b : V} (hs : SccEq E a b) : SccEq E b a := ⟨hs.2, hs.1⟩

theorem rb_scc_trans {a b c : V} (h₁ : SccEq E a b) (h₂ : SccEq E b c) :
    SccEq E a c :=
  ⟨rb_reach_trans h₁.1 h₂.1, rb_reach_trans h₂.2 h₁.2⟩

/-- 轨道行程是步行：h(S^n x) 到 h(S^{n+m} x) 有 m 步步行。 -/
theorem rb_walk_orbit (hh : Hom A E h) (x : X) (n : ℤ) :
    ∀ m : ℕ, Walk E m (h ((A.S ^ n) x)) (h ((A.S ^ (n + m)) x)) := by
  intro m
  induction m with
  | zero => simpa using Walk.nil _
  | succ m ih =>
    have e1 : (A.S ^ (n + (m + 1 : ℕ))) x = A.S ((A.S ^ (n + m)) x) := by
      have : n + ((m + 1 : ℕ) : ℤ) = 1 + (n + m) := by push_cast; ring
      rw [this, A.iter_add, A.iter_one]
    rw [e1]
    exact ih.append (Walk.single (hh.2 ((A.S ^ (n + m)) x)))

/-- 迭代复合的简写：S^a (S^b x) = S^{a+b} x。 -/
theorem rb_iter_comp (a b : ℤ) (x : X) :
    (A.S ^ a) ((A.S ^ b) x) = (A.S ^ (a + b)) x := by
  rw [← A.iter_add]

/-! ## 恒定轨道与穿越点 -/

/-- 恒定轨道：整条轨道的行程落在同一个 SCC 内。 -/
def rb_constOrb (A : Action X) (E : V → V → Prop) (h : X → V) (x : X) : Prop :=
  ∀ n : ℤ, SccEq E (h x) (h ((A.S ^ n) x))

/-- 穿越点：从前一点到此点换了 SCC。 -/
def rb_entry (A : Action X) (E : V → V → Prop) (h : X → V) (y : X) : Prop :=
  ¬ SccEq E (h ((A.S ^ (-1 : ℤ)) y)) (h y)

/-- 恒定性在 S 下不变。 -/
theorem rb_constOrb_succ (hh : Hom A E h) (x : X) :
    rb_constOrb A E h (A.S x) ↔ rb_constOrb A E h x := by
  constructor
  · intro hc n
    have h1 : SccEq E (h x) (h (A.S x)) := by
      have := hc (-1)
      rw [← A.iter_one, rb_iter_comp] at this
      simp only [show (-1 : ℤ) + 1 = 0 by norm_num, A.iter_zero] at this
      -- this : SccEq E (h (A.S x)) (h x)（注意 S x = S^1 x 的写法）
      exact rb_scc_symm this
    have h2 : SccEq E (h (A.S x)) (h ((A.S ^ n) x)) := by
      have := hc (n - 1)
      rw [← A.iter_one, rb_iter_comp] at this
      have e : n - 1 + 1 = n := by ring
      rw [e] at this
      exact this
    exact rb_scc_trans h1 h2
  · intro hc n
    have h1 : SccEq E (h (A.S x)) (h x) := by
      have := hc 1
      rw [A.iter_one] at this
      exact rb_scc_symm this
    have h2 : SccEq E (h x) (h ((A.S ^ n) (A.S x))) := by
      have e : (A.S ^ n) (A.S x) = (A.S ^ (n + 1)) x := by
        rw [← A.iter_one, rb_iter_comp]
      rw [e]
      exact hc (n + 1)
    exact rb_scc_trans h1 h2

/-- 恒定轨道上 h x 在圈上：边 h x → h(Sx) 再沿 SCC 返回。 -/
theorem rb_cyclic_of_constOrb (hh : Hom A E h) {x : X}
    (hc : rb_constOrb A E h x) : Cyclic E (h x) := by
  obtain ⟨γ, hγ⟩ := (hc 1).2
  rw [A.iter_one] at hγ
  exact ⟨1 + γ, by omega, (Walk.single (hh.2 x)).append hγ⟩

/-- 恒定轨道的周期在 S 下不变，且属于周期集。 -/
theorem rb_period_succ_of_constOrb (hh : Hom A E h) {x : X}
    (hc : rb_constOrb A E h x) :
    periodAt E (h (A.S x)) = periodAt E (h x) := by
  have hs : SccEq E (h x) (h (A.S x)) := by
    have := hc 1; rwa [A.iter_one] at this
  exact (periodAt_eq_of_scc hs (rb_cyclic_of_constOrb hh hc)).symm

theorem rb_period_mem_of_constOrb (hh : Hom A E h) {x : X}
    (hc : rb_constOrb A E h x) : periodAt E (h x) ∈ periods E := by
  unfold periods
  exact Finset.mem_image.mpr ⟨h x, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, rb_cyclic_of_constOrb hh hc⟩, rfl⟩

/-! ## 可测性辅助：h 纤维的有限并 -/

/-- {x | P (h x)} 可测（V 有限）。 -/
theorem rb_measurableSet_h (hh : Hom A E h) (P : V → Prop) :
    MeasurableSet {x | P (h x)} := by
  have heq : {x | P (h x)} =
      ⋃ v ∈ Finset.univ.filter P, h ⁻¹' {v} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro hx; exact ⟨h x, hx, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ => hh.1 v

/-- {x | P (h(S^m x)) (h(S^n x))} 可测。 -/
theorem rb_measurableSet_h_pair (hh : Hom A E h) (P : V → V → Prop)
    (m n : ℤ) :
    MeasurableSet {x | P (h ((A.S ^ m) x)) (h ((A.S ^ n) x))} := by
  have heq : {x | P (h ((A.S ^ m) x)) (h ((A.S ^ n) x))} =
      ⋃ q ∈ Finset.univ.filter (fun q : V × V => P q.1 q.2),
        ((A.S ^ m) ⁻¹' (h ⁻¹' {q.1})) ∩ ((A.S ^ n) ⁻¹' (h ⁻¹' {q.2})) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      exact ⟨(h ((A.S ^ m) x), h ((A.S ^ n) x)), hx, rfl, rfl⟩
    · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩; exact huv
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun q _ => ?_
  exact ((hh.1 q.1).preimage (A.measurable_iter m)).inter
    ((hh.1 q.2).preimage (A.measurable_iter n))

/-- 恒定轨道集可测（可数交）。 -/
theorem rb_measurableSet_constOrb (hh : Hom A E h) :
    MeasurableSet {x | rb_constOrb A E h x} := by
  have heq : {x | rb_constOrb A E h x} =
      ⋂ n : ℤ, {x | SccEq E (h x) (h ((A.S ^ n) x))} := by
    ext x; simp [rb_constOrb]
  rw [heq]
  refine MeasurableSet.iInter fun n => ?_
  have := rb_measurableSet_h_pair hh (SccEq E) 0 n
  simpa using this

/-- 穿越偏移集 {x | entry (S^k x)} 可测。 -/
theorem rb_measurableSet_entry_iter (hh : Hom A E h) (k : ℤ) :
    MeasurableSet {x | rb_entry A E h ((A.S ^ k) x)} := by
  have heq : {x | rb_entry A E h ((A.S ^ k) x)} =
      {x | ¬ SccEq E (h ((A.S ^ (k - 1)) x)) (h ((A.S ^ k) x))} := by
    ext x
    simp only [Set.mem_ofPred_eq, rb_entry, rb_iter_comp,
      show (-1 : ℤ) + k = k - 1 by ring]
  rw [heq]
  exact rb_measurableSet_h_pair hh (fun u v => ¬ SccEq E u v) (k - 1) k

/-- S (S^n x) = S^{n+1} x。 -/
theorem rb_succ_iter (n : ℤ) (x : X) :
    A.S ((A.S ^ n) x) = (A.S ^ (n + 1)) x := by
  rw [← A.iter_one, rb_iter_comp]
  congr 2; ring

/-! ## 势函数与穿越有限性 -/

/-- 势函数：从 w 可达的顶点数。 -/
noncomputable def rb_pot (E : V → V → Prop) (w : V) : ℕ :=
  (Finset.univ.filter (fun u => Reach E w u)).card

theorem rb_pot_le_card (w : V) : rb_pot E w ≤ Fintype.card V := by
  unfold rb_pot
  exact le_trans (Finset.card_filter_le _ _) (le_of_eq (Finset.card_univ))

theorem rb_pot_le_of_edge {w u : V} (he : E w u) : rb_pot E u ≤ rb_pot E w := by
  unfold rb_pot
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact rb_reach_trans ⟨1, Walk.single he⟩ ht

/-- 穿越边使势函数严格减小：w 可达自身但不可从 u 返回。 -/
theorem rb_pot_lt_of_edge_not_scc {w u : V} (he : E w u)
    (hs : ¬ SccEq E w u) : rb_pot E u < rb_pot E w := by
  unfold rb_pot
  refine Finset.card_lt_card ⟨fun t ht => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact rb_reach_trans ⟨1, Walk.single he⟩ ht
  · intro hsub
    apply hs
    refine ⟨⟨1, Walk.single he⟩, ?_⟩
    have hw : w ∈ Finset.univ.filter (fun t => Reach E w t) := by
      simp [rb_reach_refl]
    have := hsub hw
    simpa using this

/-- 势函数沿轨道单调不增。 -/
theorem rb_pot_orbit_antitone (hh : Hom A E h) (x : X) :
    Antitone fun n : ℤ => rb_pot E (h ((A.S ^ n) x)) := by
  intro m n hmn
  obtain ⟨k, hk⟩ := Int.le.dest hmn
  subst hk
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : rb_pot E (h ((A.S ^ (m + ((k + 1 : ℕ) : ℤ))) x))
        ≤ rb_pot E (h ((A.S ^ (m + (k : ℤ))) x)) := by
      have he := hh.2 ((A.S ^ (m + (k : ℤ))) x)
      rw [rb_succ_iter] at he
      have e : m + (k : ℤ) + 1 = m + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e] at he
      exact rb_pot_le_of_edge he
    exact le_trans hstep (by simpa using ih)

/-- 穿越偏移只有有限个：每次穿越势函数严格减、且有下界。 -/
theorem rb_entry_finite (hh : Hom A E h) (x : X) :
    {n : ℤ | rb_entry A E h ((A.S ^ n) x)}.Finite := by
  set ψ : ℤ → ℕ := fun n => rb_pot E (h ((A.S ^ n) x)) with hψ
  have hdrop : ∀ n, rb_entry A E h ((A.S ^ n) x) → ψ n < ψ (n - 1) := by
    intro n hn
    have hns : ¬ SccEq E (h ((A.S ^ (n - 1)) x)) (h ((A.S ^ n) x)) := by
      have := hn
      unfold rb_entry at this
      rwa [rb_iter_comp, show (-1 : ℤ) + n = n - 1 by ring] at this
    have he := hh.2 ((A.S ^ (n - 1)) x)
    rw [rb_succ_iter, show n - 1 + 1 = n by ring] at he
    exact rb_pot_lt_of_edge_not_scc he hns
  have hanti := rb_pot_orbit_antitone hh x
  have hinj : Set.InjOn (fun n => ψ (n - 1))
      {n : ℤ | rb_entry A E h ((A.S ^ n) x)} := by
    intro n₁ hn₁ n₂ hn₂ heq
    change ψ (n₁ - 1) = ψ (n₂ - 1) at heq
    simp only [Set.mem_ofPred_eq] at hn₁ hn₂
    rcases lt_trichotomy n₁ n₂ with hlt | he | hgt
    · exfalso
      have h1 : ψ (n₂ - 1) ≤ ψ n₁ := hanti (by omega)
      have h2 := hdrop n₁ hn₁
      omega
    · exact he
    · exfalso
      have h1 : ψ (n₁ - 1) ≤ ψ n₂ := hanti (by omega)
      have h2 := hdrop n₂ hn₂
      omega
  have hsub : (fun n => ψ (n - 1)) '' {n : ℤ | rb_entry A E h ((A.S ^ n) x)}
      ⊆ ↑(Finset.range (Fintype.card V + 1)) := by
    rintro _ ⟨n, -, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (rb_pot_le_card _)
  exact Set.Finite.of_finite_image
    (Set.Finite.subset (Finset.finite_toSet _) hsub) hinj

/-! ## 穿越存在性与代表元 -/

/-- 非恒定轨道必有穿越点。 -/
theorem rb_exists_entry_of_not_constOrb (hh : Hom A E h) {x : X}
    (hc : ¬ rb_constOrb A E h x) :
    ∃ n : ℤ, rb_entry A E h ((A.S ^ n) x) := by
  by_contra hcon
  push_neg at hcon
  apply hc
  have hstep : ∀ n : ℤ, SccEq E (h ((A.S ^ (n - 1)) x)) (h ((A.S ^ n) x)) := by
    intro n
    have := hcon n
    unfold rb_entry at this
    push_neg at this
    rwa [rb_iter_comp, show (-1 : ℤ) + n = n - 1 by ring] at this
  intro n
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · induction m with
    | zero => simpa using rb_scc_refl (h x)
    | succ m ih =>
      have hs := hstep ((m + 1 : ℕ) : ℤ)
      have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [e] at hs
      exact rb_scc_trans ih hs
  · induction m with
    | zero => simpa using rb_scc_refl (h x)
    | succ m ih =>
      have hs := hstep (-(m : ℤ))
      have e1 : (-(m : ℤ)) - 1 = -(((m + 1 : ℕ)) : ℤ) := by push_cast; ring
      rw [e1] at hs
      exact rb_scc_trans ih (rb_scc_symm hs)

/-- 恒定轨道无穿越点。 -/
theorem rb_not_entry_of_constOrb {x : X} (hc : rb_constOrb A E h x)
    (n : ℤ) : ¬ rb_entry A E h ((A.S ^ n) x) := by
  intro hn
  apply hn
  rw [rb_iter_comp, show (-1 : ℤ) + n = n - 1 by ring]
  exact rb_scc_trans (rb_scc_symm (hc (n - 1))) (hc n)

/-- 穿越轨道上 f 在穿越点中取得最小值。 -/
theorem rb_exists_min_entry (hh : Hom A E h) {x : X}
    (hc : ¬ rb_constOrb A E h x) :
    ∃ k : ℤ, rb_entry A E h ((A.S ^ k) x) ∧
      ∀ m : ℤ, rb_entry A E h ((A.S ^ m) x) →
        A.f ((A.S ^ k) x) ≤ A.f ((A.S ^ m) x) := by
  obtain ⟨n₀, hn₀⟩ := rb_exists_entry_of_not_constOrb hh hc
  set D := {n : ℤ | rb_entry A E h ((A.S ^ n) x)} with hD
  have hfin := rb_entry_finite hh x
  obtain ⟨k, hkD, hkmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun k => -A.f ((A.S ^ k) x))
    ⟨n₀, by rwa [Set.Finite.mem_toFinset]⟩
  rw [Set.Finite.mem_toFinset] at hkD
  refine ⟨k, hkD, fun m hm => ?_⟩
  have := hkmax m (by rwa [Set.Finite.mem_toFinset])
  linarith

/-- 代表元偏移：穿越轨道上 f 最小穿越点的偏移（恒定轨道取 0）。 -/
noncomputable def rb_kmin (hh : Hom A E h) (x : X) : ℤ :=
  if hc : ¬ rb_constOrb A E h x then
    Classical.choose (rb_exists_min_entry hh hc)
  else 0

theorem rb_kmin_spec (hh : Hom A E h) {x : X}
    (hc : ¬ rb_constOrb A E h x) :
    rb_entry A E h ((A.S ^ rb_kmin hh x) x) ∧
      ∀ m : ℤ, rb_entry A E h ((A.S ^ m) x) →
        A.f ((A.S ^ rb_kmin hh x) x) ≤ A.f ((A.S ^ m) x) := by
  unfold rb_kmin
  rw [dif_pos hc]
  exact Classical.choose_spec (rb_exists_min_entry hh hc)

/-- 最小穿越点唯一：f 单射 + 作用自由。 -/
theorem rb_min_entry_unique (hh : Hom A E h) {x : X} {k₁ k₂ : ℤ}
    (h₁ : rb_entry A E h ((A.S ^ k₁) x) ∧
      ∀ m : ℤ, rb_entry A E h ((A.S ^ m) x) →
        A.f ((A.S ^ k₁) x) ≤ A.f ((A.S ^ m) x))
    (h₂ : rb_entry A E h ((A.S ^ k₂) x) ∧
      ∀ m : ℤ, rb_entry A E h ((A.S ^ m) x) →
        A.f ((A.S ^ k₂) x) ≤ A.f ((A.S ^ m) x)) :
    k₁ = k₂ := by
  have hfeq : A.f ((A.S ^ k₁) x) = A.f ((A.S ^ k₂) x) :=
    le_antisymm (h₁.2 k₂ h₂.1) (h₂.2 k₁ h₁.1)
  have hpt : (A.S ^ k₁) x = (A.S ^ k₂) x := A.injective_f hfeq
  have h3 : (A.S ^ (k₁ - k₂)) x = x := by
    have := congrArg (fun y => (A.S ^ (-k₂)) y) hpt
    rw [rb_iter_comp, rb_iter_comp, show -k₂ + k₂ = 0 by ring,
      A.iter_zero, show -k₂ + k₁ = k₁ - k₂ by ring] at this
    exact this
  by_contra hne
  exact A.free (k₁ - k₂) (sub_ne_zero.mpr hne) x h3

/-! ## SCC 代表元与相位坐标拼接 -/

/-- 每 SCC 取定代表元：用 Fintype.equivFin 的序号在类内取最小者。 -/
theorem rb_exists_rep :
    ∃ rep : V → V, (∀ w, SccEq E w (rep w)) ∧
      ∀ w u, SccEq E w u → rep w = rep u := by
  classical
  set key : V → ℕ := fun w => (Fintype.equivFin V w).val with hkey
  have hkeyinj : Function.Injective key := by
    intro a b hab
    apply Fintype.equivFin V |>.injective
    exact Fin.ext hab
  have hex : ∀ w, ∃ r, SccEq E w r ∧
      ∀ u, SccEq E w u → key r ≤ key u := by
    intro w
    obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun u => SccEq E w u))
      (fun u => -(key u : ℤ))
      ⟨w, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact rb_scc_refl w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r, hr, fun u hu => ?_⟩
    have := hrmax u (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hu)
    omega
  choose rep hrep_scc hrep_min using hex
  refine ⟨rep, hrep_scc, fun w u hwu => ?_⟩
  apply hkeyinj
  apply le_antisymm
  · exact hrep_min w (rep u) (rb_scc_trans hwu (hrep_scc u))
  · exact hrep_min u (rep w) (rb_scc_trans (rb_scc_symm hwu) (hrep_scc w))

/-- SCC 代表元（选择公理取定）。 -/
noncomputable def rb_rep (E : V → V → Prop) : V → V :=
  Classical.choose (rb_exists_rep (E := E))

theorem rb_rep_scc (w : V) : SccEq E w (rb_rep E w) :=
  (Classical.choose_spec (rb_exists_rep (E := E))).1 w

theorem rb_rep_eq_of_scc {w u : V} (hs : SccEq E w u) :
    rb_rep E w = rb_rep E u :=
  (Classical.choose_spec (rb_exists_rep (E := E))).2 w u hs

/-- 以 v 为锚的圈分解坐标（v 非圈上时取 0）。 -/
noncomputable def rb_phaseCoord (E : V → V → Prop) (v : V) :
    V → ZMod (periodAt E v) :=
  if hc : Cyclic E v then Classical.choose (exists_phase_coord hc) else 0

theorem rb_phaseCoord_edge {v w u : V} (hc : Cyclic E v)
    (hw : SccEq E v w) (hu : SccEq E v u) (he : E w u) :
    rb_phaseCoord E v u = rb_phaseCoord E v w + 1 := by
  unfold rb_phaseCoord
  rw [dif_pos hc]
  exact Classical.choose_spec (exists_phase_coord hc) w u hw hu he

/-- 以 v 为锚、值在 ZMod p 中的圈分解坐标（周期不符时取 0）。
把 castHom 放在这一层，使 rb_phi 中换代表元时类型不依赖代表元。 -/
noncomputable def rb_phaseCoordP (E : V → V → Prop) (p : ℕ) (v : V) :
    V → ZMod p :=
  if hper : periodAt E v = p then
    ZMod.castHom (dvd_of_eq hper.symm) (ZMod p) ∘ rb_phaseCoord E v
  else 0

theorem rb_phaseCoordP_edge {v w u : V} {p : ℕ} (hc : Cyclic E v)
    (hper : periodAt E v = p) (hw : SccEq E v w) (hu : SccEq E v u)
    (he : E w u) :
    rb_phaseCoordP E p v u = rb_phaseCoordP E p v w + 1 := by
  unfold rb_phaseCoordP
  rw [dif_pos hper]
  simp only [Function.comp_apply, rb_phaseCoord_edge hc hw hu he,
    map_add, map_one]

/-- 周期 p 的全局相位函数：取 w 所在 SCC 代表元锚定的坐标。 -/
noncomputable def rb_phi (E : V → V → Prop) (p : ℕ) (w : V) : ZMod p :=
  rb_phaseCoordP E p (rb_rep E w) w

/-- 同 SCC、周期 p 的边上 rb_phi 增 1。 -/
theorem rb_phi_edge {w u : V} {p : ℕ} (hs : SccEq E w u)
    (hc : Cyclic E w) (hp : periodAt E w = p) (he : E w u) :
    rb_phi E p u = rb_phi E p w + 1 := by
  have hrep : rb_rep E w = rb_rep E u := rb_rep_eq_of_scc hs
  have hvw : SccEq E (rb_rep E w) w := rb_scc_symm (rb_rep_scc w)
  have hvu : SccEq E (rb_rep E w) u := rb_scc_trans hvw hs
  have hcv : Cyclic E (rb_rep E w) := cyclic_of_scc (rb_rep_scc w) hc
  have hper : periodAt E (rb_rep E w) = p := by
    rw [periodAt_eq_of_scc hvw hcv, hp]
  unfold rb_phi
  rw [← hrep]
  exact rb_phaseCoordP_edge hcv hper hvw hvu he

/-! ## 分片与相位函数 -/

/-- 周期 p 的片：恒定且周期为 p 的轨道；穿越轨道全部并入 p₀ 片。 -/
def rb_piece (A : Action X) (E : V → V → Prop) (h : X → V)
    (p₀ p : ℕ) : Set X :=
  {x | rb_constOrb A E h x ∧ periodAt E (h x) = p} ∪
    (if p = p₀ then {x | ¬ rb_constOrb A E h x} else ∅)

/-- 周期 p 的相位函数：恒定片内用圈分解坐标，穿越部分用
代表元偏移的负数，其余取 0。 -/
noncomputable def rb_phase (hh : Hom A E h) (p₀ p : ℕ) (x : X) : ZMod p :=
  if rb_constOrb A E h x ∧ periodAt E (h x) = p then
    rb_phi E p (h x)
  else if ¬ rb_constOrb A E h x ∧ p = p₀ then
    ((-(rb_kmin hh x) : ℤ) : ZMod p)
  else 0

theorem rb_mem_piece {p₀ p : ℕ} {x : X} :
    x ∈ rb_piece A E h p₀ p ↔
      (rb_constOrb A E h x ∧ periodAt E (h x) = p) ∨
        (¬ rb_constOrb A E h x ∧ p = p₀) := by
  unfold rb_piece
  by_cases hp : p = p₀ <;> simp [hp]

theorem rb_piece_measurable (hh : Hom A E h) (p₀ p : ℕ) :
    MeasurableSet (rb_piece A E h p₀ p) := by
  unfold rb_piece
  refine MeasurableSet.union ?_ ?_
  · have heq : {x | rb_constOrb A E h x ∧ periodAt E (h x) = p} =
        {x | rb_constOrb A E h x} ∩ {x | periodAt E (h x) = p} := rfl
    rw [heq]
    exact (rb_measurableSet_constOrb hh).inter
      (rb_measurableSet_h hh (fun v => periodAt E v = p))
  · split
    · exact (rb_measurableSet_constOrb hh).compl
    · exact MeasurableSet.empty

theorem rb_piece_invariant (hh : Hom A E h) (p₀ p : ℕ) :
    A.Invariant (rb_piece A E h p₀ p) := by
  intro x
  rw [rb_mem_piece, rb_mem_piece]
  have hconst : rb_constOrb A E h (A.S x) ↔ rb_constOrb A E h x :=
    rb_constOrb_succ hh x
  constructor
  · rintro (⟨hc, hp⟩ | ⟨ht, hp⟩)
    · exact Or.inl ⟨hconst.mpr hc,
        by rw [rb_period_succ_of_constOrb hh hc, hp]⟩
    · exact Or.inr ⟨fun h => ht (hconst.mp h), hp⟩
  · rintro (⟨hc, hp⟩ | ⟨ht, hp⟩)
    · have hc' : rb_constOrb A E h x := hconst.mp hc
      exact Or.inl ⟨hc', by rw [← rb_period_succ_of_constOrb hh hc', hp]⟩
    · exact Or.inr ⟨fun h => ht (hconst.mpr h), hp⟩

/-- 代表元偏移在 S 下减 1。 -/
theorem rb_kmin_succ (hh : Hom A E h) {x : X}
    (hc : ¬ rb_constOrb A E h x) :
    rb_kmin hh (A.S x) = rb_kmin hh x - 1 := by
  have hSx : ¬ rb_constOrb A E h (A.S x) :=
    fun h => hc ((rb_constOrb_succ hh x).mp h)
  have key : ∀ m : ℤ, (A.S ^ m) (A.S x) = (A.S ^ (m + 1)) x := by
    intro m; rw [← A.iter_one, rb_iter_comp]
  have specx := rb_kmin_spec hh hc
  refine rb_min_entry_unique hh (rb_kmin_spec hh hSx) ⟨?_, ?_⟩
  · rw [key, show rb_kmin hh x - 1 + 1 = rb_kmin hh x by ring]
    exact specx.1
  · intro m hm
    rw [key] at hm
    rw [key, show rb_kmin hh x - 1 + 1 = rb_kmin hh x by ring, key]
    exact specx.2 (m + 1) hm

/-- 相位函数在片上满足 a(Sx) = a(x) + 1。 -/
theorem rb_phase_succ (hh : Hom A E h) (p₀ p : ℕ) {x : X}
    (hx : x ∈ rb_piece A E h p₀ p) :
    rb_phase hh p₀ p (A.S x) = rb_phase hh p₀ p x + 1 := by
  rcases rb_mem_piece.mp hx with ⟨hc, hp⟩ | ⟨ht, hp⟩
  · have hcS : rb_constOrb A E h (A.S x) := (rb_constOrb_succ hh x).mpr hc
    have hpS : periodAt E (h (A.S x)) = p := by
      rw [rb_period_succ_of_constOrb hh hc, hp]
    unfold rb_phase
    rw [if_pos ⟨hcS, hpS⟩, if_pos ⟨hc, hp⟩]
    have hs : SccEq E (h x) (h (A.S x)) := by
      have := hc 1; rwa [A.iter_one] at this
    exact rb_phi_edge hs (rb_cyclic_of_constOrb hh hc) hp (hh.2 x)
  · subst hp
    have hSx : ¬ rb_constOrb A E h (A.S x) :=
      fun h => ht ((rb_constOrb_succ hh x).mp h)
    unfold rb_phase
    rw [if_neg (fun hcon => hSx hcon.1), if_pos ⟨hSx, rfl⟩,
      if_neg (fun hcon => ht hcon.1), if_pos ⟨ht, rfl⟩,
      rb_kmin_succ hh ht]
    push_cast
    ring

/-- 相位函数纤维可测：分恒定/穿越/其余三部分，穿越部分是
「最小穿越点偏移 ≡ r」的可数并交表达式。 -/
theorem rb_phase_fiber_measurable (hh : Hom A E h) (p₀ p : ℕ)
    (r : ZMod p) :
    MeasurableSet ((rb_phase hh p₀ p) ⁻¹' {r}) := by
  have hconst : MeasurableSet {x | rb_constOrb A E h x} :=
    rb_measurableSet_constOrb hh
  have hC : MeasurableSet
      {x | (rb_constOrb A E h x ∧ periodAt E (h x) = p) ∧
        rb_phi E p (h x) = r} :=
    (hconst.inter (rb_measurableSet_h hh (fun v => periodAt E v = p))).inter
      (rb_measurableSet_h hh (fun v => rb_phi E p v = r))
  have hT : MeasurableSet
      {x | ¬ rb_constOrb A E h x ∧ p = p₀ ∧
        ((-(rb_kmin hh x) : ℤ) : ZMod p) = r} := by
    by_cases hp : p = p₀
    · have heq : {x | ¬ rb_constOrb A E h x ∧ p = p₀ ∧
            ((-(rb_kmin hh x) : ℤ) : ZMod p) = r} =
          {x | ¬ rb_constOrb A E h x} ∩
            ⋃ k : ℤ, (if ((-(k) : ℤ) : ZMod p) = r then
              {x | rb_entry A E h ((A.S ^ k) x)} ∩
                ⋂ m : ℤ, ({x | rb_entry A E h ((A.S ^ m) x)})ᶜ ∪
                  {x | A.f ((A.S ^ k) x) ≤ A.f ((A.S ^ m) x)}
              else ∅) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨hnc, -, hk⟩
          refine ⟨hnc, rb_kmin hh x, ?_⟩
          rw [if_pos hk]
          refine ⟨(rb_kmin_spec hh hnc).1, ?_⟩
          rw [Set.mem_iInter]
          intro m
          by_cases hm : rb_entry A E h ((A.S ^ m) x)
          · exact Or.inr ((rb_kmin_spec hh hnc).2 m hm)
          · exact Or.inl hm
        · rintro ⟨hnc, k, hk⟩
          by_cases hkr : ((-(k) : ℤ) : ZMod p) = r
          · rw [if_pos hkr] at hk
            obtain ⟨hentry, hmin⟩ := hk
            have hmin' : ∀ m : ℤ, rb_entry A E h ((A.S ^ m) x) →
                A.f ((A.S ^ k) x) ≤ A.f ((A.S ^ m) x) := by
              intro m hm
              have hmem := Set.mem_iInter.mp hmin m
              rcases hmem with hcompl | hineq
              · exact absurd hm hcompl
              · exact hineq
            have hkeq : k = rb_kmin hh x :=
              rb_min_entry_unique hh ⟨hentry, hmin'⟩ (rb_kmin_spec hh hnc)
            exact ⟨hnc, hp, by rwa [hkeq] at hkr⟩
          · rw [if_neg hkr] at hk
            exact absurd hk (by simp)
      rw [heq]
      refine hconst.compl.inter (MeasurableSet.iUnion fun k => ?_)
      split_ifs
      · refine (rb_measurableSet_entry_iter hh k).inter
          (MeasurableSet.iInter fun m => ?_)
        exact (rb_measurableSet_entry_iter hh m).compl.union
          (measurableSet_le
            (A.measurable_f.comp (A.measurable_iter k))
            (A.measurable_f.comp (A.measurable_iter m)))
      · exact MeasurableSet.empty
    · have heq : {x | ¬ rb_constOrb A E h x ∧ p = p₀ ∧
          ((-(rb_kmin hh x) : ℤ) : ZMod p) = r} = ∅ := by
        ext x
        simp [hp]
      rw [heq]
      exact MeasurableSet.empty
  have hR : MeasurableSet
      {x | (¬ (rb_constOrb A E h x ∧ periodAt E (h x) = p) ∧
        ¬ (¬ rb_constOrb A E h x ∧ p = p₀)) ∧ r = 0} := by
    have heqR : {x | (¬ (rb_constOrb A E h x ∧ periodAt E (h x) = p) ∧
          ¬ (¬ rb_constOrb A E h x ∧ p = p₀)) ∧ r = 0} =
        ({x | rb_constOrb A E h x} ∩ {x | periodAt E (h x) = p})ᶜ ∩
          {x | ¬ (¬ rb_constOrb A E h x ∧ p = p₀)} ∩ {x : X | r = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    rw [heqR]
    refine ((hconst.inter
      (rb_measurableSet_h hh (fun v => periodAt E v = p))).compl.inter ?_).inter ?_
    · by_cases hp : p = p₀
      · have heq : {x | ¬ (¬ rb_constOrb A E h x ∧ p = p₀)} =
            {x | rb_constOrb A E h x} := by
          ext x; simp [hp]
        rw [heq]; exact hconst
      · have heq : {x | ¬ (¬ rb_constOrb A E h x ∧ p = p₀)} = Set.univ := by
          ext x; simp [hp]
        rw [heq]; exact MeasurableSet.univ
    · by_cases hr : r = 0
      · have heq : {x : X | r = 0} = Set.univ := by simp [hr]
        rw [heq]; exact MeasurableSet.univ
      · have heq : {x : X | r = 0} = ∅ := by
          ext x; simp [hr]
        rw [heq]; exact MeasurableSet.empty
  have heq : (rb_phase hh p₀ p) ⁻¹' {r} =
      {x | (rb_constOrb A E h x ∧ periodAt E (h x) = p) ∧
        rb_phi E p (h x) = r} ∪
      {x | ¬ rb_constOrb A E h x ∧ p = p₀ ∧
        ((-(rb_kmin hh x) : ℤ) : ZMod p) = r} ∪
      {x | (¬ (rb_constOrb A E h x ∧ periodAt E (h x) = p) ∧
        ¬ (¬ rb_constOrb A E h x ∧ p = p₀)) ∧ r = 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    unfold rb_phase
    split_ifs with h₁ h₂ <;> tauto
  rw [heq]
  exact (hC.union hT).union hR

/-! ## 组装 -/

/-- 周期集非空：任一轨道行程必重复顶点，给出圈上顶点。 -/
theorem rb_periods_nonempty [Nonempty X] (hh : Hom A E h) :
    ∃ p, p ∈ periods E := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card V + 1) => h ((A.S ^ (i.val : ℤ)) x₀))
    (by simp)
  wlog hlt : i.val < j.val generalizing i j with H
  · exact H j i (Ne.symm hij) hfeq.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun hle => hij (Fin.ext hle.symm)))
  have hw := rb_walk_orbit hh x₀ (i.val : ℤ) (j.val - i.val)
  have e : (i.val : ℤ) + ((j.val - i.val : ℕ) : ℤ) = (j.val : ℤ) := by
    rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
  rw [e, ← hfeq] at hw
  exact ⟨periodAt E (h ((A.S ^ (i.val : ℤ)) x₀)), by
    unfold periods
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨j.val - i.val, by omega, hw⟩⟩, rfl⟩⟩

/-- §2 必要性：同态存在 ⇒ 按周期分划。 -/
theorem rb_necessity {X V : Type*} [MeasurableSpace X] [Fintype V]
    [DecidableEq V] [Nonempty X]
    (A : Action X) (E : V → V → Prop) (h : X → V) (hh : Hom A E h) :
    PeriodPartition A E := by
  obtain ⟨p₀, hp₀⟩ := rb_periods_nonempty (A := A) (E := E) (h := h) hh
  refine ⟨rb_piece A E h p₀, fun p _ => ⟨rb_piece_invariant hh p₀ p,
    rb_piece_measurable hh p₀ p, rb_phase hh p₀ p,
    rb_phase_fiber_measurable hh p₀ p, fun x hx => rb_phase_succ hh p₀ p hx⟩, ?_, ?_⟩
  · intro p q _ _ hpq
    rw [Set.disjoint_left]
    intro x hx hy
    rw [rb_mem_piece] at hx hy
    rcases hx with ⟨hc, hp⟩ | ⟨ht, hp⟩ <;> rcases hy with ⟨hc', hq⟩ | ⟨ht', hq⟩
    · exact hpq (by rw [← hp, hq])
    · exact ht' hc
    · exact ht hc'
    · exact hpq (by rw [hp, hq])
  · intro x
    by_cases hc : rb_constOrb A E h x
    · exact ⟨periodAt E (h x), rb_period_mem_of_constOrb hh hc,
        rb_mem_piece.mpr (Or.inl ⟨hc, rfl⟩)⟩
    · exact ⟨p₀, hp₀, rb_mem_piece.mpr (Or.inr ⟨hc, rfl⟩)⟩

end Rb
