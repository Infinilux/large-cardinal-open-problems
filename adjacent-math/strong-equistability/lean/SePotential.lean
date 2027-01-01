/-
强等稳定代入反例（原文 §2）之三：势函数关键引理与 G 的强等稳定。
接口假设（另一路 worker 在显式图上证明，此处只作假设传入）：
hcut：连通二部真子集 U 割边数 ≤3 则 U 为单点；
hzero：边和为 0/1 且 1 边至多 3 条的势函数必有零点。
-/
import SeLineComplement
import SeCubicTreeCut
import Mathlib.LinearAlgebra.Dual.Lemmas

open Finset SimpleGraph

namespace Se

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
  [DecidableRel H.Adj]

/-- 在诱导子图 {v | P v} 中从 a 可达的顶点集，其诱导子图连通。 -/
theorem se_induce_reachable_connected {P : V → Prop} {a : V} (ha : P a) :
    (H.induce {v | ∃ h : P v, (H.induce {v | P v}).Reachable ⟨a, ha⟩ ⟨v, h⟩}).Connected := by
  classical
  set U : Set V := {v | ∃ h : P v, (H.induce {v | P v}).Reachable ⟨a, ha⟩ ⟨v, h⟩} with hU
  have haU : a ∈ U := ⟨ha, Reachable.refl _⟩
  -- 诱导子图 {v | P v} 中的路可搬到诱导子图 U 中（路上顶点都从 a 可达）。
  have hwalk : ∀ {x b : {v // P v}}, (H.induce {v | P v}).Walk x b → x.1 ∈ U →
      ∃ hx hb, (H.induce U).Reachable ⟨x.1, hx⟩ ⟨b.1, hb⟩ := by
    intro x b p
    induction p with
    | nil => intro hxx; exact ⟨hxx, hxx, Reachable.refl _⟩
    | @cons x c b hadj p ih =>
      intro hx
      have hx' := hx
      obtain ⟨hPx, hreach⟩ := hx
      have hcU : c.1 ∈ U :=
        ⟨c.2, hreach.trans ⟨Walk.cons hadj Walk.nil⟩⟩
      obtain ⟨hc, hb, hreach'⟩ := ih hcU
      exact ⟨hx', hb, ⟨Walk.cons (show (H.induce U).Adj ⟨x.1, hx'⟩ ⟨c.1, hc⟩ from hadj)
        hreach'.some⟩⟩
  haveI : Nonempty U := ⟨⟨a, haU⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨hPx, hreachx⟩ := x.2
  obtain ⟨hPy, hreachy⟩ := y.2
  obtain ⟨hx1, hx2, h1⟩ := hwalk hreachx.some haU
  obtain ⟨hy1, hy2, h2⟩ := hwalk hreachy.some haU
  have e1 : (⟨x.1, hx2⟩ : U) = x := Subtype.ext rfl
  have e2 : (⟨y.1, hy2⟩ : U) = y := Subtype.ext rfl
  have e3 : (⟨a, hx1⟩ : U) = ⟨a, hy1⟩ := Subtype.ext rfl
  rw [e1] at h1
  rw [e2, ← e3] at h2
  exact h1.symm.trans h2

/-- 边的一端与另一端相邻。 -/
theorem se_adj_other {e : SeEdge H} {v : V} (hv : v ∈ e.1) :
    H.Adj v (Sym2.Mem.other hv) := by
  obtain ⟨x, y, hadj, heq⟩ := se_edge_exists (e := e)
  have hmem : Sym2.Mem.other hv ∈ s(x, y) := heq ▸ Sym2.other_mem hv
  have hv' : v ∈ s(x, y) := heq ▸ hv
  rw [Sym2.mem_iff] at hmem hv'
  have hne : Sym2.Mem.other hv ≠ v :=
    Sym2.other_ne (by rw [heq, Sym2.mk_isDiag_iff]; exact hadj.ne) hv
  rcases hv' with rfl | rfl <;> rcases hmem with h | h
  · exact absurd h hne
  · rw [h]; exact hadj
  · rw [h]; exact hadj.symm
  · exact absurd h hne

/-- 原文 §2 关键引理：非空边集 S，|S| ≤ 3，指示向量在关联矩阵行空间中
（即存在势函数 φ 使每边 φu+φv = 1_S），则 S 是完整星。 -/
theorem se_potential_star (hcubic : ∀ v, H.degree v = 3) (hconn : H.Connected)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (H.induce (U : Set V)).Connected →
      (∃ col : V → Bool, ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v) →
      StrongEquistability.cutCount H U ≤ 3 → ∃ a, U = {a})
    (hzero : ∀ φ : V → ℝ, ∀ S : Finset (Sym2 V), #S ≤ 3 →
      (∀ u v, H.Adj u v → φ u + φ v = if s(u, v) ∈ S then 1 else 0) →
      ∃ z, φ z = 0)
    {S : Finset (Sym2 V)} (hSne : S.Nonempty) (hScard : #S ≤ 3)
    (hSsub : S ⊆ H.edgeFinset) {φ : V → ℝ}
    (hφ : ∀ u v, H.Adj u v → φ u + φ v = if s(u, v) ∈ S then 1 else 0) :
    ∃ a, S = (SeStar H a).image Subtype.val := by
  classical
  obtain ⟨z, hz⟩ := hzero φ S hScard hφ
  -- 边和为整数、H 连通、φ z = 0，故 φ 处处整数。
  have hint : ∀ v, ∃ k : ℤ, φ v = k := by
    have key : ∀ {u v : V}, H.Walk u v → (∃ k : ℤ, φ u = k) → ∃ k : ℤ, φ v = k := by
      intro u v p
      induction p with
      | nil => exact id
      | @cons a b c hadj p ih =>
        rintro ⟨k, hk⟩
        apply ih
        refine ⟨(if s(a, b) ∈ S then 1 else 0) - k, ?_⟩
        have hsum := hφ a b hadj
        split_ifs <;> simp_all <;> linarith
    intro v
    exact key (hconn z v).some ⟨0, by simp [hz]⟩
  -- S 非空给出正势顶点 p₀。
  obtain ⟨e, heS⟩ := hSne
  obtain ⟨p₀, hp₀⟩ : ∃ p, 0 < φ p := by
    obtain ⟨x, y, hadj, heq⟩ := se_edge_exists (e := ⟨e, hSsub heS⟩)
    have hsum := hφ x y hadj
    rw [if_pos (heq ▸ heS)] at hsum
    by_cases hx : 0 < φ x
    · exact ⟨x, hx⟩
    · exact ⟨y, by linarith⟩
  -- U：在 {φ ≠ 0} 诱导子图中从 p₀ 可达的顶点集。
  set U : Finset V := Finset.univ.filter (fun v =>
    ∃ h : φ v ≠ 0, (H.induce {v | φ v ≠ 0}).Reachable ⟨p₀, ne_of_gt hp₀⟩ ⟨v, h⟩) with hUdef
  have hUmem : ∀ v, v ∈ U ↔ ∃ h : φ v ≠ 0,
      (H.induce {v | φ v ≠ 0}).Reachable ⟨p₀, ne_of_gt hp₀⟩ ⟨v, h⟩ := by
    intro v; simp [hUdef]
  have hp₀U : p₀ ∈ U := (hUmem p₀).mpr ⟨ne_of_gt hp₀, Reachable.refl _⟩
  have hUne : ∀ v ∈ U, φ v ≠ 0 := fun v hv => ((hUmem v).mp hv).choose
  -- U 中顶点的势绝对值至少 1。
  have hUge : ∀ v ∈ U, 1 ≤ φ v ∨ φ v ≤ -1 := by
    intro v hv
    obtain ⟨k, hk⟩ := hint v
    have hk0 : k ≠ 0 := by
      intro h; apply hUne v hv; rw [hk, h]; simp
    rcases lt_or_gt_of_ne hk0 with h | h
    · right; rw [hk]; exact_mod_cast (by omega : k ≤ -1)
    · left; rw [hk]; exact_mod_cast (by omega : 1 ≤ k)
  -- U 的边界边都在 S 中：边界邻居势为 0，U 中端点势为非零整数，
  -- 边和只能是 1。
  have hboundary : ∀ u ∈ U, ∀ w ∈ H.neighborFinset u \ U, s(u, w) ∈ S ∧ φ w = 0 := by
    intro u hu w hw
    rw [Finset.mem_sdiff, mem_neighborFinset] at hw
    obtain ⟨hadj, hwU⟩ := hw
    have hw0 : φ w = 0 := by
      by_contra hwne
      apply hwU
      rw [hUmem]
      obtain ⟨hu0, hreach⟩ := (hUmem u).mp hu
      exact ⟨hwne, hreach.trans ⟨Walk.cons
          (show (H.induce {v | φ v ≠ 0}).Adj ⟨u, hu0⟩ ⟨w, hwne⟩ from hadj) Walk.nil⟩⟩
    have hsum := hφ u w hadj
    rw [hw0, add_zero] at hsum
    refine ⟨?_, hw0⟩
    by_contra hnotS
    rw [if_neg hnotS] at hsum
    exact hUne u hu hsum
  -- cutCount U ≤ |S| ≤ 3：边界边单射地映入 S
  -- （U 中端点势非零、外部端点势为零，故边决定两端点）。
  have hcutle : StrongEquistability.cutCount H U ≤ 3 := by
    have hle : StrongEquistability.cutCount H U ≤ #S := by
      rw [StrongEquistability.cutCount, ← Finset.card_sigma]
      apply Finset.card_le_card_of_injOn (fun p => s(p.1, p.2))
      · rintro ⟨u, w⟩ hp
        rw [Finset.mem_coe, Finset.mem_sigma] at hp
        exact (hboundary u hp.1 w hp.2).1
      · rintro ⟨u, w⟩ hp ⟨u', w'⟩ hp' heq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp hp'
        dsimp only at hp hp' heq
        have hw0 : φ w = 0 := (hboundary u hp.1 w hp.2).2
        have hw'0 : φ w' = 0 := (hboundary u' hp'.1 w' hp'.2).2
        have huu : u = u' := by
          have hmem : u ∈ s(u', w') := heq ▸ Sym2.mem_mk_left u w
          rw [Sym2.mem_iff] at hmem
          rcases hmem with h | h
          · exact h
          · exact absurd (h ▸ hw'0) (hUne u hp.1)
        have hww : w = w' := by
          have hmem : w ∈ s(u', w') := heq ▸ Sym2.mem_mk_right u w
          rw [Sym2.mem_iff] at hmem
          rcases hmem with h | h
          · have hadj : H.Adj u w := by
              have h2 := hp.2
              rw [Finset.mem_sdiff, mem_neighborFinset] at h2
              exact h2.1
            exact absurd (huu ▸ h.symm) hadj.ne
          · exact h
        simp [huu, hww]
    omega
  -- 应用 hcut 接口：U 为单点。
  obtain ⟨a, haU⟩ := hcut U ⟨p₀, hp₀U⟩
    (fun h => by
      have hzU : z ∈ U := h ▸ Finset.mem_univ z
      exact hUne z hzU hz)
    (by
      have h := se_induce_reachable_connected (H := H) (P := fun v => φ v ≠ 0)
        (a := p₀) (ne_of_gt hp₀)
      have hset : (U : Set V) = {v | ∃ h : φ v ≠ 0,
          (H.induce {v | φ v ≠ 0}).Reachable ⟨p₀, ne_of_gt hp₀⟩ ⟨v, h⟩} := by
        ext v; simp [hUmem v]
      rwa [hset])
    ⟨fun v => decide (0 < φ v), by
      intro u hu v hv hadj
      have hsum := hφ u v hadj
      have hsum' : φ u + φ v = 0 ∨ φ u + φ v = 1 := by
        split_ifs at hsum <;> [exact Or.inr hsum; exact Or.inl hsum]
      rcases hUge u hu with hu1 | hu1 <;> rcases hUge v hv with hv1 | hv1
      · exfalso; rcases hsum' with h | h <;> linarith
      · simp [show 0 < φ u by linarith, show ¬ (0 < φ v) by linarith]
      · simp [show ¬ (0 < φ u) by linarith, show 0 < φ v by linarith]
      · exfalso; rcases hsum' with h | h <;> linarith⟩
    hcutle
  have hap₀ : a = p₀ := by
    have hmem : p₀ ∈ ({a} : Finset V) := haU ▸ hp₀U
    have : p₀ = a := by simpa using hmem
    exact this.symm
  have haU' : U = {p₀} := hap₀ ▸ haU
  -- p₀ 的星含于 S，两边基数都是 3，故相等。
  refine ⟨p₀, ?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ (by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, se_star_card hcubic p₀]
    exact hScard)
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨f, hfstar, rfl⟩ := he
  have hp₀f : p₀ ∈ f.1 := se_mem_star.mp hfstar
  set w := Sym2.Mem.other hp₀f with hwdef
  have hadj : H.Adj p₀ w := se_adj_other hp₀f
  have hwU : w ∉ U := by
    intro hw
    rw [haU'] at hw
    simp only [Finset.mem_singleton] at hw
    exact hadj.ne hw.symm
  have hwmem : w ∈ H.neighborFinset p₀ \ U := by
    rw [Finset.mem_sdiff, mem_neighborFinset]
    exact ⟨hadj, hwU⟩
  have hS' := (hboundary p₀ hp₀U w hwmem).1
  rwa [Sym2.other_spec hp₀f] at hS'


/-- 无符号关联映射 A：顶点势函数 ↦ 边和（对边端点集求和）。 -/
def seIncidence (H : SimpleGraph V) [DecidableRel H.Adj] :
    (V → ℝ) →ₗ[ℝ] (SeEdge H → ℝ) where
  toFun φ e := ∑ w ∈ e.1.toFinset, φ w
  map_add' φ ψ := by
    funext e
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext e
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]

/-- 关联映射在边 s(u,v) 处的值就是 φu+φv。 -/
theorem se_incidence_apply_adj {φ : V → ℝ} {u v : V} (hadj : H.Adj u v)
    (h : s(u, v) ∈ H.edgeFinset) :
    seIncidence H φ ⟨s(u, v), h⟩ = φ u + φ v := by
  show ∑ w ∈ s(u, v).toFinset, φ w = φ u + φ v
  rw [Sym2.toFinset_mk_eq, Finset.sum_pair hadj.ne]

/-- A 作用于顶点 v 的单位向量得到星 v 的指示向量。 -/
theorem se_incidence_single (v : V) :
    seIncidence H (Pi.single v 1) = fun e => if e ∈ SeStar H v then 1 else 0 := by
  funext e
  show ∑ w ∈ e.1.toFinset, Pi.single v (1 : ℝ) w = _
  simp [Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Sym2.mem_toFinset]

/-- 原文 §2 主结论：G 强等稳定（在 hcut、hzero 接口假设下）。 -/
theorem se_strongly (hcubic : ∀ v, H.degree v = 3)
    (htri : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj a c → False)
    (hconn : H.Connected)
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (H.induce (U : Set V)).Connected →
      (∃ col : V → Bool, ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → col u ≠ col v) →
      StrongEquistability.cutCount H U ≤ 3 → ∃ a, U = {a})
    (hzero : ∀ φ : V → ℝ, ∀ S : Finset (Sym2 V), #S ≤ 3 →
      (∀ u v, H.Adj u v → φ u + φ v = if s(u, v) ∈ S then 1 else 0) →
      ∃ z, φ z = 0) :
    SeStronglyEquistable (SeG H) := by
  classical
  intro S hSne hSmax γ hγ
  by_cases hcard : 4 ≤ #S
  · -- |S| ≥ 4：均匀权重给出 ≥ 4/3 > γ。
    refine ⟨fun _ => 1 / 3, (se_uniform_normal hcubic htri hconn).1, ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    intro h
    have hS4 : (4 : ℝ) ≤ #S := by exact_mod_cast hcard
    linarith
  · -- |S| ≤ 3 且 S 非星：指示向量不在行空间，取核中向量扰动均匀权重。
    have hScard : #S ≤ 3 := by omega
    set b : SeEdge H → ℝ := fun e => if e ∈ S then 1 else 0 with hbdef
    have hb : b ∉ LinearMap.range (seIncidence H) := by
      rintro ⟨φ, hφb⟩
      obtain ⟨a, ha⟩ := se_potential_star hcubic hconn hcut hzero
        (S := S.image Subtype.val)
        (by obtain ⟨e, he⟩ := hSne; exact ⟨e.1, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩)
        (le_trans (Finset.card_image_le) hScard)
        (by
          intro e he
          rw [Finset.mem_image] at he
          obtain ⟨f, -, rfl⟩ := he
          exact f.2)
        (φ := φ) (by
          intro u v hadj
          have h1 := congrFun hφb ⟨s(u, v), se_mem_edgeFinset_of_adj hadj⟩
          rw [se_incidence_apply_adj hadj] at h1
          by_cases hmem : (⟨s(u, v), se_mem_edgeFinset_of_adj hadj⟩ : SeEdge H) ∈ S
          · have hmem' : s(u, v) ∈ S.image Subtype.val :=
              Finset.mem_image.mpr ⟨⟨s(u, v), se_mem_edgeFinset_of_adj hadj⟩, hmem, rfl⟩
            rw [if_pos hmem']
            rw [hbdef] at h1
            simpa [hmem] using h1
          · rw [if_neg (by
              rw [Finset.mem_image]
              rintro ⟨e, heS, heq⟩
              have he : e = ⟨s(u, v), se_mem_edgeFinset_of_adj hadj⟩ := Subtype.ext heq
              exact hmem (he ▸ heS))]
            rw [hbdef] at h1
            simpa [hmem] using h1)
      apply hSmax
      have hSeq : S = SeStar H a := by
        ext e
        constructor
        · intro he
          have : e.1 ∈ (SeStar H a).image Subtype.val := by
            rw [← ha]
            exact Finset.mem_image.mpr ⟨e, he, rfl⟩
          rw [Finset.mem_image] at this
          obtain ⟨f, hf, hfe⟩ := this
          exact Subtype.ext hfe ▸ hf
        · intro he
          have : e.1 ∈ S.image Subtype.val := by
            rw [ha]
            exact Finset.mem_image.mpr ⟨e, he, rfl⟩
          rw [Finset.mem_image] at this
          obtain ⟨f, hf, hfe⟩ := this
          exact Subtype.ext hfe ▸ hf
      rw [hSeq]
      exact se_star_maximal hcubic a
    -- 线性代数：对偶泛函在行空间上为零、在 b 上非零。
    obtain ⟨f, hfb, hfA⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
    have hfzero : ∀ φ : V → ℝ, f (seIncidence H φ) = 0 := by
      intro φ
      have hmem : f (seIncidence H φ) ∈ (LinearMap.range (seIncidence H)).map f :=
        ⟨seIncidence H φ, ⟨φ, rfl⟩, rfl⟩
      rw [hfA] at hmem
      simpa using hmem
    set y : SeEdge H → ℝ := fun e => f (Pi.single e 1) with hydef
    have hystar : ∀ v, ∑ e ∈ SeStar H v, y e = 0 := by
      intro v
      have hsum : ∑ e ∈ SeStar H v, y e = f (∑ e ∈ SeStar H v, Pi.single e (1 : ℝ)) := by
        rw [map_sum]
      rw [hsum]
      have hind : (∑ e ∈ SeStar H v, Pi.single e (1 : ℝ)) =
          fun e => if e ∈ SeStar H v then 1 else 0 := by
        funext e'
        simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
      rw [hind, ← se_incidence_single v]
      exact hfzero _
    have hyS : ∑ e ∈ S, y e ≠ 0 := by
      have hsum : ∑ e ∈ S, y e = f (∑ e ∈ S, Pi.single e (1 : ℝ)) := by
        rw [map_sum]
      rw [hsum]
      have hind : (∑ e ∈ S, Pi.single e (1 : ℝ)) = b := by
        funext e'
        simp [hbdef, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
          Finset.sum_ite_eq']
      rw [hind]
      exact hfb
    -- 小扰动保严格正与星和，S 权重随 ε 线性变化，可避开 γ。
    set M : ℝ := ∑ e, |y e| with hMdef
    have hM : 0 ≤ M := Finset.sum_nonneg fun e _ => abs_nonneg _
    set ε₀ : ℝ := 1 / (3 * (M + 1)) with hε₀def
    have hε₀ : 0 < ε₀ := by positivity
    have hcand : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        SeNormal (SeG H) (fun e => 1 / 3 + ε * y e) ∧
        ∑ e ∈ S, (1 / 3 + ε * y e) = #S / 3 + ε * ∑ e ∈ S, y e := by
      intro ε hε hεle
      constructor
      · rw [se_normal_iff_star hcubic htri hconn]
        constructor
        · intro e
          have hye : |y e| ≤ M :=
            Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ e)
          have hbound : |ε * y e| < 1 / 3 := by
            rw [abs_mul, abs_of_pos hε]
            calc ε * |y e| ≤ ε₀ * M := by
                    apply mul_le_mul hεle hye (abs_nonneg _) (le_of_lt hε₀)
              _ < 1 / 3 := by
                    rw [hε₀def]
                    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity : (0:ℝ) < 3 * (M + 1))]
                    linarith
          have := abs_lt.mp hbound
          linarith [this.1]
        · intro v
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hystar v, mul_zero, add_zero,
            Finset.sum_const, se_star_card hcubic v]
          norm_num
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    by_cases hγ1 : #S / 3 + ε₀ * ∑ e ∈ S, y e = γ
    · obtain ⟨hnorm, hsum⟩ := hcand (ε₀ / 2) (by linarith) (by linarith)
      refine ⟨fun e => 1 / 3 + ε₀ / 2 * y e, hnorm, ?_⟩
      rw [hsum]
      intro h
      have hdiff : ε₀ * ∑ e ∈ S, y e = ε₀ / 2 * ∑ e ∈ S, y e := by linarith
      have : ε₀ / 2 * ∑ e ∈ S, y e = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · exact hyS h1
    · obtain ⟨hnorm, hsum⟩ := hcand ε₀ hε₀ le_rfl
      exact ⟨fun e => 1 / 3 + ε₀ * y e, hnorm, by rw [hsum]; exact hγ1⟩

end Se
