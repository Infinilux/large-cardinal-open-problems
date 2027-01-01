/-
强等稳定代入反例（原文 §2）之二：G = H 的线图的补图。
顶点为 H 的边，两边在 G 中相邻 ⟺ 不同且在 H 中无公共端点。
在接口假设（H 三正则、无三角形、连通）下证：
G 的极大独立集恰为 H 的三边星；normal weighting ⟺ 星和全为 1；
常数 1/3 是严格正 normal weighting。
-/
import SeEquistable
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Finset SimpleGraph

namespace Se

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
  [DecidableRel H.Adj]

/-- H 的边构成的类型，即 G 的顶点集。 -/
abbrev SeEdge (H : SimpleGraph V) [DecidableRel H.Adj] := {e // e ∈ H.edgeFinset}

/-- G：H 的线图的补图。 -/
def SeG (H : SimpleGraph V) [DecidableRel H.Adj] : SimpleGraph (SeEdge H) where
  Adj e f := e ≠ f ∧ ∀ v, v ∈ e.1 → v ∉ f.1
  symm := ⟨fun e f h => ⟨h.1.symm, fun v hvf hve => h.2 v hve hvf⟩⟩
  loopless := ⟨fun e h => h.1 rfl⟩

theorem se_adj_iff {e f : SeEdge H} :
    (SeG H).Adj e f ↔ e ≠ f ∧ ∀ v, v ∈ e.1 → v ∉ f.1 := Iff.rfl

/-- H 中顶点 v 处的三边星（G 的顶点集的子集）。 -/
def SeStar (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset (SeEdge H) :=
  Finset.univ.filter (fun e => v ∈ e.1)

@[simp] theorem se_mem_star {v : V} {e : SeEdge H} :
    e ∈ SeStar H v ↔ v ∈ e.1 := by simp [SeStar]

theorem se_mem_edgeFinset_of_adj {a b : V} (h : H.Adj a b) :
    s(a, b) ∈ H.edgeFinset := by
  rw [mem_edgeFinset, mem_edgeSet]
  exact h

/-- 边在 H 中相邻的端点表示。 -/
theorem se_edge_exists {e : SeEdge H} :
    ∃ a b, H.Adj a b ∧ e.1 = s(a, b) := by
  refine ⟨e.1.out.1, e.1.out.2, ?_, Sym2.mk_fst_out_snd_out e.1 |>.symm⟩
  have h := e.2
  rw [mem_edgeFinset] at h
  have h2 : s(e.1.out.1, e.1.out.2) ∈ H.edgeSet := by
    rw [Sym2.mk_fst_out_snd_out]; exact h
  rwa [mem_edgeSet] at h2

/-- 星与邻居集之间的求和对应。 -/
theorem se_star_sum_eq_neighbor_sum (v : V) (y : Sym2 V → ℝ) :
    ∑ e ∈ SeStar H v, y e.1 = ∑ u ∈ H.neighborFinset v, y s(v, u) := by
  refine Finset.sum_bij' (fun e he => Sym2.Mem.other (se_mem_star.mp he))
    (fun u hu => ⟨s(v, u), se_mem_edgeFinset_of_adj ((mem_neighborFinset H v u).mp hu)⟩)
    ?hi ?hj ?left ?right ?h
  case hi =>
    intro e he
    have hv : v ∈ e.1 := se_mem_star.mp he
    obtain ⟨a, b, hadj, heq⟩ := se_edge_exists (e := e)
    apply (mem_neighborFinset H v _).mpr
    have hmem : Sym2.Mem.other hv ∈ s(a, b) := heq ▸ Sym2.other_mem hv
    have hv' : v ∈ s(a, b) := heq ▸ hv
    rw [Sym2.mem_iff] at hmem hv'
    have hne : Sym2.Mem.other hv ≠ v :=
      Sym2.other_ne (by
        rw [heq, Sym2.mk_isDiag_iff]; exact hadj.ne) hv
    rcases hv' with rfl | rfl <;> rcases hmem with h | h
    · exact absurd h hne
    · rw [h]; exact hadj
    · rw [h]; exact hadj.symm
    · exact absurd h hne
  case hj =>
    intro u hu
    simp only [SeStar, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Sym2.mem_mk_left v u
  case left =>
    intro e he
    apply Subtype.ext
    exact Sym2.other_spec (se_mem_star.mp he)
  case right =>
    intro u hu
    have hadj : H.Adj v u := (mem_neighborFinset H v u).mp hu
    have hmem := Sym2.other_mem (se_mem_star.mp (show
      (⟨s(v, u), se_mem_edgeFinset_of_adj hadj⟩ : SeEdge H) ∈ SeStar H v from
      se_mem_star.mpr (Sym2.mem_mk_left v u)))
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact absurd h (Sym2.other_ne (by
        rw [Sym2.mk_isDiag_iff]; exact hadj.ne) _)
    · exact h
  case h =>
    intro e he
    rw [Sym2.other_spec]

/-- 星恰有三条边。 -/
theorem se_star_card (hcubic : ∀ v, H.degree v = 3) (v : V) :
    #(SeStar H v) = 3 := by
  have h := se_star_sum_eq_neighbor_sum (H := H) v (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hdeg : #(H.neighborFinset v) = 3 := by
    rw [card_neighborFinset_eq_degree, hcubic v]
  rw [hdeg] at h
  exact_mod_cast h

/-- 星是 G 的独立集。 -/
theorem se_star_indep (v : V) :
    (SeG H).IsIndepSet (↑(SeStar H v) : Set (SeEdge H)) := by
  intro e he f hf hef hadj
  exact hadj.2 v (se_mem_star.mp (by simpa using he)) (se_mem_star.mp (by simpa using hf))

/-- 星是 G 的极大独立集：星外每条边都与星中某边无公共端点。 -/
theorem se_star_maximal (hcubic : ∀ v, H.degree v = 3) (v : V) :
    Maximal (SeG H).IsIndepSet (↑(SeStar H v) : Set (SeEdge H)) := by
  rw [se_maximalIndep_iff]
  refine ⟨se_star_indep v, fun e he => ?_⟩
  have hv : v ∉ e.1 := fun h => he (se_mem_star.mpr h)
  obtain ⟨a, b, hadj, heq⟩ := se_edge_exists (e := e)
  have hva : a ≠ v := fun h => hv (heq ▸ h ▸ Sym2.mem_mk_left a b)
  have hvb : b ≠ v := fun h => hv (heq ▸ h ▸ Sym2.mem_mk_right a b)
  have hcard : #(H.neighborFinset v) = 3 := by
    rw [card_neighborFinset_eq_degree, hcubic v]
  obtain ⟨w, hw, hwa, hwb⟩ : ∃ w ∈ H.neighborFinset v, w ≠ a ∧ w ≠ b := by
    by_contra hc
    push_neg at hc
    have hsub : H.neighborFinset v ⊆ {a, b} := by
      intro w hw
      by_cases h : w = a
      · simp [h]
      · have := hc w hw h
        simp [this]
    have := Finset.card_le_card hsub
    rw [hcard] at this
    have : #({a, b} : Finset V) ≤ 2 := by
      refine le_trans (Finset.card_insert_le a {b}) ?_
      simp
    omega
  rw [mem_neighborFinset] at hw
  refine ⟨⟨s(v, w), se_mem_edgeFinset_of_adj hw⟩, by simp, ?_, ?_⟩
  · intro hEq
    have : v ∈ e.1 := by
      have h := congrArg Subtype.val hEq
      simp only [] at h
      rw [h]
      exact Sym2.mem_mk_left v w
    exact hv this
  · intro x hx hxf
    rw [heq, Sym2.mem_iff] at hx
    rw [Sym2.mem_iff] at hxf
    rcases hx with rfl | rfl <;> rcases hxf with h | h
    · exact hva h
    · exact hwa h.symm
    · exact hvb h
    · exact hwb h.symm

/-- 独立集中的两条不同边必有公共端点。 -/
theorem se_common_of_indep {S : Finset (SeEdge H)}
    (hi : (SeG H).IsIndepSet (S : Set (SeEdge H)))
    {e f : SeEdge H} (he : e ∈ S) (hf : f ∈ S) (hne : e ≠ f) :
    ∃ v, v ∈ e.1 ∧ v ∈ f.1 := by
  by_contra hc
  push_neg at hc
  exact hi (by simpa using he) (by simpa using hf) hne ⟨hne, hc⟩

/-- G 的极大独立集恰为星（无三角形排除三边两两相交而无公共点的情形）。 -/
theorem se_maximal_eq_star (hcubic : ∀ v, H.degree v = 3)
    (htri : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj a c → False)
    (hconn : H.Connected) {S : Finset (SeEdge H)}
    (hS : Maximal (SeG H).IsIndepSet (S : Set (SeEdge H))) :
    ∃ v, S = SeStar H v := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨u, hu⟩ : ∃ u, H.Adj v₀ u := by
      have hcard : #(H.neighborFinset v₀) = 3 := by
        rw [card_neighborFinset_eq_degree, hcubic v₀]
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(H.neighborFinset v₀))
      exact ⟨u, by rwa [mem_neighborFinset] at hu⟩
    obtain ⟨w, hwS, -⟩ := (se_maximalIndep_iff.mp hS).2
      ⟨s(v₀, u), se_mem_edgeFinset_of_adj hu⟩ (by rw [hempty]; simp)
    rw [hempty] at hwS
    simp at hwS
  obtain ⟨e₀, he₀⟩ := hSne
  obtain ⟨a, b, hadj, he₀eq⟩ := se_edge_exists (e := e₀)
  have hcommon : (∀ e ∈ S, a ∈ e.1) ∨ (∀ e ∈ S, b ∈ e.1) := by
    by_contra hc
    push_neg at hc
    obtain ⟨⟨e₁, he₁, ha₁⟩, ⟨e₂, he₂, hb₂⟩⟩ := hc
    have hb₁ : b ∈ e₁.1 := by
      have hne : e₀ ≠ e₁ := fun h => ha₁ (h ▸ he₀eq ▸ Sym2.mem_mk_left a b)
      obtain ⟨v, hv₀, hv₁⟩ := se_common_of_indep hS.1 he₀ he₁ hne
      rw [he₀eq, Sym2.mem_iff] at hv₀
      rcases hv₀ with rfl | rfl
      · exact absurd hv₁ ha₁
      · exact hv₁
    have ha₂ : a ∈ e₂.1 := by
      have hne : e₀ ≠ e₂ := fun h => hb₂ (h ▸ he₀eq ▸ Sym2.mem_mk_right a b)
      obtain ⟨v, hv₀, hv₂⟩ := se_common_of_indep hS.1 he₀ he₂ hne
      rw [he₀eq, Sym2.mem_iff] at hv₀
      rcases hv₀ with rfl | rfl
      · exact hv₂
      · exact absurd hv₂ hb₂
    obtain ⟨c, hc₁⟩ : ∃ c, e₁.1 = s(b, c) := by
      obtain ⟨x, y, -, hxy⟩ := se_edge_exists (e := e₁)
      rw [hxy, Sym2.mem_iff] at hb₁
      rcases hb₁ with rfl | rfl
      · exact ⟨y, hxy⟩
      · exact ⟨x, by rw [hxy, Sym2.eq_swap]⟩
    obtain ⟨d, hd₂⟩ : ∃ d, e₂.1 = s(a, d) := by
      obtain ⟨x, y, -, hxy⟩ := se_edge_exists (e := e₂)
      rw [hxy, Sym2.mem_iff] at ha₂
      rcases ha₂ with rfl | rfl
      · exact ⟨y, hxy⟩
      · exact ⟨x, by rw [hxy, Sym2.eq_swap]⟩
    have hca : c ≠ a := fun h => ha₁ (hc₁ ▸ h ▸ Sym2.mem_mk_right b c)
    have hdb : d ≠ b := fun h => hb₂ (hd₂ ▸ h ▸ Sym2.mem_mk_right a d)
    have hadj₁ : H.Adj b c := by
      have h := e₁.2
      rw [hc₁, mem_edgeFinset, mem_edgeSet] at h
      exact h
    have hadj₂ : H.Adj a d := by
      have h := e₂.2
      rw [hd₂, mem_edgeFinset, mem_edgeSet] at h
      exact h
    have hcd : c = d := by
      have hne : e₁ ≠ e₂ := fun h => ha₁ (h ▸ ha₂)
      obtain ⟨v, hv₁, hv₂⟩ := se_common_of_indep hS.1 he₁ he₂ hne
      rw [hc₁, Sym2.mem_iff] at hv₁
      rw [hd₂, Sym2.mem_iff] at hv₂
      rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
      · exact (hadj.ne (h1.symm.trans h2).symm).elim
      · exact (hdb (h1.symm.trans h2).symm).elim
      · exact (hca (h1.symm.trans h2)).elim
      · exact h1.symm.trans h2
    exact htri a b c hadj hadj₁ (hcd ▸ hadj₂)
  rcases hcommon with h | h
  · refine ⟨a, ?_⟩
    apply Finset.Subset.antisymm
    · intro e he
      exact se_mem_star.mpr (h e he)
    · intro e he
      have := hS.2 (se_star_indep a) (show (↑S : Set (SeEdge H)) ⊆ ↑(SeStar H a) from
        fun x hx => Finset.mem_coe.mpr (se_mem_star.mpr (h x (Finset.mem_coe.mp hx))))
      exact this (by simpa using he)
  · refine ⟨b, ?_⟩
    apply Finset.Subset.antisymm
    · intro e he
      exact se_mem_star.mpr (h e he)
    · intro e he
      have := hS.2 (se_star_indep b) (show (↑S : Set (SeEdge H)) ⊆ ↑(SeStar H b) from
        fun x hx => Finset.mem_coe.mpr (se_mem_star.mpr (h x (Finset.mem_coe.mp hx))))
      exact this (by simpa using he)

/-- normal weighting ⟺ 非负且星和全为 1。 -/
theorem se_normal_iff_star (hcubic : ∀ v, H.degree v = 3)
    (htri : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj a c → False)
    (hconn : H.Connected) (x : SeEdge H → ℝ) :
    SeNormal (SeG H) x ↔ (∀ e, 0 ≤ x e) ∧ ∀ v, ∑ e ∈ SeStar H v, x e = 1 := by
  constructor
  · intro hx
    exact ⟨hx.1, fun v => hx.2 _ (se_star_maximal hcubic v)⟩
  · rintro ⟨hx0, hxstar⟩
    refine ⟨hx0, fun S hS => ?_⟩
    obtain ⟨v, rfl⟩ := se_maximal_eq_star hcubic htri hconn hS
    exact hxstar v

/-- 常数 1/3 是严格正 normal weighting。 -/
theorem se_uniform_normal (hcubic : ∀ v, H.degree v = 3)
    (htri : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj a c → False)
    (hconn : H.Connected) :
    SeNormal (SeG H) (fun _ => 1 / 3) ∧ ∀ _e : SeEdge H, (0 : ℝ) < 1 / 3 := by
  refine ⟨(se_normal_iff_star hcubic htri hconn _).mpr ⟨fun _ => by norm_num, fun v => ?_⟩,
    fun _ => by norm_num⟩
  rw [Finset.sum_const, se_star_card hcubic v]
  norm_num

end Se
