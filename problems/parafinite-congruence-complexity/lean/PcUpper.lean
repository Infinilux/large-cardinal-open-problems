/-
形式化原文 §2–§3：紧致性/范畴刻画与 Σ⁰₃ 上界。
§1 见 PcKernel，Borel 类定义见 PcDefs。
注：原文边族 (2) 只含非对角无序对；形式化用非对角有序对集有限，
与之等价（每无序对至多对应两个有序对）。不能用全部有序对像集有限：
常元多项式给出全部对角对，商无限时像集恒无限。
-/
import SyntacticKernel
import PcDefs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Data.Fin.Tuple.Basic

namespace ParafiniteCongruence

open Set Function

/-! ## 通用引理：有限坐标集 clopen、Borel 类运算 -/

/-- 只依赖有限个坐标的子集是 clopen（§3 反复使用）。 -/
theorem pc_isClopen_of_finite_coords {ι : Type*} {F : Finset ι}
    {s : Set (ι → Bool)}
    (h : ∀ e e' : ι → Bool, (∀ x ∈ F, e x = e' x) → (e ∈ s ↔ e' ∈ s)) :
    IsClopen s := by
  have h_eq : s = ⋃ t ∈ {t : F → Bool | ∃ e ∈ s, ∀ x : F, e x = t x},
      ⋂ x : F, {e : ι → Bool | e x = t x} := by
    ext e
    simp only [mem_iUnion, mem_iInter, mem_setOf_eq]
    constructor
    · intro he
      exact ⟨fun x => e x, ⟨e, he, fun _ => rfl⟩, fun _ => rfl⟩
    · rintro ⟨t, ⟨e', he', ht⟩, he⟩
      exact (h e' e (fun x hx => by rw [ht ⟨x, hx⟩, he ⟨x, hx⟩])).mp he'
  rw [h_eq]
  refine (finite_univ.subset (subset_univ _)).isClopen_biUnion fun t _ => ?_
  refine isClopen_iInter_of_finite fun x => ?_
  exact (isClopen_discrete {t x}).preimage (continuous_apply x.1)

/-- 可数交的开集是 Π⁰₂。 -/
theorem pc_pi02_iInter {X ι : Type*} [TopologicalSpace X] [Countable ι]
    {U : ι → Set X} (h : ∀ i, IsOpen (U i)) :
    Pi02 (⋂ i, U i) := by
  by_cases hι : Nonempty ι
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    exact ⟨U ∘ g, fun n => h _, (hg.iInter_comp (g := U)).symm⟩
  · haveI : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨fun _ => Set.univ, fun _ => isOpen_univ, by simp⟩

/-- 可数并的闭集是 Σ⁰₂。 -/
theorem pc_sigma02_iUnion {X ι : Type*} [TopologicalSpace X] [Countable ι]
    {F : ι → Set X} (h : ∀ i, IsClosed (F i)) :
    Sigma02 (⋃ i, F i) := by
  by_cases hι : Nonempty ι
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    exact ⟨F ∘ g, fun n => h _, (hg.iUnion_comp (g := F)).symm⟩
  · haveI : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨fun _ => ∅, fun _ => isClosed_empty, by simp⟩

/-- Σ⁰₂ 的补是 Π⁰₂。 -/
theorem pc_pi02_compl_of_sigma02 {X : Type*} [TopologicalSpace X]
    {s : Set X} (h : Sigma02 s) : Pi02 sᶜ := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨fun n => (F n)ᶜ, fun n => (hF n).isOpen_compl, by rw [compl_iUnion]⟩

/-- 两个 Π⁰₂ 集之交是 Π⁰₂（指标取 ℕ⊕ℕ）。 -/
theorem pc_pi02_inter {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : Pi02 s) (ht : Pi02 t) : Pi02 (s ∩ t) := by
  obtain ⟨U, hU, rfl⟩ := hs
  obtain ⟨V, hV, rfl⟩ := ht
  have h := pc_pi02_iInter (U := Sum.elim U V) (fun i => by cases i <;> simp [hU, hV])
  rwa [Set.iInter_sum] at h
  -- Sum.elim 在 inl/inr 上化简后即两交
  -- （rwa 失败时由下方等式处理）

/-- 可数个 Π⁰₂ 集之并是 Σ⁰₃。 -/
theorem pc_sigma03_iUnion_pi02 {X : Type*} [TopologicalSpace X]
    {s : ℕ → Set X} (h : ∀ n, Pi02 (s n)) : Sigma03 (⋃ n, s n) := by
  choose U hU h_eq using h
  exact ⟨U, hU, by rw [iUnion_congr h_eq]⟩

/-! ## 一元多项式集可数 -/

variable {A Op : Type*} {arity : Op → ℕ}

/-- 按构造高度分层的一元多项式。 -/
def pc_stage : ℕ → Set (Term A Op arity)
  | 0 => {Term.var} ∪ Set.range Term.const
  | n + 1 => pc_stage n ∪ ⋃ f, (fun g => Term.app f g) ''
      {g | ∀ i, g i ∈ pc_stage n}

theorem pc_stage_countable [Countable A] [Countable Op] (n : ℕ) :
    (pc_stage (A := A) (Op := Op) (arity := arity) n).Countable := by
  induction n with
  | zero =>
    exact (countable_singleton _).union (countable_range _)
  | succ n ih =>
    refine ih.union (countable_iUnion fun f => ?_)
    refine Set.Countable.image ?_ _
    haveI : Countable (pc_stage (A := A) (Op := Op) (arity := arity) n) := ih
    refine Function.Injective.countable
      (f := fun g : {g : Fin (arity f) → Term A Op arity //
          ∀ i, g i ∈ pc_stage n} => fun i => (⟨g.1 i, g.2 i⟩ :
          pc_stage (A := A) (Op := Op) (arity := arity) n)) ?_
    intro g g' hg
    apply Subtype.ext
    funext i
    have := congrFun hg i
    exact Subtype.ext_iff.mp this

theorem pc_stage_mono : Monotone (pc_stage (A := A) (Op := Op) (arity := arity)) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem pc_exists_stage (t : Term A Op arity) :
    ∃ n, t ∈ pc_stage (A := A) (Op := Op) (arity := arity) n := by
  induction t with
  | var => exact ⟨0, Or.inl rfl⟩
  | const b => exact ⟨0, Or.inr ⟨b, rfl⟩⟩
  | app f g ih =>
    choose n hn using ih
    refine ⟨Finset.sup Finset.univ n + 1, Or.inr ?_⟩
    refine mem_iUnion.mpr ⟨f, ⟨g, fun i => pc_stage_mono ?_ (hn i), rfl⟩⟩
    exact Finset.le_sup (Finset.mem_univ i)

/-- §3 障碍数据可数的前提：一元多项式集可数。 -/
instance pc_countable_term [Countable A] [Countable Op] :
    Countable (Term A Op arity) := by
  classical
  haveI : ∀ n, Countable (pc_stage (A := A) (Op := Op) (arity := arity) n) :=
    fun n => pc_stage_countable n
  refine Function.Injective.countable
    (f := fun t : Term A Op arity =>
      (⟨Nat.find (pc_exists_stage t),
        ⟨t, Nat.find_spec (pc_exists_stage t)⟩⟩ :
        Σ n, pc_stage (A := A) (Op := Op) (arity := arity) n)) ?_
  intro t t' h
  exact congrArg (fun s => s.2.1) h

/-! ## §2 紧致性/范畴刻画 -/

/-- 商类记号 `[a]`。 -/
abbrev pc_mk {interp : ∀ f, (Fin (arity f) → A) → A} {ρ : A → A → Prop}
    (hρ : IsCongruence interp ρ) (a : A) : Quotient ⟨ρ, hρ.1⟩ :=
  Quotient.mk ⟨ρ, hρ.1⟩ a

/-- 边族 (2) 有限：非对角有序对集有限（与无序边族有限等价）。 -/
def pc_edgeFinite {interp : ∀ f, (Fin (arity f) → A) → A} {ρ : A → A → Prop}
    (hρ : IsCongruence interp ρ) (a b : A) : Prop :=
  {x | ∃ p : Term A Op arity, pc_mk hρ (p.eval interp a) ≠ pc_mk hρ (p.eval interp b)
    ∧ x = (pc_mk hρ (p.eval interp a), pc_mk hρ (p.eval interp b))}.Finite

/-- 原文 good for k：每个有限的有限边族约束子族可同时用 k 色满足。 -/
def GoodFor (k : ℕ) {interp : ∀ f, (Fin (arity f) → A) → A} {ρ : A → A → Prop}
    (hρ : IsCongruence interp ρ) : Prop :=
  ∀ L : List (A × A), (∀ x ∈ L, pc_edgeFinite hρ x.1 x.2) →
    ∃ c : Quotient ⟨ρ, hρ.1⟩ → Fin k, ∀ x ∈ L,
      pc_mk hρ x.1 ≠ pc_mk hρ x.2 →
      ∃ p : Term A Op arity,
        c (pc_mk hρ (p.eval interp x.1)) ≠ c (pc_mk hρ (p.eval interp x.2))

/-- 有限像集可由有限列代表元穷尽。 -/
theorem pc_exists_list_cover {α β : Type*} {f : α → β} {P : α → Prop}
    (h : {x | ∃ a, P a ∧ x = f a}.Finite) :
    ∃ L : List α, ∀ a, P a → ∃ b ∈ L, f b = f a := by
  classical
  set T := h.toFinset with hT
  have hchoose : ∀ x : T, ∃ a, P a ∧ f a = x.1 := by
    intro x
    have hx : x.1 ∈ {x | ∃ a, P a ∧ x = f a} := h.mem_toFinset.mp x.2
    obtain ⟨a, ha, he⟩ := hx
    exact ⟨a, ha, he.symm⟩
  choose g hgP hgf using hchoose
  refine ⟨Finset.univ.toList.map g, fun a ha => ?_⟩
  have hmem : f a ∈ T := h.mem_toFinset.mpr ⟨a, ha, rfl⟩
  refine ⟨g ⟨f a, hmem⟩, ?_, hgf ⟨f a, hmem⟩⟩
  exact List.mem_map.mpr ⟨⟨f a, hmem⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- 二色翻转。 -/
def pc_opp (x : Fin 2) : Fin 2 := ⟨1 - x.1, by have := x.2; omega⟩

theorem pc_opp_ne (x : Fin 2) : pc_opp x ≠ x := by
  fin_cases x <;> decide

theorem pc_ne_opp (x : Fin 2) : x ≠ pc_opp x := Ne.symm (pc_opp_ne x)

/-- 单坐标对不等条件 clopen。 -/
theorem pc_isClopen_ne_apply {B : Type*} {m : ℕ} (u v : B) :
    IsClopen {c : B → Fin m | c u ≠ c v} := by
  show IsClopen ((fun c : B → Fin m => (c u, c v)) ⁻¹' {y : Fin m × Fin m | y.1 ≠ y.2})
  exact (isClopen_discrete _).preimage
    ((continuous_apply u).prodMk (continuous_apply v))

/-- 原文稠密性一步：有限已染集 F 外的边两端按 F 内已染情况补染，
F 上不变且该边双色。 -/
def pc_extend {B : Type*} [DecidableEq B] (F : Finset B) (c : B → Fin 2) (u v : B) : B → Fin 2 :=
  Function.update (Function.update c u
    (if v ∈ F then pc_opp (c v) else if u ∈ F then c u else 0)) v
    (if v ∈ F then c v else if u ∈ F then pc_opp (c u) else 1)

theorem pc_extend_ne {B : Type*} [DecidableEq B] {F : Finset B} {c : B → Fin 2} {u v : B}
    (huv : u ≠ v) (hnot : ¬ (u ∈ F ∧ v ∈ F)) :
    pc_extend F c u v u ≠ pc_extend F c u v v := by
  unfold pc_extend
  by_cases hv : v ∈ F
  · have hu : u ∉ F := fun hu => hnot ⟨hu, hv⟩
    simp [Function.update, huv, Ne.symm huv, hv, pc_opp_ne]
  · by_cases hu : u ∈ F
    · simp [Function.update, huv, Ne.symm huv, hv, hu, pc_opp_ne, pc_ne_opp]
    · simp [Function.update, huv, Ne.symm huv, hv, hu]

theorem pc_extend_eq_on {B : Type*} [DecidableEq B] {F : Finset B} {c : B → Fin 2} {u v x : B}
    (hnot : ¬ (u ∈ F ∧ v ∈ F)) (hx : x ∈ F) :
    pc_extend F c u v x = c x := by
  unfold pc_extend
  by_cases hxu : x = u
  · subst hxu
    have hv : v ∉ F := fun hv => hnot ⟨hx, hv⟩
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    simp [Function.update, hv, hx, hxv]
  · by_cases hxv : x = v
    · subst hxv
      simp [Function.update, hx]
    · simp [Function.update, hxu, hxv]

/-- 无限边族：任一有限顶点集外有边（不两端都在集内）。 -/
theorem pc_exists_edge_not_both_mem
    {interp : ∀ f, (Fin (arity f) → A) → A} {ρ : A → A → Prop}
    {hρ : IsCongruence interp ρ} {a b : A}
    (hinf : ¬ pc_edgeFinite hρ a b) (F : Finset (Quotient ⟨ρ, hρ.1⟩)) :
    ∃ p : Term A Op arity, pc_mk hρ (p.eval interp a) ≠ pc_mk hρ (p.eval interp b)
      ∧ ¬ (pc_mk hρ (p.eval interp a) ∈ F ∧ pc_mk hρ (p.eval interp b) ∈ F) := by
  by_contra hcon
  push_neg at hcon
  apply hinf
  refine Set.Finite.subset ((F.finite_toSet).prod F.finite_toSet) ?_
  rintro x ⟨p, hp, rfl⟩
  exact hcon p hp

/-- §2 Claim：parafinite 当且仅当对某个正 k good。 -/
theorem pc_parafinite_iff_goodFor [Countable A] [Countable Op]
    {interp : ∀ f, (Fin (arity f) → A) → A} {ρ : A → A → Prop}
    (hρ : IsCongruence interp ρ) :
    Parafinite interp ρ ↔ ∃ k, 0 < k ∧ GoodFor k hρ := by
  classical
  constructor
  · -- 必要性：(1) 的染色直接满足每个有限子族（商多项式提升回 A）。
    intro hpar
    obtain ⟨k, hk, c, hc⟩ := (parafinite_iff_exists_coloring interp hρ).mp hpar
    refine ⟨k, hk, fun L _ => ⟨c, fun x _ hne => ?_⟩⟩
    obtain ⟨p, hp⟩ := hc _ _ hne
    obtain ⟨q, hq⟩ := exists_lift_eval interp hρ p
    refine ⟨q, ?_⟩
    show c (Quotient.mk ⟨ρ, hρ.1⟩ (q.eval interp x.1)) ≠
      c (Quotient.mk ⟨ρ, hρ.1⟩ (q.eval interp x.2))
    rw [hq, hq]; exact hp
  · rintro ⟨k, hk, hgood⟩
    -- 有限边族：紧致性。指标为类不同且边族有限的对。
    set ι := {x : A × A // pc_mk hρ x.1 ≠ pc_mk hρ x.2 ∧ pc_edgeFinite hρ x.1 x.2}
    set C : ι → Set (Quotient ⟨ρ, hρ.1⟩ → Fin k) := fun x =>
      {c | ∃ p : Term A Op arity,
        c (pc_mk hρ (p.eval interp x.1.1)) ≠ c (pc_mk hρ (p.eval interp x.1.2))}
    have hCclosed : ∀ x, IsClosed (C x) := by
      intro x
      obtain ⟨L, hL⟩ := pc_exists_list_cover (f := fun p : Term A Op arity =>
        (pc_mk hρ (p.eval interp x.1.1), pc_mk hρ (p.eval interp x.1.2)))
        (P := fun p => pc_mk hρ (p.eval interp x.1.1) ≠ pc_mk hρ (p.eval interp x.1.2))
        x.2.2
      have h_eq : C x = ⋃ q ∈ {q | q ∈ L},
          {c : Quotient ⟨ρ, hρ.1⟩ → Fin k |
            c (pc_mk hρ (q.eval interp x.1.1)) ≠ c (pc_mk hρ (q.eval interp x.1.2))} := by
        ext c
        simp only [C, mem_setOf_eq, mem_iUnion, exists_prop]
        constructor
        · rintro ⟨p, hp⟩
          have hne : pc_mk hρ (p.eval interp x.1.1) ≠ pc_mk hρ (p.eval interp x.1.2) :=
            fun he => hp (by rw [he])
          obtain ⟨q, hqL, hq⟩ := hL p hne
          refine ⟨q, hqL, ?_⟩
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg Prod.snd hq
          simp only [] at h1 h2
          rw [h1, h2]; exact hp
        · rintro ⟨q, -, hq⟩
          exact ⟨q, hq⟩
      rw [h_eq]
      refine (List.finite_toSet L).isClosed_biUnion fun q _ => ?_
      exact (pc_isClopen_ne_apply _ _).isClosed
    have hCfin : ∀ u : Finset ι, (Set.univ ∩ ⋂ x ∈ u, C x).Nonempty := by
      intro u
      obtain ⟨c, hc⟩ := hgood (u.toList.map Subtype.val) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact x.2.2)
      refine ⟨c, mem_univ c, mem_biInter fun x hx => ?_⟩
      exact hc x.1 (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩) x.2.1
    obtain ⟨c₀, -, hc₀⟩ := isCompact_univ.inter_iInter_nonempty C hCclosed hCfin
    -- 无限边族：独立二色，稠密开要求 + Baire（2^B 紧 Hausdorff 故 Baire）。
    set U : A × A → Set (Quotient ⟨ρ, hρ.1⟩ → Fin 2) := fun x =>
      if pc_mk hρ x.1 ≠ pc_mk hρ x.2 ∧ ¬ pc_edgeFinite hρ x.1 x.2 then
        {c | ∃ p : Term A Op arity,
          c (pc_mk hρ (p.eval interp x.1)) ≠ c (pc_mk hρ (p.eval interp x.2))}
      else Set.univ
    have hUopen : ∀ x, IsOpen (U x) := by
      intro x
      by_cases hx : pc_mk hρ x.1 ≠ pc_mk hρ x.2 ∧ ¬ pc_edgeFinite hρ x.1 x.2
      · simp only [U, if_pos hx]
        have : {c : Quotient ⟨ρ, hρ.1⟩ → Fin 2 | ∃ p : Term A Op arity,
            c (pc_mk hρ (p.eval interp x.1)) ≠ c (pc_mk hρ (p.eval interp x.2))}
            = ⋃ p : Term A Op arity, {c : Quotient ⟨ρ, hρ.1⟩ → Fin 2 |
              c (pc_mk hρ (p.eval interp x.1)) ≠ c (pc_mk hρ (p.eval interp x.2))} := by
          ext c; simp
        rw [this]
        refine isOpen_iUnion fun p => ?_
        exact (pc_isClopen_ne_apply _ _).isOpen
      · simp [U, hx]
    have hUdense : ∀ x, Dense (U x) := by
      intro x
      by_cases hx : pc_mk hρ x.1 ≠ pc_mk hρ x.2 ∧ ¬ pc_edgeFinite hρ x.1 x.2
      · rw [dense_iff_inter_open]
        intro W hW ⟨c, hc⟩
        obtain ⟨t, htbasis, hct, htW⟩ :=
          (isTopologicalBasis_pi fun _ =>
            TopologicalSpace.isTopologicalBasis_opens).exists_subset_of_mem_open hc hW
        obtain ⟨V, F, -, rfl⟩ := htbasis
        obtain ⟨p, hpne, hpF⟩ := pc_exists_edge_not_both_mem hx.2 F
        refine ⟨pc_extend F c (pc_mk hρ (p.eval interp x.1))
          (pc_mk hρ (p.eval interp x.2)), htW ?_, ?_⟩
        · refine mem_pi.mpr fun i hi => ?_
          rw [pc_extend_eq_on hpF (Finset.mem_coe.mp hi)]
          exact mem_pi.mp hct i hi
        · simp only [U, if_pos hx, mem_setOf_eq]
          exact ⟨p, pc_extend_ne hpne hpF⟩
      · simp [U, hx]
    obtain ⟨c₁, hc₁⟩ := (dense_iInter_of_isOpen hUopen hUdense).nonempty
    -- 乘积染色 2k 色，经 §1 衔接。
    refine (parafinite_iff_exists_coloring interp hρ).mpr
      ⟨k * 2, Nat.mul_pos hk (Nat.succ_pos 1), fun u => finProdFinEquiv (c₀ u, c₁ u), ?_⟩
    intro u v huv
    obtain ⟨a, rfl⟩ := Quotient.exists_rep u
    obtain ⟨b, rfl⟩ := Quotient.exists_rep v
    by_cases hfin : pc_edgeFinite hρ a b
    · obtain ⟨p, hp⟩ := mem_iInter.mp hc₀ ⟨(a, b), huv, hfin⟩
      refine ⟨p.mapConst (Quotient.mk ⟨ρ, hρ.1⟩), fun he => hp ?_⟩
      rw [← quotient_mk_eval interp hρ p a, ← quotient_mk_eval interp hρ p b] at he
      exact congrArg Prod.fst (finProdFinEquiv.injective he)
    · have hmem := mem_iInter.mp hc₁ (a, b)
      have hcond : pc_mk hρ a ≠ pc_mk hρ b ∧ ¬ pc_edgeFinite hρ a b := ⟨huv, hfin⟩
      simp only [U, if_pos hcond, mem_setOf_eq] at hmem
      obtain ⟨p, hp⟩ := hmem
      refine ⟨p.mapConst (Quotient.mk ⟨ρ, hρ.1⟩), fun he => hp ?_⟩
      rw [← quotient_mk_eval interp hρ p a, ← quotient_mk_eval interp hρ p b] at he
      exact congrArg Prod.snd (finProdFinEquiv.injective he)


/-! ## §3 Σ⁰₃ 上界：编码空间 `(A × A) → Bool` -/

/-- 同余公理的单条有限坐标条件（反射/对称/传递/相容）。 -/
def pc_congrCond (interp : ∀ f, (Fin (arity f) → A) → A) :
    (A ⊕ (A × A) ⊕ (A × A × A) ⊕
      Σ f, (Fin (arity f) → A) × (Fin (arity f) → A)) → Set (A × A → Bool)
  | Sum.inl a => {e | e (a, a) = true}
  | Sum.inr (Sum.inl (a, b)) => {e | e (a, b) = true → e (b, a) = true}
  | Sum.inr (Sum.inr (Sum.inl (a, b, c))) =>
      {e | e (a, b) = true → e (b, c) = true → e (a, c) = true}
  | Sum.inr (Sum.inr (Sum.inr ⟨f, u, v⟩)) =>
      {e | (∀ i, e (u i, v i) = true) → e (interp f u, interp f v) = true}

theorem pc_congrCond_clopen (interp : ∀ f, (Fin (arity f) → A) → A)
    (i : A ⊕ (A × A) ⊕ (A × A × A) ⊕
      Σ f, (Fin (arity f) → A) × (Fin (arity f) → A)) :
    IsClopen (pc_congrCond interp i) := by
  classical
  rcases i with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨f, u, v⟩
  · refine pc_isClopen_of_finite_coords (F := {(a, a)}) fun e e' h => ?_
    simp only [pc_congrCond, mem_setOf_eq]
    rw [h (a, a) (by simp)]
  · refine pc_isClopen_of_finite_coords (F := {(a, b), (b, a)}) fun e e' h => ?_
    simp only [pc_congrCond, mem_setOf_eq]
    rw [h (a, b) (by simp), h (b, a) (by simp)]
  · refine pc_isClopen_of_finite_coords (F := {(a, b), (b, c), (a, c)}) fun e e' h => ?_
    simp only [pc_congrCond, mem_setOf_eq]
    rw [h (a, b) (by simp), h (b, c) (by simp), h (a, c) (by simp)]
  · refine pc_isClopen_of_finite_coords
      (F := Finset.univ.image (fun i => (u i, v i)) ∪ {(interp f u, interp f v)})
      fun e e' h => ?_
    simp only [pc_congrCond, mem_setOf_eq]
    have h1 : ∀ i, e (u i, v i) = e' (u i, v i) :=
      fun i => h _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have h2 : e (interp f u, interp f v) = e' (interp f u, interp f v) :=
      h _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    constructor <;> intro he hant
    · rw [← h2]; exact he fun i => by rw [h1 i]; exact hant i
    · rw [h2]; exact he fun i => by rw [← h1 i]; exact hant i

/-- 同余集是可数个 clopen 条件之交。 -/
theorem pc_congrSet_eq_iInter (interp : ∀ f, (Fin (arity f) → A) → A) :
    {e : A × A → Bool | IsCongruence interp (fun a b => e (a, b) = true)}
      = ⋂ i, pc_congrCond interp i := by
  ext e
  simp only [mem_setOf_eq, mem_iInter]
  constructor
  · intro h i
    rcases i with a | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨f, u, v⟩
    · exact h.1.refl a
    · exact fun hab => h.1.symm hab
    · exact fun hab hbc => h.1.trans hab hbc
    · exact fun hant => h.2 f u v hant
  · intro h
    refine ⟨⟨fun a => h (Sum.inl a), fun hab => h (Sum.inr (Sum.inl (_, _))) hab,
      fun hab hbc => h (Sum.inr (Sum.inr (Sum.inl (_, _, _)))) hab hbc⟩,
      fun f u v hant => h (Sum.inr (Sum.inr (Sum.inr ⟨f, u, v⟩))) hant⟩

/-- 同余集本身闭（原文 §1 首段）。 -/
theorem pc_congrSet_closed (interp : ∀ f, (Fin (arity f) → A) → A) :
    IsClosed {e : A × A → Bool | IsCongruence interp (fun a b => e (a, b) = true)} := by
  rw [pc_congrSet_eq_iInter]
  exact isClosed_iInter fun i => (pc_congrCond_clopen interp i).isClosed

/-- 同余集是 Π⁰₂（每条公理 clopen、共可数条；§3 末句 ambient 版用）。 -/
theorem pc_congrSet_pi02 [Countable A] [Countable Op]
    (interp : ∀ f, (Fin (arity f) → A) → A) :
    Pi02 {e : A × A → Bool | IsCongruence interp (fun a b => e (a, b) = true)} := by
  rw [pc_congrSet_eq_iInter]
  exact pc_pi02_iInter fun i => (pc_congrCond_clopen interp i).isOpen

/-- 障碍数据：有限对列 + 每对有限多项式列（可数类型）。 -/
abbrev pc_obstructionData := List ((A × A) × List (Term A Op arity))

/-- 障碍数据中展示的全部输出元。 -/
def pc_displayed (interp : ∀ f, (Fin (arity f) → A) → A)
    (d : pc_obstructionData (A := A) (Op := Op) (arity := arity)) : List A :=
  d.flatMap fun x => x.2.flatMap fun q =>
    [q.eval interp x.1.1, q.eval interp x.1.2]

/-- 固定障碍数据描述的集合：原文三条要求。 -/
def pc_obstructionSet (k : ℕ) (interp : ∀ f, (Fin (arity f) → A) → A)
    (d : pc_obstructionData (A := A) (Op := Op) (arity := arity)) :
    Set (A × A → Bool) :=
  {e | (∀ x ∈ d, e (x.1.1, x.1.2) = false)
    ∧ (∀ x ∈ d, ∀ p : Term A Op arity,
        e (p.eval interp x.1.1, p.eval interp x.1.2) = true
        ∨ ∃ q ∈ x.2,
          (e (q.eval interp x.1.1, p.eval interp x.1.1) = true
            ∧ e (q.eval interp x.1.2, p.eval interp x.1.2) = true)
          ∨ (e (q.eval interp x.1.1, p.eval interp x.1.2) = true
            ∧ e (q.eval interp x.1.2, p.eval interp x.1.1) = true))
    ∧ ¬ ∃ c : A → Fin k,
        (∀ x ∈ pc_displayed interp d, ∀ y ∈ pc_displayed interp d,
          e (x, y) = true → c x = c y)
        ∧ ∀ x ∈ d, ∃ q ∈ x.2,
            c (q.eval interp x.1.1) ≠ c (q.eval interp x.1.2)}

/-- 固定障碍数据的集合闭：要求 1、3 有限坐标故 clopen，
要求 2 是可数个 clopen 条件之交故闭。 -/
theorem pc_obstructionSet_closed (k : ℕ)
    (interp : ∀ f, (Fin (arity f) → A) → A)
    (d : pc_obstructionData (A := A) (Op := Op) (arity := arity)) :
    IsClosed (pc_obstructionSet k interp d) := by
  classical
  unfold pc_obstructionSet
  rw [Set.setOf_and, Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · -- 要求 1：类不同，clopen。
    refine (pc_isClopen_of_finite_coords
      (F := d.toFinset.image Prod.fst) fun e e' h => ?_).isClosed
    simp only [mem_setOf_eq]
    have h1 : ∀ x ∈ d, e (x.1.1, x.1.2) = e' (x.1.1, x.1.2) := by
      intro x hx
      have := h x.1 (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
      simpa using this
    exact forall_congr' fun x => forall_congr' fun hx => by rw [h1 x hx]
  · -- 要求 2：列表穷尽边族，对每个 p 有限坐标，取交。
    have h_eq : {e : A × A → Bool | ∀ x ∈ d, ∀ p : Term A Op arity,
          e (p.eval interp x.1.1, p.eval interp x.1.2) = true
          ∨ ∃ q ∈ x.2,
            (e (q.eval interp x.1.1, p.eval interp x.1.1) = true
              ∧ e (q.eval interp x.1.2, p.eval interp x.1.2) = true)
            ∨ (e (q.eval interp x.1.1, p.eval interp x.1.2) = true
              ∧ e (q.eval interp x.1.2, p.eval interp x.1.1) = true)}
        = ⋂ x, ⋂ _ : x ∈ d, ⋂ p : Term A Op arity,
          {e : A × A → Bool |
            e (p.eval interp x.1.1, p.eval interp x.1.2) = true
            ∨ ∃ q ∈ x.2,
              (e (q.eval interp x.1.1, p.eval interp x.1.1) = true
                ∧ e (q.eval interp x.1.2, p.eval interp x.1.2) = true)
              ∨ (e (q.eval interp x.1.1, p.eval interp x.1.2) = true
                ∧ e (q.eval interp x.1.2, p.eval interp x.1.1) = true)} := by
      ext e
      simp [mem_iInter]
    rw [h_eq]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun p => ?_
    refine (pc_isClopen_of_finite_coords
      (F := {(p.eval interp x.1.1, p.eval interp x.1.2)} ∪
        x.2.toFinset.biUnion fun q =>
          [(q.eval interp x.1.1, p.eval interp x.1.1),
           (q.eval interp x.1.2, p.eval interp x.1.2),
           (q.eval interp x.1.1, p.eval interp x.1.2),
           (q.eval interp x.1.2, p.eval interp x.1.1)].toFinset) fun e e' h => ?_).isClosed
    simp only [mem_setOf_eq]
    have htr : ∀ e e' : A × A → Bool,
        (∀ z ∈ ({(p.eval interp x.1.1, p.eval interp x.1.2)} ∪
          x.2.toFinset.biUnion fun q =>
            [(q.eval interp x.1.1, p.eval interp x.1.1),
             (q.eval interp x.1.2, p.eval interp x.1.2),
             (q.eval interp x.1.1, p.eval interp x.1.2),
             (q.eval interp x.1.2, p.eval interp x.1.1)].toFinset), e z = e' z) →
        (e (p.eval interp x.1.1, p.eval interp x.1.2) = true
          ∨ ∃ q ∈ x.2,
            (e (q.eval interp x.1.1, p.eval interp x.1.1) = true
              ∧ e (q.eval interp x.1.2, p.eval interp x.1.2) = true)
            ∨ (e (q.eval interp x.1.1, p.eval interp x.1.2) = true
              ∧ e (q.eval interp x.1.2, p.eval interp x.1.1) = true)) →
        (e' (p.eval interp x.1.1, p.eval interp x.1.2) = true
          ∨ ∃ q ∈ x.2,
            (e' (q.eval interp x.1.1, p.eval interp x.1.1) = true
              ∧ e' (q.eval interp x.1.2, p.eval interp x.1.2) = true)
            ∨ (e' (q.eval interp x.1.1, p.eval interp x.1.2) = true
              ∧ e' (q.eval interp x.1.2, p.eval interp x.1.1) = true)) := by
      intro e e' h he
      have hcoord := h
      rcases he with he | ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl (by rw [← hcoord _ (by simp)]; exact he)
      · refine Or.inr ⟨q, hq, Or.inl ⟨?_, ?_⟩⟩
        · rw [← hcoord _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp⟩))]; exact h1
        · rw [← hcoord _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp⟩))]; exact h2
      · refine Or.inr ⟨q, hq, Or.inr ⟨?_, ?_⟩⟩
        · rw [← hcoord _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp⟩))]; exact h1
        · rw [← hcoord _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp⟩))]; exact h2
    exact ⟨htr e e' h, htr e' e fun z hz => (h z hz).symm⟩
  · -- 要求 3：有限染色不可满足，只依赖展示输出间的有限个坐标，clopen。
    refine (pc_isClopen_of_finite_coords
      (F := (pc_displayed interp d).toFinset ×ˢ (pc_displayed interp d).toFinset)
      fun e e' h => ?_).isClosed
    simp only [mem_setOf_eq]
    have htr : ∀ e e' : A × A → Bool,
        (∀ z ∈ ((pc_displayed interp d).toFinset ×ˢ
            (pc_displayed interp d).toFinset), e z = e' z) →
        (¬ ∃ c : A → Fin k,
          (∀ x ∈ pc_displayed interp d, ∀ y ∈ pc_displayed interp d,
            e (x, y) = true → c x = c y)
          ∧ ∀ x ∈ d, ∃ q ∈ x.2,
              c (q.eval interp x.1.1) ≠ c (q.eval interp x.1.2)) →
        (¬ ∃ c : A → Fin k,
          (∀ x ∈ pc_displayed interp d, ∀ y ∈ pc_displayed interp d,
            e' (x, y) = true → c x = c y)
          ∧ ∀ x ∈ d, ∃ q ∈ x.2,
              c (q.eval interp x.1.1) ≠ c (q.eval interp x.1.2)) := by
      intro e e' h he ⟨c, hconst, hsep⟩
      refine he ⟨c, fun x hx y hy hxy => hconst x hx y hy ?_, hsep⟩
      have hcoord := h (x, y) (Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hy⟩)
      exact hcoord.symm.trans hxy
    exact ⟨htr e e' h, htr e' e fun z hz => (h z hz).symm⟩


/-- 编码下商类相等即坐标为真。 -/
theorem pc_mk_eq_iff {interp : ∀ f, (Fin (arity f) → A) → A} {e : A × A → Bool}
    (hρ : IsCongruence interp (fun a b => e (a, b) = true)) (a b : A) :
    pc_mk hρ a = pc_mk hρ b ↔ e (a, b) = true :=
  Quotient.eq

/-- 展示输出的成员刻画。 -/
theorem pc_displayed_mem {interp : ∀ f, (Fin (arity f) → A) → A}
    {d : pc_obstructionData (A := A) (Op := Op) (arity := arity)}
    {x : (A × A) × List (Term A Op arity)} {q : Term A Op arity}
    (hx : x ∈ d) (hq : q ∈ x.2) :
    q.eval interp x.1.1 ∈ pc_displayed interp d
      ∧ q.eval interp x.1.2 ∈ pc_displayed interp d := by
  unfold pc_displayed
  constructor <;>
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨q, hq, by simp⟩⟩

/-- 原文 §3 核心：不 good 当且仅当有有限障碍数据（三条要求）。 -/
theorem pc_not_good_iff_exists_obstruction
    {interp : ∀ f, (Fin (arity f) → A) → A} {k : ℕ} (hk : 0 < k)
    (e : A × A → Bool)
    (hρ : IsCongruence interp (fun a b => e (a, b) = true)) :
    ¬ GoodFor k hρ ↔ ∃ d : pc_obstructionData (A := A) (Op := Op) (arity := arity),
      e ∈ pc_obstructionSet k interp d := by
  classical
  constructor
  · intro hng
    rw [GoodFor, not_forall] at hng
    obtain ⟨L, hng⟩ := hng
    rw [not_imp, not_exists] at hng
    obtain ⟨hfin, hbad⟩ := hng
    -- 只保留类不同的对；每对取穷尽边族的有限多项式列。
    set L' := L.filter (fun x => !e (x.1, x.2)) with hL'
    have hchoose : ∀ x : {x // x ∈ L'}, ∃ M : List (Term A Op arity),
        ∀ p : Term A Op arity,
          pc_mk hρ (p.eval interp x.1.1) ≠ pc_mk hρ (p.eval interp x.1.2) →
          ∃ q ∈ M, (pc_mk hρ (q.eval interp x.1.1), pc_mk hρ (q.eval interp x.1.2))
            = (pc_mk hρ (p.eval interp x.1.1), pc_mk hρ (p.eval interp x.1.2)) := by
      intro x
      exact pc_exists_list_cover (hfin x.1 (List.mem_filter.mp x.2).1)
    choose M hM using hchoose
    set d := L'.attach.map (fun x => (x.1, M x)) with hd
    refine ⟨d, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      have h := (List.mem_filter.mp x.2).2
      simpa using h
    · intro y hy p
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
      by_cases hp : e (p.eval interp x.1.1, p.eval interp x.1.2) = true
      · exact Or.inl hp
      · refine Or.inr ?_
        have hne : pc_mk hρ (p.eval interp x.1.1) ≠ pc_mk hρ (p.eval interp x.1.2) :=
          fun he => hp ((pc_mk_eq_iff hρ _ _).mp he)
        obtain ⟨q, hq, hpair⟩ := hM x p hne
        refine ⟨q, hq, Or.inl ⟨?_, ?_⟩⟩
        · exact (pc_mk_eq_iff hρ _ _).mp (congrArg Prod.fst hpair)
        · exact (pc_mk_eq_iff hρ _ _).mp (congrArg Prod.snd hpair)
    · -- 有限染色若可满足，扩到整个商（展示集外任意），与不 good 矛盾。
      rintro ⟨c, hconst, hsep⟩
      set C : Quotient ⟨(fun a b => e (a, b) = true), hρ.1⟩ → Fin k := fun u =>
        if h : ∃ z ∈ pc_displayed interp d, pc_mk hρ z = u then c h.choose
        else ⟨0, hk⟩ with hC
      have hCkey : ∀ z ∈ pc_displayed interp d, C (pc_mk hρ z) = c z := by
        intro z hz
        simp only [hC]
        rw [dif_pos ⟨z, hz, rfl⟩]
        exact hconst _ (⟨z, hz, rfl⟩ : ∃ w ∈ pc_displayed interp d,
          pc_mk hρ w = pc_mk hρ z).choose_spec.1 z hz
          ((pc_mk_eq_iff hρ _ _).mp
            (⟨z, hz, rfl⟩ : ∃ w ∈ pc_displayed interp d,
              pc_mk hρ w = pc_mk hρ z).choose_spec.2)
      refine hbad C fun x hxL hne => ?_
      have hfalse : e (x.1, x.2) = false := by
        cases h : e (x.1, x.2) with
        | false => rfl
        | true => exact absurd ((pc_mk_eq_iff hρ x.1 x.2).mpr h) hne
      have hxL' : x ∈ L' := List.mem_filter.mpr ⟨hxL, by simp [hfalse]⟩
      have hy : (x, M ⟨x, hxL'⟩) ∈ d :=
        List.mem_map.mpr ⟨⟨x, hxL'⟩, List.mem_attach _ _, rfl⟩
      obtain ⟨q, hq, hsepq⟩ := hsep _ hy
      refine ⟨q, ?_⟩
      rw [hCkey _ (pc_displayed_mem hy hq).1, hCkey _ (pc_displayed_mem hy hq).2]
      exact hsepq
  · rintro ⟨d, hd1, hd2, hd3⟩ hgood
    obtain ⟨c, hc⟩ := hgood (d.map Prod.fst) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      -- 要求 2 蕴含边族含于有限列出对（及交换）中，故有限。
      refine Set.Finite.subset
        (((List.finite_toSet y.2).image (fun q =>
            (pc_mk hρ (q.eval interp y.1.1), pc_mk hρ (q.eval interp y.1.2)))).union
          ((List.finite_toSet y.2).image (fun q =>
            (pc_mk hρ (q.eval interp y.1.2), pc_mk hρ (q.eval interp y.1.1))))) ?_
      rintro z ⟨p, hpne, rfl⟩
      rcases hd2 y hy p with hp | ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact absurd ((pc_mk_eq_iff hρ _ _).mpr hp) hpne
      · exact Or.inl ⟨q, hq, Prod.ext ((pc_mk_eq_iff hρ _ _).mpr h1)
          ((pc_mk_eq_iff hρ _ _).mpr h2)⟩
      · exact Or.inr ⟨q, hq, Prod.ext ((pc_mk_eq_iff hρ _ _).mpr h2)
          ((pc_mk_eq_iff hρ _ _).mpr h1)⟩)
    refine hd3 ⟨fun a => c (pc_mk hρ a), fun x _ y _ hxy => ?_, fun y hy => ?_⟩
    · show c (pc_mk hρ x) = c (pc_mk hρ y)
      rw [(pc_mk_eq_iff hρ x y).mpr hxy]
    · have hne : pc_mk hρ y.1.1 ≠ pc_mk hρ y.1.2 := by
        intro he
        have htrue := (pc_mk_eq_iff hρ _ _).mp he
        rw [hd1 y hy] at htrue
        exact Bool.false_ne_true htrue
      obtain ⟨p, hp⟩ := hc y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩) hne
      rcases hd2 y hy p with hp' | ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact absurd (by rw [(pc_mk_eq_iff hρ _ _).mpr hp']) hp
      · refine ⟨q, hq, ?_⟩
        show c (pc_mk hρ (q.eval interp y.1.1)) ≠ c (pc_mk hρ (q.eval interp y.1.2))
        rw [(pc_mk_eq_iff hρ _ _).mpr h1, (pc_mk_eq_iff hρ _ _).mpr h2]
        exact hp
      · refine ⟨q, hq, ?_⟩
        show c (pc_mk hρ (q.eval interp y.1.1)) ≠ c (pc_mk hρ (q.eval interp y.1.2))
        rw [(pc_mk_eq_iff hρ _ _).mpr h1, (pc_mk_eq_iff hρ _ _).mpr h2]
        exact Ne.symm hp

/-- §3 上界：parafinite 同余集在 ambient 编码空间中是 Σ⁰₃。
固定 k 不 good 是障碍闭集的可数并（Σ⁰₂），good 为 Π⁰₂，
再与同余集（Π⁰₂）相交、对 k 取并。 -/
theorem pc_parafiniteSet_sigma03 [Countable A] [Countable Op]
    (interp : ∀ f, (Fin (arity f) → A) → A) :
    Sigma03 {e : A × A → Bool | IsCongruence interp (fun a b => e (a, b) = true)
      ∧ Parafinite interp (fun a b => e (a, b) = true)} := by
  classical
  have h_eq : {e : A × A → Bool | IsCongruence interp (fun a b => e (a, b) = true)
        ∧ Parafinite interp (fun a b => e (a, b) = true)}
      = ⋃ n, ({e : A × A → Bool | IsCongruence interp (fun a b => e (a, b) = true)}
        ∩ (⋃ d : pc_obstructionData (A := A) (Op := Op) (arity := arity),
            pc_obstructionSet (n + 1) interp d)ᶜ) := by
    ext e
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hρ, hpar⟩
      obtain ⟨k, hk, hgood⟩ := (pc_parafinite_iff_goodFor hρ).mp hpar
      refine ⟨k - 1, hρ, ?_⟩
      have hkk : k - 1 + 1 = k := by omega
      rw [hkk]
      intro hbad
      exact (pc_not_good_iff_exists_obstruction hk e hρ).mpr hbad hgood
    · rintro ⟨n, hρ, hnotbad⟩
      refine ⟨hρ, (pc_parafinite_iff_goodFor hρ).mpr ⟨n + 1, Nat.succ_pos n, ?_⟩⟩
      by_contra hng
      exact hnotbad ((pc_not_good_iff_exists_obstruction (Nat.succ_pos n) e hρ).mp hng)
  rw [h_eq]
  refine pc_sigma03_iUnion_pi02 fun n => pc_pi02_inter (pc_congrSet_pi02 interp) ?_
  exact pc_pi02_compl_of_sigma02
    (pc_sigma02_iUnion fun d => pc_obstructionSet_closed (n + 1) interp d)


end ParafiniteCongruence
