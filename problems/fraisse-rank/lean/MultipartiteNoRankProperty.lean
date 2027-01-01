import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# 整题覆盖说明（中文）

原文 `StrongAmalgamationIsNotEnough.md` §2「非退化反例」全部结论：
有限完全多部图类（非边关系为等价关系）是 Fraïssé 类，具有强融合
（按原文：两边等价类仅当同交 A 的同一类时合并，其余分开）与全扩张
性质（加单点部）；σF 的可数成员恰为可数完全多部图；无限多个无限部
⇒ 秩为 ∞；只有 m 个无限部 ⇒ 序数秩 ≤ ω+m（有限部中的位置秩有限，
m+1 次全扩张请求给出 m+1 个不同部）；特别 ω·2 不实现，秩性质失败。
§1 完全图反例与 Q7.4 在同目录另两文件。

秩递归按原文 Definition 2.3 专化到本类：有限位置 A 上的一点素扩张型
恰为「加入 A 中某点所在的部」或「新部（全扩张，与 A 全邻接）」；
`rank_source_successor` 证明该递归与抽象素扩张挑战等价。
-/

set_option autoImplicit false

namespace MultipartiteNoRankProperty

open SimpleGraph Ordinal
open scoped Classical

universe u v

/-- 等价关系 r 给出的完全多部图：相异且不同部才相邻。 -/
def graphOf {V : Type u} (r : Setoid V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ r.r x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hr => h.2 (r.iseqv.symm hr)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graphOf_adj {V : Type u} (r : Setoid V) (x y : V) :
    (graphOf r).Adj x y ↔ x ≠ y ∧ ¬ r.r x y := Iff.rfl

/-- 有限完全多部图类。 -/
def InClass {V : Type u} (G : SimpleGraph V) : Prop :=
  Finite V ∧ ∃ r : Setoid V, G = graphOf r

/-- 限制等价关系到子集。 -/
def restrictSetoid {V : Type u} (r : Setoid V) (s : Set V) : Setoid s where
  r a b := r.r a.val b.val
  iseqv := ⟨fun a => r.iseqv.refl a.val, fun h => r.iseqv.symm h,
    fun h₁ h₂ => r.iseqv.trans h₁ h₂⟩

/-- 沿双射拉回等价关系。 -/
def comapSetoid {V : Type u} {W : Type v} (e : W ≃ V) (r : Setoid V) :
    Setoid W where
  r x y := r.r (e x) (e y)
  iseqv := ⟨fun x => r.iseqv.refl _, fun h => r.iseqv.symm h,
    fun h₁ h₂ => r.iseqv.trans h₁ h₂⟩

/-- 不交并上的等价关系：跨边不同部。 -/
def sumSetoid {V : Type u} {W : Type v} (r : Setoid V) (s : Setoid W) :
    Setoid (V ⊕ W) where
  r x y := match x, y with
    | Sum.inl a, Sum.inl b => r.r a b
    | Sum.inr a, Sum.inr b => s.r a b
    | _, _ => False
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | a)
      · exact r.iseqv.refl a
      · exact s.iseqv.refl a
    · rintro (a | a) (b | b) h <;>
        first | exact r.iseqv.symm h | exact s.iseqv.symm h | exact False.elim h
    · rintro (a | a) (b | b) (c | c) h₁ h₂ <;>
        first | exact r.iseqv.trans h₁ h₂ | exact s.iseqv.trans h₁ h₂ |
          exact False.elim h₁ | exact False.elim h₂

theorem induce_graphOf {V : Type u} (r : Setoid V) (s : Set V) :
    (graphOf r).induce s = graphOf (restrictSetoid r s) := by
  ext a b
  exact ⟨fun h => ⟨fun he => h.1 (congrArg Subtype.val he), h.2⟩,
    fun h => ⟨fun he => h.1 (Subtype.ext he), h.2⟩⟩

theorem class_hereditary {V : Type u} {G : SimpleGraph V}
    (hG : InClass G) (s : Set V) : InClass (G.induce s) := by
  obtain ⟨hfin, r, rfl⟩ := hG
  haveI := hfin
  exact ⟨inferInstance, _, induce_graphOf r s⟩

theorem class_iso_closed {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : InClass G) (e : G ≃g H) :
    InClass H := by
  obtain ⟨hfin, r, rfl⟩ := hG
  refine ⟨Finite.of_injective e.symm e.symm.injective, comapSetoid e.symm r, ?_⟩
  ext x y
  have h := e.symm.map_rel_iff (a := x) (b := y)
  simp only [graphOf_adj] at h ⊢
  rw [← h]
  exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg e.symm he), hr⟩,
    fun ⟨hne, hr⟩ => ⟨fun he => hne (by rw [← e.apply_symm_apply x,
      ← e.apply_symm_apply y, he]), hr⟩⟩

/-- 每个同构型有 Fin n 上的代表元（故同构型至多可数）。 -/
theorem class_representative {V : Type u} {G : SimpleGraph V} (hG : InClass G) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), InClass H ∧ Nonempty (G ≃g H) := by
  classical
  obtain ⟨hfin, r, rfl⟩ := hG
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, graphOf (comapSetoid e.symm r),
    ⟨inferInstance, _, rfl⟩, ⟨?_⟩⟩
  exact { e with
    map_rel_iff' := by
      intro a b
      simp only [graphOf_adj, comapSetoid, Equiv.symm_apply_apply]
      exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg e he), hr⟩,
        fun ⟨hne, hr⟩ => ⟨fun he => hne (e.injective he), hr⟩⟩ }

theorem class_arbitrarily_large (n : ℕ) :
    InClass (completeGraph (Fin n)) := by
  refine ⟨inferInstance, ⟨Eq, eq_equivalence⟩, ?_⟩
  ext x y
  simp [graphOf_adj]

/-- 嵌入在完全多部图间保持且反映「同部」。 -/
theorem embedding_rel_iff {V : Type u} {W : Type v} {r : Setoid V} {s : Setoid W}
    (f : graphOf r ↪g graphOf s) (a a' : V) :
    s.r (f a) (f a') ↔ r.r a a' := by
  by_cases h : a = a'
  · subst h; exact ⟨fun _ => r.iseqv.refl a, fun _ => s.iseqv.refl _⟩
  · have hne : f a ≠ f a' := fun he => h (f.injective he)
    have hadj := f.map_rel_iff (a := a) (b := a')
    simp only [graphOf_adj] at hadj
    constructor
    · intro hs
      by_contra hr
      exact (hadj.mpr ⟨h, hr⟩).2 hs
    · intro hr
      by_contra hs
      exact (hadj.mp ⟨hne, hs⟩).2 hr

/-- 两有限完全多部图可联合嵌入（不交并，跨边全连）。 -/
theorem joint_embedding {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : InClass G) (hH : InClass H) :
    ∃ (Z : Type u) (J : SimpleGraph Z), InClass J ∧
      Nonempty (G ↪g J) ∧ Nonempty (H ↪g J) := by
  obtain ⟨hfinV, r, rfl⟩ := hG
  obtain ⟨hfinW, s, rfl⟩ := hH
  letI : Finite V := hfinV; letI : Finite W := hfinW
  letI := Fintype.ofFinite V; letI := Fintype.ofFinite W
  refine ⟨V ⊕ W, graphOf (sumSetoid r s), ⟨inferInstance, _, rfl⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact ⟨⟨Sum.inl, Sum.inl_injective⟩, by
      intro a b; simp [graphOf_adj, sumSetoid]⟩
  · exact ⟨⟨Sum.inr, Sum.inr_injective⟩, by
      intro a b; simp [graphOf_adj, sumSetoid]⟩

/-- 强融合的键：B 侧类照旧；C 侧新点若其类交 A 则并入 A 对应 B 类，
否则自成一类（原文的合并规则）。 -/
noncomputable def amalgamKey {A B C : Type u} (rB : Setoid B) (rC : Setoid C)
    (f : A → B) (g : A → C) :
    B ⊕ {c : C // c ∉ Set.range g} → Quotient rB ⊕ Quotient rC
  | Sum.inl b => Sum.inl (Quotient.mk rB b)
  | Sum.inr c =>
      if h : ∃ a, rC.r (g a) c.val then
        Sum.inl (Quotient.mk rB (f (Classical.choose h)))
      else Sum.inr (Quotient.mk rC c.val)

def amalgamSetoid {A B C : Type u} (rB : Setoid B) (rC : Setoid C)
    (f : A → B) (g : A → C) : Setoid (B ⊕ {c : C // c ∉ Set.range g}) :=
  ⟨fun x y => amalgamKey rB rC f g x = amalgamKey rB rC f g y,
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

def StrongAmalgamation : Prop :=
  ∀ {A B C : Type u} {G : SimpleGraph A} {H : SimpleGraph B} {I : SimpleGraph C},
    InClass G → InClass H → InClass I →
      ∀ (f : G ↪g H) (g : G ↪g I),
        ∃ (D : Type u) (J : SimpleGraph D), InClass J ∧
          ∃ (i : H ↪g J) (j : I ↪g J),
            (∀ a, i (f a) = j (g a)) ∧
            (∀ b c, i b = j c → ∃ a, f a = b ∧ g a = c)

theorem strong_amalgamation : StrongAmalgamation.{u} := by
  classical
  intro A B C G H I hG hH hI f g
  obtain ⟨hfinA, rA, rfl⟩ := hG
  obtain ⟨hfinB, rB, rfl⟩ := hH
  obtain ⟨hfinC, rC, rfl⟩ := hI
  letI : Finite B := hfinB; letI : Finite C := hfinC
  letI := Fintype.ofFinite B; letI := Fintype.ofFinite C
  -- 同部在两嵌入下保持反映
  have hf : ∀ a a', rB.r (f a) (f a') ↔ rA.r a a' :=
    fun a a' => embedding_rel_iff f a a'
  have hg : ∀ a a', rC.r (g a) (g a') ↔ rA.r a a' :=
    fun a a' => embedding_rel_iff g a a'
  let D := B ⊕ {c : C // c ∉ Set.range g}
  let rr : C → D := fun c =>
    if h : c ∈ Set.range g then Sum.inl (f (Classical.choose h))
    else Sum.inr ⟨c, h⟩
  have rr_inj : Function.Injective rr := by
    intro c d heq
    by_cases hc : c ∈ Set.range g <;> by_cases hd : d ∈ Set.range g
    · have h : f (Classical.choose hc) = f (Classical.choose hd) :=
        Sum.inl.inj (by simpa only [rr, dite_eq_left hc, dite_eq_left hd] using heq)
      have hh := congrArg g (f.injective h)
      exact (Classical.choose_spec hc).symm.trans
        (hh.trans (Classical.choose_spec hd))
    · simp only [rr, dite_eq_left hc, dite_eq_right hd] at heq; cases heq
    · simp only [rr, dite_eq_right hc, dite_eq_left hd] at heq; cases heq
    · have h : (⟨c, hc⟩ : {x : C // x ∉ Set.range g}) = ⟨d, hd⟩ :=
        Sum.inr.inj (by simpa only [rr, dite_eq_right hc, dite_eq_right hd] using heq)
      exact congrArg Subtype.val h
  -- 键在 C 侧的刻画
  have key_rr : ∀ c, amalgamKey rB rC f g (rr c) =
      if h : ∃ a, rC.r (g a) c then
        Sum.inl (Quotient.mk rB (f (Classical.choose h)))
      else Sum.inr (Quotient.mk rC c) := by
    intro c
    by_cases hc : c ∈ Set.range g
    · have hc0 := hc
      obtain ⟨a₀, ha₀⟩ := hc0
      have hex : ∃ a, rC.r (g a) c := ⟨a₀, ha₀.symm ▸ rC.iseqv.refl (g a₀)⟩
      rw [dif_pos hex]
      have h1 : rr c = Sum.inl (f (Classical.choose (show ∃ a, g a = c from hc))) := dif_pos hc
      rw [h1]
      show Sum.inl (Quotient.mk rB (f (Classical.choose (show ∃ a, g a = c from hc)))) = _
      congr 1
      apply Quotient.sound
      apply (hf _ _).mpr
      apply (hg _ _).mp
      rw [Classical.choose_spec hc]
      exact rC.iseqv.symm (Classical.choose_spec hex)
    · have h1 : rr c = Sum.inr ⟨c, hc⟩ := dif_neg hc
      rw [h1]
      rfl
  -- 融合关系限制到 C 侧恰为 rC
  have rel_rr : ∀ c c', amalgamKey rB rC f g (rr c) =
      amalgamKey rB rC f g (rr c') ↔ rC.r c c' := by
    intro c c'
    rw [key_rr c, key_rr c']
    by_cases h : ∃ a, rC.r (g a) c <;> by_cases h' : ∃ a, rC.r (g a) c'
    · rw [dif_pos h, dif_pos h']
      constructor
      · intro he
        have hq : Quotient.mk rB (f (Classical.choose h)) =
            Quotient.mk rB (f (Classical.choose h')) := Sum.inl.inj he
        have hr : rA.r (Classical.choose h) (Classical.choose h') :=
          (hf _ _).mp (Quotient.exact hq)
        exact rC.iseqv.trans (rC.iseqv.symm (Classical.choose_spec h))
          (rC.iseqv.trans ((hg _ _).mpr hr) (Classical.choose_spec h'))
      · intro hr
        congr 1
        apply Quotient.sound
        apply (hf _ _).mpr
        apply (hg _ _).mp
        exact rC.iseqv.trans (Classical.choose_spec h)
          (rC.iseqv.trans hr (rC.iseqv.symm (Classical.choose_spec h')))
    · rw [dif_pos h, dif_neg h']
      constructor
      · intro he; cases he
      · intro hr
        exact absurd ⟨Classical.choose h,
          rC.iseqv.trans (Classical.choose_spec h) hr⟩ h'
    · rw [dif_neg h, dif_pos h']
      constructor
      · intro he; cases he
      · intro hr
        exact absurd ⟨Classical.choose h',
          rC.iseqv.trans (Classical.choose_spec h') (rC.iseqv.symm hr)⟩ h
    · rw [dif_neg h, dif_neg h']
      exact ⟨fun he => Quotient.exact (Sum.inr.inj he),
        fun hr => by rw [Quotient.sound hr]⟩
  refine ⟨D, graphOf (amalgamSetoid rB rC f g), ⟨inferInstance, _, rfl⟩, ?_⟩
  let i : graphOf rB ↪g graphOf (amalgamSetoid rB rC f g) :=
    ⟨⟨Sum.inl, Sum.inl_injective⟩, by
      intro b b'
      change (graphOf (amalgamSetoid rB rC f g)).Adj (Sum.inl b) (Sum.inl b') ↔ _
      simp only [graphOf_adj, amalgamSetoid, amalgamKey, Sum.inl.injEq,
        Quotient.eq]
      exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg Sum.inl he), hr⟩,
        fun ⟨hne, hr⟩ => ⟨fun he => hne (Sum.inl.inj he), hr⟩⟩⟩
  let j : graphOf rC ↪g graphOf (amalgamSetoid rB rC f g) :=
    ⟨⟨rr, rr_inj⟩, by
      intro c c'
      change (graphOf (amalgamSetoid rB rC f g)).Adj (rr c) (rr c') ↔ _
      simp only [graphOf_adj]
      exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg rr he),
          fun hrel => hr ((rel_rr c c').mpr hrel)⟩,
        fun ⟨hne, hr⟩ => ⟨fun he => hne (rr_inj he),
          fun (hrel : amalgamKey rB rC f g (rr c) =
            amalgamKey rB rC f g (rr c')) =>
            hr ((rel_rr c c').mp hrel)⟩⟩⟩
  refine ⟨i, j, ?_, ?_⟩
  · intro a
    show Sum.inl (f a) = rr (g a)
    have h : g a ∈ Set.range g := ⟨a, rfl⟩
    have he : Classical.choose h = a := g.injective (Classical.choose_spec h)
    simp [rr, h, he]
  · intro b c heq
    change Sum.inl b = rr c at heq
    by_cases hc : c ∈ Set.range g
    · have h1 : rr c = Sum.inl (f (Classical.choose (show ∃ a, g a = c from hc))) := dif_pos hc
      have hh : b = f (Classical.choose (show ∃ a, g a = c from hc)) := by
        apply Sum.inl.inj
        rw [← h1]; exact heq
      exact ⟨Classical.choose (show ∃ a, g a = c from hc), hh.symm, Classical.choose_spec hc⟩
    · have h1 : rr c = Sum.inr ⟨c, hc⟩ := dif_neg hc
      rw [h1] at heq
      cases heq

/-- 全扩张：加一个单点部，新点与旧点全邻接。 -/
def optionSetoid {V : Type u} (r : Setoid V) : Setoid (Option V) where
  r x y := match x, y with
    | Option.some a, Option.some b => r.r a b
    | Option.none, Option.none => True
    | _, _ => False
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | a)
      · trivial
      · exact r.iseqv.refl a
    · rintro (a | a) (b | b) h <;>
        first | exact r.iseqv.symm h | trivial | exact False.elim h
    · rintro (a | a) (b | b) (c | c) h₁ h₂ <;>
        first | exact r.iseqv.trans h₁ h₂ | trivial |
          exact False.elim h₁ | exact False.elim h₂

def FullExtensionProperty : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V}, InClass G →
    ∃ (W : Type u) (H : SimpleGraph W), InClass H ∧
      ∃ (e : G ↪g H) (x : W), x ∉ Set.range e ∧
        (∀ y, y = x ∨ y ∈ Set.range e) ∧ ∀ a, H.Adj x (e a)

theorem full_extension : FullExtensionProperty.{u} := by
  intro V G hG
  obtain ⟨hfin, r, rfl⟩ := hG
  haveI : Finite V := hfin
  haveI : Fintype V := Fintype.ofFinite V
  refine ⟨Option V, graphOf (optionSetoid r),
    ⟨Finite.of_fintype (Option V), _, rfl⟩, ?_⟩
  let e : graphOf r ↪g graphOf (optionSetoid r) :=
    ⟨⟨Option.some, Option.some_injective V⟩, by
      intro a b; simp [graphOf_adj, optionSetoid]⟩
  refine ⟨e, none, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    change some a = none at ha
    contradiction
  · intro y
    cases y with
    | none => exact Or.inl rfl
    | some y => exact Or.inr ⟨y, rfl⟩
  · intro a
    exact ⟨by simp, by change ¬False; exact not_false⟩

/-- σF 成员：可数且为有限类成员的升链并。 -/
def SigmaMember {X : Type u} [DecidableEq X] (G : SimpleGraph X) : Prop :=
  Countable X ∧ ∃ chain : ℕ → Finset X,
    Monotone chain ∧ (∀ x, ∃ n, x ∈ chain n) ∧
      ∀ n, InClass (G.induce (chain n : Set X))

theorem sigma_member_multipartite {X : Type u} [DecidableEq X]
    {G : SimpleGraph X} (h : SigmaMember G) :
    ∃ r : Setoid X, G = graphOf r := by
  obtain ⟨_, cs, hm, hu, hc⟩ := h
  -- 非边（或相等）即同部；传递性由含三点的链成员给出
  let r : Setoid X := ⟨fun x y => x = y ∨ ¬ G.Adj x y, by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | hxy)
      · exact Or.inl rfl
      · exact Or.inr (fun hyx => hxy (G.adj_symm hyx))
    · rintro x y z (rfl | hxy) (rfl | hyz)
      · exact Or.inl rfl
      · exact Or.inr hyz
      · exact Or.inr hxy
      · by_cases hxz : x = z
        · exact Or.inl hxz
        · refine Or.inr (fun hadj => ?_)
          obtain ⟨i, hi⟩ := hu x
          obtain ⟨j, hj⟩ := hu y
          obtain ⟨k, hk⟩ := hu z
          let n := max (max i j) k
          have hx : x ∈ cs n := hm (le_trans (le_max_left _ _) (le_max_left _ _)) hi
          have hy : y ∈ cs n := hm (le_trans (le_max_right _ _) (le_max_left _ _)) hj
          have hz : z ∈ cs n := hm (le_max_right _ _) hk
          obtain ⟨_, s, hs⟩ := hc n
          have hxy' : s.r ⟨x, hx⟩ ⟨y, hy⟩ := by
            by_contra hcon
            apply hxy
            have : (G.induce (cs n : Set X)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
              rw [hs]
              exact ⟨fun he => hcon (he ▸ s.iseqv.refl _), hcon⟩
            exact this
          have hyz' : s.r ⟨y, hy⟩ ⟨z, hz⟩ := by
            by_contra hcon
            apply hyz
            have : (G.induce (cs n : Set X)).Adj ⟨y, hy⟩ ⟨z, hz⟩ := by
              rw [hs]
              exact ⟨fun he => hcon (he ▸ s.iseqv.refl _), hcon⟩
            exact this
          have hxz' := s.iseqv.trans hxy' hyz'
          have : (G.induce (cs n : Set X)).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hadj
          rw [hs] at this
          exact this.2 hxz'⟩
  refine ⟨r, ?_⟩
  ext x y
  simp only [graphOf_adj]
  constructor
  · intro hadj
    exact ⟨G.ne_of_adj hadj, by
      rintro (rfl | hna)
      · exact G.ne_of_adj hadj rfl
      · exact hna hadj⟩
  · rintro ⟨hne, hr⟩
    by_contra hna
    exact hr (Or.inr hna)

theorem multipartite_is_sigma_member {X : Type u} [DecidableEq X] [Countable X]
    (r : Setoid X) : SigmaMember (graphOf r) := by
  classical
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat X
  let cut : ℕ → Set X := fun n => code ⁻¹' Set.Iic n
  have hcut : ∀ n, (cut n).Finite := fun n =>
    (Set.finite_Iic n).preimage_embedding ⟨code, hcode⟩
  let cs : ℕ → Finset X := fun n => (hcut n).toFinset
  refine ⟨inferInstance, cs, ?_, ?_, ?_⟩
  · intro i j hij x hx
    have hm : x ∈ cut i := (hcut i).mem_toFinset.mp hx
    exact (hcut j).mem_toFinset.mpr
      (show code x ≤ j from (show code x ≤ i from hm).trans hij)
  · intro x
    refine ⟨code x, (hcut (code x)).mem_toFinset.mpr ?_⟩
    change code x ≤ code x
    exact le_rfl
  · intro n
    rw [induce_graphOf]
    exact ⟨Finite.of_fintype _, _, rfl⟩

theorem sigma_member_iff {X : Type u} [DecidableEq X] {G : SimpleGraph X} :
    SigmaMember G ↔ Countable X ∧ ∃ r : Setoid X, G = graphOf r := by
  constructor
  · intro h; exact ⟨h.1, sigma_member_multipartite h⟩
  · rintro ⟨hc, r, rfl⟩
    exact multipartite_is_sigma_member r

/-- 位置 A 上的一点素扩张型：none = 新部（全扩张），
some a = 加入 a 所在的部。 -/
def RealizesType {X : Type u} (r : Setoid X) (A : Finset X)
    (t : Option {a // a ∈ A}) (x : X) : Prop :=
  x ∉ A ∧ t.elim (∀ a ∈ A, ¬ r.r x a) (fun a => r.r x a.val)

/-- 秩 ≥ α：挑战者任选更小序数与素扩张型，应答者实现之。 -/
def RankGE {X : Type u} [DecidableEq X] (r : Setoid X)
    (alpha : Ordinal.{v}) (A : Finset X) : Prop :=
  ∀ beta, beta < alpha → ∀ t : Option {a // a ∈ A},
    ∃ x, RealizesType r A t x ∧ RankGE r beta (insert x A)
termination_by alpha
decreasing_by assumption

theorem rank_zero {X : Type u} [DecidableEq X] (r : Setoid X) (A : Finset X) :
    RankGE r (0 : Ordinal.{v}) A := by
  rw [RankGE]
  intro beta h
  exact False.elim (not_lt_zero h)

theorem rank_monotone {X : Type u} [DecidableEq X] (r : Setoid X)
    {alpha beta : Ordinal.{v}} (hab : beta ≤ alpha) {A : Finset X}
    (h : RankGE r alpha A) : RankGE r beta A := by
  rw [RankGE] at h ⊢
  intro gamma hg
  exact h gamma (lt_of_lt_of_le hg hab)

theorem rank_succ {X : Type u} [DecidableEq X] (r : Setoid X)
    (alpha : Ordinal.{v}) (A : Finset X) :
    RankGE r (Order.succ alpha) A ↔
      ∀ t : Option {a // a ∈ A},
        ∃ x, RealizesType r A t x ∧ RankGE r alpha (insert x A) := by
  rw [RankGE]
  constructor
  · intro h
    exact h alpha (Order.lt_succ_iff.mpr le_rfl)
  · intro h beta hb t
    obtain ⟨x, hx, hr⟩ := h t
    exact ⟨x, hx, rank_monotone r (Order.le_of_lt_succ hb) hr⟩

theorem rank_limit {X : Type u} [DecidableEq X] (r : Setoid X)
    (alpha : Ordinal.{v}) (A : Finset X) (hlim : Order.IsSuccLimit alpha) :
    RankGE r alpha A ↔ ∀ beta < alpha, RankGE r beta A := by
  constructor
  · intro h beta hb
    exact rank_monotone r hb.le h
  · intro h
    rw [RankGE]
    intro beta hb
    exact (rank_succ r beta A).mp (h _ (hlim.succ_lt hb))

def RankIs {X : Type u} [DecidableEq X] (r : Setoid X)
    (alpha : Ordinal.{v}) (A : Finset X) : Prop :=
  RankGE r alpha A ∧ ¬ RankGE r (Order.succ alpha) A

def InfiniteRank {X : Type u} [DecidableEq X] (r : Setoid X) (A : Finset X) :
    Prop :=
  ∀ alpha : Ordinal.{v}, RankGE r alpha A

/-- 位置 A 的诱导等价关系。 -/
def posSetoid {X : Type u} (r : Setoid X) (A : Finset X) :
    Setoid {a // a ∈ A} :=
  ⟨fun a b => r.r a.val b.val, ⟨fun a => r.iseqv.refl a.val,
    fun h => r.iseqv.symm h, fun h₁ h₂ => r.iseqv.trans h₁ h₂⟩⟩

/-- 素扩张型 t 的典范一点扩张：新点加入指定部，或自成新部。 -/
def primeSetoid {X : Type u} (r : Setoid X) (A : Finset X)
    (t : Option {a // a ∈ A}) : Setoid (Option {a // a ∈ A}) where
  r x y := match x, y with
    | Option.some a, Option.some b => r.r a.val b.val
    | Option.none, Option.none => True
    | Option.none, Option.some b => ∃ a₀, t = some a₀ ∧ r.r a₀.val b.val
    | Option.some b, Option.none => ∃ a₀, t = some a₀ ∧ r.r a₀.val b.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (b | b)
      · trivial
      · exact r.iseqv.refl b.val
    · rintro (b | b) (c | c) h <;>
        first | exact r.iseqv.symm h | trivial | exact h
    · rintro (b | b) (c | c) (d | d) h₁ h₂ <;>
        first
          | exact r.iseqv.trans h₁ h₂
          | trivial
          | exact h₁
          | exact h₂
          | (obtain ⟨a₀, ha₀, hr₁⟩ := h₁
             obtain ⟨a₁, ha₁, hr₂⟩ := h₂
             rw [ha₀] at ha₁
             injection ha₁ with h
             subst h
             exact r.iseqv.trans (r.iseqv.symm hr₁) hr₂)
          | (obtain ⟨a₀, ha₀, hr⟩ := h₁
             exact ⟨a₀, ha₀, r.iseqv.trans hr h₂⟩)
          | (obtain ⟨a₀, ha₀, hr⟩ := h₂
             exact ⟨a₀, ha₀, r.iseqv.trans hr (r.iseqv.symm h₁)⟩)

/-- 秩递归后继步恰为原文的抽象素扩张挑战：任一素扩张（一点扩张的
完全多部图）须在 X 中实现且秩下降。 -/
theorem rank_source_successor {X : Type u} [DecidableEq X] (r : Setoid X)
    (alpha : Ordinal.{u}) (A : Finset X) :
    RankGE r (Order.succ alpha) A ↔
      ∀ (Y : Type u) (s : Setoid Y)
        (e : graphOf (posSetoid r A) ↪g graphOf s) (y : Y),
        y ∉ Set.range e → (∀ z, z = y ∨ z ∈ Set.range e) →
        ∃ x, (∃ g : graphOf s ↪g graphOf r,
            (∀ a, g (e a) = a.val) ∧ g y = x ∧
            ∀ z, z ∈ Set.range g ↔ z ∈ insert x A) ∧
          x ∉ A ∧ RankGE r alpha (insert x A) := by
  classical
  rw [rank_succ]
  constructor
  · intro h Y s e y hy hall
    -- 由抽象扩张读出型 t，并实现之
    suffices key : ∃ t x, RealizesType r A t x ∧
        RankGE r alpha (insert x A) ∧ ∀ a, r.r x a.val ↔ s.r y (e a) by
      obtain ⟨t, x, hx, hrank, hrel⟩ := key
      let gfun : Y → X := fun z =>
        if hz : z = y then x
        else (Classical.choose ((hall z).resolve_left hz)).val
      have hg_y : gfun y = x := dif_pos rfl
      have hg_fix : ∀ a, gfun (e a) = a.val := by
        intro a
        have hne : e a ≠ y := fun he => hy ⟨a, he⟩
        show (if hz : e a = y then x
          else (Classical.choose ((hall (e a)).resolve_left hz)).val) = a.val
        rw [dif_neg hne]
        have hspec := Classical.choose_spec ((hall (e a)).resolve_left hne)
        have : Classical.choose ((hall (e a)).resolve_left hne) = a :=
          e.injective hspec
        rw [this]
      have hg_ne : ∀ z (hz : z ≠ y),
          gfun z = (Classical.choose ((hall z).resolve_left hz)).val :=
        fun z hz => dif_neg hz
      have hg_inj : Function.Injective gfun := by
        intro z z' heq
        by_cases hz : z = y <;> by_cases hz' : z' = y
        · rw [hz, hz']
        · subst hz
          rw [hg_y, hg_ne z' hz'] at heq
          exact False.elim (hx.1 (heq.symm ▸
            (Classical.choose ((hall z').resolve_left hz')).property))
        · subst hz'
          rw [hg_y, hg_ne z hz] at heq
          exact False.elim (hx.1 (heq ▸
            (Classical.choose ((hall z).resolve_left hz)).property))
        · rw [hg_ne z hz, hg_ne z' hz'] at heq
          have hchoose : Classical.choose ((hall z).resolve_left hz) =
              Classical.choose ((hall z').resolve_left hz') :=
            Subtype.ext heq
          have h1 := Classical.choose_spec ((hall z).resolve_left hz)
          have h2 := Classical.choose_spec ((hall z').resolve_left hz')
          rw [hchoose] at h1
          exact h1.symm.trans h2
      have rel_g : ∀ z z', r.r (gfun z) (gfun z') ↔ s.r z z' := by
        intro z z'
        by_cases hz : z = y <;> by_cases hz' : z' = y
        · subst hz; subst hz'
          rw [hg_y]
          exact ⟨fun _ => s.iseqv.refl _, fun _ => r.iseqv.refl x⟩
        · subst hz
          obtain ⟨a', ha'⟩ := (hall z').resolve_left hz'
          rw [hg_y, ← ha', hg_fix a']
          exact hrel a'
        · subst hz'
          obtain ⟨a, ha⟩ := (hall z).resolve_left hz
          rw [hg_y, ← ha, hg_fix a]
          exact ⟨fun hr => s.iseqv.symm ((hrel a).mp (r.iseqv.symm hr)),
            fun hs => r.iseqv.symm ((hrel a).mpr (s.iseqv.symm hs))⟩
        · obtain ⟨a, ha⟩ := (hall z).resolve_left hz
          obtain ⟨a', ha'⟩ := (hall z').resolve_left hz'
          rw [← ha, ← ha', hg_fix a, hg_fix a']
          exact (embedding_rel_iff e a a').symm
      let g : graphOf s ↪g graphOf r := ⟨⟨gfun, hg_inj⟩, by
        intro z z'
        change (graphOf r).Adj (gfun z) (gfun z') ↔ (graphOf s).Adj z z'
        simp only [graphOf_adj]
        exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg gfun he),
            fun hs => hr ((rel_g z z').mpr hs)⟩,
          fun ⟨hne, hr⟩ => ⟨fun he => hne (hg_inj he),
            fun hrr => hr ((rel_g z z').mp hrr)⟩⟩⟩
      refine ⟨x, ⟨g, hg_fix, hg_y, ?_⟩, hx.1, hrank⟩
      intro w
      constructor
      · rintro ⟨z, hz⟩
        change gfun z = w at hz
        by_cases hzy : z = y
        · subst hzy
          rw [hg_y] at hz
          exact Finset.mem_insert.mpr (Or.inl hz.symm)
        · rw [hg_ne z hzy] at hz
          exact Finset.mem_insert.mpr (Or.inr (hz ▸
            (Classical.choose ((hall z).resolve_left hzy)).property))
      · intro hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ⟨y, hg_y⟩
        · exact ⟨e ⟨w, hw⟩, hg_fix ⟨w, hw⟩⟩
    by_cases hfull : ∀ a, ¬ s.r y (e a)
    · obtain ⟨x, hx, hrank⟩ := h none
      exact ⟨none, x, hx, hrank, fun a =>
        ⟨fun hr => absurd hr (hx.2 a.val a.property),
         fun hs => absurd hs (hfull a)⟩⟩
    · push Not at hfull
      obtain ⟨a₀, ha₀⟩ := hfull
      obtain ⟨x, hx, hrank⟩ := h (some a₀)
      refine ⟨some a₀, x, hx, hrank, fun a => ⟨fun hr => ?_, fun hs => ?_⟩⟩
      · exact s.iseqv.trans ha₀ ((embedding_rel_iff e a₀ a).mpr
          (r.iseqv.trans (r.iseqv.symm hx.2) hr))
      · exact r.iseqv.trans hx.2 ((embedding_rel_iff e a₀ a).mp
          (s.iseqv.trans (s.iseqv.symm ha₀) hs))
  · intro h t
    let e : graphOf (posSetoid r A) ↪g graphOf (primeSetoid r A t) :=
      ⟨⟨Option.some, Option.some_injective _⟩, by
        intro a b
        change (graphOf (primeSetoid r A t)).Adj (some a) (some b) ↔
          (graphOf (posSetoid r A)).Adj a b
        simp only [graphOf_adj, primeSetoid, posSetoid, Option.some_inj]
        exact ⟨fun ⟨hne, hr⟩ => ⟨fun he => hne (congrArg some he), hr⟩,
          fun ⟨hne, hr⟩ => ⟨fun he => hne (Option.some.inj he), hr⟩⟩⟩
    obtain ⟨x, ⟨g, hgfix, hgy, _⟩, hxA, hrank⟩ := h (Option {a // a ∈ A})
      (primeSetoid r A t) e none
      (by rintro ⟨a, ha⟩; cases ha)
      (fun z => by cases z with
        | none => exact Or.inl rfl
        | some a => exact Or.inr ⟨a, rfl⟩)
    refine ⟨x, ⟨hxA, ?_⟩, hrank⟩
    cases t with
    | none =>
      intro a ha
      by_contra hrx
      have hadj : (graphOf (primeSetoid r A none)).Adj none (some ⟨a, ha⟩) :=
        ⟨by simp, by rintro ⟨a₀, ha₀, -⟩; cases ha₀⟩
      have hadj2 := (g.map_rel_iff (a := none) (b := some ⟨a, ha⟩)).mpr hadj
      rw [hgy] at hadj2
      have hga := hgfix ⟨a, ha⟩
      change g (some ⟨a, ha⟩) = a at hga
      rw [hga] at hadj2
      exact hadj2.2 hrx
    | some a₀ =>
      by_contra hrx
      have hadj : (graphOf r).Adj x a₀.val :=
        ⟨fun he => hxA (he ▸ a₀.property), hrx⟩
      have hadj2 := (g.map_rel_iff (a := none) (b := some a₀)).mp
        (show (graphOf r).Adj (g none) (g (some a₀)) from by
          rw [hgy]
          have hga := hgfix a₀
          change g (some a₀) = a₀.val at hga
          rw [hga]; exact hadj)
      exact hadj2.2 ⟨a₀, rfl, r.iseqv.refl a₀.val⟩

/-- x 所在的部。 -/
def part {X : Type u} (r : Setoid X) (x : X) : Set X := {y | r.r y x}

theorem part_eq {X : Type u} (r : Setoid X) (x : X) :
    part r x = {y | Quotient.mk r y = Quotient.mk r x} := by
  ext y
  simp [part, Quotient.eq]

/-- 无限部的集合（以商类型计）。 -/
def infiniteParts {X : Type u} (r : Setoid X) : Set (Quotient r) :=
  {q | {y | Quotient.mk r y = q}.Infinite}

/-- 无限多个无限部 ⇒ 秩 ∞：应答者始终留在无限部内，
全扩张请求用未触及的无限部应答（原文 §2）。 -/
theorem infinite_rank_of_many {X : Type u} [DecidableEq X] (r : Setoid X)
    (hinf : (infiniteParts r).Infinite) (A : Finset X)
    (hA : ∀ a ∈ A, (part r a).Infinite) : InfiniteRank r A := by
  intro alpha
  induction alpha using WellFoundedLT.induction generalizing A with
  | ind alpha ih =>
    rw [RankGE]
    intro beta hb t
    cases t with
    | none =>
      obtain ⟨q, hq, hqA⟩ := hinf.exists_notMem_finset (A.image (Quotient.mk r))
      obtain ⟨x, hx⟩ := Quotient.exists_rep q
      have hxA : x ∉ A := fun hxA =>
        hqA (Finset.mem_image.mpr ⟨x, hxA, hx⟩)
      refine ⟨x, ⟨hxA, ?_⟩, ih beta hb (insert x A) ?_⟩
      · intro a ha hrx
        apply hqA
        refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
        rw [← hx]
        exact Quotient.sound (r.iseqv.symm hrx)
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · rw [part_eq, hx]; exact hq
        · exact hA a ha
    | some a =>
      obtain ⟨x, hxpart, hxA⟩ := (hA a.val a.property).exists_notMem_finset A
      refine ⟨x, ⟨hxA, hxpart⟩, ih beta hb (insert x A) ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with hb | hb
      · rw [hb]
        have he : part r x = part r a.val := by
          ext y
          exact ⟨fun h => r.iseqv.trans h hxpart,
            fun h => r.iseqv.trans h (r.iseqv.symm hxpart)⟩
        rw [he]; exact hA a.val a.property
      · exact hA b hb

/-- 含有限部中点的位置：有限秩下界至多为该部剩余点数
（挑战者反复请求加入同一部，原文 §2）。 -/
theorem rank_nat_le_of_finite_part {X : Type u} [DecidableEq X] (r : Setoid X) :
    ∀ (n : ℕ) (A : Finset X) (a : X), a ∈ A → (hfin : (part r a).Finite) →
      RankGE r (n : Ordinal.{u}) A → n ≤ (hfin.toFinset \ A).card := by
  intro n
  induction n with
  | zero => intro A a _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro A a ha hfin h
    have hsucc : RankGE r (Order.succ (n : Ordinal.{u})) A := by
      rwa [Nat.cast_add_one, ← Order.succ_eq_add_one] at h
    obtain ⟨x, hx, hr⟩ := (rank_succ r (n : Ordinal.{u}) A).mp hsucc
      (some ⟨a, ha⟩)
    have hxpart : x ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact hx.2
    have hle := ih (insert x A) a (Finset.mem_insert_of_mem ha) hfin hr
    rw [Finset.sdiff_insert] at hle
    have hxmem : x ∈ hfin.toFinset \ A :=
      Finset.mem_sdiff.mpr ⟨hxpart, hx.1⟩
    rw [Finset.card_erase_of_mem hxmem] at hle
    have hpos : 0 < (hfin.toFinset \ A).card :=
      Finset.card_pos.mpr ⟨x, hxmem⟩
    omega

theorem not_rankGE_omega_of_finite_part {X : Type u} [DecidableEq X]
    (r : Setoid X) {A : Finset X} {a : X} (ha : a ∈ A)
    (hfin : (part r a).Finite) : ¬ RankGE r Ordinal.omega0.{u} A := by
  intro h
  have hle := rank_nat_le_of_finite_part r (hfin.toFinset \ A).card.succ
    A a ha hfin
    (rank_monotone r (Ordinal.natCast_lt_omega0 _).le h)
  omega

/-- k 次全扩张请求：得到 k 个两两不同部的新点，位置秩仍 ≥ ω。 -/
theorem exists_full_chain {X : Type u} [DecidableEq X] (r : Setoid X) :
    ∀ (k : ℕ) (A : Finset X),
      RankGE r (Ordinal.omega0 + (k : Ordinal.{u})) A →
      ∃ S : Finset X, Disjoint S A ∧ S.card = k ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ r.r x y) ∧
        (∀ s ∈ S, ∀ a ∈ A, ¬ r.r s a) ∧
        RankGE r Ordinal.omega0.{u} (A ∪ S) := by
  intro k
  induction k with
  | zero =>
    intro A h
    refine ⟨∅, by simp, rfl, by simp, by simp, ?_⟩
    simpa using h
  | succ k ih =>
    intro A h
    have hsucc : RankGE r (Order.succ (Ordinal.omega0 + (k : Ordinal.{u}))) A := by
      have he : Ordinal.omega0 + ((k + 1 : ℕ) : Ordinal.{u}) =
          Order.succ (Ordinal.omega0 + (k : Ordinal.{u})) := by
        rw [Nat.cast_add_one, ← add_assoc, Order.succ_eq_add_one]
      rwa [he] at h
    obtain ⟨x, hx, hr⟩ := (rank_succ r _ A).mp hsucc none
    obtain ⟨S, hdis, hcard, hpair, hadj, hrank⟩ := ih (insert x A) hr
    refine ⟨insert x S, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨hx.1, hdis.mono le_rfl (Finset.subset_insert x A)⟩
    · rw [Finset.card_insert_of_notMem, hcard]
      intro hxS
      exact (Finset.disjoint_left.mp hdis hxS) (Finset.mem_insert_self x A)
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hu | hu <;>
        rcases Finset.mem_insert.mp hv with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · rw [hu]
        exact fun hrv => hadj v hv x (Finset.mem_insert_self x A)
          (r.iseqv.symm hrv)
      · rw [hv]
        exact hadj u hu x (Finset.mem_insert_self x A)
      · exact hpair u hu v hv huv
    · intro s hs a ha
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hx.2 a ha
      · exact hadj s hs a (Finset.mem_insert_of_mem ha)
    · have he : A ∪ insert x S = insert x A ∪ S := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [he]; exact hrank

/-- 只有 m 个无限部 ⇒ 秩 < ω+m+1（原文 §2 的界）。 -/
theorem not_rankGE_of_few_infinite_parts {X : Type u} [DecidableEq X]
    (r : Setoid X) (hfin : (infiniteParts r).Finite) :
    ¬ RankGE r (Ordinal.omega0 +
      ((hfin.toFinset.card + 1 : ℕ) : Ordinal.{u})) ∅ := by
  intro h
  obtain ⟨S, -, hcard, hpair, -, hrank⟩ :=
    exists_full_chain r (hfin.toFinset.card + 1) ∅ h
  rw [Finset.empty_union] at hrank
  by_cases hall : ∀ x ∈ S, (part r x).Infinite
  · have hinj : Set.InjOn (Quotient.mk r) S := by
      intro x hx y hy hxy
      by_contra hne
      exact hpair x hx y hy hne (Quotient.exact hxy)
    have himg : (S.image (Quotient.mk r)).card = S.card :=
      Finset.card_image_of_injOn hinj
    have hsub : S.image (Quotient.mk r) ⊆ hfin.toFinset := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      rw [Set.Finite.mem_toFinset]
      have hpart := hall x hx
      rwa [part_eq] at hpart
    have hle := Finset.card_le_card hsub
    omega
  · push Not at hall
    obtain ⟨x, hxS, hxfin⟩ := hall
    exact not_rankGE_omega_of_finite_part r hxS hxfin hrank

/-- 序数秩 ≤ ω+m（m 为无限部个数）。 -/
theorem rank_le_of_few_infinite_parts {X : Type u} [DecidableEq X]
    (r : Setoid X) (hfin : (infiniteParts r).Finite)
    {alpha : Ordinal.{u}} (h : RankIs r alpha ∅) :
    alpha ≤ Ordinal.omega0 + (hfin.toFinset.card : Ordinal.{u}) := by
  by_contra hle
  push Not at hle
  have hsucc : Order.succ (Ordinal.omega0 +
      (hfin.toFinset.card : Ordinal.{u})) ≤ alpha :=
    Order.succ_le_iff.mpr hle
  have he : Order.succ (Ordinal.omega0 +
        (hfin.toFinset.card : Ordinal.{u})) =
      Ordinal.omega0 + ((hfin.toFinset.card + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add_one, ← add_assoc, Order.succ_eq_add_one]
  rw [he] at hsucc
  exact not_rankGE_of_few_infinite_parts r hfin
    (rank_monotone r hsucc h.1)

/-- 本类的秩性质：每个可数序数由某 σF 成员在空位置实现。 -/
def RankProperty : Prop :=
  ∀ alpha : Ordinal.{u}, alpha.card ≤ Cardinal.aleph0 →
    ∃ (X : Type u) (_ : DecidableEq X) (r : Setoid X),
      SigmaMember (graphOf r) ∧ RankIs r alpha ∅

/-- ω·2 不实现：无限多无限部时秩 ∞，否则秩 ≤ ω+m < ω·2。 -/
theorem not_rank_property : ¬ RankProperty.{u} := by
  intro h
  obtain ⟨X, inst, r, -, hrank⟩ := h (Ordinal.omega0 * 2) (by
    rw [Ordinal.card_mul, Ordinal.card_omega0]
    simp)
  by_cases hinf : (infiniteParts r).Infinite
  · exact hrank.2 (infinite_rank_of_many r hinf ∅ (by simp) _)
  · have hfin := Set.not_infinite.mp hinf
    have hle := rank_le_of_few_infinite_parts r hfin hrank
    have hlt : Ordinal.omega0.{u} + (hfin.toFinset.card : Ordinal.{u}) <
        Ordinal.omega0.{u} * 2 := by
      have h2 : Ordinal.omega0.{u} * 2 =
          Ordinal.omega0.{u} + Ordinal.omega0.{u} :=
        Ordinal.mul_two _
      rw [h2]
      exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
    exact absurd hle (not_le_of_gt hlt)

def FraisseClassBasics : Prop :=
  (∀ {V : Type u} {G : SimpleGraph V}, InClass G → ∀ s : Set V,
    InClass (G.induce s)) ∧
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
    InClass G → (G ≃g H) → InClass H) ∧
  (∀ {V : Type u} {G : SimpleGraph V}, InClass G →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), InClass H ∧ Nonempty (G ≃g H)) ∧
  (∀ n : ℕ, InClass (completeGraph (Fin n))) ∧
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
    InClass G → InClass H → ∃ (D : Type u) (J : SimpleGraph D), InClass J ∧
      Nonempty (G ↪g J) ∧ Nonempty (H ↪g J))

theorem fraisse_class_basics : FraisseClassBasics.{u} :=
  ⟨fun h => class_hereditary h, fun h e => class_iso_closed h e,
    fun h => class_representative h, class_arbitrarily_large,
    fun h k => joint_embedding h k⟩

/-- 原文 §2 非退化反例：完全多部图类有强融合与全扩张性质，
但无秩性质。 -/
theorem q7_2_nondegenerate_counterexample :
    FraisseClassBasics.{u} ∧ StrongAmalgamation.{u} ∧
      FullExtensionProperty.{u} ∧ ¬ RankProperty.{u} :=
  ⟨fraisse_class_basics, strong_amalgamation, full_extension,
    not_rank_property⟩

#print axioms sigma_member_iff
#print axioms rank_source_successor
#print axioms infinite_rank_of_many
#print axioms rank_le_of_few_infinite_parts
#print axioms q7_2_nondegenerate_counterexample

end MultipartiteNoRankProperty
