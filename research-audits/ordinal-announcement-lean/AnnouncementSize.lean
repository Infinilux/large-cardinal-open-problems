import OrdinalAnnouncement

set_option warningAsError true

/-! # 一般超限公告的首稳阶段与基数上界
目标集可能在无入边世界继续删除，因此稳定性必须针对整套边关系，而非目标集。 -/
namespace OrdinalAnnouncement
open Ordinal Order Cardinal
universe u v
variable {W : Type u} {I : Type v}
variable (R : I→W→W→Prop) (V : Nat→W→Prop) (p : PF.F I)

theorem stage_mono {a b : Ordinal.{u}} (h : a≤b) (x : W) :
    stage R V p b x → stage R V p a x := by
  induction b using Ordinal.limitRecOn with
  | zero => have e := le_zero_iff.mp h; subst a; exact id
  | add_one b ih =>
    by_cases e : a=b+1
    · subst a; exact id
    · intro H
      rw [stage_succ] at H
      exact ih (le_of_lt_add_one (lt_of_le_of_ne h e)) H.1
  | limit b hb ih =>
    by_cases e : a=b
    · subst a; exact id
    · intro H
      rw [stage_limit _ _ _ _ hb] at H
      exact H a (lt_of_le_of_ne h e)

/-- 边更新可直接由当前边集决定，与曾删除但没有入边的世界无关。 -/
theorem edge_step (a : Ordinal.{u}) :
    cut R (stage R V p (a+1)) = fun i x y =>
      cut R (stage R V p a) i x y ∧ PF.ev (cut R (stage R V p a)) V p y := by
  rw [stage_succ]
  funext i x y; apply propext
  exact and_assoc.symm

theorem edge_mono {a b : Ordinal.{u}} (h : a≤b) (i : I) (x y : W) :
    cut R (stage R V p b) i x y → cut R (stage R V p a) i x y :=
  fun k => ⟨k.1,stage_mono R V p h y k.2⟩

/-- 某阶段模型相等意味着所有后续模型相等，包括极限阶段。 -/
theorem stable_persist {a : Ordinal.{u}} (s : stable R V p a) (b : Ordinal.{u}) (h : a≤b) :
    cut R (stage R V p b) = cut R (stage R V p a) := by
  induction b using Ordinal.limitRecOn with
  | zero => have e := le_zero_iff.mp h; subst a; rfl
  | add_one b ih =>
    by_cases e : a=b+1
    · subst a; rfl
    · have k : a≤b := le_of_lt_add_one (lt_of_le_of_ne h e)
      rw [edge_step,ih k,← edge_step,← s]
  | limit b hb ih =>
    funext i x y; apply propext
    refine ⟨edge_mono R V p h i x y,fun H => ⟨H.1,?_⟩⟩
    rw [stage_limit _ _ _ _ hb]
    intro c hc
    by_cases k : c≤a
    · exact stage_mono R V p k y H.2
    · have e := ih c hc (le_of_not_ge k)
      exact (show cut R (stage R V p c) i x y from e.symm ▸ H).2

theorem stable_after {a b : Ordinal.{u}} (s : stable R V p a) (h : a≤b) :
    stable R V p b := by
  unfold stable
  rw [stable_persist R V p s b h,stable_persist R V p s (b+1) (h.trans (lt_add_one b).le)]

-- 每一步严格变化都见证至少一个旧目标失去入边；不要求选中的世界本身当前仍有出边。
theorem lost_target (a : Ordinal.{u}) (h : ¬stable R V p a) :
    ∃ y,stage R V p a y ∧ ¬stage R V p (a+1) y := by
  classical
  by_contra e
  push Not at e
  apply h
  funext i x y; apply propext
  exact ⟨fun k => ⟨k.1,e y k.2⟩,edge_mono R V p (lt_add_one a).le i x y⟩

/-- 任意连续严格的超限步段都注入原论域，故其序数基数不大于世界数。 -/
theorem strict_prefix_card (γ : Ordinal.{u}) (h : ∀ a<γ,¬stable R V p a) :
    γ.card ≤ #W := by
  classical
  let a (i : γ.ToType) := i.toOrd.val
  have ha (i : γ.ToType) : a i<γ := i.toOrd.property
  have e (i : γ.ToType) : ∃ y,stage R V p (a i) y ∧ ¬stage R V p (a i+1) y :=
    lost_target R V p _ (h _ (ha i))
  choose f hf using e
  have no (i j : γ.ToType) (k : a i<a j) (t : f i=f j) : False := by
    have e := stage_mono R V p (add_one_le_of_lt k) (f j) (hf j).1
    exact (hf i).2 (t.symm ▸ e)
  have hf' : Function.Injective f := by
    intro i j t
    have k : a i=a j := le_antisymm
      (le_of_not_gt (fun h => no j i h t.symm)) (le_of_not_gt (fun h => no i j h t))
    exact ToType.mk.symm.injective (Subtype.ext k)
  rw [← Cardinal.mk_toType γ]
  exact Cardinal.mk_le_of_injective hf'

theorem exists_stable : ∃ a : Ordinal.{u}, stable R V p a := by
  classical
  by_contra h
  push Not at h
  have e := strict_prefix_card R V p (Order.succ (#W)).ord (fun a _ => h a)
  rw [Cardinal.card_ord] at e
  exact (not_le_of_gt (lt_succ (#W))) e

/-- 原纸稿 §1：对任意主体集、任意原始框架和固定公告，存在首个相等阶段 ρ；
其基数至多为原世界数，此后所有模型都等于该阶段的模型。 -/
theorem exact_size_bound :
    ∃ ρ : Ordinal.{u}, ρ.card≤#W ∧
      (∀ a,stable R V p a ↔ ρ≤a) ∧
      ∀ a≥ρ,cut R (stage R V p a) = cut R (stage R V p ρ) := by
  classical
  let S : Set Ordinal.{u} := {a | stable R V p a}
  have hn : S.Nonempty := exists_stable R V p
  let ρ := WellFoundedLT.min S hn
  have hr : stable R V p ρ := WellFounded.min_mem _ S hn
  have hmin {a : Ordinal.{u}} (h : stable R V p a) : ρ≤a := WellFoundedLT.min_le (show a∈S from h)
  refine ⟨ρ,strict_prefix_card R V p ρ (fun a h k => (not_le_of_gt h) (hmin k)),?_,?_⟩
  · exact fun a => ⟨hmin,stable_after R V p hr⟩
  · exact fun a => stable_persist R V p hr a

end OrdinalAnnouncement
