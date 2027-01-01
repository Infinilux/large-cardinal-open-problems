/-
整题补齐：problems/bounded-finitely-periodic-free-extension §3 第三条
（长度 𝔟 超限迭代：最终有界有限周期群有 𝔟 个生成元的自由积扩张）。
主定理与 §3 前两条在 BfpFreeExtension.lean（bfp_main、bfp_b_le_a_fp）。
本文件：沿 𝔟.ord.ToType 良序逐阶段用 bfp_main 加一个生成元；
每阶段旧群由 <𝔟 个新生成元与原群生成，故仍最终有界（界数定义）
且有限周期（有限词只涉及有限个生成元，落入某早期阶段）；
最后既约词按最大指标音节化归约到该阶段的单生成元词性质。
-/
import BfpFreeExtension
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.List.Chain
import BfpIteration2

namespace Bfp

open Filter Cardinal
open scoped Classical

variable (G : Subgroup (Equiv.Perm ℕ))

variable {ι : Type} [LinearOrder ι]
/-! ## 超限迭代构造 -/

section Iteration

variable [WellFoundedLT ι]

/-- 阶段旧群：原群与指标 < i 的新生成元生成的群。 -/
def bfp_stageK (h : ι → Equiv.Perm ℕ) (i : ι) :
    Subgroup (Equiv.Perm ℕ) :=
  Subgroup.closure ((G : Set (Equiv.Perm ℕ))
    ∪ Set.range (fun j : {j // j < i} => h j))

theorem bfp_le_stageK (h : ι → Equiv.Perm ℕ) (i : ι) :
    G ≤ bfp_stageK G h i :=
  fun g hg => Subgroup.subset_closure (Or.inl hg)

theorem bfp_gen_mem_stageK {h : ι → Equiv.Perm ℕ} {i j : ι} (hj : j < i) :
    h j ∈ bfp_stageK G h i :=
  Subgroup.subset_closure (Or.inr ⟨⟨j, hj⟩, rfl⟩)

/-- 阶段旧群的像写法。 -/
theorem bfp_stageK_eq_image (h : ι → Equiv.Perm ℕ) (i : ι) :
    bfp_stageK G h i = Subgroup.closure ((G : Set (Equiv.Perm ℕ))
      ∪ h '' {j | j < i}) := by
  unfold bfp_stageK
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro (hx | ⟨⟨j, hj⟩, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (hx | ⟨j, hj, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨j, hj⟩, rfl⟩

/-- 有限指标支撑：闭包元只涉及有限个生成元。 -/
theorem bfp_closure_finite_indices {h : ι → Equiv.Perm ℕ} {s : Set ι}
    {x : Equiv.Perm ℕ}
    (hx : x ∈ Subgroup.closure ((G : Set (Equiv.Perm ℕ)) ∪ h '' s)) :
    ∃ t : Finset ι, ↑t ⊆ s ∧
      x ∈ Subgroup.closure ((G : Set (Equiv.Perm ℕ)) ∪ h '' ↑t) := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · exact ⟨∅, by simp, Subgroup.subset_closure (Or.inl hy)⟩
    · exact ⟨{j}, by simpa using hj,
        Subgroup.subset_closure (Or.inr ⟨j, by simp, rfl⟩)⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | mul y z _ _ ihy ihz =>
    obtain ⟨t₁, ht₁, hy⟩ := ihy
    obtain ⟨t₂, ht₂, hz⟩ := ihz
    refine ⟨t₁ ∪ t₂, by
      intro j hj
      simp only [Finset.coe_union, Set.mem_union] at hj
      rcases hj with hj | hj
      · exact ht₁ hj
      · exact ht₂ hj, mul_mem ?_ ?_⟩ <;>
      · apply Subgroup.closure_mono _ (by assumption)
        intro a ha
        rcases ha with ha | ⟨j, hj, rfl⟩
        · exact Or.inl ha
        · exact Or.inr ⟨j, by simp [hj], rfl⟩
  | inv y _ ihy =>
    obtain ⟨t, ht, hy⟩ := ihy
    exact ⟨t, ht, inv_mem hy⟩

/-- 在阶段旧群上选自由生成元（旧群有限周期且有界时由 bfp_main）。 -/
noncomputable def bfp_pick (i : ι) (prev : ∀ j, j < i → Equiv.Perm ℕ) :
    Equiv.Perm ℕ :=
  if hcond : bfp_Fp (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range (fun j : {j // j < i} => prev j j.2)))
      ∧ bfp_Bounded (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range (fun j : {j // j < i} => prev j j.2))) then
    Classical.choose (bfp_main hcond.1 hcond.2)
  else 1

theorem bfp_pick_spec (i : ι) (prev : ∀ j, j < i → Equiv.Perm ℕ)
    (hfp : bfp_Fp (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
      ∪ Set.range (fun j : {j // j < i} => prev j j.2))))
    (hbound : bfp_Bounded (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
      ∪ Set.range (fun j : {j // j < i} => prev j j.2)))) :
    bfp_pick G i prev ∉ Subgroup.closure ((G : Set (Equiv.Perm ℕ))
      ∪ Set.range (fun j : {j // j < i} => prev j j.2)) ∧
    bfp_Fp (Subgroup.closure
      ((Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range (fun j : {j // j < i} => prev j j.2))
        : Set (Equiv.Perm ℕ)) ∪ {bfp_pick G i prev})) ∧
    ∀ w : List (bfp_Ltr (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range (fun j : {j // j < i} => prev j j.2)))),
      bfp_Reduced w → (∃ ε, Sum.inr ε ∈ w) →
      (bfp_Per (bfp_eval (bfp_pick G i prev) w)).Finite ∧
        bfp_eval (bfp_pick G i prev) w ≠ 1 := by
  have hcond : bfp_Fp (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range (fun j : {j // j < i} => prev j j.2)))
      ∧ bfp_Bounded (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range (fun j : {j // j < i} => prev j j.2))) :=
    ⟨hfp, hbound⟩
  have hspec := Classical.choose_spec (bfp_main hcond.1 hcond.2)
  rw [bfp_pick, dif_pos hcond]
  exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

/-- 超限递推得到的生成元族。 -/
noncomputable def bfp_gen (G : Subgroup (Equiv.Perm ℕ)) (ι : Type)
    [LinearOrder ι] [WellFoundedLT ι] :
    ι → Equiv.Perm ℕ :=
  WellFounded.fix wellFounded_lt (fun i rec => bfp_pick G i rec)

theorem bfp_gen_eq (i : ι) :
    bfp_gen G ι i = bfp_pick G i (fun j _ => bfp_gen G ι j) :=
  WellFounded.fix_eq _ _ i


/-- 阶段性质：新生成元自由、扩张有限周期、词性质。 -/
def bfp_StageProp (i : ι) : Prop :=
  bfp_gen G ι i ∉ bfp_stageK G (bfp_gen G ι) i ∧
  bfp_Fp (Subgroup.closure
    ((bfp_stageK G (bfp_gen G ι) i : Set (Equiv.Perm ℕ))
      ∪ {bfp_gen G ι i})) ∧
  ∀ w : List (bfp_Ltr (bfp_stageK G (bfp_gen G ι) i)), bfp_Reduced w →
    (∃ ε, Sum.inr ε ∈ w) →
    (bfp_Per (bfp_eval (bfp_gen G ι i) w)).Finite ∧
      bfp_eval (bfp_gen G ι i) w ≠ 1

/-- 阶段旧群有限周期：元只涉及有限个早期生成元，
落入最大指标处的单步扩张。 -/
theorem bfp_stageK_fp (hGfp : bfp_Fp G) {i : ι}
    (ih : ∀ j, j < i → bfp_StageProp G j) :
    bfp_Fp (bfp_stageK G (bfp_gen G ι) i) := by
  intro x hx hx1
  rw [bfp_stageK_eq_image] at hx
  obtain ⟨t, ht, hxt⟩ := bfp_closure_finite_indices G hx
  by_cases ht0 : t = ∅
  · subst ht0
    simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hxt
    have hxG : x ∈ G := by
      have hle : Subgroup.closure (G : Set (Equiv.Perm ℕ)) ≤ G :=
        (Subgroup.closure_le G).mpr (fun g hg => hg)
      exact hle hxt
    exact hGfp x hxG hx1
  · obtain ⟨m, hm⟩ := t.nonempty_of_ne_empty ht0
    set m := t.max' ⟨m, hm⟩ with hmdef
    have hmt : m ∈ t := t.max'_mem _
    have hmi : m < i := ht hmt
    have hxle : x ∈ Subgroup.closure
        ((bfp_stageK G (bfp_gen G ι) m : Set (Equiv.Perm ℕ))
          ∪ {bfp_gen G ι m}) := by
      apply Subgroup.closure_mono _ hxt
      intro a ha
      rcases ha with ha | ⟨j, hj, rfl⟩
      · exact Or.inl (bfp_le_stageK G _ m ha)
      · have hjm : j ≤ m := t.le_max' j hj
        rcases lt_or_eq_of_le hjm with hlt | rfl
        · exact Or.inl (bfp_gen_mem_stageK G hlt)
        · exact Or.inr rfl
    exact (ih m hmi).2.1 x hxle hx1

/-- 阶段旧群最终有界：生成族 = 原群 + <𝔟 个新生成元及其逆，
由界数定义有共同界，再用有界生成族闭包引理。 -/
theorem bfp_stageK_bounded (hGbound : bfp_Bounded G) {i : ι}
    (hcard : #{j // j < i} < bfp_bounding_card) :
    bfp_Bounded (bfp_stageK G (bfp_gen G ι) i) := by
  obtain ⟨d0, hd0⟩ := hGbound
  set F1 : Set (ℕ → ℕ) :=
    (fun j : {j // j < i} => ((bfp_gen G ι j : Equiv.Perm ℕ) : ℕ → ℕ))
      '' Set.univ with hF1
  set F2 : Set (ℕ → ℕ) :=
    (fun j : {j // j < i} => (((bfp_gen G ι j)⁻¹ : Equiv.Perm ℕ) : ℕ → ℕ))
      '' Set.univ with hF2
  have hcard1 : #F1 < bfp_bounding_card :=
    lt_of_le_of_lt (le_trans (Cardinal.mk_image_le (s := (Set.univ : Set {j // j < i})))
      (le_of_eq Cardinal.mk_univ)) hcard
  have hcard2 : #F2 < bfp_bounding_card :=
    lt_of_le_of_lt (le_trans (Cardinal.mk_image_le (s := (Set.univ : Set {j // j < i})))
      (le_of_eq Cardinal.mk_univ)) hcard
  obtain ⟨d1, hd1⟩ := bfp_bounded_of_card_lt hcard1
  obtain ⟨d2, hd2⟩ := bfp_bounded_of_card_lt hcard2
  set S : Set (Equiv.Perm ℕ) := (G : Set (Equiv.Perm ℕ))
    ∪ {x | ∃ j, j < i ∧ (x = bfp_gen G ι j ∨ x = (bfp_gen G ι j)⁻¹)} with hS
  have hclosure : Subgroup.closure S = bfp_stageK G (bfp_gen G ι) i := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with hx | ⟨j, hj, rfl | rfl⟩
      · exact bfp_le_stageK G _ i hx
      · exact bfp_gen_mem_stageK G hj
      · exact inv_mem (bfp_gen_mem_stageK G hj)
    · apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with hx | ⟨⟨j, hj⟩, rfl⟩
      · exact Subgroup.subset_closure (Or.inl hx)
      · exact Subgroup.subset_closure (Or.inr ⟨j, hj, Or.inl rfl⟩)
  rw [← hclosure]
  apply bfp_bounded_closure_of_bounded_family
  · refine ⟨fun j => max (d0 j) (max (d1 j) (d2 j)), fun x hx => ?_⟩
    rcases hx with hx | ⟨j, hj, rfl | rfl⟩
    · filter_upwards [hd0 x hx] with k hk
      exact lt_of_lt_of_le hk (le_max_left _ _)
    · have hmem : ((bfp_gen G ι j : Equiv.Perm ℕ) : ℕ → ℕ) ∈ F1 :=
        ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
      filter_upwards [hd1 _ hmem] with k hk
      exact lt_of_lt_of_le hk
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hmem : (((bfp_gen G ι j)⁻¹ : Equiv.Perm ℕ) : ℕ → ℕ) ∈ F2 :=
        ⟨⟨j, hj⟩, Set.mem_univ _, rfl⟩
      filter_upwards [hd2 _ hmem] with k hk
      exact lt_of_lt_of_le hk
        (le_trans (le_max_right _ _) (le_max_right _ _))
  · intro x hx
    rcases hx with hx | ⟨j, hj, rfl | rfl⟩
    · exact Or.inl (G.inv_mem hx)
    · exact Or.inr ⟨j, hj, Or.inr rfl⟩
    · exact Or.inr ⟨j, hj, Or.inl (by simp)⟩

/-- 阶段归纳：每阶段性质、旧群有限周期与有界同时成立。 -/
theorem bfp_stage_all (hGfp : bfp_Fp G) (hGbound : bfp_Bounded G)
    (hcard : ∀ i : ι, #{j // j < i} < bfp_bounding_card) :
    ∀ i : ι, bfp_StageProp G i ∧ bfp_Fp (bfp_stageK G (bfp_gen G ι) i)
      ∧ bfp_Bounded (bfp_stageK G (bfp_gen G ι) i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hfp : bfp_Fp (bfp_stageK G (bfp_gen G ι) i) :=
      bfp_stageK_fp G hGfp (fun j hj => (ih j hj).1)
    have hbound : bfp_Bounded (bfp_stageK G (bfp_gen G ι) i) :=
      bfp_stageK_bounded G hGbound (hcard i)
    have hspec := bfp_pick_spec G i (fun j _ => bfp_gen G ι j)
      hfp hbound
    refine ⟨⟨?_, ?_, ?_⟩, hfp, hbound⟩
    · rw [bfp_gen_eq]
      exact hspec.1
    · rw [bfp_gen_eq]
      exact hspec.2.1
    · intro w hw hcontains
      rw [bfp_gen_eq]
      exact hspec.2.2 w hw hcontains

end Iteration

/-- §3 第三条：最终有界有限周期群有 𝔟 个生成元的自由积扩张：
扩张群有限周期、真包含原群，且每个含新生成元字母的循环既约词
像的周期点集有限、非平凡（自由积正规形意义下单射）。 -/
theorem bfp_free_extension_b (hGfp : bfp_Fp G) (hGbound : bfp_Bounded G) :
    ∃ (ι : Type) (h : ι → Equiv.Perm ℕ), #ι = bfp_bounding_card ∧
      G ≤ Subgroup.closure ((G : Set (Equiv.Perm ℕ)) ∪ Set.range h) ∧
      bfp_Fp (Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range h)) ∧
      (∀ i, h i ∈ Subgroup.closure ((G : Set (Equiv.Perm ℕ))
        ∪ Set.range h)) ∧
      ∀ w : List (bfp_LtrI G ι), bfp_ReducedI w →
        (∃ j ε, Sum.inr (j, ε) ∈ w) →
        (bfp_Per (bfp_evalI h w)).Finite ∧ bfp_evalI h w ≠ 1 := by
  set ι := bfp_bounding_card.ord.ToType with hι
  have hcard : ∀ i : ι, #{j // j < i} < bfp_bounding_card := by
    intro i
    have hle : #{j // j < i} ≤ i.toOrd.1.card := by
      have hinj : Function.Injective
          (fun j : {j // j < i} =>
            Ordinal.ToType.mk ⟨j.1.toOrd.1, j.2⟩ :
            {j // j < i} → i.toOrd.1.ToType) := by
        intro a b hab
        have h1 : a.1.toOrd.1 = b.1.toOrd.1 := by
          have := congrArg (fun x : i.toOrd.1.ToType => x.toOrd.1) hab
          simpa using this
        have h2 : a.1.toOrd = b.1.toOrd := Subtype.ext h1
        have h3 : a.1 = b.1 := by
          have := congrArg Ordinal.ToType.mk h2
          simpa using this
        exact Subtype.ext h3
      calc #{j // j < i} ≤ #i.toOrd.1.ToType :=
            Cardinal.mk_le_of_injective hinj
        _ = i.toOrd.1.card := Cardinal.mk_toType _
    exact lt_of_le_of_lt hle (Cardinal.lt_ord.mp i.toOrd.2)
  have hstage := bfp_stage_all (ι := ι) G hGfp hGbound hcard
  refine ⟨ι, bfp_gen G ι, ?_, ?_, ?_, ?_, ?_⟩
  · exact Cardinal.mk_ord_toType _
  · intro g hg
    exact Subgroup.subset_closure (Or.inl hg)
  · -- 扩张群有限周期：元落入某阶段单步扩张
    intro x hx hx1
    obtain ⟨t, -, hxt⟩ := bfp_closure_finite_indices G (h := bfp_gen G ι) (s := Set.univ) (by
      convert hx using 2
      simp [Set.image_univ])
    by_cases ht0 : t = ∅
    · subst ht0
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hxt
      have hxG : x ∈ G :=
        (Subgroup.closure_le G).mpr (fun g hg => hg) hxt
      exact hGfp x hxG hx1
    · obtain ⟨m, hm⟩ := t.nonempty_of_ne_empty ht0
      set m := t.max' ⟨m, hm⟩ with hmdef
      have hxle : x ∈ Subgroup.closure
          ((bfp_stageK G (bfp_gen G ι) m : Set (Equiv.Perm ℕ))
            ∪ {bfp_gen G ι m}) := by
        apply Subgroup.closure_mono _ hxt
        intro a ha
        rcases ha with ha | ⟨j, hj, rfl⟩
        · exact Or.inl (bfp_le_stageK G _ m ha)
        · have hjm : j ≤ m := t.le_max' j hj
          rcases lt_or_eq_of_le hjm with hlt | rfl
          · exact Or.inl (bfp_gen_mem_stageK G hlt)
          · exact Or.inr rfl
      exact (hstage m).1.2.1 x hxle hx1
  · intro i
    exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  · intro w hw hcontains
    obtain ⟨m, hmcontains, hmmax⟩ := bfp_exists_max_index hcontains
    exact bfp_wordI_of_stage
      (fun i => bfp_le_stageK G _ i)
      (fun i j hj => bfp_gen_mem_stageK G hj)
      (fun i => (hstage i).2.1)
      (fun i => (hstage i).1.2.2)
      m w hw.1 (fun j ε hj => hmmax j ε hj) hcontains

end Bfp

