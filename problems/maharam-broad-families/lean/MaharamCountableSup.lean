/-
形式化范围：原文 §1 的 countable-sup property——ccc 完备布尔代数中，
任意 S 都有可数子族与 S 同 join（§3 用到的对偶 meet 版一并给出）。
原文路线：若无可数子族达到 ∨S，递归选 s_α 不在先前 join 之下，
差 s_α∖∨_{β<α}s_β 非零且两两不交，与 ccc 矛盾。
此处取同一论证的极大形式：Zorn 取极大两两不交非零族 D（每元在某个
s∈S 之下），ccc 给 D 可数；极大性迫使每个 s∈S 都在 ∨D 之下，
故 D 对应的可数个 s 已达到 ∨S。ω₁ 递归与极大族给出同一不交族，
差别只在选取方式。
未做：§1 度量完备性与可分子代数 C 的构造、§2 CH 构造、§3 MA_{ω₁}
障碍、§4 相对一致性；ccc 以「两两不交非零族皆可数」编码。
-/
import Mathlib.Data.Set.Countable
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn

variable {A : Type*} [CompleteBooleanAlgebra A]

/-- ccc：两两不交的非零元族必可数。 -/
def mb_ccc (A : Type*) [CompleteBooleanAlgebra A] : Prop :=
  ∀ D : Set A, (∀ d ∈ D, d ≠ ⊥) → D.PairwiseDisjoint id → D.Countable

/-- countable-sup property：ccc 完备布尔代数中任意 S 有可数子族同 join。 -/
theorem mb_countable_sup (h : mb_ccc A) (S : Set A) :
    ∃ T ⊆ S, T.Countable ∧ sSup T = sSup S := by
  -- 候选族：非零、且在某个 s ∈ S 之下的元组成的两两不交族
  set 𝒟 : Set (Set A) := {D | (∀ d ∈ D, d ≠ ⊥ ∧ ∃ s ∈ S, d ≤ s) ∧
    D.PairwiseDisjoint id} with h𝒟
  -- 链的并仍是候选族：并中两元落在链的同一成员里
  obtain ⟨D, hDmax⟩ := zorn_subset 𝒟 (fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun X hX ↦ Set.subset_sUnion_of_mem hX⟩
    · rintro d ⟨X, hX, hd⟩
      exact (hc hX).1 d hd
    · intro x hx y hy hxy
      obtain ⟨X, hX, hxX⟩ := hx
      obtain ⟨Y, hY, hyY⟩ := hy
      rcases hchain.total hX hY with h | h
      · exact (hc hY).2 (h hxX) hyY hxy
      · exact (hc hX).2 hxX (h hyY) hxy)
  obtain ⟨hD, hDdisj⟩ := hDmax.prop
  -- ccc：极大族可数；每元选一个盖住它的 s ∈ S
  have hDcount : D.Countable :=
    h D (fun d hd ↦ (hD d hd).1) hDdisj
  haveI : Countable D := hDcount
  choose f hfS hfd using fun d : D ↦ (hD d d.2).2
  refine ⟨Set.range f, Set.range_subset_iff.mpr hfS, Set.countable_range f, ?_⟩
  apply le_antisymm
  · exact sSup_le (Set.forall_mem_range.mpr fun d ↦ le_sSup (hfS d))
  · -- 极大性：每个 s ∈ S 都在 ∨D 之下，而 ∨D ≤ ∨(range f)
    have hDT : sSup D ≤ sSup (Set.range f) :=
      sSup_le fun d hd ↦ (hfd ⟨d, hd⟩).trans (le_sSup ⟨⟨d, hd⟩, rfl⟩)
    refine sSup_le fun s hs ↦ hDT.trans' ?_
    -- 若 s ≰ ∨D，则 e = s ∖ ∨D 非零、在 s 之下、与 D 每元不交，可加入 D
    by_contra hsD
    set e := s \ sSup D with he
    have he0 : e ≠ ⊥ := by
      intro h0
      apply hsD
      -- e = s ⊓ (∨D)ᶜ = ⊥ 即 Disjoint s (∨D)ᶜ，故 s ≤ ∨D
      rw [he, sdiff_eq] at h0
      exact disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr h0.le)
    have heD : ∀ d ∈ D, Disjoint e d := fun d hd ↦
      (disjoint_sdiff_self_left).mono_right (le_sSup hd)
    have hmem : insert e D ∈ 𝒟 := by
      constructor
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxD
        · exact ⟨he0, s, hs, sdiff_le⟩
        · exact hD x hxD
      · intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hxD <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hyD
        · exact absurd rfl hxy
        · exact heD y hyD
        · exact (heD x hxD).symm
        · exact hDdisj hxD hyD hxy
    -- 极大性迫使 e ∈ D，但 e 与 ∨D 不交、e ≤ ∨D 蕴含 e = ⊥，矛盾
    have hein : e ∈ D :=
      hDmax.2 hmem (Set.subset_insert e D) (Set.mem_insert e D)
    exact he0 (le_bot_iff.mp (inf_eq_left.mpr (le_sSup hein) ▸
      disjoint_iff_inf_le.mp disjoint_sdiff_self_left))

/-- 对偶版（原文 §3 用到）：任意 S 有可数子族同 meet。由补运算化归 join 版。 -/
theorem mb_countable_inf (h : mb_ccc A) (S : Set A) :
    ∃ T ⊆ S, T.Countable ∧ sInf T = sInf S := by
  obtain ⟨T, hTS, hTcount, hTsup⟩ := mb_countable_sup h (Compl.compl '' S)
  refine ⟨Compl.compl '' T, ?_, hTcount.image _, ?_⟩
  · rintro x ⟨y, hyT, rfl⟩
    obtain ⟨z, hzS, hz⟩ := hTS hyT
    rwa [← hz, compl_compl]
  · rw [← compl_sSup', hTsup, compl_sSup', Set.image_image]
    simp
