/-
形式化范围：原文 Jeřábek 引理——amorphous 集上的任一偏序有余有限反链。
完全按原文路线：到 ω 的映射像有限；上下锥不能同为无限；一类点无限；
该类上有限锥基数取值有限，一条纤维无限故余有限，且为反链。
未做：WOAM⇒CUT、CAC^ℵ₀ 及其余部分；ZF/ZFA 中的无选择性（Lean 本身含选择公理，
此处只形式化组合论证本身，amorphous 以「每子集有限或余有限」编码）。
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Antichain
import Mathlib.Tactic

namespace Amorph

/-- 无定形集：无限，且每个无限子集的补集有限
（等价于不能分成两个无限子集）。 -/
def IsAmorphous (A : Type*) : Prop :=
  Infinite A ∧ ∀ s : Set A, s.Infinite → sᶜ.Finite

variable {A : Type*}

/-- 两个不交的无限子集与无定形性矛盾。 -/
theorem not_disjoint_infinite (hA : IsAmorphous A) {s t : Set A} (hs : s.Infinite) (ht : t.Infinite)
    (h : Disjoint s t) : False :=
  ht ((hA.2 s hs).subset (Set.subset_compl_iff_disjoint_right.mpr h.symm))

/-- 原文第一步：无定形集到 ω 的任一映射像有限
（无限像可典范地分成两个无限部分，拉回即得两个不交无限子集）。 -/
theorem finite_range (hA : IsAmorphous A) (f : A → ℕ) : (Set.range f).Finite := by
  by_contra hf
  rw [Set.not_finite] at hf
  -- 取像中的单射序列，偶、奇子列给出像的两个不交无限部分
  set u := fun n => (hf.natEmbedding _ n : ℕ) with hu
  have hu_inj : Function.Injective u :=
    Subtype.val_injective.comp (hf.natEmbedding _).injective
  have hu_mem : ∀ n, u n ∈ Set.range f := fun n => (hf.natEmbedding _ n).2
  -- 两部分在 f 下的原像
  set s := f ⁻¹' Set.range (u ∘ (2 * ·)) with hs
  set t := f ⁻¹' Set.range (u ∘ (2 * · + 1)) with ht
  have hdis : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro x ⟨m, hm⟩ ⟨n, hn⟩
    -- u (2m) = f x = u (2n+1)，与 u 单射及奇偶矛盾
    have : u (2 * m) = u (2 * n + 1) := hm.trans hn.symm
    have := hu_inj this
    omega
  -- 原像无限：若原像有限，其像有限，但像含无限集 range (u ∘ (2·))
  have hinf : ∀ g : ℕ → ℕ, Function.Injective g →
      (f ⁻¹' Set.range (u ∘ g)).Infinite := by
    intro g hg hfin
    have h1 : (Set.range (u ∘ g)).Infinite :=
      Set.infinite_range_of_injective (hu_inj.comp hg)
    have h2 : Set.range (u ∘ g) ⊆ f '' (f ⁻¹' Set.range (u ∘ g)) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨Classical.choose (hu_mem (g n)),
        ⟨n, (Classical.choose_spec (hu_mem (g n))).symm⟩,
        Classical.choose_spec (hu_mem (g n))⟩
    exact h1 ((hfin.image f).subset h2)
  exact not_disjoint_infinite hA
    (hinf _ (fun a b h => by omega))
    (hinf _ (fun a b h => by omega)) hdis

variable [PartialOrder A]

/-- 下锥类无限时：有限下锥基数的某条纤维即余有限反链（原文核心步）。 -/
theorem exists_cofinite_antichain_of_infinite_lower (hA : IsAmorphous A)
    (hD : {x : A | (Set.Iio x).Finite}.Infinite) :
    ∃ s : Set A, sᶜ.Finite ∧ IsAntichain (· ≤ ·) s := by
  -- D 本身无定形（子集无限则在 A 中补有限，在 D 中补更小），锥基数映射像有限
  have hD' : IsAmorphous {x : A // (Set.Iio x).Finite} :=
    ⟨Set.Infinite.to_subtype hD, fun s hs =>
      (Set.finite_image_iff Subtype.val_injective.injOn).mp
        ((hA.2 _ (hs.image Subtype.val_injective.injOn)).subset
          (by rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
              exact hx (Subtype.ext hxy.symm ▸ hy)))⟩
  have hfin := finite_range hD' (fun x : {x : A // (Set.Iio x).Finite} =>
    (Set.Iio x.1).ncard)
  -- 有限个纤维覆盖无限的 D，故某条纤维无限
  obtain ⟨n, -, hn⟩ : ∃ n ∈ Set.range (fun x : {x : A // (Set.Iio x).Finite} =>
      (Set.Iio x.1).ncard),
      {x : {x : A // (Set.Iio x).Finite} | (Set.Iio x.1).ncard = n}.Infinite := by
    by_contra h
    push Not at h
    have : (Set.univ : Set {x : A // (Set.Iio x).Finite}).Finite := by
      have hcov : (Set.univ : Set {x : A // (Set.Iio x).Finite}) ⊆
          ⋃ n ∈ Set.range (fun x : {x : A // (Set.Iio x).Finite} =>
            (Set.Iio x.1).ncard),
            {x | (Set.Iio x.1).ncard = n} := by
        intro x _
        exact Set.mem_biUnion ⟨x, rfl⟩ rfl
      exact (hfin.biUnion fun n hn => h n hn).subset hcov
    exact (Set.infinite_univ_iff.mpr (Set.Infinite.to_subtype hD)) this
  -- 纤维在 A 中的像 s：无限故余有限
  refine ⟨Subtype.val '' {x : {x : A // (Set.Iio x).Finite} |
    (Set.Iio x.1).ncard = n}, hA.2 _ ?_, ?_⟩
  · exact hn.image (Subtype.val_injective.injOn)
  · -- 反链：可比的不同点下锥严格嵌套，与基数同为 n 矛盾
    rintro _ ⟨⟨x, hx⟩, hxn, rfl⟩ _ ⟨⟨y, hy⟩, hyn, rfl⟩ hxy hle
    apply hxy
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hle hne
    have hss : Set.Iio x ⊂ Set.Iio y :=
      ⟨fun z hz => lt_trans hz hlt, fun hsub => lt_irrefl x (hsub hlt)⟩
    have := Set.ncard_lt_ncard hss hy
    rw [hxn, hyn] at this
    exact lt_irrefl n this

/-- Jeřábek 引理：amorphous 集上的任一偏序有余有限反链。 -/
theorem exists_cofinite_antichain (hA : IsAmorphous A) :
    ∃ s : Set A, sᶜ.Finite ∧ IsAntichain (· ≤ ·) s := by
  -- 每点的上下锥不交，不能同为无限
  have hcone : ∀ x : A, (Set.Iio x).Finite ∨ (Set.Ioi x).Finite := by
    intro x
    by_contra h
    push Not at h
    exact not_disjoint_infinite hA h.1 h.2
      (Set.disjoint_left.mpr fun _ hz1 hz2 => absurd (lt_trans hz1 hz2) (lt_irrefl _))
  -- 两类点覆盖全集，一类无限
  by_cases hD : {x : A | (Set.Iio x).Finite}.Infinite
  · exact exists_cofinite_antichain_of_infinite_lower hA hD
  · -- 上锥类无限：在对偶序上用下锥情形
    have hU : {x : A | (Set.Ioi x).Finite}.Infinite := by
      by_contra hU
      rw [Set.not_infinite] at hD hU
      have : (Set.univ : Set A).Finite := by
        have hcov : (Set.univ : Set A) ⊆
            {x | (Set.Iio x).Finite} ∪ {x | (Set.Ioi x).Finite} :=
          fun x _ => (hcone x).elim Or.inl Or.inr
        exact (hD.union hU).subset hcov
      exact (Set.infinite_univ_iff.mpr hA.1) this
    have hA' : IsAmorphous Aᵒᵈ := ⟨hA.1, fun s hs => hA.2 s hs⟩
    obtain ⟨s, hs, hanti⟩ :=
      exists_cofinite_antichain_of_infinite_lower hA' hU
    exact ⟨s, hs, fun x hx y hy hxy hle =>
      hanti hy hx (fun h => hxy h.symm) hle⟩

end Amorph
