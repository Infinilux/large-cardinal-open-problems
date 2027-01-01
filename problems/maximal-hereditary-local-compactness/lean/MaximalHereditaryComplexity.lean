module

public import MaximalHereditaryCompact
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FunProp

@[expose] public section
open Set MeasureTheory
open scoped Topology
namespace Amorocho

abbrev mh_WCode := Finset ℕ → Bool
def mh_decode (u : mh_WCode) : Set (Finset ℕ) := {F | u F = true}

theorem mh_her_meas : Measurable (fun u : mh_WCode => mh_Her (mh_decode u)) := by
  change Measurable (fun u : mh_WCode => ∀ A B : Finset ℕ, A ⊆ B → u B = true → u A = true)
  fun_prop

/-- 有限阻塞树的每个固定节点的成员测试都是 Borel。 -/
theorem mh_test_meas {k : ℕ} (p : Fin k → ℕ) : Measurable (fun u : mh_WCode => mh_T (mh_decode u) p) := by
  unfold mh_T mh_decode
  simp only [mem_ofPred_eq]
  fun_prop

/-- 无限后继等价于后继标号无界，是可数交可数并的测试。 -/
theorem mh_succ_infinite_iff (T : mh_Tree) {l : ℕ} (q : Fin l → ℕ) :
    ¬ (mh_Succ T q).Finite ↔ ∀ b : ℕ, ∃ j : ℕ, b < j ∧ T (l+1) (Fin.snoc q j) := by
  rw [Set.finite_iff_bddAbove]
  change (¬ ∃ b : ℕ, ∀ j : ℕ, T (l+1) (Fin.snoc q j) → j ≤ b) ↔ _
  push Not
  exact forall_congr' fun b => exists_congr fun j => and_comm

def mh_Bad (u : mh_WCode) (c : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ l, ∃ q : Fin l → ℕ, q ∈ mh_Level (fun _ p => mh_T (mh_decode u) p) (fun i : Fin k => c i.val) l ∧
    ¬ (mh_Succ (fun _ p => mh_T (mh_decode u) p) q).Finite

theorem mh_bad_meas (k : ℕ) : Measurable (fun z : mh_WCode × (ℕ → ℕ) => mh_Bad z.1 z.2 k) := by
  unfold mh_Bad
  apply Measurable.exists
  intro l
  apply Measurable.exists
  intro q
  apply Measurable.and
  · by_cases hkl : k ≤ l
    · have he : (fun z : mh_WCode × (ℕ → ℕ) =>
          q ∈ mh_Level (fun _ p => mh_T (mh_decode z.1) p) (fun i : Fin k => z.2 i.val) l) =
          (fun z => mh_T (mh_decode z.1) q ∧ ∀ i : Fin k, q (i.castLE hkl) = z.2 i.val) := by
        funext z
        apply propext
        exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hkl,h⟩⟩
      rw [he]
      exact ((mh_test_meas q).comp measurable_fst).and (Measurable.forall fun i => by fun_prop)
    · have he : (fun z : mh_WCode × (ℕ → ℕ) =>
          q ∈ mh_Level (fun _ p => mh_T (mh_decode z.1) p) (fun i : Fin k => z.2 i.val) l) =
          (fun _ => False) := by
        funext z; exact propext ⟨fun ⟨h,_⟩ => hkl h,False.elim⟩
      rw [he]; exact measurable_const
  · simp_rw [mh_succ_infinite_iff]
    exact Measurable.forall fun b => Measurable.exists fun j =>
      measurable_const.and ((mh_test_meas (Fin.snoc q j)).comp measurable_fst)

/-- 不局部紧恰意味着存在每个初段都有无限分支后代的实际枝。 -/
theorem mh_bad_path_iff (u : mh_WCode) (hW : mh_Her (mh_decode u)) :
    (∃ c : ℕ → ℕ, ∀ k, mh_Bad u c k) ↔
      ¬ LocallyCompactSpace {a : mh_Space // mh_Max (mh_decode u) a} := by
  classical
  let T : mh_Tree := fun _ p => mh_T (mh_decode u) p
  have hT : mh_Pruned T := fun _ _ => mh_tree_pruned hW
  rw [(mh_homeomorph (mh_decode u) hW).locallyCompactSpace_iff]
  change (∃ c : ℕ → ℕ, ∀ k, mh_Bad u c k) ↔ ¬ LocallyCompactSpace {c : ℕ → ℕ // mh_Path T c}
  rw [mh_tree_lc_iff hT]
  push Not
  constructor
  · rintro ⟨c,hbad⟩
    refine ⟨c,?_,?_⟩
    · intro k
      obtain ⟨l,q,⟨hkl,hq,hqp⟩,_⟩ := hbad k
      have he : (fun i : Fin k => q (i.castLE hkl)) = (fun i => c i.val) := funext hqp
      exact he ▸ mh_pruned_prefix hT hkl hq
    · intro k
      obtain ⟨l,q,hq,hbad⟩ := hbad k
      exact ⟨l,q,hq,hbad⟩
  · rintro ⟨c,_,h⟩
    exact ⟨c,h⟩

/-- 纸稿定理5的上界：真遗传代码中局部紧性的补集是解析集。这里不假定任何完备性定理。 -/
theorem mh_lc_coanalytic_upper :
    AnalyticSet {u : mh_WCode | ¬ (mh_Her (mh_decode u) ∧
      LocallyCompactSpace {a : mh_Space // mh_Max (mh_decode u) a})} := by
  classical
  let R : Set (mh_WCode × (ℕ → ℕ)) :=
    {z | ¬ mh_Her (mh_decode z.1) ∨ ∀ k, mh_Bad z.1 z.2 k}
  have hR : MeasurableSet R := (((mh_her_meas.comp measurable_fst).not).or
    (Measurable.forall mh_bad_meas)).setOf
  have he : {u : mh_WCode | ¬ (mh_Her (mh_decode u) ∧
      LocallyCompactSpace {a : mh_Space // mh_Max (mh_decode u) a})} = Prod.fst '' R := by
    ext u
    constructor
    · intro h
      by_cases hW : mh_Her (mh_decode u)
      · obtain ⟨c,hc⟩ := (mh_bad_path_iff u hW).mpr (fun hlc => h ⟨hW,hlc⟩)
        exact ⟨(u,c),Or.inr hc,rfl⟩
      · exact ⟨(u,fun _ => 0),Or.inl hW,rfl⟩
    · rintro ⟨⟨u,c⟩,hc,rfl⟩ ⟨hW,hL⟩
      exact hc.elim (fun hn => hn hW) (fun h => (mh_bad_path_iff u hW).mp ⟨c,h⟩ hL)
  rw [he]
  have : PolishSpace mh_WCode := { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  have : PolishSpace (ℕ → ℕ) := { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  have : PolishSpace (mh_WCode × (ℕ → ℕ)) := { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  exact hR.analyticSet.image_of_continuous continuous_fst

end Amorocho
