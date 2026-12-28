import UnconditionalSeminorm
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
set_option autoImplicit false
namespace BanachIdeal
open Set Finset

def SSquare (p q : Seminorm ℝ C00) (A : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, A = B ∪ C ∧ SMember p B ∧ SMember q C

theorem ind_sub (F G : Finset ℕ) (hG : G ⊆ F) : ind F - ind G = ind (F \ G) := by
  classical
  ext i
  simp only [Finsupp.sub_apply,ind_apply,Finset.mem_sdiff]
  by_cases hfi : i ∈ F <;> by_cases hgi : i ∈ G
  · simp [hfi,hgi]
  · simp [hfi,hgi]
  · exact (hfi (hG hgi)).elim
  · simp [hfi,hgi]

theorem ind_mono {p : Seminorm ℝ C00} (hp : CoordinateMonotone p)
    {F G : Finset ℕ} (hFG : F ⊆ G) : p (ind F) ≤ p (ind G) := by
  apply hp
  intro i
  by_cases h : i ∈ F
  · simp [ind_apply,h,hFG h]
  · simp [ind_apply,h]

theorem SMember_inf_of_square (p q : Seminorm ℝ C00) (A : Set ℕ) :
    SSquare p q A → SMember (p ⊓ q) A := by
  classical
  rintro ⟨B,C,rfl,⟨M,hM⟩,⟨N,hN⟩⟩
  refine ⟨M+N,fun F hF => ?_⟩
  let G := F.filter (fun i => i ∈ B)
  have hG : G ⊆ F := Finset.filter_subset _ _
  have hGB : (G : Set ℕ) ⊆ B := fun i hi => (Finset.mem_filter.mp hi).2
  have hGC : ((F \ G : Finset ℕ) : Set ℕ) ⊆ C := by
    intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    rcases hF hi'.1 with hB | hC
    · exact (hi'.2 (Finset.mem_filter.mpr ⟨hi'.1,hB⟩)).elim
    · exact hC
  rw [Seminorm.inf_apply]
  refine (ciInf_le Seminorm.bddBelow_range_add (ind G)).trans ?_
  rw [ind_sub F G hG]
  exact add_le_add (hM G hGB) (hN _ hGC)

theorem round_split (p q : Seminorm ℝ C00) (hp : CoordinateMonotone p)
    (hq : CoordinateMonotone q) (F : Finset ℕ) (M : ℝ)
    (hF : (p ⊓ q) (ind F) ≤ M) :
    ∃ G : Finset ℕ, G ⊆ F ∧ p (ind G) ≤ 2*(M+1) ∧
      q (ind (F \ G)) ≤ 2*(M+1) := by
  classical
  have hlt : (⨅ u : C00, p u + q (ind F - u)) < M+1 := by
    rw [← Seminorm.inf_apply]
    linarith
  obtain ⟨u,hu⟩ := exists_lt_of_ciInf_lt hlt
  let G := F.filter (fun i => (1/2 : ℝ) ≤ |u i|)
  have hG : G ⊆ F := Finset.filter_subset _ _
  have hP : p (ind G) ≤ 2 * p u := by
    calc
      _ ≤ p ((2 : ℝ) • u) := by
        apply hp
        intro i
        rw [ind_apply,Finsupp.smul_apply,smul_eq_mul,abs_mul]
        have hab : |(2 : ℝ)| = 2 := by norm_num
        rw [hab]
        by_cases hi : i ∈ G
        · have hh := (Finset.mem_filter.mp hi).2
          simp [hi]
          linarith
        · simp [hi]
      _ = _ := by rw [map_smul_eq_mul]; norm_num
  have hQ : q (ind (F \ G)) ≤ 2 * q (ind F - u) := by
    calc
      _ ≤ q ((2 : ℝ) • (ind F - u)) := by
        apply hq
        intro i
        rw [ind_apply,Finsupp.smul_apply,smul_eq_mul,abs_mul,Finsupp.sub_apply]
        have hab : |(2 : ℝ)| = 2 := by norm_num
        rw [hab]
        by_cases hi : i ∈ F \ G
        · have hh := Finset.mem_sdiff.mp hi
          have hsmall : |u i| < 1/2 := by
            by_contra! hh'
            exact hh.2 (Finset.mem_filter.mpr ⟨hh.1,hh'⟩)
          rw [ite_eq_left hi]
          rw [ind_apply,ite_eq_left hh.1,abs_one]
          have hbound : (1/2 : ℝ) ≤ |1-u i| := by
            have ha := le_abs_self (u i)
            have hb := le_abs_self (1-u i)
            linarith
          linarith
        · simp [hi]
      _ = _ := by rw [map_smul_eq_mul]; norm_num
  have hpu := apply_nonneg p u
  have hqu := apply_nonneg q (ind F-u)
  exact ⟨G,hG,by linarith,by linarith⟩

/-- A finite color split of F with both seminorm costs bounded. -/
def GoodColor (p q : Seminorm ℝ C00) (K : ℝ) (F : Finset ℕ) (c : ℕ → Bool) : Prop :=
  p (ind (F.filter (fun i => c i = true))) ≤ K ∧
  q (ind (F.filter (fun i => c i = false))) ≤ K

theorem goodColor_smaller {p q : Seminorm ℝ C00} (hp : CoordinateMonotone p)
    (hq : CoordinateMonotone q) {K : ℝ} {F G : Finset ℕ} {c : ℕ → Bool}
    (hFG : F ⊆ G) (hG : GoodColor p q K G c) : GoodColor p q K F c :=
  ⟨(ind_mono hp (Finset.filter_subset_filter _ hFG)).trans hG.1,
   (ind_mono hq (Finset.filter_subset_filter _ hFG)).trans hG.2⟩

theorem round_split_color (p q : Seminorm ℝ C00) (hp : CoordinateMonotone p)
    (hq : CoordinateMonotone q) (F : Finset ℕ) (M : ℝ)
    (hF : (p ⊓ q) (ind F) ≤ M) :
    ∃ c : ℕ → Bool, GoodColor p q (2*(M+1)) F c := by
  classical
  obtain ⟨G,hGF,hpG,hqG⟩ := round_split p q hp hq F M hF
  let c (i : ℕ) := decide (i ∈ G)
  have hG : F.filter (fun i => c i = true) = G := by
    ext i
    simp [c,Finset.mem_filter]
    exact fun hi => hGF hi
  have hC : F.filter (fun i => c i = false) = F \ G := by
    ext i
    simp [c,Finset.mem_filter,Finset.mem_sdiff]
  exact ⟨c,by simpa only [GoodColor,hG,hC] using And.intro hpG hqG⟩

section CompactColors
local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

theorem goodColor_closed (p q : Seminorm ℝ C00) (K : ℝ) (F : Finset ℕ) :
    IsClosed {c : ℕ → Bool | GoodColor p q K F c} := by
  classical
  let T := F.powerset.filter (fun G => p (ind G) ≤ K ∧ q (ind (F \ G)) ≤ K)
  let cyl (G : Finset ℕ) : Set (ℕ → Bool) := {c | ∀ i ∈ F, c i = decide (i ∈ G)}
  have hEq : {c : ℕ → Bool | GoodColor p q K F c} = ⋃ G ∈ T, cyl G := by
    ext c
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro hc
      let G := F.filter (fun i => c i = true)
      have hC : F.filter (fun i => c i = false) = F \ G := by
        ext i
        cases hci : c i <;> simp [G,hci]
      refine ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        hc.1, hC ▸ hc.2⟩,?_⟩
      intro i hi
      cases hci : c i <;> simp [G,hi,hci]
    · rintro ⟨G,hG,hc⟩
      have hGF := Finset.mem_powerset.mp (Finset.mem_filter.mp hG).1
      have hP : F.filter (fun i => c i = true) = G := by
        ext i
        constructor
        · intro hi
          have hh := Finset.mem_filter.mp hi
          have hci := hc i hh.1
          simpa [hci] using hh.2
        · intro hi
          refine Finset.mem_filter.mpr ⟨hGF hi,?_⟩
          simp [hc i (hGF hi),hi]
      have hQ : F.filter (fun i => c i = false) = F \ G := by
        ext i
        constructor
        · intro hi
          have hh := Finset.mem_filter.mp hi
          exact Finset.mem_sdiff.mpr ⟨hh.1,by simpa [hc i hh.1] using hh.2⟩
        · intro hi
          have hh := Finset.mem_sdiff.mp hi
          exact Finset.mem_filter.mpr ⟨hh.1,by simp [hc i hh.1,hh.2]⟩
      simpa only [GoodColor,hP,hQ] using (Finset.mem_filter.mp hG).2
  rw [hEq]
  apply isClosed_biUnion_finset
  intro G _
  have hEq' : cyl G = ⋂ i ∈ F, {c : ℕ → Bool | c i = decide (i ∈ G)} := by
    ext c
    simp [cyl]
  rw [hEq']
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem global_color {p q : Seminorm ℝ C00} (hp : CoordinateMonotone p)
    (hq : CoordinateMonotone q) (A : Set ℕ) (K : ℝ)
    (h : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → ∃ c : ℕ → Bool, GoodColor p q K F c) :
    ∃ c : ℕ → Bool, ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → GoodColor p q K F c := by
  classical
  let T : {F : Finset ℕ // (F : Set ℕ) ⊆ A} → Set (ℕ → Bool) :=
    fun F => {c | GoodColor p q K F.val c}
  have hclosed (F : {F : Finset ℕ // (F : Set ℕ) ⊆ A}) : IsClosed (T F) :=
    goodColor_closed p q K F.val
  have hfin (s : Finset {F : Finset ℕ // (F : Set ℕ) ⊆ A}) :
      (⋂ i ∈ s, T i).Nonempty := by
    let F := s.biUnion Subtype.val
    have hFA : (F : Set ℕ) ⊆ A := by
      intro i hi
      obtain ⟨G,hG,hiG⟩ := Finset.mem_biUnion.mp hi
      exact G.property hiG
    obtain ⟨c,hc⟩ := h F hFA
    refine ⟨c,mem_iInter.mpr fun G => mem_iInter.mpr fun hG => ?_⟩
    exact goodColor_smaller hp hq (fun i hi => Finset.mem_biUnion.mpr ⟨G,hG,hi⟩) hc
  obtain ⟨c,hc⟩ := CompactSpace.iInter_nonempty hclosed hfin
  exact ⟨c,fun F hF => mem_iInter.mp hc ⟨F,hF⟩⟩
end CompactColors

theorem SMember_inf_iff_square (p q : Seminorm ℝ C00)
    (hp : CoordinateMonotone p) (hq : CoordinateMonotone q) (A : Set ℕ) :
    SMember (p ⊓ q) A ↔ SSquare p q A := by
  classical
  refine ⟨?_, SMember_inf_of_square p q A⟩
  rintro ⟨M,hM⟩
  obtain ⟨c,hc⟩ := global_color hp hq A (2*(M+1))
    (fun F hF => round_split_color p q hp hq F M (hM F hF))
  let B := {i ∈ A | c i = true}
  let C := {i ∈ A | c i = false}
  have hAB : A = B ∪ C := by
    ext i
    cases hci : c i <;> simp [B,C,hci]
  refine ⟨B,C,hAB,⟨2*(M+1),?_⟩,⟨2*(M+1),?_⟩⟩
  · intro F hF
    have hFA : (F : Set ℕ) ⊆ A := fun i hi => (hF hi).1
    have hEq : F.filter (fun i => c i = true) = F := by
      apply Finset.filter_true_of_mem
      exact fun i hi => (hF hi).2
    simpa only [hEq] using (hc F hFA).1
  · intro F hF
    have hFA : (F : Set ℕ) ⊆ A := fun i hi => (hF hi).1
    have hEq : F.filter (fun i => c i = false) = F := by
      apply Finset.filter_true_of_mem
      exact fun i hi => (hF hi).2
    simpa only [hEq] using (hc F hFA).2

end BanachIdeal

#print axioms BanachIdeal.SMember_inf_iff_square
