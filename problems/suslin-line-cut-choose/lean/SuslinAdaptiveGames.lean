import SuslinCountableDistributivity

namespace SuslinGames
open Set Function Cardinal Order TopologicalSpace CubeGames BaireGames
open scoped Cardinal Topology
noncomputable section

variable {A J : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
  [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
  [LinearOrder J] [WellFoundedLT J] [Countable J]

/-- An interval decides all answers through stage j when every point
inside it generates the same actual history through that stage. -/
def Decides (K : Set A) (σ : Strategy A J) (j : J) : Set (Set A) :=
  {U | Inside K U ∧ ∀ x∈U,∀y∈U,∀ k≤j, history σ x k=history σ y k}

omit [OrderTopology A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Countable J] in
lemma decides_down (K : Set A) (σ : Strategy A J) (j : J) :
    DownwardIntervals K (Decides K σ j) := by
  intro U hU V hV hVU
  exact ⟨hV,fun x hx y hy k hk => hU.2 x (hVU hx) y (hVU hy) k hk⟩

lemma decides_dense (hccc : CountableChainCondition A) {K : Set A}
    (hK : NowhereSeparable K) (σ : Strategy A J) (j : J) :
    DenseIntervals K (Decides K σ j) := by
  refine wellFounded_lt.induction (C:=fun j=>DenseIntervals K (Decides K σ j)) j ?_
  intro j IH U hU
  let D : {k : J // k<j}→Set (Set A) := fun k=>Decides K σ k.1
  obtain ⟨W,hWU,hW⟩ := countable_distributivity hccc hK D
    (fun k=>IH k.1 k.2) (fun k V hV=>hV.1)
    (fun k=>decides_down K σ k.1) hU
  have hWK : Inside K W := ⟨hWU.1,hWU.2.trans hU.2⟩
  have hprev : ∀ x∈W,∀y∈W,∀k<j, history σ x k=history σ y k :=
    fun x hx y hy k hk=> (hW ⟨k,hk⟩).2 x hx y hy k le_rfl
  obtain ⟨z,hz⟩ := basic_nonempty hWU.1
  let Q : Set A := σ j (fun k=>history σ z k.1)
  have hQ : IsOpen Q := (σ j (fun k=>history σ z k.1)).2
  have hchoose : ∃ V,Inside W V ∧ (V⊆Q ∨ V⊆Qᶜ) := by
    by_cases h : (W∩Q).Nonempty
    · obtain ⟨V,hV⟩ := interval_inside_open ((basic_open hWU.1).inter hQ) h
      exact ⟨V,⟨hV.1,hV.2.trans inter_subset_left⟩,
        Or.inl (hV.2.trans inter_subset_right)⟩
    · exact ⟨W,⟨hWU.1,Subset.rfl⟩,Or.inr (fun x hx hq=>h ⟨x,hx,hq⟩)⟩
  obtain ⟨V,hVW,hside⟩ := hchoose
  refine ⟨V,⟨⟨hVW.1,hVW.2.trans hWK.2⟩,?_⟩,
    ⟨hVW.1,hVW.2.trans hWU.2⟩⟩
  intro x hx y hy k hk
  rcases lt_or_eq_of_le hk with hlt|he
  · exact hprev x (hVW.2 hx) y (hVW.2 hy) k hlt
  · subst k
    have hxq : (fun k : {k : J // k<j}=>history σ x k.1) =
        (fun k : {k : J // k<j}=>history σ z k.1) :=
      funext fun k=>hprev x (hVW.2 hx) z hz k.1 k.2
    have hyq : (fun k : {k : J // k<j}=>history σ y k.1) =
        (fun k : {k : J // k<j}=>history σ z k.1) :=
      funext fun k=>hprev y (hVW.2 hy) z hz k.1 k.2
    have he₁ := history_eq σ x j
    have he₂ := history_eq σ y j
    rw [hxq] at he₁
    rw [hyq] at he₂
    rcases hside with hin|hout
    · exact (he₁.2 (hin hx)).trans (he₂.2 (hin hy)).symm
    · have h₁ : history σ x j=false := by
        cases hxj : history σ x j
        · rfl
        · exact False.elim ((hout hx) (he₁.1 hxj))
      have h₂ : history σ y j=false := by
        cases hyj : history σ y j
        · rfl
        · exact False.elim ((hout hy) (he₂.1 hyj))
      exact h₁.trans h₂.symm

/-- Every actual countable-length adaptive strategy has a terminal
outcome containing an interval inside K. No determinacy hypothesis. -/
theorem terminal_interval (hccc : CountableChainCondition A) {K : Set A}
    (hKb : BasicInterval K) (hK : NowhereSeparable K) (σ : Strategy A J) :
    ∃ h : J→Bool,∃ V : Set A,Inside K V ∧ V⊆outcome σ h := by
  obtain ⟨V,hV,hall⟩ := countable_distributivity hccc hK (Decides K σ)
    (decides_dense hccc hK σ) (fun j U hU=>hU.1) (decides_down K σ) (U:=K)
    ⟨hKb,Subset.rfl⟩
  obtain ⟨x,hx⟩ := basic_nonempty hV.1
  refine ⟨history σ x,V,hV,?_⟩
  intro y hy
  have he : history σ y=history σ x :=
    funext fun j=>(hall j).2 y hy x hx j le_rfl
  rw [← he]
  exact history_outcome σ y

end
end SuslinGames
