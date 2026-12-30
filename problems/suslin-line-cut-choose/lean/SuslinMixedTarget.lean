import SuslinAdaptiveGames

namespace SuslinGames
open Set Function Cardinal Order TopologicalSpace
open scoped Cardinal Topology
noncomputable section

variable {A : Type} [LinearOrder A] [DenselyOrdered A]

lemma localSeparable_of_countable {K : Set A} (hK : K.Countable) :
    LocallySeparable K := by
  refine ⟨K,hK,Subset.rfl,?_⟩
  intro U hU
  obtain ⟨x,hx⟩ := basic_nonempty hU.1
  exact ⟨x,hU.2 hx,hx⟩

omit [DenselyOrdered A] in
lemma minimum_interval {K : Set A} (hK : BasicInterval K) :
    ∃ V : Set A, Inside K V ∧ ∀ W,Inside V W → #(W)=#(V) := by
  let C : Set Cardinal.{0} := {c | ∃ U : Set A,Inside K U ∧ #U=c}
  have hC : C.Nonempty := ⟨#K,K,⟨hK,Subset.rfl⟩,rfl⟩
  obtain ⟨V,hV,he⟩ := csInf_mem hC
  refine ⟨V,hV,?_⟩
  intro W hW
  apply le_antisymm (mk_le_mk_of_subset hW.2)
  rw [he]
  exact csInf_le (OrderBot.bddBelow _) ⟨W,⟨hW.1,hW.2.trans hV.2⟩,rfl⟩

lemma uncountable_of_nowhere {K : Set A} (hKb : BasicInterval K) (hK : NowhereSeparable K) :
    ℵ₀<#K := by
  apply lt_of_not_ge
  intro h
  exact hK K ⟨hKb,Subset.rfl⟩ (localSeparable_of_countable (le_aleph0_iff_set_countable.1 h))

lemma exists_pair_in_interval {V : Set A} (hV : BasicInterval V) :
    ∃ a∈V,∃ b∈V,a<b := by
  obtain ⟨l,r,hlr,rfl⟩ := hV
  obtain ⟨x,hx⟩ := exists_between hlr
  obtain ⟨y,hy⟩ := exists_between hx.2
  exact ⟨x,hx,y,⟨hx.1.trans hy.1,hy.2⟩,hy.1⟩

section PairChoice
variable {X J : Type} [LinearOrder J] [WellFoundedLT J] [Nonempty X]

def used (j : J) (p : {i : J // i<j}→X×X) : Set X :=
  range (fun i=>(p i).1) ∪ range (fun i=>(p i).2)

def PairGood (S : J→Set X) (j : J) (p : {i : J // i<j}→X×X) (v : X×X) : Prop :=
  v.1∈S j ∧ v.2∈S j ∧ v.1≠v.2 ∧ v.1∉used j p ∧ v.2∉used j p

omit [WellFoundedLT J] [Nonempty X] in
lemma goodPair_exists {c : Cardinal.{0}} (hc : ℵ₀≤c) (S : J→Set X)
    (hS : ∀ j,#(S j)=c) (hinit : ∀ j : J,#(Iio j)<c)
    (j : J) (p : {i : J // i<j}→X×X) : ∃ v,PairGood S j p v := by
  have hused : #(used j p)<c :=
    mk_union_le _ _ |>.trans_lt (add_lt_of_lt hc
      (mk_range_le.trans_lt (hinit j)) (mk_range_le.trans_lt (hinit j)))
  have h₁ : ∃ x∈S j,x∉used j p := by
    by_contra hn
    push Not at hn
    exact hused.not_ge ((hS j).symm.trans_le (mk_le_mk_of_subset hn))
  obtain ⟨x,hx,hxu⟩ := h₁
  have hused' : #(insert x (used j p) : Set X)<c :=
    mk_insert_le.trans_lt (add_lt_of_lt hc hused (one_lt_aleph0.trans_le hc))
  have h₂ : ∃ y∈S j,y∉insert x (used j p) := by
    by_contra hn
    push Not at hn
    exact hused'.not_ge ((hS j).symm.trans_le (mk_le_mk_of_subset hn))
  obtain ⟨y,hy,hyu⟩ := h₂
  exact ⟨(x,y),hx,hy,fun he=>hyu (mem_insert_iff.2 (Or.inl he.symm)),hxu,
    fun h=>hyu (mem_insert_of_mem _ h)⟩

def choosePair (S : J→Set X) (j : J) (p : {i : J // i<j}→X×X) : X×X := by
  classical
  exact if h : ∃ v,PairGood S j p v then h.choose
    else (Classical.choice ‹Nonempty X›,Classical.choice ‹Nonempty X›)

def pairRun (S : J→Set X) : J→X×X :=
  wellFounded_lt.fix (fun j p=>choosePair S j (fun i=>p i.1 i.2))

lemma pairRun_eq (S : J→Set X) (j : J) :
    pairRun S j=choosePair S j (fun i=>pairRun S i.1) := by
  unfold pairRun
  rw [WellFounded.fix_eq]

lemma pairRun_good {c : Cardinal.{0}} (hc : ℵ₀≤c) (S : J→Set X)
    (hS : ∀ j,#(S j)=c) (hinit : ∀ j : J,#(Iio j)<c) (j : J) :
    PairGood S j (fun i=>pairRun S i.1) (pairRun S j) := by
  classical
  rw [pairRun_eq S j]
  unfold choosePair
  have h := goodPair_exists hc S hS hinit j (fun i=>pairRun S i.1)
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Choose two disjoint selector functions for any well-ordered family of
sets all of size c whose proper initial segments have size < c. -/
lemma two_selectors {c : Cardinal.{0}} (hc : ℵ₀≤c) (S : J→Set X)
    (hS : ∀ j,#(S j)=c) (hinit : ∀ j : J,#(Iio j)<c) :
    ∃ f g : J→X,(∀ j,f j∈S j ∧ g j∈S j) ∧ Disjoint (range f) (range g) := by
  let p := pairRun S
  have hg := pairRun_good hc S hS hinit
  refine ⟨fun j=>(p j).1,fun j=>(p j).2,fun j=>⟨(hg j).1,(hg j).2.1⟩,?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨i,rfl⟩ ⟨j,he⟩
  rcases lt_trichotomy i j with hij | h | hji
  · exact (hg j).2.2.2.2 (Or.inl ⟨⟨i,hij⟩,he.symm⟩)
  · subst j
    exact (hg i).2.2.1 he.symm
  · exact (hg i).2.2.2.1 (Or.inr ⟨⟨j,hji⟩,he⟩)

end PairChoice

/-- Every interval of minimal infinite cardinality admits two disjoint
sets meeting every nonempty subinterval. This supplies the resolvability
ingredient of the original proof without an unformalized external input. -/
theorem mixed_target {K : Set A} (hKb : BasicInterval K) (hKinf : ℵ₀≤#K)
    (hmin : ∀ W,Inside K W → #W=#K) :
    ∃ T : Set A,Hits T K ∧ Hits Tᶜ K := by
  have : Nonempty A := ⟨(basic_nonempty hKb).choose⟩
  let c := #K
  let J := c.ord.ToType
  have hJ : #J=c := by rw [Cardinal.mk_toType,Cardinal.card_ord]
  let e : J ≃ K×K := Classical.choice (Cardinal.eq.mp (by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,hJ,mul_eq_self hKinf]; rfl))
  let S : J→Set A := fun j=>if (e j).1.1<(e j).2.1 then Ioo (e j).1.1 (e j).2.1 else K
  have hS : ∀ j,#(S j)=c := by
    intro j
    unfold S
    split_ifs with h
    · exact hmin _ ⟨⟨_,_,h,rfl⟩,fun x hx=>basic_convex hKb (e j).1.2 (e j).2.2
      hx.1.le hx.2.le⟩
    · rfl
  have hinit : ∀ j : J,#(Iio j)<c := by
    intro j
    exact (mk_Iio_lt j ((congrArg Cardinal.ord hJ).trans (Ordinal.type_toType c.ord).symm)).trans_le hJ.le
  obtain ⟨f,g,hfg,hdis⟩ := two_selectors hKinf S hS hinit
  have he : ∀ U,Inside K U → ∃ j,S j⊆U := by
    intro U hU
    obtain ⟨a,ha,b,hb,hab⟩ := exists_pair_in_interval hU.1
    obtain ⟨j,hej⟩ := e.surjective (⟨a,hU.2 ha⟩,⟨b,hU.2 hb⟩)
    refine ⟨j,?_⟩
    unfold S
    rw [hej]
    rw [ite_eq_left hab]
    exact fun x hx=>basic_convex hU.1 ha hb hx.1.le hx.2.le
  refine ⟨range f,?_,?_⟩
  · intro U hU
    obtain ⟨j,hj⟩ := he U hU
    exact ⟨f j,⟨j,rfl⟩,hj (hfg j).1⟩
  · intro U hU
    obtain ⟨j,hj⟩ := he U hU
    exact ⟨g j,fun hn=>Set.disjoint_left.1 hdis hn ⟨j,rfl⟩,hj (hfg j).2⟩

end
end SuslinGames
