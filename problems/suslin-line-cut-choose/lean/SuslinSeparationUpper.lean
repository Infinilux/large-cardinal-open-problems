import SuslinMixedTarget

namespace SuslinGames
open Set Function Cardinal Order TopologicalSpace CubeGames BaireGames
open scoped Cardinal Topology
noncomputable section

variable {A J : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
  [DenselyOrdered A] [LinearOrder J] [WellFoundedLT J]

def OrderConvex (K : Set A) : Prop :=
  ∀ a∈K,∀ b∈K,∀ c : A,a≤c → c≤b → c∈K

def splitWitness (K : Set A) : Prop :=
  ∃ a b c : A,a∈K ∧ b∈K ∧ a<c ∧ c<b

/-- Choose an open initial ray cutting a nonsingleton convex region in
two; use the whole space when no such cut is needed. -/
def rayQuery (K : Set A) : {U : Set A // IsOpen U} := by
  classical
  exact if h : splitWitness K then ⟨Iio h.choose_spec.choose_spec.choose,isOpen_Iio⟩
    else ⟨univ,isOpen_univ⟩

def priorSet (j : J)
    (p : (i : {i : J // i<j}) → ({k : J // k < i.val}→Bool) → {U : Set A // IsOpen U})
    (h : {i : J // i<j}→Bool) : Set A :=
  {x | ∀ i, x∈(if h i then (p i (fun k=>h ⟨k.1,k.2.trans i.2⟩) : Set A)
                       else (p i (fun k=>h ⟨k.1,k.2.trans i.2⟩) : Set A)ᶜ)}

def rayStrategy : Strategy A J :=
  wellFounded_lt.fix (fun j p past=>rayQuery (priorSet j (fun i=>p i.1 i.2) past))

def earlierOutcome (σ : Strategy A J) (h : J→Bool) (j : J) : Set A :=
  {x | ∀ i<j,x∈(if h i then (σ i (fun k=>h k.1) : Set A)
                       else (σ i (fun k=>h k.1) : Set A)ᶜ)}

omit [DenselyOrdered A] in
lemma rayStrategy_unfold (h : J→Bool) (j : J) :
    (rayStrategy : Strategy A J) j (fun i=>h i.1) = rayQuery (earlierOutcome rayStrategy h j) := by
  nth_rw 1 [rayStrategy]
  rw [WellFounded.fix_eq]
  congr 1
  ext x
  simp [priorSet,earlierOutcome,rayStrategy,Subtype.forall]

omit [DenselyOrdered A] in
lemma ray_side_convex (K : Set A) (h : Bool) :
    OrderConvex (if h then (rayQuery K : Set A) else (rayQuery K : Set A)ᶜ) := by
  classical
  by_cases hs : splitWitness K
  · have he : (rayQuery K : Set A)=Iio hs.choose_spec.choose_spec.choose := by
      unfold rayQuery
      rw [dite_eq_left hs]
    rw [he]
    cases h with
    | false =>
      intro a ha b hb c hac hcb
      exact fun hc=>ha (hac.trans_lt hc)
    | true =>
      intro a ha b hb c hac hcb
      exact hcb.trans_lt hb
  · have he : (rayQuery K : Set A)=Set.univ := by
      unfold rayQuery
      rw [dite_eq_right hs]
    rw [he]
    cases h with
    | false =>
      intro a ha b hb c hac hcb
      exact False.elim (ha (mem_univ a))
    | true =>
      intro a ha b hb c hac hcb
      exact mem_univ _

omit [DenselyOrdered A] in
lemma earlierOutcome_convex (h : J→Bool) (j : J) :
    OrderConvex (earlierOutcome (rayStrategy : Strategy A J) h j) := by
  intro a ha b hb c hac hcb i hi
  have ha' := ha i hi
  have hb' := hb i hi
  rw [rayStrategy_unfold] at ha' hb' ⊢
  exact ray_side_convex _ (h i) a ha' b hb' c hac hcb

omit [DenselyOrdered A] in
lemma ray_discard {K : Set A} (hK : OrderConvex K) (hs : splitWitness K) (h : Bool) :
    ∃ V : Set A,BasicInterval V ∧ V⊆K ∧
      V⊆(if h then (rayQuery K : Set A)ᶜ else (rayQuery K : Set A)) := by
  classical
  let a := hs.choose
  let b := hs.choose_spec.choose
  let c := hs.choose_spec.choose_spec.choose
  obtain ⟨ha,hb,hac,hcb⟩ := hs.choose_spec.choose_spec.choose_spec
  have he : (rayQuery K : Set A)=Iio c := by
    unfold rayQuery
    rw [dite_eq_left hs]
  cases h with
  | false =>
    refine ⟨Ioo a c,⟨a,c,hac,rfl⟩,?_ ,?_⟩
    · intro x hx
      exact hK a ha b hb x hx.1.le (hx.2.trans hcb).le
    · rw [he]
      exact Ioo_subset_Iio_self
  | true =>
    refine ⟨Ioo c b,⟨c,b,hcb,rfl⟩,?_ ,?_⟩
    · intro x hx
      exact hK a ha b hb x (hac.trans hx.1).le hx.2.le
    · rw [he]
      exact fun x hx => fun hn => (hx.1.trans hn).false

omit [LinearOrder A] [OrderTopology A] [DenselyOrdered A] [WellFoundedLT J] in
lemma terminal_subset_earlier (σ : Strategy A J) (h : J→Bool) (j : J) :
    outcome σ h⊆earlierOutcome σ h j := fun _ hx i _=>hx i

omit [TopologicalSpace A] [OrderTopology A] in
lemma exists_splitWitness {K : Set A} {x y : A} (hx : x∈K) (hy : y∈K) (hne : x≠y) :
    splitWitness K := by
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · obtain ⟨z,hxz,hzy⟩ := exists_between hxy
    exact ⟨x,y,z,hx,hy,hxz,hzy⟩
  · obtain ⟨z,hyz,hzx⟩ := exists_between hyx
    exact ⟨y,x,z,hy,hx,hyz,hzx⟩

/-- At every unresolved stage the strategy discards a nonempty open
interval. An uncountable play with two possible points would give an
uncountable pairwise disjoint family of open intervals, violating ccc. -/
theorem rayStrategy_wins (hccc : CountableChainCondition A) (hJ : ℵ₀<#J) :
    WinsSeparation (rayStrategy : Strategy A J) := by
  intro h x hx y hy
  by_contra hne
  have hsplit : ∀ j,splitWitness (earlierOutcome (rayStrategy : Strategy A J) h j) :=
    fun j=>exists_splitWitness (terminal_subset_earlier _ _ _ hx)
      (terminal_subset_earlier _ _ _ hy) hne
  have hV : ∀ j,∃ V : Set A,BasicInterval V ∧
      V⊆earlierOutcome (rayStrategy : Strategy A J) h j ∧
      V⊆(if h j then ((rayStrategy : Strategy A J) j (fun i=>h i.1) : Set A)ᶜ
                  else ((rayStrategy : Strategy A J) j (fun i=>h i.1) : Set A)) := by
    intro j
    rw [rayStrategy_unfold]
    exact ray_discard (earlierOutcome_convex h j) (hsplit j) (h j)
  choose V hV using hV
  have hd : ∀ i j : J,i<j → Disjoint (V i) (V j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro a hai haj
    have h₁ := (hV i).2.2 hai
    have h₂ := (hV j).2.1 haj i hij
    by_cases he : h i=true
    · exact (by simpa [he] using h₁ : a∉((rayStrategy : Strategy A J) i (fun k=>h k.1) : Set A))
        (by simpa [he] using h₂)
    · have he' : h i=false := Bool.eq_false_of_not_eq_true he
      exact (by simpa [he'] using h₂ : a∉((rayStrategy : Strategy A J) i (fun k=>h k.1) : Set A))
        (by simpa [he'] using h₁)
  have hi : Injective V := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · obtain ⟨a,ha⟩ := basic_nonempty (hV i).1
      exact Set.disjoint_left.1 (hd i j hlt) ha (he ▸ ha)
    · obtain ⟨a,ha⟩ := basic_nonempty (hV j).1
      exact Set.disjoint_left.1 (hd j i hgt) ha (he.symm ▸ ha)
  have hcnt : (range V).Countable := hccc _
    (by rintro _ ⟨j,rfl⟩; exact ⟨basic_open (hV j).1,basic_nonempty (hV j).1⟩)
    (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
      have hne' : i≠j := fun h=>hne (congrArg V h)
      rcases lt_or_gt_of_ne hne' with he|he
      · exact hd _ _ he
      · exact (hd _ _ he).symm)
  have hcard := le_aleph0_iff_set_countable.2 hcnt
  rw [mk_range_eq _ hi] at hcard
  exact hJ.not_ge hcard

end
end SuslinGames
