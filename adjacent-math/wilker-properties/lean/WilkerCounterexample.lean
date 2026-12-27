import Mathlib.Topology.Sober
import Mathlib.Topology.CompactOpen
import Mathlib.Data.Nat.Find

namespace WilkerProperties
open Set

abbrev Chain := Option ℕ

structure TailOpen (refined : Bool) (U : Set Chain) : Prop where
  up : ∀ n m, n≤m → some n∈U → some m∈U
  infinity : none∈U → ∃ n : ℕ, some n∈U
  forceInfinity : refined=false → ∀ n : ℕ, some n∈U → none∈U

@[instance_reducible] def tailTopology (refined : Bool) : TopologicalSpace Chain where
  IsOpen := TailOpen refined
  isOpen_univ := ⟨fun _ _ _ _ => mem_univ _,fun _ => ⟨0,mem_univ _⟩,fun _ _ _ => mem_univ _⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun n m h hm => ⟨hU.up n m h hm.1,hV.up n m h hm.2⟩,?_,?_⟩
    · intro h
      obtain ⟨i,hi⟩ := hU.infinity h.1
      obtain ⟨j,hj⟩ := hV.infinity h.2
      exact ⟨max i j,hU.up _ _ (le_max_left ..) hi,hV.up _ _ (le_max_right ..) hj⟩
    · intro hr n hn
      exact ⟨hU.forceInfinity hr n hn.1,hV.forceInfinity hr n hn.2⟩
  isOpen_sUnion S hS := by
    refine ⟨?_,?_,?_⟩
    · intro n m hnm hn
      obtain ⟨U,hU,hn⟩ := mem_sUnion.mp hn
      exact mem_sUnion.mpr ⟨U,hU,(hS U hU).up n m hnm hn⟩
    · intro hn
      obtain ⟨U,hU,hn⟩ := mem_sUnion.mp hn
      obtain ⟨n,hn⟩ := (hS U hU).infinity hn
      exact ⟨n,mem_sUnion.mpr ⟨U,hU,hn⟩⟩
    · intro hr n hn
      obtain ⟨U,hU,hn⟩ := mem_sUnion.mp hn
      exact mem_sUnion.mpr ⟨U,hU,(hS U hU).forceInfinity hr n hn⟩

abbrev sigma : TopologicalSpace Chain := tailTopology false
abbrev tau : TopologicalSpace Chain := tailTopology true

def finiteTail (n : ℕ) : Set Chain := {x | ∃ m≥n, x = some m}
def tail (n : ℕ) : Set Chain := finiteTail n ∪ {none}

@[simp] theorem some_mem_finiteTail (n m : ℕ) : some m ∈ finiteTail n ↔ n ≤ m := by
  simp [finiteTail]
@[simp] theorem none_not_mem_finiteTail (n : ℕ) : none ∉ finiteTail n := by simp [finiteTail]
@[simp] theorem some_mem_tail (n m : ℕ) : some m ∈ tail n ↔ n ≤ m := by simp [tail]
@[simp] theorem none_mem_tail (n : ℕ) : none ∈ tail n := Or.inr rfl

theorem isOpen_tail (b : Bool) (n : ℕ) : @IsOpen Chain (tailTopology b) (tail n) := by
  show TailOpen b (tail n)
  exact ⟨fun i j h hi => (some_mem_tail ..).mpr (((some_mem_tail ..).mp hi).trans h),
    fun _ => ⟨n,(some_mem_tail ..).mpr le_rfl⟩,fun _ _ _ => none_mem_tail _⟩

theorem isOpen_finiteTail (n : ℕ) : @IsOpen Chain tau (finiteTail n) := by
  show TailOpen true (finiteTail n)
  exact ⟨fun i j h hi => (some_mem_finiteTail ..).mpr (((some_mem_finiteTail ..).mp hi).trans h),
    fun h => (none_not_mem_finiteTail _ h).elim, fun h => Bool.noConfusion h⟩

theorem tau_strictly_finer :
    (∀ U, @IsOpen Chain sigma U → @IsOpen Chain tau U) ∧
      ∃ U, @IsOpen Chain tau U ∧ ¬@IsOpen Chain sigma U := by
  constructor
  · intro U h
    exact ⟨h.up,h.infinity,fun hf => Bool.noConfusion hf⟩
  · refine ⟨finiteTail 0,isOpen_finiteTail 0,?_⟩
    intro h
    exact none_not_mem_finiteTail _ (h.forceInfinity rfl 0 (by simp))

theorem base_T0 : @T0Space Chain sigma := by
  let _ : TopologicalSpace Chain := sigma
  apply (t0Space_iff_exists_isOpen_xor_mem Chain).mpr
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => exact (h rfl).elim
    | some m => exact ⟨tail (m+1),isOpen_tail false _,Or.inl ⟨none_mem_tail _,by simp⟩⟩
  | some n =>
    cases y with
    | none => exact ⟨tail (n+1),isOpen_tail false _,Or.inr ⟨none_mem_tail _,by simp⟩⟩
    | some m =>
      have hn : n≠m := fun e => h (congrArg some e)
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact ⟨tail m,isOpen_tail false _,Or.inr ⟨by simp,by simp [h']⟩⟩
      · exact ⟨tail n,isOpen_tail false _,Or.inl ⟨by simp,by simp [h']⟩⟩

theorem closed_down {C : Set Chain} (hc : @IsClosed Chain sigma C) {n m : ℕ}
    (h : n≤m) (hm : some m∈C) : some n∈C := by
  classical
  by_contra hh
  have hO : TailOpen false Cᶜ := hc.isOpen_compl
  exact hO.up n m h hh hm

theorem closed_with_infty {C : Set Chain} (hc : @IsClosed Chain sigma C) (hi : none∈C) :
    C = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  cases x with
  | none => exact hi
  | some n =>
    by_contra hn
    have hO : TailOpen false Cᶜ := hc.isOpen_compl
    exact hO.forceInfinity rfl n hn hi

theorem base_quasiSober : @QuasiSober Chain sigma := by
  classical
  let _ : TopologicalSpace Chain := sigma
  constructor
  intro C hI hC
  by_cases hinf : none∈C
  · refine ⟨none,(isGenericPoint_iff_forall_closed hC hinf).mpr ?_⟩
    intro D hD hinf'
    rw [closed_with_infty hD hinf']
    exact subset_univ _
  · have hO : TailOpen false Cᶜ := hC.isOpen_compl
    obtain ⟨s,hs⟩ := hO.infinity hinf
    let he : ∃ n : ℕ, some n∉C := ⟨s,hs⟩
    let n := Nat.find he
    have hn : some n∉C := Nat.find_spec he
    have hex : ∃ m : ℕ, some m∈C := by
      obtain ⟨x,hx⟩ := hI.nonempty
      cases x with
      | none => exact (hinf hx).elim
      | some m => exact ⟨m,hx⟩
    obtain ⟨m,hm⟩ := hex
    have hnlt (k : ℕ) (hk : some k∈C) : k<n :=
      lt_of_not_ge (fun h => hn (closed_down hC h hk))
    have hnpos : 0<n := Nat.zero_lt_of_lt (hnlt _ hm)
    have hgen : some (n-1)∈C := by
      by_contra h
      have hh := Nat.find_min' he h
      change n≤n-1 at hh
      omega
    refine ⟨some (n-1),(isGenericPoint_iff_forall_closed hC hgen).mpr ?_⟩
    intro D hD hd a ha
    cases a with
    | none => exact (hinf ha).elim
    | some k =>
      have hk := hnlt k ha
      exact closed_down hD (by omega) hd

theorem refined_not_quasiSober : ¬@QuasiSober Chain tau := by
  classical
  let _ : TopologicalSpace Chain := tau
  intro hS
  have hp : IsIrreducible (univ : Set Chain) := by
    refine ⟨⟨none,mem_univ _⟩,?_⟩
    intro U V hU hV hnU hnV
    have hf (W : Set Chain) (hW : IsOpen W) (hN : (univ ∩ W).Nonempty) :
        ∃ n : ℕ, some n∈W := by
      obtain ⟨x,_,hx⟩ := hN
      cases x with
      | none => exact hW.infinity hx
      | some n => exact ⟨n,hx⟩
    obtain ⟨n,hn⟩ := hf U hU hnU
    obtain ⟨m,hm⟩ := hf V hV hnV
    exact ⟨some (max n m),mem_univ _,hU.up _ _ (le_max_left ..) hn,hV.up _ _ (le_max_right ..) hm⟩
  obtain ⟨x,hx⟩ := hS.sober hp isClosed_univ
  cases x with
  | none =>
    exact none_not_mem_finiteTail 0 ((hx.mem_open_set_iff (isOpen_finiteTail 0)).mpr
      ⟨some 0,mem_univ _,by simp⟩)
  | some n =>
    have h := (hx.mem_open_set_iff (isOpen_tail true (n+1))).mpr ⟨none,mem_univ _,none_mem_tail _⟩
    exact (by simp : some n ∉ tail (n+1)) h

/-- The closure test with respect to the codomain topology still holds
for the strictly finer topology, even for arbitrary families F. -/
theorem closure_test (F : Set Chain) (g : Chain)
    (h : ∀ U, @IsOpen Chain sigma U → (g∈U ↔ (F∩U).Nonempty)) :
    g ∈ @closure Chain tau F := by
  let _ : TopologicalSpace Chain := tau
  cases g with
  | none =>
    apply mem_closure_iff.mpr
    intro U hU hinf
    obtain ⟨n,hn⟩ := hU.infinity hinf
    obtain ⟨x,hxF,hxT⟩ := (h (tail n) (isOpen_tail false n)).mp (none_mem_tail n)
    refine ⟨x,?_,hxF⟩
    cases x with
    | none => exact hinf
    | some m => exact hU.up _ _ ((some_mem_tail ..).mp hxT) hn
  | some n =>
    have hn : some n∈tail n := by simp
    obtain ⟨x,hxF,hxT⟩ := (h (tail n) (isOpen_tail false n)).mp hn
    have hmiss : ¬(F∩tail (n+1)).Nonempty := by
      rw [← h (tail (n+1)) (isOpen_tail false (n+1))]
      simp
    have hx : x=some n := by
      cases x with
      | none => exact (hmiss ⟨none,hxF,none_mem_tail _⟩).elim
      | some m =>
        apply congrArg some
        have hn := (some_mem_tail ..).mp hxT
        have hh : ¬ n+1≤m := fun hnm => hmiss ⟨some m,hxF,(some_mem_tail ..).mpr hnm⟩
        omega
    exact subset_closure (hx ▸ hxF)

/-- Compact-open maps from the one-point domain identify with the codomain. -/
noncomputable def onePointCompactOpen :
    @Homeomorph Chain (@ContinuousMap PUnit.{1} Chain ⊥ sigma) sigma
      (@ContinuousMap.compactOpen PUnit.{1} Chain ⊥ sigma) := by
  letI : TopologicalSpace PUnit.{1} := ⊥
  let _ : TopologicalSpace Chain := sigma
  exact Homeomorph.continuousMapOfUnique

/-- Q5.5: the singleton-domain compact-open model has a sober codomain;
the strictly finer topology passes the closure test and is not sober. -/
theorem singleton_refinement_counterexample :
    @T0Space Chain sigma ∧ @QuasiSober Chain sigma ∧
    ((∀ U, @IsOpen Chain sigma U → @IsOpen Chain tau U) ∧
      ∃ U, @IsOpen Chain tau U ∧ ¬@IsOpen Chain sigma U) ∧
    (∀ F g, (∀ U, @IsOpen Chain sigma U → (g∈U ↔ (F∩U).Nonempty)) →
      g∈ @closure Chain tau F) ∧
    ¬ @QuasiSober Chain tau :=
  ⟨base_T0,base_quasiSober,tau_strictly_finer,closure_test,refined_not_quasiSober⟩

abbrev FnModel := @ContinuousMap PUnit.{1} Chain ⊥ sigma
abbrev compactOpenTopology : TopologicalSpace FnModel :=
  @ContinuousMap.compactOpen PUnit.{1} Chain ⊥ sigma

def evaluate (f : FnModel) : Chain := f PUnit.unit

@[instance_reducible] def refinedFnTopology : TopologicalSpace FnModel :=
  TopologicalSpace.induced evaluate tau

noncomputable def fineHomeo : @Homeomorph FnModel Chain refinedFnTopology tau := by
  let _ : TopologicalSpace FnModel := refinedFnTopology
  let _ : TopologicalSpace Chain := tau
  let e : FnModel ≃ Chain := (@Homeomorph.toEquiv Chain FnModel sigma compactOpenTopology onePointCompactOpen).symm
  refine ⟨e,continuous_induced_dom,?_⟩
  apply continuous_induced_rng.mpr
  exact continuous_id

theorem refinedFn_strict :
    (∀ O, @IsOpen FnModel compactOpenTopology O → @IsOpen FnModel refinedFnTopology O) ∧
      ∃ O, @IsOpen FnModel refinedFnTopology O ∧ ¬@IsOpen FnModel compactOpenTopology O := by
  let _ : TopologicalSpace Chain := sigma
  constructor
  · intro O hO
    let V := onePointCompactOpen.symm '' O
    have hV : @IsOpen Chain sigma V := onePointCompactOpen.symm.isOpenMap O hO
    have he : evaluate ⁻¹' V = O := by
      ext x
      constructor
      · rintro ⟨f,hf,he⟩
        have he' : onePointCompactOpen.symm f = onePointCompactOpen.symm x := he
        exact onePointCompactOpen.symm.injective he' ▸ hf
      · intro hx
        exact ⟨x,hx,rfl⟩
    exact ⟨V,tau_strictly_finer.1 V hV,he⟩
  · obtain ⟨U,hU,hn⟩ := tau_strictly_finer.2
    refine ⟨evaluate ⁻¹' U,⟨U,hU,rfl⟩,?_⟩
    intro ho
    exact hn (onePointCompactOpen.continuous.isOpen_preimage _ ho)

theorem refinedFn_not_quasiSober : ¬@QuasiSober FnModel refinedFnTopology := by
  intro h
  let _ : TopologicalSpace FnModel := refinedFnTopology
  let _ : TopologicalSpace Chain := tau
  let _ : QuasiSober FnModel := h
  exact refined_not_quasiSober fineHomeo.symm.isClosedEmbedding.quasiSober

/-- In the actual compact-open function space on PUnit.{1}, the equality of
inverse images from Property S implies the closure conclusion for the
counterexample refinement, without the pointwise-order requirement. -/
theorem refinedFn_inverse_image_closure_test (F : Set FnModel) (g : FnModel)
    (h : ∀ U : Set Chain, @IsOpen Chain sigma U →
      (g : PUnit.{1} → Chain) ⁻¹' U = ⋃ f ∈ F, (f : PUnit.{1} → Chain) ⁻¹' U) :
    g∈ @closure FnModel refinedFnTopology F := by
  let _ : TopologicalSpace FnModel := refinedFnTopology
  let _ : TopologicalSpace Chain := tau
  have htest (U : Set Chain) (hU : @IsOpen Chain sigma U) :
      evaluate g∈U ↔ ((evaluate '' F) ∩ U).Nonempty := by
    have hs := Set.ext_iff.mp (h U hU) PUnit.unit
    constructor
    · intro hg
      obtain ⟨f,hf⟩ := mem_iUnion.mp (hs.mp hg)
      obtain ⟨hfF,hfU⟩ := mem_iUnion.mp hf
      exact ⟨evaluate f,⟨f,hfF,rfl⟩,hfU⟩
    · rintro ⟨_,⟨f,hf,rfl⟩,hfU⟩
      exact hs.mpr (mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,hfU⟩⟩)
  have H := closure_test (evaluate '' F) (evaluate g) htest
  change fineHomeo g∈closure (fineHomeo '' F) at H
  rw [← fineHomeo.image_closure] at H
  obtain ⟨f,hf,he⟩ := H
  exact fineHomeo.injective he ▸ hf

theorem propertyS_closure_counterexample_Q55 :
    @T0Space Chain sigma ∧ @QuasiSober Chain sigma ∧ ¬@QuasiSober FnModel refinedFnTopology ∧
      (∀ O, @IsOpen FnModel compactOpenTopology O → @IsOpen FnModel refinedFnTopology O) ∧
      (∃ O, @IsOpen FnModel refinedFnTopology O ∧ ¬@IsOpen FnModel compactOpenTopology O) ∧
      ∀ (F : Set FnModel) (g : FnModel),
        (∀ U : Set Chain, @IsOpen Chain sigma U →
          (g : PUnit.{1} → Chain) ⁻¹' U = ⋃ f∈F, (f : PUnit.{1} → Chain) ⁻¹' U) →
        g∈ @closure FnModel refinedFnTopology F :=
  ⟨base_T0,base_quasiSober,refinedFn_not_quasiSober,refinedFn_strict.1,
    refinedFn_strict.2,refinedFn_inverse_image_closure_test⟩

end WilkerProperties
#print axioms WilkerProperties.propertyS_closure_counterexample_Q55

