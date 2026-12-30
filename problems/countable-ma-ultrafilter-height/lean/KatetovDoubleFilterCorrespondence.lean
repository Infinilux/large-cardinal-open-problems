import KatetovDoubleHausdorff
import RootIntervalChain

/-! Complete proof of the source's interval realization, for a distinguished
point having a clopen neighborhood base. No H-closed theorem is assumed. -/
namespace AscendingOpenFilters
open Set Filter
open scoped Topology
namespace Doubled
variable {X : Type*} [TopologicalSpace X] [T2Space X] (r : X)

omit [T2Space X] in
theorem lift0_mono : Monotone (lift0 r) := by
  intro A B hAB p hp
  exact point_cases r (P:=fun p => p∈lift0 r A → p∈lift0 r B)
    (fun _ _ h => hAB h) (by simp) (by simp) p hp

omit [T2Space X] in
@[simp] theorem lift0_inter (A B : Set X) :
    lift0 r (A∩B)=lift0 r A∩lift0 r B := by
  ext p
  exact point_cases r (P:=fun p => p∈lift0 r (A∩B) ↔ p∈lift0 r A∩lift0 r B)
    (fun x hx => Iff.rfl) (by simp) (by simp) p

omit [T2Space X] in
@[simp] theorem lift0_empty : lift0 r ∅ = ∅ := by
  ext p
  exact point_cases r (P:=fun p => p∈lift0 r ∅ ↔ p∈(∅:Set (Doubled r)))
    (by simp) (by simp) (by simp) p

omit [T2Space X] in
theorem lift0_nonroot : lift0 r ({r}:Set X)ᶜ = lift0 r univ := by
  ext p
  apply point_cases r (P:=fun p => p∈lift0 r ({r}:Set X)ᶜ ↔ p∈lift0 r univ) ?_ ?_ ?_ p
  · intro x hx
    simp [hx]
  · simp
  · simp

omit [T2Space X] in
theorem lift0_slice0 (O : Set (Doubled r)) : lift0 r (slice0 r O)=O∩lift0 r univ := by
  ext p
  apply point_cases r (P:=fun p => p∈lift0 r (slice0 r O) ↔ p∈O∩lift0 r univ) ?_ ?_ ?_ p
  · intro x hx
    simp [slice0,hx]
  · simp
  · simp

omit [T2Space X] in
theorem lift0_slice0_compl (O : Set (Doubled r)) :
    lift0 r (slice0 r O)ᶜ=Oᶜ∩lift0 r univ := by
  ext p
  apply point_cases r (P:=fun p=>p∈lift0 r (slice0 r O)ᶜ ↔ p∈Oᶜ∩lift0 r univ) ?_ ?_ ?_ p
  · intro x hx
    simp [slice0,hx]
  · simp
  · simp

/-- The second copy with the ultrafilter points absorbs every possible free
open filter; hence each such filter must contain the complement, copy zero. -/
theorem first_supported {F : Filter (Doubled r)} (hF : FreeOpen F) : lift0 r univ∈F := by
  by_contra hn
  let G : Filter X := Filter.comap (second r) F
  have hG : FreeOpen G := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨O,hOF,hsub⟩
      obtain ⟨P,hP,hPF,hPO⟩ := hF.1.2 O hOF
      have hp : slice1 r P⊆(∅:Set X) :=
        (slice1_mono r hPO).trans hsub
      apply hn
      apply mem_of_superset hPF
      intro p
      apply point_cases r (P:=fun p => p∈P → p∈lift0 r univ) ?_ ?_ ?_ p
      · intro x hx _
        exact mem_univ x
      · intro x hx
        exact False.elim (hp hx)
      · intro U hU
        have hs := ((isOpen_iff r P).mp hP).2.2 U hU
        exact False.elim (U.property.1.1.1 (mem_of_superset hs.2 hp))
    · rintro A ⟨O,hOF,hsub⟩
      obtain ⟨P,hP,hPF,hPO⟩ := hF.1.2 O hOF
      exact ⟨slice1 r P,((isOpen_iff r P).mp hP).2.1,
        ⟨P,hPF,subset_rfl⟩,(slice1_mono r hPO).trans hsub⟩
    · intro x
      obtain ⟨O,hO,hx,hOF⟩ := hF.2 (second r x)
      exact ⟨slice1 r O,((isOpen_iff r O).mp hO).2.1,hx,⟨Oᶜ,hOF,subset_rfl⟩⟩
  obtain ⟨U,hUG,hU⟩ := freeOpenUltra_extension hG
  let u : ExtraPoints X := ⟨U,hU⟩
  obtain ⟨O,hO,hu,hOF⟩ := hF.2 (extra r u)
  have h1U := ((isOpen_iff r O).mp hO).2.2 u hu
  have hcG : (slice1 r O)ᶜ∈G := ⟨Oᶜ,hOF,subset_rfl⟩
  exact no_disjoint_members hU.1.1.1 h1U.2 (hUG hcG) disjoint_compl_right

def restrictFirst (F : Filter (Doubled r)) (h : lift0 r univ∈F) : Filter X where
  sets := {A | lift0 r A∈F}
  univ_sets := h
  sets_of_superset := fun hA hAB => mem_of_superset hA (lift0_mono r hAB)
  inter_sets := by
    intro A B hA hB
    change lift0 r (A∩B)∈F
    rw [lift0_inter]
    exact inter_mem hA hB

omit [T2Space X] in
@[simp] theorem mem_restrictFirst {F : Filter (Doubled r)} {h : lift0 r univ∈F} {A : Set X} :
    A∈restrictFirst r F h ↔ lift0 r A∈F := Iff.rfl

def ClopenRootBase : Prop :=
  ∀ W : Set X, IsOpen W → r∈W → ∃ C : Set X, IsOpen C ∧ IsOpen Cᶜ ∧ r∈C ∧ C⊆W

theorem restrictFirst_properOpen {F : Filter (Doubled r)} (hF : FreeOpen F) :
    ProperOpen (restrictFirst r F (first_supported r hF)) := by
  constructor
  · intro h
    exact hF.1.1 (by simpa only [mem_restrictFirst,lift0_empty] using h)
  · intro A hA
    obtain ⟨O,hO,hOF,hsub⟩ := hF.1.2 _ ((mem_restrictFirst r).mp hA)
    refine ⟨slice0 r O,((isOpen_iff r O).mp hO).1,?_ ,?_⟩
    · rw [mem_restrictFirst,lift0_slice0]
      exact inter_mem hOF (first_supported r hF)
    · exact (slice0_mono r hsub).trans (by rw [slice0_lift0]; exact inter_subset_left)

theorem restrictFirst_compl {F : Filter (Doubled r)} (hF : FreeOpen F) {O : Set (Doubled r)}
    (hO : Oᶜ∈F) : (slice0 r O)ᶜ∈restrictFirst r F (first_supported r hF) := by
  rw [mem_restrictFirst,lift0_slice0_compl]
  exact inter_mem hO (first_supported r hF)

theorem restrictFirst_free_away {F : Filter (Doubled r)} (hF : FreeOpen F)
    (x : X) (hx : x≠r) :
    ∃ O : Set X, IsOpen O ∧ x∈O ∧ Oᶜ∈restrictFirst r F (first_supported r hF) := by
  obtain ⟨O,hO,hxO,hOF⟩ := hF.2 (first r x hx)
  exact ⟨slice0 r O,((isOpen_iff r O).mp hO).1,⟨hx,hxO⟩,restrictFirst_compl r hF hOF⟩

theorem restrictFirst_root {F : Filter (Doubled r)} (hF : FreeOpen F)
    (hbase : ClopenRootBase r) : RootInterval r (restrictFirst r F (first_supported r hF)) := by
  classical
  let G := restrictFirst r F (first_supported r hF)
  have hG := restrictFirst_properOpen r hF
  refine ⟨hG,?_,?_⟩
  · intro W hW
    obtain ⟨V,hVW,hV,hrV⟩ := mem_nhds_iff.mp hW
    obtain ⟨C,hC,hCc,hrC,hCV⟩ := hbase V hV hrV
    by_cases hCG : C∈G
    · exact mem_of_superset hCG (hCV.trans hVW)
    · let H := withSet G Cᶜ
      have hH : FreeOpen H := by
        refine ⟨⟨withSet_proper (by simpa using hCG),withSet_open hG.2 hCc⟩,?_⟩
        intro x
        by_cases hx : x=r
        · exact ⟨C,hC,hx.symm ▸ hrC,withSet_contains G Cᶜ⟩
        · obtain ⟨O,hO,hxO,hOG⟩ := restrictFirst_free_away r hF x hx
          exact ⟨O,hO,hxO,withSet_le G Cᶜ hOG⟩
      obtain ⟨U,hUH,hU⟩ := freeOpenUltra_extension hH
      let u : ExtraPoints X := ⟨U,hU⟩
      obtain ⟨O,hO,huO,hOF⟩ := hF.2 (extra r u)
      have hs := ((isOpen_iff r O).mp hO).2.2 u huO
      have hGc := restrictFirst_compl r hF hOF
      have hUc : (slice0 r O)ᶜ∈U := hUH (withSet_le G Cᶜ hGc)
      exact False.elim (no_disjoint_members hU.1.1.1 hs.1 hUc disjoint_compl_right)
  · rw [mem_restrictFirst,lift0_nonroot]
    exact first_supported r hF

def extendFirst (G : Filter X) (h : ({r}:Set X)ᶜ∈G) : Filter (Doubled r) where
  sets := {O | slice0 r O∈G}
  univ_sets := by change slice0 r univ∈G; rwa [slice0_univ]
  sets_of_superset := fun hO hOP => mem_of_superset hO (slice0_mono r hOP)
  inter_sets := by
    intro O P hO hP
    change slice0 r (O∩P)∈G
    rw [slice0_inter]
    exact inter_mem hO hP

omit [T2Space X] in
@[simp] theorem mem_extendFirst {G : Filter X} {h : ({r}:Set X)ᶜ∈G} {O : Set (Doubled r)} :
    O∈extendFirst r G h ↔ slice0 r O∈G := Iff.rfl

omit [T2Space X] in
theorem extendFirst_lift0 {G : Filter X} {h : ({r}:Set X)ᶜ∈G} {A : Set X} :
    lift0 r A∈extendFirst r G h ↔ A∈G := by
  rw [mem_extendFirst,slice0_lift0]
  exact ⟨fun hh => mem_of_superset hh inter_subset_left,fun hh => inter_mem hh h⟩

theorem extendFirst_free {G : Filter X} (hG : RootInterval r G) :
    FreeOpen (extendFirst r G hG.2.2) := by
  let F := extendFirst r G hG.2.2
  have h0 : lift0 r univ∈F := (extendFirst_lift0 r).mpr univ_mem
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    exact hG.1.1 (by simpa only [mem_extendFirst,slice0_empty] using h)
  · intro O hO
    obtain ⟨A,hA,hAG,hAO⟩ := hG.1.2 (slice0 r O) ((mem_extendFirst r).mp hO)
    refine ⟨lift0 r A,lift0_open r hA,(extendFirst_lift0 r).mpr hAG,?_⟩
    exact (lift0_mono r hAO).trans (by rw [lift0_slice0]; exact inter_subset_left)
  · intro p
    refine point_cases r (P:=fun p => ∃ O : Set (Doubled r), IsOpen O ∧ p∈O ∧ Oᶜ∈F) ?_ ?_ ?_ p
    · intro x hx
      obtain ⟨A,B,hA,hB,hxA,hrB,hd⟩ := t2_separation hx
      have hBF : lift0 r B∈F := (extendFirst_lift0 r).mpr (hG.2.1 (hB.mem_nhds hrB))
      refine ⟨lift0 r A,lift0_open r hA,hxA,mem_of_superset hBF ?_⟩
      exact fun p hp hpa => Set.disjoint_left.mp (first_disjoint_first r hd) hpa hp
    · intro x
      exact ⟨lift1 r univ,lift1_open r isOpen_univ,mem_univ x,mem_of_superset h0
        (fun p hp hpa => Set.disjoint_left.mp (first_disjoint_second r univ univ) hp hpa)⟩
    · intro U
      obtain ⟨A,B,hA,hB,hrA,hBU,hd⟩ := freeUltra_separate r U
      have hAF : lift0 r A∈F := (extendFirst_lift0 r).mpr (hG.2.1 (hA.mem_nhds hrA))
      exact ⟨joint r U B,joint_open r hB hBU,(mem_joint_extra r U U B).mpr rfl,
        mem_of_superset hAF (fun p hp hpu => Set.disjoint_left.mp (first_disjoint_joint r U hd) hp hpu)⟩

theorem restrict_extend {G : Filter X} (hG : RootInterval r G) :
    restrictFirst r (extendFirst r G hG.2.2) (first_supported r (extendFirst_free r hG))=G := by
  ext A
  rw [mem_restrictFirst]
  exact extendFirst_lift0 r (h:=hG.2.2)

theorem extend_restrict {F : Filter (Doubled r)} (hF : FreeOpen F) (hbase : ClopenRootBase r) :
    extendFirst r (restrictFirst r F (first_supported r hF)) (restrictFirst_root r hF hbase).2.2=F := by
  ext O
  rw [mem_extendFirst,mem_restrictFirst,lift0_slice0]
  exact ⟨fun h => mem_of_superset h inter_subset_left,fun h => inter_mem h (first_supported r hF)⟩

noncomputable def realizeMap (G : RootIntervalPoset r) : FreeOpenPoset (Doubled r) :=
  ⟨extendFirst r G.val G.property.2.2,extendFirst_free r G.property⟩

theorem realizeMap_order (G H : RootIntervalPoset r) :
    realizeMap r G≤realizeMap r H ↔ G≤H := by
  change extendFirst r H.val H.property.2.2≤extendFirst r G.val G.property.2.2 ↔ H.val≤G.val
  constructor
  · intro h A hA
    exact (extendFirst_lift0 r).mp (h ((extendFirst_lift0 r).mpr hA))
  · intro h O hO
    exact (mem_extendFirst r).mpr (h ((mem_extendFirst r).mp hO))

noncomputable def realizeIso (hbase : ClopenRootBase r) :
    RootIntervalPoset r ≃o FreeOpenPoset (Doubled r) :=
  OrderIso.ofBijective (realizeMap r) ⟨fun G H he => le_antisymm ((realizeMap_order r G H).mp he.le)
    ((realizeMap_order r H G).mp he.ge), fun F =>
    ⟨⟨restrictFirst r F.val (first_supported r F.property),restrictFirst_root r F.property hbase⟩,
      Subtype.ext (extend_restrict r F.property hbase)⟩⟩ (realizeMap_order r)

#print axioms realizeIso
end Doubled
end AscendingOpenFilters
