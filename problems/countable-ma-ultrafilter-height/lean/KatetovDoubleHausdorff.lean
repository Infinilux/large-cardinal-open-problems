import KatetovDoubleTopology

namespace AscendingOpenFilters
open Set Filter
namespace Doubled
variable {X : Type*} [TopologicalSpace X] (r : X)

theorem point_cases {P : Doubled r → Prop}
    (h0 : ∀ x hx, P (first r x hx))
    (h1 : ∀ x, P (second r x))
    (he : ∀ U, P (extra r U)) : ∀ p, P p := by
  rintro (⟨x,hx⟩|(x|U))
  · exact h0 x hx
  · exact h1 x
  · exact he U

theorem disjoint_slices {O P : Set (Doubled r)}
    (h0 : Disjoint (slice0 r O) (slice0 r P))
    (h1 : Disjoint (slice1 r O) (slice1 r P))
    (he : ∀ U, extra r U∈O → extra r U∉P) : Disjoint O P := by
  apply Set.disjoint_left.mpr
  intro p
  refine point_cases r (P:=fun p => p∈O → p∉P) ?_ ?_ ?_ p
  · intro x hx hO hP
    exact Set.disjoint_left.mp h0 ⟨hx,hO⟩ ⟨hx,hP⟩
  · intro x hO hP
    exact Set.disjoint_left.mp h1 hO hP
  · exact he

theorem first_disjoint_first {A B : Set X} (h : Disjoint A B) :
    Disjoint (lift0 r A) (lift0 r B) := by
  apply disjoint_slices r
  · simpa only [slice0_lift0] using h.mono inter_subset_left inter_subset_left
  · simp
  · simp

theorem second_disjoint_second {A B : Set X} (h : Disjoint A B) :
    Disjoint (lift1 r A) (lift1 r B) := by
  apply disjoint_slices r <;> simp [h]

theorem first_disjoint_second (A B : Set X) :
    Disjoint (lift0 r A) (lift1 r B) := by
  apply disjoint_slices r <;> simp

theorem first_disjoint_joint {A B : Set X} (U : ExtraPoints X) (h : Disjoint A B) :
    Disjoint (lift0 r A) (joint r U B) := by
  apply disjoint_slices r
  · simpa only [slice0_lift0,slice0_joint] using h.mono inter_subset_left inter_subset_left
  · simp
  · simp

theorem second_disjoint_joint {A B : Set X} (U : ExtraPoints X) (h : Disjoint A B) :
    Disjoint (lift1 r A) (joint r U B) := by
  apply disjoint_slices r <;> simp [h]

theorem joint_disjoint_joint {A B : Set X} {U V : ExtraPoints X}
    (hUV : U≠V) (h : Disjoint A B) : Disjoint (joint r U A) (joint r V B) := by
  apply disjoint_slices r
  · simpa only [slice0_joint] using h.mono inter_subset_left inter_subset_left
  · simpa only [slice1_joint] using h
  · intro W
    simp only [mem_joint_extra]
    intro he he'
    exact hUV (he.symm.trans he')

theorem freeUltra_separate (x : X) (U : ExtraPoints X) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x∈A ∧ B∈U.val ∧ Disjoint A B := by
  obtain ⟨A,hA,hx,hAc⟩ := U.property.2 x
  obtain ⟨B,hB,hBU,hsub⟩ := U.property.1.1.2 _ hAc
  exact ⟨A,B,hA,hB,hx,hBU,disjoint_compl_right.mono_right hsub⟩

variable [T2Space X]

private theorem first_first_sep {x y : X} {hx : x≠r} {hy : y≠r} (h : x≠y) :
    ∃ O P : Set (Doubled r), IsOpen O ∧ IsOpen P ∧ first r x hx∈O ∧ first r y hy∈P ∧ Disjoint O P := by
  obtain ⟨A,B,hA,hB,hxA,hyB,hd⟩ := t2_separation h
  exact ⟨lift0 r A,lift0 r B,lift0_open r hA,lift0_open r hB,hxA,hyB,first_disjoint_first r hd⟩

private theorem second_second_sep {x y : X} (h : x≠y) :
    ∃ O P : Set (Doubled r), IsOpen O ∧ IsOpen P ∧ second r x∈O ∧ second r y∈P ∧ Disjoint O P := by
  obtain ⟨A,B,hA,hB,hxA,hyB,hd⟩ := t2_separation h
  exact ⟨lift1 r A,lift1 r B,lift1_open r hA,lift1_open r hB,hxA,hyB,second_disjoint_second r hd⟩

private theorem first_second_sep (x y : X) (hx : x≠r) :
    ∃ O P : Set (Doubled r), IsOpen O ∧ IsOpen P ∧ first r x hx∈O ∧ second r y∈P ∧ Disjoint O P :=
  ⟨lift0 r univ,lift1 r univ,lift0_open r isOpen_univ,lift1_open r isOpen_univ,
    mem_univ x,mem_univ y,first_disjoint_second r _ _⟩

private theorem first_extra_sep (x : X) (hx : x≠r) (U : ExtraPoints X) :
    ∃ O P : Set (Doubled r), IsOpen O ∧ IsOpen P ∧ first r x hx∈O ∧ extra r U∈P ∧ Disjoint O P := by
  obtain ⟨A,B,hA,hB,hxA,hBU,hd⟩ := freeUltra_separate x U
  exact ⟨lift0 r A,joint r U B,lift0_open r hA,joint_open r hB hBU,
    hxA,(mem_joint_extra r U U B).mpr rfl,first_disjoint_joint r U hd⟩

private theorem second_extra_sep (x : X) (U : ExtraPoints X) :
    ∃ O P : Set (Doubled r), IsOpen O ∧ IsOpen P ∧ second r x∈O ∧ extra r U∈P ∧ Disjoint O P := by
  obtain ⟨A,B,hA,hB,hxA,hBU,hd⟩ := freeUltra_separate x U
  exact ⟨lift1 r A,joint r U B,lift1_open r hA,joint_open r hB hBU,
    hxA,(mem_joint_extra r U U B).mpr rfl,second_disjoint_joint r U hd⟩

private theorem extra_extra_sep {U V : ExtraPoints X} (h : U≠V) :
    ∃ O P : Set (Doubled r), IsOpen O ∧ IsOpen P ∧ extra r U∈O ∧ extra r V∈P ∧ Disjoint O P := by
  obtain ⟨A,B,hA,hB,hAU,hBV,hd⟩ := openUltra_disjoint U.property.1 V.property.1
    (fun he => h (Subtype.ext he))
  exact ⟨joint r U A,joint r V B,joint_open r hA hAU,joint_open r hB hBV,
    (mem_joint_extra r U U A).mpr rfl,(mem_joint_extra r V V B).mpr rfl,joint_disjoint_joint r h hd⟩

instance : T2Space (Doubled r) := by
  constructor
  intro p q hne
  rcases p with (⟨x,hx⟩|(x|U)) <;> rcases q with (⟨y,hy⟩|(y|V))
  · exact first_first_sep r (hx:=hx) (hy:=hy) (fun he => hne ((first_inj r).mpr he))
  · exact first_second_sep r x y hx
  · exact first_extra_sep r x hx V
  · obtain ⟨O,P,hO,hP,hyO,hxP,hd⟩ := first_second_sep r y x hy
    exact ⟨P,O,hP,hO,hxP,hyO,hd.symm⟩
  · exact second_second_sep r (fun he => hne ((second_inj r).mpr he))
  · exact second_extra_sep r x V
  · obtain ⟨O,P,hO,hP,hyO,hUP,hd⟩ := first_extra_sep r y hy U
    exact ⟨P,O,hP,hO,hUP,hyO,hd.symm⟩
  · obtain ⟨O,P,hO,hP,hyO,hUP,hd⟩ := second_extra_sep r y U
    exact ⟨P,O,hP,hO,hUP,hyO,hd.symm⟩
  · exact extra_extra_sep r (fun he => hne ((extra_inj r).mpr he))

end Doubled
end AscendingOpenFilters
