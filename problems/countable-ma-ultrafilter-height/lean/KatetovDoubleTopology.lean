import OpenFilterBasics

/-! Source Construction 1 written directly as two copies with shared
free open ultrafilter points, deleting the distinguished point in copy zero. -/
namespace AscendingOpenFilters
open Set Filter

variable {X : Type*} [TopologicalSpace X]
abbrev ExtraPoints (X : Type*) [TopologicalSpace X] := {F : Filter X // FreeOpenUltra F}

def Doubled (r : X) := {x : X // x ≠ r} ⊕ (X ⊕ ExtraPoints X)

namespace Doubled
variable (r : X)

def first (x : X) (hx : x≠r) : Doubled r := Sum.inl ⟨x,hx⟩
def second (x : X) : Doubled r := Sum.inr (Sum.inl x)
def extra (F : ExtraPoints X) : Doubled r := Sum.inr (Sum.inr F)

def slice0 (O : Set (Doubled r)) : Set X := {x | ∃ hx : x≠r, first r x hx∈O}
def slice1 (O : Set (Doubled r)) : Set X := second r ⁻¹' O

def lift0 (A : Set X) : Set (Doubled r) := {p | match p with
  | Sum.inl x => x.val∈A
  | _ => False}

def lift1 (A : Set X) : Set (Doubled r) := {p | match p with
  | Sum.inr (Sum.inl x) => x∈A
  | _ => False}

def joint (U : ExtraPoints X) (A : Set X) : Set (Doubled r) :=
  lift0 r A ∪ lift1 r A ∪ {extra r U}

@[simp] theorem mem_lift0_first (A : Set X) (x : X) (hx : x≠r) :
    first r x hx∈lift0 r A ↔ x∈A := Iff.rfl
@[simp] theorem mem_lift0_second (A : Set X) (x : X) :
    second r x∉lift0 r A := not_false
@[simp] theorem mem_lift0_extra (A : Set X) (U : ExtraPoints X) :
    extra r U∉lift0 r A := not_false
@[simp] theorem mem_lift1_first (A : Set X) (x : X) (hx : x≠r) :
    first r x hx∉lift1 r A := not_false
@[simp] theorem mem_lift1_second (A : Set X) (x : X) :
    second r x∈lift1 r A ↔ x∈A := Iff.rfl
@[simp] theorem mem_lift1_extra (A : Set X) (U : ExtraPoints X) :
    extra r U∉lift1 r A := not_false

@[simp] theorem first_inj {x y : X} {hx : x≠r} {hy : y≠r} :
    first r x hx=first r y hy ↔ x=y := by simp [first,Doubled]
@[simp] theorem second_inj {x y : X} : second r x=second r y ↔ x=y := by simp [second,Doubled]
@[simp] theorem extra_inj {U V : ExtraPoints X} :
    extra r U=extra r V ↔ U=V := by simp [extra,Doubled]
@[simp] theorem first_ne_second (x y : X) (hx : x≠r) : first r x hx≠second r y := by simp [first,second,Doubled]
@[simp] theorem first_ne_extra (x : X) (hx : x≠r) (U : ExtraPoints X) :
    first r x hx≠extra r U := by simp [first,extra,Doubled]
@[simp] theorem second_ne_extra (x : X) (U : ExtraPoints X) :
    second r x≠extra r U := by simp [second,extra,Doubled]

@[simp] theorem mem_joint_first (U : ExtraPoints X) (A : Set X) (x : X) (hx : x≠r) :
    first r x hx∈joint r U A ↔ x∈A := by simp [joint]
@[simp] theorem mem_joint_second (U : ExtraPoints X) (A : Set X) (x : X) :
    second r x∈joint r U A ↔ x∈A := by simp [joint]
@[simp] theorem mem_joint_extra (U V : ExtraPoints X) (A : Set X) :
    extra r V∈joint r U A ↔ V=U := by simp [joint]

theorem slice0_mono : Monotone (slice0 r) := fun _ _ h _ ⟨hx,hh⟩ => ⟨hx,h hh⟩
theorem slice1_mono : Monotone (slice1 r) := fun _ _ h _ hh => h hh

@[simp] theorem slice0_univ : slice0 r univ = ({r}:Set X)ᶜ := by ext x; simp [slice0]
@[simp] theorem slice1_univ : slice1 r univ = univ := rfl
@[simp] theorem slice0_empty : slice0 r ∅ = ∅ := by ext x; simp [slice0]
@[simp] theorem slice1_empty : slice1 r ∅ = ∅ := rfl

@[simp] theorem slice0_inter (O P : Set (Doubled r)) :
    slice0 r (O∩P)=slice0 r O∩slice0 r P := by
  ext x
  constructor
  · rintro ⟨hx,hO,hP⟩
    exact ⟨⟨hx,hO⟩,⟨hx,hP⟩⟩
  · rintro ⟨⟨hx,hO⟩,⟨_,hP⟩⟩
    exact ⟨hx,hO,hP⟩

@[simp] theorem slice1_inter (O P : Set (Doubled r)) :
    slice1 r (O∩P)=slice1 r O∩slice1 r P := rfl

@[simp] theorem slice0_sUnion (S : Set (Set (Doubled r))) :
    slice0 r (⋃₀ S)=⋃₀ (slice0 r '' S) := by
  ext x
  constructor
  · rintro ⟨hx,hxS⟩
    obtain ⟨O,hO,hxO⟩ := Set.mem_sUnion.mp hxS
    exact Set.mem_sUnion.mpr ⟨slice0 r O,⟨O,hO,rfl⟩,⟨hx,hxO⟩⟩
  · intro hx
    obtain ⟨_,⟨O,hO,rfl⟩,hxO⟩ := Set.mem_sUnion.mp hx
    obtain ⟨hx,hxO⟩ := hxO
    exact ⟨hx,Set.mem_sUnion.mpr ⟨O,hO,hxO⟩⟩

@[simp] theorem slice1_sUnion (S : Set (Set (Doubled r))) :
    slice1 r (⋃₀ S)=⋃₀ (slice1 r '' S) := by
  ext x
  constructor
  · intro hx
    obtain ⟨O,hO,hxO⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨slice1 r O,⟨O,hO,rfl⟩,hxO⟩
  · intro hx
    obtain ⟨_,⟨O,hO,rfl⟩,hxO⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨O,hO,hxO⟩

@[simp] theorem slice0_lift0 (A : Set X) :
    slice0 r (lift0 r A)=A∩({r}:Set X)ᶜ := by
  ext x
  change (∃ hx : x≠r, x∈A) ↔ x∈A ∧ x≠r
  tauto

@[simp] theorem slice1_lift0 (A : Set X) : slice1 r (lift0 r A)=∅ := rfl
@[simp] theorem slice0_lift1 (A : Set X) : slice0 r (lift1 r A)=∅ := by ext x; simp [slice0]
@[simp] theorem slice1_lift1 (A : Set X) : slice1 r (lift1 r A)=A := rfl

@[simp] theorem slice0_joint (U : ExtraPoints X) (A : Set X) :
    slice0 r (joint r U A)=A∩({r}:Set X)ᶜ := by
  ext x
  simp [slice0,Set.mem_inter_iff,and_comm]

@[simp] theorem slice1_joint (U : ExtraPoints X) (A : Set X) :
    slice1 r (joint r U A)=A := by
  ext x; change second r x∈joint r U A ↔ x∈A; simp

theorem freeUltra_root_compl (U : ExtraPoints X) : ({r}:Set X)ᶜ∈U.val := by
  obtain ⟨O,_,hr,hO⟩ := U.property.2 r
  exact mem_of_superset hO (fun x hx he => hx (he ▸ hr))

variable [T2Space X]

instance : TopologicalSpace (Doubled r) where
  IsOpen O := IsOpen (slice0 r O) ∧ IsOpen (slice1 r O) ∧
    ∀ U : ExtraPoints X, extra r U∈O → slice0 r O∈U.val ∧ slice1 r O∈U.val
  isOpen_univ := by
    rw [slice0_univ,slice1_univ]
    exact ⟨isClosed_singleton.isOpen_compl,isOpen_univ,
      fun U _ => ⟨freeUltra_root_compl r U,univ_mem⟩⟩
  isOpen_inter := by
    intro O P hO hP
    rw [slice0_inter,slice1_inter]
    exact ⟨hO.1.inter hP.1,hO.2.1.inter hP.2.1,
      fun U hU => ⟨inter_mem (hO.2.2 U hU.1).1 (hP.2.2 U hU.2).1,
      inter_mem (hO.2.2 U hU.1).2 (hP.2.2 U hU.2).2⟩⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨?_,?_,?_⟩
    · rw [slice0_sUnion]
      apply isOpen_sUnion
      intro W hW
      obtain ⟨O,hO,he⟩ := hW
      rw [←he]
      exact (hS O hO).1
    · rw [slice1_sUnion]
      apply isOpen_sUnion
      intro W hW
      obtain ⟨O,hO,he⟩ := hW
      rw [←he]
      exact (hS O hO).2.1
    · intro U hU
      obtain ⟨O,hO,hu⟩ := Set.mem_sUnion.mp hU
      exact ⟨mem_of_superset ((hS O hO).2.2 U hu).1 (slice0_mono r (Set.subset_sUnion_of_mem hO)),
        mem_of_superset ((hS O hO).2.2 U hu).2 (slice1_mono r (Set.subset_sUnion_of_mem hO))⟩

theorem isOpen_iff (O : Set (Doubled r)) :
    IsOpen O ↔ IsOpen (slice0 r O) ∧ IsOpen (slice1 r O) ∧
     ∀ U : ExtraPoints X, extra r U∈O → slice0 r O∈U.val ∧ slice1 r O∈U.val := Iff.rfl

theorem lift0_open {A : Set X} (hA : IsOpen A) : IsOpen (lift0 r A) := by
  rw [isOpen_iff,slice0_lift0,slice1_lift0]
  exact ⟨hA.inter isClosed_singleton.isOpen_compl,isOpen_empty,by simp⟩

theorem lift1_open {A : Set X} (hA : IsOpen A) : IsOpen (lift1 r A) := by
  rw [isOpen_iff,slice0_lift1,slice1_lift1]
  exact ⟨isOpen_empty,hA,by simp⟩

theorem joint_open {U : ExtraPoints X} {A : Set X} (hA : IsOpen A) (hAU : A∈U.val) :
    IsOpen (joint r U A) := by
  rw [isOpen_iff,slice0_joint,slice1_joint]
  refine ⟨hA.inter isClosed_singleton.isOpen_compl,hA,?_⟩
  intro V hv
  have he := (mem_joint_extra r U V A).mp hv
  subst V
  exact ⟨inter_mem hAU (freeUltra_root_compl r U),hAU⟩

end Doubled
end AscendingOpenFilters
