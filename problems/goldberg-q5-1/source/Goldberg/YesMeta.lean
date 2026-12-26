import YesMetaZFC.SetTheory.Filter
import Goldberg.Partition
/- Connect the quotient argument to the generated and maximal-proper filter
interfaces of YesMetaZFC. The internal version is in Internal.lean. -/
set_option autoImplicit false
namespace Goldberg

open YesMetaZFC.SetTheory
universe u
variable {X : Type u} (F : Basis X)

noncomputable def Basis.filter : Filter X := Filter.generated F.basic

noncomputable def Basis.plus (B : Event X) : Filter X :=
  Filter.generated (fun A => F.filter.sets A ∨ A = B)

theorem Basis.generated_iff (A : Event X) : F.filter.sets A ↔ F.Large A := by
  let G : Filter X := {
    sets := F.Large
    univ_mem := ⟨_,F.top,fun _ _ => trivial⟩
    upward := by
      rintro _ _ ⟨C,hC,h⟩ sub
      exact ⟨C,hC,fun x hx => sub (h x hx)⟩
    inter_mem := by
      rintro _ _ ⟨C,hC,h⟩ ⟨D,hD,k⟩
      exact ⟨_,F.inter hC hD,fun x hx => ⟨h x hx.1,k x hx.2⟩⟩ }
  constructor
  · exact Filter.generated_le_of_base_l (base := F.basic) G
      (fun C hc => ⟨C,hc,fun _ h => h⟩) A
  · rintro ⟨C,hC,h⟩
    exact F.filter.upward (Filter.base_mem_generated_l (base := F.basic) hC)
      (fun x hx => h x hx)

theorem Basis.filter_proper : F.filter.Proper := by
  intro h
  obtain ⟨C,hC,e⟩ := (F.generated_iff _).mp h
  obtain ⟨x,hx⟩ := F.nonempty hC
  exact e x hx

theorem Basis.plus_iff (B A : Event X) :
    (F.plus B).sets A ↔ F.Adjoin B A := by
  let G : Filter X := {
    sets := F.Adjoin B
    univ_mem := ⟨_,F.top,fun _ _ _ => trivial⟩
    upward := by
      rintro _ _ ⟨C,hC,h⟩ sub
      exact ⟨C,hC,fun x hx b => sub (h x hx b)⟩
    inter_mem := by
      rintro _ _ ⟨C,hC,h⟩ ⟨D,hD,k⟩
      exact ⟨_,F.inter hC hD,fun x hx b => ⟨h x hx.1 b,k x hx.2 b⟩⟩ }
  let base : Filter.SetFamily X := fun A => F.filter.sets A ∨ A = B
  constructor
  · apply Filter.generated_le_of_base_l (base := base) G _ A
    rintro C (hc|rfl)
    · obtain ⟨D,hD,h⟩ := (F.generated_iff _).mp hc
      exact ⟨D,hD,fun x hx _ => h x hx⟩
    · exact ⟨_,F.top,fun _ _ h => h⟩
  · rintro ⟨C,hC,h⟩
    have hc : base C := Or.inl (Filter.base_mem_generated_l (base := F.basic) hC)
    have hb : base B := Or.inr rfl
    exact (F.plus B).upward ((F.plus B).inter_mem
      (Filter.base_mem_generated_l (base := base) hc)
      (Filter.base_mem_generated_l (base := base) hb)) (fun x hx => h x hx.1 hx.2)

theorem Basis.maximal {B : Event X} (a : F.Atom B) : (F.plus B).IsUltrafilter := by
  refine ⟨fun h => a.2.2.1 ((F.plus_iff _ _).mp h),?_⟩
  intro G ext proper A h
  rcases a.2.2.2.2.2 A with yes | no
  · exact (F.plus_iff _ _).mpr yes
  · have neg := ext _ ((F.plus_iff _ _).mpr no)
    exact False.elim (Filter.not_complement_mem_of_proper_l proper h neg)

/-- The generated filter is proper and every positive set contains a
positive B whose adjunction gives a maximal proper YesMetaZFC filter. -/
def FilterAtomic (G : Filter X) :=
  G.Proper ∧ ∀ A : Event X, (∀ C, G.sets C → ∃ x, C x ∧ A x) →
    ∃ B : Event X, Sub B A ∧ (∀ C, G.sets C → ∃ x, C x ∧ B x) ∧
      (Filter.generated (fun C => G.sets C ∨ C = B)).IsUltrafilter

theorem Split.filter_atomic {F : Basis X} (s : Split F) (logic : EM) :
    FilterAtomic F.filter := by
  refine ⟨F.filter_proper,?_⟩
  intro A h
  obtain ⟨B,hb,ha⟩ := s.atomic logic A (fun C hc =>
    h C (Filter.base_mem_generated_l (base := F.basic) hc))
  refine ⟨B,hb,?_,F.maximal ha⟩
  intro C hc
  obtain ⟨D,hD,sub⟩ := (F.generated_iff _).mp hc
  obtain ⟨x,hx,k⟩ := ha.1 D hD
  exact ⟨x,sub x hx,k⟩

end Goldberg
