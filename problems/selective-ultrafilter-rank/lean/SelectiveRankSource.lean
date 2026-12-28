import SelectiveRankAddition
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Combinatorics.Hindman

/-! Source-facing endpoint: identify the recursive tree stage with the
entire generated hierarchy at ω₁, its rank with the minimal ordinal
of entry, and the sum with Mathlib's actual Čech–Stone addition. -/
open Set Filter Ordinal
namespace SelectiveRank

theorem height_lt_omega_one (t : Tree) : height t < ω₁ := by
  induction t with
  | leaf n => exact (omega_pos 1)
  | node t ih =>
    rw [height]
    exact Ordinal.iSup_lt_omega_one fun n => (Cardinal.isSuccLimit_omega 1).add_one_lt (ih n)

/-- The entire generated collection is G^p_{ω₁}, as in Definition 3.7. -/
theorem generated_iff_omega_one (p u : UF) : Generated p u ↔ u∈Stage p ω₁ := by
  exact ⟨fun ⟨t,he⟩ => ⟨t,he,height_lt_omega_one t⟩,fun ⟨t,he,_⟩ => ⟨t,he⟩⟩

theorem stage_stable_omega_one (p : UF) : Stage p (ω₁+1) = Stage p ω₁ := by
  ext u
  constructor
  · rintro ⟨t,he,_⟩
    exact (generated_iff_omega_one p u).mp ⟨t,he⟩
  · intro hu
    have hle : (ω₁ : Ordinal.{0}) ≤ (ω₁ : Ordinal.{0})+1 := by simp
    exact stage_mono p hle hu

theorem rank_entry {p u : UF} (h : Generated p u) (α : Ordinal.{0}) :
    u ∈ Stage p (α+1) ↔ rank p u≤α := by
  rw [rank_stage_iff h]
  simp

theorem rank_minimal {p u : UF} (h : Generated p u) :
    u∈Stage p (rank p u+1) ∧ ∀ α, u∈Stage p (α+1) → rank p u ≤ α :=
  ⟨(rank_entry h _).mpr le_rfl,fun _ => (rank_entry h _).mp⟩

attribute [local instance] Ultrafilter.add

theorem ufAdd_eq (u v : UF) : ufAdd u v=u+v := by
  apply Ultrafilter.ext
  intro A
  rw [mem_add]
  exact (Ultrafilter.eventually_add u v (fun x => x∈A)).symm

/-- Published Question 3.21, with actual Mathlib ultrafilter addition
and the original hierarchy G^p_{ω₁}. Selective is the nonprincipal
binary Ramsey property, explicitly an equivalent definition in the
paper's introduction. -/
theorem question3_21_source {p u v : UF} (hp : Selective p)
    (hu : u∈Stage p ω₁) (hv : v∈Stage p ω₁) :
    rank p (u+v)=rank p v+rank p u := by
  rw [←ufAdd_eq]
  exact question3_21 hp ((generated_iff_omega_one p u).mpr hu) ((generated_iff_omega_one p v).mpr hv)

#print axioms question3_21_source
end SelectiveRank
