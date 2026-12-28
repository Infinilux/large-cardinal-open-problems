import PartitionCardinalSpectrum
import PartitionChoice
import Mathlib.Algebra.Group.Action.End

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

abbrev LargeIndex (θ : Cardinal.{u}) := (Order.succ θ).ord.ToType

/-- θ⁺ many distinct cardinalities above θ, below the threshold
aleph_(θ⁺). We restrict to these large values, so the small cardinalities
need not be counted in the spectrum obstruction. -/
noncomputable def largeCard (θ : Cardinal.{u}) (i : LargeIndex θ) : Cardinal.{u} :=
  ℵ_ (θ.ord + i.toOrd.val + 1)

theorem largeCard_inj (θ : Cardinal.{u}) : Injective (largeCard θ) := by
  intro i j h
  have h' := Cardinal.aleph.injective h
  have h'' : θ.ord + i.toOrd.val = θ.ord + j.toOrd.val := (Ordinal.add_right_cancel 1).mp (by simpa using h')
  have he : i.toOrd.val=j.toOrd.val := add_left_cancel h''
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext he)

theorem largeCard_gt (θ : Cardinal.{u}) (i : LargeIndex θ) : θ < largeCard θ i := by
  apply (Cardinal.le_aleph_ord θ).trans_lt
  apply aleph_lt_aleph.mpr
  exact (show θ.ord≤θ.ord+i.toOrd.val from le_self_add).trans_lt (by simp)

theorem largeCard_lt (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (i : LargeIndex θ) :
    largeCard θ i < ℵ_ (Order.succ θ).ord := by
  have hc : i.toOrd.val.card≤θ := Ordinal.card_le_iff.mpr i.toOrd.property
  apply aleph_lt_aleph.mpr
  apply Ordinal.card_le_iff.mp
  rw [Ordinal.card_add_one,Ordinal.card_add,Cardinal.card_ord]
  calc
    θ+i.toOrd.val.card+1 ≤ θ+θ+1 := add_le_add (add_le_add le_rfl hc) le_rfl
    _ = θ := by rw [Cardinal.add_eq_self hθ,Cardinal.add_eq_left hθ (one_le_aleph0.trans hθ)]

/-- Every actual subset of the atoms is symmetric, using the two-block
partition determined by that subset and its complement. -/
theorem atom_subset_symmetric (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (A : Set α) : SymmetricObject (α:=α) θ A := by
  classical
  let P : Support α θ := {
    Labels := ULift.{u} Bool
    lab := fun x => ULift.up (decide (x∈A))
    bound := by rw [Cardinal.mk_uLift,Cardinal.mk_fintype,Fintype.card_bool,lift_natCast]; exact Cardinal.natCast_le_aleph0.trans hθ }
  refine ⟨P,?_⟩
  intro g hg
  change g '' A=A
  have hinv (x : α) : g x∈A ↔ x∈A := by
    have h := congrArg ULift.down (hg x)
    change decide (g x∈A)=decide (x∈A) at h
    exact decide_eq_decide.mp h
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hinv y).mpr hy
  · intro hx
    refine ⟨g.symm x,(hinv (g.symm x)).mp ?_,g.apply_symm_apply x⟩
    simpa using hx

/-- An actual cardinality class of subsets of atoms is invariant under
all atom permutations. -/
def SizeClass (c : Cardinal.{u}) : Set (Set α) := {A | #A=c}

theorem cardinal_smul_set (g : Perm α) (A : Set α) : #((g•A : Set α))=#A := by
  change #(g '' A)=#A
  exact Cardinal.mk_image_eq g.injective

theorem sizeClass_invariant (c : Cardinal.{u}) (g : Perm α) : g • SizeClass (α:=α) c=SizeClass c := by
  ext A
  constructor
  · intro hA
    obtain ⟨B,hB,rfl⟩ := Set.mem_smul_set.mp hA
    exact (cardinal_smul_set g B).trans hB
  · intro hA
    refine Set.mem_smul_set.mpr ⟨g⁻¹•A,?_,smul_inv_smul g A⟩
    exact (cardinal_smul_set g⁻¹ A).trans hA

/-- Above the threshold, the explicit ordinal-indexed family of invariant
cardinality classes has no choice function with a partition support. -/
theorem threshold_choice_negative (θ : Cardinal.{u}) (hθ : ℵ₀≤θ)
    (hbig : ℵ_ (Order.succ θ).ord≤#α) :
    ∃ W : Set (Set (Set α)), FMOrdinalWO (α:=α) θ W ∧
      (∀ S∈W, S.Nonempty ∧ ∀x∈S, SymmetricObject (α:=α) θ x) ∧ ¬ SupportedChoice (α:=α) θ W := by
  let I := LargeIndex θ
  let S : I→Set (Set α) := fun i => SizeClass (largeCard θ i)
  let W : Set (Set (Set α)) := Set.range S
  have hSW (i : I) : S i∈W := ⟨i,rfl⟩
  have hS (i : I) (g : Perm α) : g • S i=S i := sizeClass_invariant _ _
  have hW : FMOrdinalWO (α:=α) θ W := by
    apply (ordinalWO_iff_pointwise θ W).mpr
    let P : Support α θ := ⟨PUnit,fun _ => PUnit.unit,by rw [Cardinal.mk_eq_one]; exact one_le_aleph0.trans hθ⟩
    refine ⟨P,?_⟩
    rintro g _ B ⟨i,rfl⟩
    exact hS i g
  have hEach : ∀ B∈W, B.Nonempty ∧ ∀ A∈B, SymmetricObject (α:=α) θ A := by
    rintro B ⟨i,rfl⟩
    have hle : largeCard θ i≤#α := ((largeCard_lt θ hθ i).le).trans hbig
    obtain ⟨A,hA⟩ := Cardinal.le_mk_iff_exists_set.mp hle
    exact ⟨⟨A,hA⟩,fun A _ => atom_subset_symmetric θ hθ A⟩
  refine ⟨W,hW,hEach,?_⟩
  rintro ⟨f,hf,⟨P,hP⟩⟩
  let T : I→Set α := fun i => f ⟨S i,hSW i⟩
  have hTcard (i : I) : #(T i)=largeCard θ i := hf ⟨S i,hSW i⟩
  have hTinv (i : I) (g : Perm α) (hg : Preserves P.lab g) : g '' T i=T i := by
    change g • T i=T i
    exact chosen_fixed P hP hg (hS i g)
  have hdist : Injective (fun i => #(T i)) := by
    intro i j h
    exact largeCard_inj θ ((hTcard i).symm.trans (h.trans (hTcard j)))
  have hlarge (i : I) : θ<#(T i) := (hTcard i).symm ▸ largeCard_gt θ i
  have hh := fixed_large_cards_le P.lab θ hθ P.bound T hTinv hlarge hdist
  change #(LargeIndex θ)≤θ at hh
  rw [Cardinal.mk_toType,Cardinal.card_ord] at hh
  exact (Order.lt_succ θ).not_ge hh

theorem threshold_acwo_negative (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hbig : ℵ_ (Order.succ θ).ord≤#α) :
    ¬ PartitionACWO α θ := by
  intro h
  obtain ⟨W,hW,hEach,hn⟩ := threshold_choice_negative θ hθ hbig (α:=α)
  exact hn (h (Set α) W hW hEach)

end Venkataramani

#print axioms Venkataramani.threshold_acwo_negative
