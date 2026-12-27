import KYPriorEastonRowProductSize
import KYPriorEastonRowInverse
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic

set_option maxHeartbeats 700000
set_option Elab.async false

/-! The exact prior-ground sparse rows form an actual small group. We derive
the group laws by faithful interpretation in the product of row-permutation
groups; literal composition, inverse and identity are all still in the exact
prior-owned row pool. -/
namespace KYGroundModel.PriorEastonGroup
open KYForcingNames GroundDischarge
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows
open KYGroundModel.PriorEastonAction (legal_of_tuple)
open KYGroundModel.PriorEastonRowProduct
open KYGroundModel.PriorEastonRowInverse
open KYGroundModel.PriorEastonAssembly (StageData zero bits)
universe u
variable {P : Type u} (C : CodedGround P)
local notation "T" => GroundType C

structure System (M : GroundModelZF C) where
  Ω : T
  K : T
  A : T
  L : T
  R : T
  B : T
  exactOmega : Ω.val = KYFinalRank.ωSet
  ordinal : K.val.IsOrdinal
  stages : StageData C Ω K A L R
  pool : ∀ g : T, g.val∈B.val ↔
    Condition C g A Ω L (bits C M) R ∧ Rows C g A Ω L (zero C M)

variable {C} {M : GroundModelZF C} (S : System C M)

structure Frame where
  a : T
  n : T
  α : T
  stage : a.val∈S.A.val
  index : n.val∈S.Ω.val
  graph : ZFSet.pair a.val α.val∈S.L.val

def Points (f : Frame S) := {i : T // i.val∈f.α.val}

abbrev NativeCode := {g : T // g.val∈S.B.val}

noncomputable def permutation (g : NativeCode S) (f : Frame S) : Equiv.Perm (Points S f) :=
  decodeRow C (((S.pool g.val).1 g.property).2.permutation f.a f.stage f.n f.index f.α f.graph)

theorem permutation_spec (g : NativeCode S) (f : Frame S) (i j : Points S f) :
    permutation S g f i = j ↔ RowValue C g.val (zero C M) f.a f.n i.val j.val :=
  decodeRow_spec C _ i j

theorem faithful : Function.Injective (permutation S) := by
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  ext x
  suffices key : ∀ (b c : NativeCode S), permutation S b = permutation S c →
      x∈b.val.val → x∈c.val.val by
    exact ⟨key g h he,key h g he.symm⟩
  intro b c eq hx
  let z : T := ⟨x,C.transitive hx b.val.property⟩
  obtain ⟨a,n,i,j,hz,hne⟩ := ((S.pool b.val).1 b.property).2.moved z hx
  have hrow : tuple a.val n.val i.val j.val (zero C M).val∈b.val.val := hz ▸ hx
  obtain ⟨ha,hn,_,α,hα,hi,hj⟩ := legal_of_tuple C ((S.pool b.val).1 b.property).1 hrow
  let f : Frame S := ⟨a,n,α,ha,hn,hα⟩
  let i' : Points S f := ⟨i,hi⟩
  let j' : Points S f := ⟨j,hj⟩
  have h₁ : permutation S b f i' = j' := (permutation_spec S b f i' j').2 (Or.inl hrow)
  have h₂ : permutation S c f i' = j' := eq ▸ h₁
  rcases (permutation_spec S c f i' j').1 h₂ with hm|⟨hEq,_⟩
  · change z.val∈c.val.val
    rw [hz]
    exact hm
  · exact (hne hEq).elim

theorem empty_mem : (zero C M).val∈S.B.val :=
  (S.pool _).2 ⟨PriorEastonAssembly.empty_condition C (M:=M) S.exactOmega S.stages,
    PriorEastonAssembly.empty_rows C (M:=M) S.A S.Ω S.L⟩

noncomputable def emptyCode : NativeCode S := ⟨zero C M,empty_mem S⟩

theorem permutation_empty : permutation S (emptyCode S) = 1 := by
  funext f
  apply Equiv.ext
  intro i
  change permutation S (emptyCode S) f i = i
  exact (permutation_spec S _ f i i).2 (Or.inr ⟨rfl,by simp [emptyCode,zero]⟩)

theorem closed_product (g h : NativeCode S) :
    ∃ r : NativeCode S, permutation S r = permutation S g * permutation S h ∧
      ∀ z : T, z.val∈r.val.val ↔ ProductEntry C g.val h.val (zero C M) S.A S.Ω S.L z := by
  obtain ⟨r,hCond,hRows,hr⟩ := product_closed C (M:=M) S.exactOmega S.ordinal S.stages
    (by simp [bits,zero]) ((S.pool g.val).1 g.property).1 ((S.pool h.val).1 h.property).1
    ((S.pool g.val).1 g.property).2 ((S.pool h.val).1 h.property).2
  let r' : NativeCode S := ⟨r,(S.pool r).2 ⟨hCond,hRows⟩⟩
  refine ⟨r',?_,hr⟩
  funext f
  apply Equiv.ext
  intro i
  let t := permutation S h f i
  let j := permutation S g f t
  change permutation S r' f i = j
  apply (permutation_spec S r' f i j).2
  apply (exact_product_row C (M:=M) S.stages.graph ((S.pool g.val).1 g.property).2
    ((S.pool h.val).1 h.property).2 hr f.stage f.index f.graph i.property j.property).2
  exact ⟨t.val,t.property,(permutation_spec S h f i t).1 rfl,(permutation_spec S g f t j).1 rfl⟩

theorem closed_inverse (g : NativeCode S) :
    ∃ r : NativeCode S, permutation S r = (permutation S g)⁻¹ ∧ Swapped C g.val r.val := by
  obtain ⟨r,hCond,hRows,hr⟩ := inverse_closed C (M:=M) S.ordinal S.stages.graph
    ((S.pool g.val).1 g.property).1 ((S.pool g.val).1 g.property).2
  let r' : NativeCode S := ⟨r,(S.pool r).2 ⟨hCond,hRows⟩⟩
  refine ⟨r',?_,hr⟩
  funext f
  apply Equiv.ext
  intro i
  let j := (permutation S g f).symm i
  change permutation S r' f i = j
  apply (permutation_spec S r' f i j).2
  apply (swap_row C (M:=M) hr ((S.pool g.val).1 g.property).1 ((S.pool g.val).1 g.property).2
    S.stages.graph f.stage f.index f.graph i.property j.property).2
  exact (permutation_spec S g f j i).1 ((permutation S g f).apply_symm_apply i)

noncomputable def group : Subgroup ((f : Frame S) → Equiv.Perm (Points S f)) where
  carrier := Set.range (permutation S)
  one_mem' := ⟨emptyCode S,permutation_empty S⟩
  mul_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    obtain ⟨r,hr,_⟩ := closed_product S g h
    exact ⟨r,hr⟩
  inv_mem' := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨r,hr,_⟩ := closed_inverse S g
    exact ⟨r,hr⟩

noncomputable def groupEquiv : NativeCode S ≃ group S :=
  Equiv.ofBijective (fun x => ⟨permutation S x,x,rfl⟩)
    ⟨fun _ _ h => faithful S (congrArg Subtype.val h), by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩⟩

instance small_group : Small.{u} (group S) := by
  have : Small.{u} (NativeCode S) :=
    small_of_injective (f:=fun x => (⟨x.val.val,x.property⟩ : ↥S.B.val))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥S.B.val => z.val) h)))
  exact small_of_surjective (groupEquiv S).surjective

noncomputable def groupCode (g : group S) : T := ((groupEquiv S).symm g).val

theorem groupCode_mem (g : group S) : (groupCode S g).val∈S.B.val :=
  ((groupEquiv S).symm g).property

theorem groupCode_injective : Function.Injective (fun g : group S => (groupCode S g).val) :=
  fun _ _ h => (groupEquiv S).symm.injective (Subtype.ext (Subtype.ext h))

theorem groupCode_surjective {z : ZFSet.{u}} (hz : z∈S.B.val) :
    ∃ g : group S, (groupCode S g).val=z := by
  let z' : T := ⟨z,C.transitive hz S.B.property⟩
  exact ⟨groupEquiv S ⟨z',hz⟩,congrArg (fun t : NativeCode S => t.val.val)
    ((groupEquiv S).symm_apply_apply ⟨z',hz⟩)⟩

theorem groupCode_one : groupCode S (1 : group S) = zero C M := by
  have h : groupEquiv S (emptyCode S) = 1 := Subtype.ext (permutation_empty S)
  have he := congrArg (groupEquiv S).symm h
  rw [(groupEquiv S).symm_apply_apply] at he
  exact congrArg Subtype.val he.symm

theorem groupCode_mul (g h : group S) (z : T) :
    z.val∈(groupCode S (g*h)).val ↔
    ProductEntry C (groupCode S g) (groupCode S h) (zero C M) S.A S.Ω S.L z := by
  let G := (groupEquiv S).symm g
  let H := (groupEquiv S).symm h
  obtain ⟨r,hr,hrCode⟩ := closed_product S G H
  have hg : groupEquiv S G=g := (groupEquiv S).apply_symm_apply g
  have hh : groupEquiv S H=h := (groupEquiv S).apply_symm_apply h
  have he : groupEquiv S r = g*h := by
    apply Subtype.ext
    change permutation S r = g.val*h.val
    rw [hr,← hg,← hh]
    rfl
  have he' : r = (groupEquiv S).symm (g*h) := (groupEquiv S).eq_symm_apply.2 he
  change z.val∈((groupEquiv S).symm (g*h)).val.val ↔
    ProductEntry C G.val H.val (zero C M) S.A S.Ω S.L z
  rw [← he']
  exact hrCode z

#print axioms groupCode_mul
#print axioms small_group

end KYGroundModel.PriorEastonGroup
