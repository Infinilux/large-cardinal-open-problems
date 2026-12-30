import PartitionNormalFilter
import Mathlib.SetTheory.Cardinal.Aleph

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u

/-- Small list of allowed infinite cardinalities of blocks; all
cardinalities needed by the local construction are present. -/
structure SizeList (θ : Cardinal.{u}) where
  Idx : Type u
  val : Idx→Cardinal.{u}
  bound : #Idx≤θ

variable {θ lam : Cardinal.{u}}

abbrev BelowSize (D : SizeList θ) (lam : Cardinal.{u}) := {i : D.Idx // θ<D.val i ∧ D.val i<lam}

def CofinalSizes (D : SizeList θ) (lam : Cardinal.{u}) : Prop := lam≤⨆ i : BelowSize D lam, D.val i.val

abbrev Eligible (D : SizeList θ) (lam : Cardinal.{u}) :=
  {i : D.Idx // θ < D.val i ∧ D.val i≤lam ∧ (D.val i=lam → ¬ CofinalSizes D lam)}

abbrev PoolLabel (D : SizeList θ) (lam : Cardinal.{u}) := θ.out ⊕ (Eligible D lam × θ.out × Bool)

/-- The left labels are individual singleton pieces; each right size
is represented by two equally large indexed pools. -/
noncomputable def Piece (D : SizeList θ) (lam : Cardinal.{u}) : PoolLabel D lam→Type u
  | Sum.inl _ => PUnit
  | Sum.inr (i,_,_) => (D.val i.val).out

theorem poolLabel_bound (D : SizeList θ) (lam : Cardinal.{u}) (hθ : ℵ₀≤θ) : #(PoolLabel D lam)≤θ := by
  change #(θ.out ⊕ (Eligible D lam × (θ.out × Bool)))≤θ
  simp only [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_uzero,Cardinal.mk_out,Cardinal.mk_fintype,Fintype.card_bool,Cardinal.lift_natCast]
  have hE : #(Eligible D lam)≤θ := (mk_subtype_le _).trans D.bound
  have hm : θ*2=θ := Cardinal.mul_eq_left hθ (Cardinal.natCast_le_aleph0.trans hθ) (by simp)
  change θ + #(Eligible D lam) * (θ * 2) ≤ θ
  rw [hm]
  exact (add_le_add le_rfl (mul_le_mul' hE le_rfl)).trans (by rw [mul_eq_self hθ,add_eq_self hθ])

theorem piece_card (D : SizeList θ) (lam : Cardinal.{u}) (l : PoolLabel D lam) :
    #(Piece D lam l) = match l with | .inl _ => 1 | .inr (i,_,_) => D.val i.val := by
  rcases l with _|⟨i,_,_⟩ <;> simp [Piece]

theorem piece_le (D : SizeList θ) (lam : Cardinal.{u}) (hθ : ℵ₀≤θ) (hlam : θ<lam) (l : PoolLabel D lam) :
    #(Piece D lam l)≤lam := by
  rw [piece_card]
  rcases l with _|⟨i,_,_⟩
  · exact one_le_aleph0.trans (hθ.trans hlam.le)
  · exact i.property.2.1

theorem pool_card (D : SizeList θ) (lam : Cardinal.{u}) (hθ : ℵ₀≤θ) (hlam : θ<lam)
    (hcover : ∃ i : D.Idx, D.val i=lam) : #(Σ l : PoolLabel D lam, Piece D lam l)=lam := by
  apply le_antisymm
  · rw [Cardinal.mk_sigma]
    have h := sum_le_mk_mul_iSup (fun l : PoolLabel D lam => #(Piece D lam l))
    exact h.trans ((mul_le_mul' (poolLabel_bound D lam hθ) (ciSup_le' (piece_le D lam hθ hlam))).trans
      (Cardinal.mul_eq_right (hθ.trans hlam.le) hlam.le (ne_of_gt (aleph0_pos.trans_le hθ))).le)
  · have hn : Nonempty θ.out := by
      apply Cardinal.mk_ne_zero_iff.mp
      rw [Cardinal.mk_out]
      exact ne_of_gt (aleph0_pos.trans_le hθ)
    let a : θ.out := Classical.choice hn
    have hpiece (i : Eligible D lam) : D.val i.val ≤ #(Σ l : PoolLabel D lam, Piece D lam l) := by
      rw [Cardinal.mk_sigma]
      have hh := Cardinal.le_sum (fun l : PoolLabel D lam => #(Piece D lam l)) (.inr (i,a,false))
      rw [piece_card] at hh
      exact hh
    by_cases h : CofinalSizes D lam
    · apply h.trans (ciSup_le' ?_)
      intro i
      let hie : Eligible D lam := ⟨i.val,i.property.1,i.property.2.le,fun eq => (i.property.2.ne eq).elim⟩
      exact hpiece hie
    · obtain ⟨i,hi⟩ := hcover
      let j : Eligible D lam := ⟨i,hi ▸ hlam,hi.le,fun _ => h⟩
      simpa [j,hi] using hpiece j

/-- Enumerate every infinite cardinal at most κ by at most θ names under
the precise source threshold κ < aleph_(θ⁺). -/
theorem existsSizeList_below (θ κ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hκ : ℵ₀≤κ)
    (hsmall : κ<ℵ_ (Order.succ θ).ord) :
    ∃ D : SizeList θ, ∀ c : Cardinal.{u}, ℵ₀≤c → c≤κ → ∃ i : D.Idx, D.val i=c := by
  obtain ⟨δ,hδ⟩ := mem_range_aleph_iff.mpr hκ
  have hδlt : δ<(Order.succ θ).ord := aleph_lt_aleph.mp (hδ.symm ▸ hsmall)
  have hcδ : δ.card≤θ := Ordinal.card_le_iff.mpr hδlt
  let ν := δ+1
  let D : SizeList θ := {
    Idx := ν.ToType
    val := fun i => ℵ_ i.toOrd.val
    bound := by
      rw [Cardinal.mk_toType,show ν=δ+1 from rfl,Ordinal.card_add_one]
      exact (add_le_add hcδ le_rfl).trans (Cardinal.add_eq_left hθ (one_le_aleph0.trans hθ)).le }
  refine ⟨D,?_⟩
  intro c hc hck
  obtain ⟨γ,hγ⟩ := mem_range_aleph_iff.mpr hc
  have hγδ : γ≤δ := aleph_le_aleph.mp (by rwa [hγ,hδ])
  have hγν : γ<ν := hγδ.trans_lt (by simp [ν])
  refine ⟨Ordinal.ToType.mk ⟨γ,hγν⟩,?_⟩
  change ℵ_ ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨γ,hγν⟩)).val)=c
  simpa using hγ

end Venkataramani
