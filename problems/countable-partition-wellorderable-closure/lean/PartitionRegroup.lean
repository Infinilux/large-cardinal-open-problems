import PartitionTargets

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α β : Type u} {θ : Cardinal.{u}} (q : α→β) (D : SizeList θ)
variable (hθ : ℵ₀≤θ) (hb : #β≤θ) (hα : θ<#α)
variable (hcover : ∀ c : Cardinal.{u}, ℵ₀≤c → c≤#α → ∃ i : D.Idx, D.val i=c)

abbrev Assigned (j : β) := {l : PoolLabel D #α // assign q D hθ hb hα hcover l=j}

/-- The actual union of the pieces assigned to one target. -/
abbrev Cell (j : β) := Σ l : Assigned q D hθ hb hα hcover j, Piece D #α l.val

theorem cell_small_card (j : β) (hj : #(Fiber q j)≤θ) :
    #(Cell q D hθ hb hα hcover j)=#(Fiber q j) := by
  let A := Assigned q D hθ hb hα hcover j
  have hassigned (l : A) := (assign_small_iff q D hθ hb hα hcover l.val j hj).mp l.property
  let f : A→Fiber q j := fun l => ⟨(hassigned l).choose.val,(hassigned l).choose_spec.1⟩
  have hf : Injective f := by
    intro l k he
    have he' : (hassigned l).choose=(hassigned k).choose := Subtype.ext (congrArg (fun x : Fiber q j => x.val) he)
    apply Subtype.ext
    exact (hassigned l).choose_spec.2.trans (by rw [he']; exact (hassigned k).choose_spec.2.symm)
  let smallX (x : Fiber q j) : SmallPart q θ := ⟨x.val,by change #(Fiber q (q x.val))≤θ; rwa [x.property]⟩
  let g : Fiber q j→A := fun x => ⟨Sum.inl (smallEmbed q hθ hb (smallX x)),
    (assign_small_iff q D hθ hb hα hcover _ j hj).mpr ⟨smallX x,x.property,rfl⟩⟩
  have hg : Injective g := by
    intro x y he
    have he' := congrArg (fun l : A => l.val) he
    have hh := (smallEmbed q hθ hb).injective (Sum.inl.inj he')
    exact Subtype.ext (congrArg (fun z : SmallPart q θ => z.val) hh)
  have hA : #A = #(Fiber q j) := (mk_le_of_injective hf).antisymm (mk_le_of_injective hg)
  have hp (l : A) : #(Piece D #α l.val)=1 := by rw [(hassigned l).choose_spec.2,piece_card]
  change #(Σ l : A, Piece D #α l.val)=#(Fiber q j)
  rw [Cardinal.mk_sigma]
  simp_rw [hp]
  simpa [Cardinal.sum_const] using hA

theorem cell_large_card (j : β) (hj : θ<#(Fiber q j)) :
    #(Cell q D hθ hb hα hcover j)=#(Fiber q j) := by
  let A := Assigned q D hθ hb hα hcover j
  have hA : #A≤θ := (mk_subtype_le _).trans (poolLabel_bound D #α hθ)
  have hs (l : A) : #(Piece D #α l.val)≤#(Fiber q j) := by
    have h := assign_fit q D hθ hb hα hcover l.val
    rwa [l.property] at h
  have hUpper : #(Cell q D hθ hb hα hcover j)≤#(Fiber q j) := by
    rw [Cardinal.mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hA (ciSup_le' hs)).trans
      (Cardinal.mul_eq_right (hθ.trans hj.le) hj.le (ne_of_gt (aleph0_pos.trans_le hθ))).le)
  apply hUpper.antisymm
  have hpiece (l : PoolLabel D #α) (hr : Reserved q D hθ hb l j) :
      #(Piece D #α l)≤ #(Cell q D hθ hb hα hcover j) := by
    rw [Cardinal.mk_sigma]
    exact Cardinal.le_sum _ (⟨l,assign_reserved q D hθ hb hα hcover l j hr⟩ : A)
  by_cases hco : #(Fiber q j)=#α ∧ CofinalSizes D #α
  · rw [hco.1]
    apply hco.2.trans (ciSup_le' ?_)
    intro i
    let k : Eligible D #α := ⟨i.val,i.property.1,i.property.2.le,fun eq => (i.property.2.ne eq).elim⟩
    let l : PoolLabel D #α := .inr (k,labelEmbed hb j,true)
    have hr : Reserved q D hθ hb l j := ⟨rfl,Or.inr ⟨rfl,hco⟩⟩
    simpa [l,piece_card,k] using hpiece l hr
  · have hjle : #(Fiber q j)≤#α := mk_subtype_le _
    obtain ⟨i,hi⟩ := hcover _ (hθ.trans hj.le) hjle
    let k : Eligible D #α := ⟨i,by rwa [hi],by rwa [hi],fun he hcf => hco ⟨hi.symm.trans he,hcf⟩⟩
    let l : PoolLabel D #α := .inr (k,labelEmbed hb j,false)
    have hr : Reserved q D hθ hb l j := ⟨rfl,Or.inl ⟨rfl,hi⟩⟩
    simpa [l,piece_card,k,hi] using hpiece l hr

theorem cell_card (j : β) : #(Cell q D hθ hb hα hcover j)=#(Fiber q j) := by
  rcases le_or_gt #(Fiber q j) θ with hj|hj
  · exact cell_small_card q D hθ hb hα hcover j hj
  · exact cell_large_card q D hθ hb hα hcover j hj

abbrev PoolUniverse (D : SizeList θ) (lam : Cardinal.{u}) := Σ l : PoolLabel D lam, Piece D lam l

/-- Regrouping on the pool is literally the preimage of the assigned label. -/
noncomputable def poolCellEquiv (j : β) :
    Cell q D hθ hb hα hcover j ≃ Fiber (fun a : PoolUniverse D #α => assign q D hθ hb hα hcover a.1) j := by
  refine Equiv.ofBijective (fun x => ⟨⟨x.1.val,x.2⟩,x.1.property⟩) ⟨?_,?_⟩
  · rintro ⟨l,x⟩ ⟨k,y⟩ he
    have hl : l=k := Subtype.ext (congrArg (fun z : Fiber (fun a : PoolUniverse D #α => assign q D hθ hb hα hcover a.1) j => z.val.1) he)
    subst k
    have hh := congrArg (fun z : Fiber (fun a : PoolUniverse D #α => assign q D hθ hb hα hcover a.1) j => z.val) he
    have hxy := Sigma.mk.inj_iff.mp hh
    have hxy' : x=y := eq_of_heq hxy.2
    subst y
    rfl
  · rintro ⟨⟨l,x⟩,h⟩
    exact ⟨⟨⟨l,h⟩,x⟩,rfl⟩

/-- A permutation taking an original partition to a regrouping of the
single, previously constructed uniform pool partition. -/
theorem pool_regroup (e : α ≃ PoolUniverse D #α) :
    ∃ pi : Perm α, ∀ x : α,
      assign q D hθ hb hα hcover (e (pi x)).1=q x := by
  let r : α→β := fun x => assign q D hθ hb hα hcover (e x).1
  let er (j : β) : Fiber r j ≃ Fiber (fun a : PoolUniverse D #α => assign q D hθ hb hα hcover a.1) j := {
    toFun := fun x => ⟨e x.val,x.property⟩
    invFun := fun y => ⟨e.symm y.val,by simp [r,y.property]⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  have he (j : β) : #(Fiber r j)=#(Fiber q j) :=
    (Cardinal.mk_congr (er j)).trans ((Cardinal.mk_congr (poolCellEquiv q D hθ hb hα hcover j).symm).trans
      (cell_card q D hθ hb hα hcover j))
  let ee (j : β) : Fiber q j ≃ Fiber r j := (Cardinal.eq.mp (he j).symm).some
  let pi := (Equiv.sigmaFiberEquiv q).symm.trans ((Equiv.sigmaCongrRight ee).trans (Equiv.sigmaFiberEquiv r))
  refine ⟨pi,fun x => ?_⟩
  change r (pi x)=q x
  exact (ee (q x) ⟨x,rfl⟩).property

end Venkataramani
