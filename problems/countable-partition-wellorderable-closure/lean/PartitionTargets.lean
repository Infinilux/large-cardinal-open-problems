import PartitionPools

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α β : Type u} {θ : Cardinal.{u}} (q : α→β) (D : SizeList θ)

/-- Actual finite or countable/small target blocks, including every
infinite target of cardinality at most θ. -/
noncomputable def labelEmbed (hb : #β≤θ) : β↪θ.out :=
  ((Cardinal.le_def β θ.out).mp (by simpa using hb)).some

noncomputable def smallEmbed (hθ : ℵ₀≤θ) (hb : #β≤θ) : SmallPart q θ↪θ.out :=
  ((Cardinal.le_def (SmallPart q θ) θ.out).mp (by simpa using smallPart_card q θ hb hθ)).some

/-- Cardinality of the partition into the actual fibres. -/
theorem fiber_sum : Cardinal.sum (fun i : β => #(Fiber q i))=#α := by
  rw [← Cardinal.mk_sigma]
  exact Cardinal.mk_congr (Equiv.sigmaFiberEquiv q)

theorem target_large (hθ : ℵ₀≤θ) (hb : #β≤θ) (hα : θ<#α) : ∃ j : β, θ<#(Fiber q j) := by
  by_contra! h
  have hh := sum_le_mk_mul_iSup (fun j : β => #(Fiber q j))
  rw [fiber_sum] at hh
  exact hα.not_ge (hh.trans ((mul_le_mul' hb (ciSup_le' h)).trans (mul_eq_self hθ).le))

theorem target_for_eligible (hθ : ℵ₀≤θ) (hb : #β≤θ) (hα : θ<#α)
    (hcover : ∀ c : Cardinal.{u}, ℵ₀≤c → c≤#α → ∃ i : D.Idx, D.val i=c)
    (i : Eligible D #α) : ∃ j : β, D.val i.val≤#(Fiber q j) := by
  classical
  by_contra! h
  have hh := sum_le_mk_mul_iSup (fun j : β => #(Fiber q j))
  rw [fiber_sum] at hh
  by_cases hi : D.val i.val<#α
  · have hsum : #α≤D.val i.val := hh.trans ((mul_le_mul' hb (ciSup_le' fun j => (h j).le)).trans
      (Cardinal.mul_eq_right (hθ.trans i.property.1.le) i.property.1.le (ne_of_gt (aleph0_pos.trans_le hθ))).le)
    exact hi.not_ge hsum
  · have heq := i.property.2.1.antisymm (le_of_not_gt hi)
    have hncof := i.property.2.2 heq
    let L := ⨆ k : BelowSize D #α,D.val k.val
    have hLt : L<#α := lt_of_not_ge hncof
    have hbnd (j : β) : #(Fiber q j)≤max θ L := by
      by_cases hj : #(Fiber q j)≤θ
      · exact hj.trans (le_max_left _ _)
      · have hjbig := lt_of_not_ge hj
        have hjlt : #(Fiber q j)<#α := (h j).trans_le heq.le
        obtain ⟨k,hk⟩ := hcover _ (hθ.trans hjbig.le) hjlt.le
        let k' : BelowSize D #α := ⟨k,by rwa [hk],by rwa [hk]⟩
        have hkL : D.val k'.val≤L := le_ciSup Cardinal.bddAbove_of_small k'
        exact (hk.symm.trans_le hkL).trans (le_max_right _ _)
    have hM : max θ L < #α := max_lt hα hLt
    have hm : #α≤max θ L := hh.trans ((mul_le_mul' hb (ciSup_le' hbnd)).trans
      (Cardinal.mul_eq_right (hθ.trans (le_max_left _ _)) (le_max_left _ _) (ne_of_gt (aleph0_pos.trans_le hθ))).le)
    exact hM.not_ge hm

section Reservation
variable (hθ : ℵ₀≤θ) (hb : #β≤θ) (hα : θ<#α)
variable (hcover : ∀ c : Cardinal.{u}, ℵ₀≤c → c≤#α → ∃ i : D.Idx, D.val i=c)

/-- All reserved pieces are disjoint: singleton labels are indexed by
small target atoms; each large target has its own private index in one
of the two θ-sized pools. -/
noncomputable def Reserved (l : PoolLabel D #α) (j : β) : Prop := match l with
  | Sum.inl a => ∃ x : SmallPart q θ, smallEmbed q hθ hb x=a ∧ q x.val=j
  | Sum.inr (i,a,b) => labelEmbed hb j=a ∧
      ((b=false ∧ D.val i.val = #(Fiber q j)) ∨ (b=true ∧ #(Fiber q j)=#α ∧ CofinalSizes D #α))

theorem reserved_unique (l : PoolLabel D #α) {j k : β}
    (hj : Reserved q D hθ hb l j) (hk : Reserved q D hθ hb l k) : j=k := by
  rcases l with a|⟨i,a,b⟩
  · obtain ⟨x,hx,hx'⟩ := hj
    obtain ⟨y,hy,hy'⟩ := hk
    have he := (smallEmbed q hθ hb).injective (hx.trans hy.symm)
    subst y
    exact hx'.symm.trans hy'
  · exact (labelEmbed hb).injective (hj.1.trans hk.1.symm)

theorem reserved_piece_fit (l : PoolLabel D #α) (j : β) (h : Reserved q D hθ hb l j) :
    #(Piece D #α l)≤#(Fiber q j) := by
  rw [piece_card]
  rcases l with a|⟨i,a,b⟩
  · obtain ⟨x,_,hx⟩ := h
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x.val,hx⟩⟩)
  · rcases h.2 with h|h
    · exact h.2.le
    · rw [h.2.1]
      exact i.property.2.1

include hθ hb hα hcover in
/-- All unused pieces can go to large targets with enough cardinality.
There is never any leftover assignment into a small target. -/
theorem fallback_exists (l : PoolLabel D #α) : ∃ j : β, θ<#(Fiber q j) ∧ #(Piece D #α l)≤#(Fiber q j) := by
  rw [piece_card]
  rcases l with a|⟨i,a,b⟩
  · obtain ⟨j,hj⟩ := target_large q hθ hb hα
    exact ⟨j,hj,one_le_aleph0.trans (hθ.trans hj.le)⟩
  · obtain ⟨j,hj⟩ := target_for_eligible q D hθ hb hα hcover i
    exact ⟨j,i.property.1.trans_le hj,hj⟩

noncomputable def assign (l : PoolLabel D #α) : β :=
  if h : ∃ j, Reserved q D hθ hb l j then h.choose else (fallback_exists q D hθ hb hα hcover l).choose

theorem assign_reserved (l : PoolLabel D #α) (j : β) (hj : Reserved q D hθ hb l j) :
    assign q D hθ hb hα hcover l=j := by
  let h : ∃ k, Reserved q D hθ hb l k := ⟨j,hj⟩
  unfold assign
  rw [dite_eq_left h]
  exact reserved_unique q D hθ hb l h.choose_spec hj

theorem assign_fit (l : PoolLabel D #α) :
    #(Piece D #α l)≤#(Fiber q (assign q D hθ hb hα hcover l)) := by
  unfold assign
  split
  · rename_i h
    exact reserved_piece_fit q D hθ hb l _ h.choose_spec
  · exact (fallback_exists q D hθ hb hα hcover l).choose_spec.2

theorem assign_small_iff (l : PoolLabel D #α) (j : β) (hj : #(Fiber q j)≤θ) :
    assign q D hθ hb hα hcover l=j ↔ ∃ x : SmallPart q θ, q x.val=j ∧ l=Sum.inl (smallEmbed q hθ hb x) := by
  constructor
  · intro ha
    have hr : Reserved q D hθ hb l j := by
      unfold assign at ha
      split at ha
      · rename_i h
        exact ha ▸ h.choose_spec
      · exact ((fallback_exists q D hθ hb hα hcover l).choose_spec.1.not_ge (ha.symm ▸ hj)).elim
    rcases l with a|⟨i,a,b⟩
    · obtain ⟨x,hx,hx'⟩ := hr
      exact ⟨x,hx',congrArg Sum.inl hx.symm⟩
    · rcases hr.2 with h|h
      · exact (i.property.1.not_ge (h.2.symm ▸ hj)).elim
      · exact (hα.not_ge (h.2.1 ▸ hj)).elim
  · rintro ⟨x,hx,rfl⟩
    exact assign_reserved q D hθ hb hα hcover _ _ ⟨x,rfl,hx⟩

end Reservation
end Venkataramani
