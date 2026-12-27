import KYPriorEastonAction

set_option maxHeartbeats 400000
set_option Elab.async false

namespace KYGroundModel.PriorEastonAction
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonRows (Rows RowValue)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
variable {A W L Bit R K g Zero p p' q q' : GroundType C}

theorem move_injective_across
    (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) (hP' : Condition C p' A W L Bit R)
    {x x' y : GroundType C} (hx : x.val ∈ p.val) (hx' : x'.val ∈ p'.val)
    (h₁ : Move C g Zero x y) (h₂ : Move C g Zero x' y) : x=x' := by
  obtain ⟨a,n,i,j,d,b,hxe,hye,hr⟩ := h₁
  obtain ⟨a',n',i',j',d',b',hxe',hye',hr'⟩ := h₂
  obtain ⟨ha,hn,hj,hd,hb⟩ := tuple_inj C (hye.symm.trans hye')
  subst a'; subst n'; subst j'; subst d'; subst b'
  obtain ⟨hA,hN,_,α,hα,hiα,_⟩ := legal_of_tuple C hP (hxe ▸ hx)
  obtain ⟨_,_,_,α',hα',hi'α,_⟩ := legal_of_tuple C hP' (hxe' ▸ hx')
  have hEq : α'=α := Subtype.ext (hL.single _ _ _ hα' hα)
  have hi := (hG.permutation a hA n hN α hα).injective j
    (value_in_bound C hGV hL hα hiα hr) i hiα i' (hEq ▸ hi'α) ⟨hr,hr'⟩
  exact Subtype.ext (hxe.trans (hi.symm ▸ hxe'.symm))

include M in
/-- Exact extension order, both preservation and reflection, of each native
row action. This uses actual pointwise row bijections, not a group-morphism
or order-automorphism assumption. -/
theorem image_order_iff (hL : GraphFunction L.val A.val K.val)
    (hGV : Condition C g A W L Bit R) (hG : Rows C g A W L Zero)
    (hP : Condition C p A W L Bit R) (hP' : Condition C p' A W L Bit R)
    (hI : Image C g Zero p q) (hI' : Image C g Zero p' q') :
    q.val ⊆ q'.val ↔ p.val ⊆ p'.val := by
  constructor
  · intro h x hx
    let x₀ : GroundType C := ⟨x,C.transitive hx p.property⟩
    obtain ⟨y,hm⟩ := move_total C (M:=M) hG hP x₀ hx
    have hy := h ((hI y).2 ⟨x₀,hx,hm⟩)
    obtain ⟨x',hx',hm'⟩ := (hI' y).1 hy
    have he := move_injective_across C hL hGV hG hP hP' hx hx' hm hm'
    change x₀.val ∈ p'.val
    exact he.symm ▸ hx'
  · intro h y hy
    let y' : GroundType C := ⟨y,C.transitive hy q.property⟩
    obtain ⟨x,hx,hm⟩ := (hI y').1 hy
    exact (hI' y').2 ⟨x,h hx,hm⟩

#print axioms image_order_iff
end KYGroundModel.PriorEastonAction
