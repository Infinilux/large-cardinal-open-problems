import KYFiniteRowObstruction
import KYGlobalUltrapowerSentence

set_option maxRecDepth 2400
set_option maxHeartbeats 1600000

/-! Connect the finite negative orbit theorem to the *actual* existing
`successorClosedAt` subformula of global Φ over arbitrary membership
models. There is no semantics via `GroundType` or `ZFSet`. -/

namespace KYGroundModel.FiniteRowTransfer

open KaragilaYuan.InternalLos
open GroundDischarge GroundHS GroundOrbit
open GlobalUltrapowerSentence (chartAt rise6 rise5 rangeAt graphForAt valuedInRangeAt closedBelowAt successorClosedAt)
open scoped Classical
universe u
variable {A : Type u} (R : A → A → Prop)

def Range (k u y : A) : Prop :=
  ∃ t b q r f T : A, realize R (chartAt (n:=8) 6 7 5 4 3 2 1 0) ![T,f,r,q,b,t,k,u] ∧ R y T

theorem realize_range {n} (k u y : Fin n) (ρ : Fin n → A) :
    realize R (rangeAt k u y) ρ ↔ Range R (ρ k) (ρ u) (ρ y) := by
  simp only [rangeAt,realize,Range]
  let rnm : Fin 8 → Fin (n+6) := ![0,1,2,3,4,5,rise6 k,rise6 u]
  have he : relabel rnm (chartAt (n:=8) 6 7 5 4 3 2 1 0) =
      chartAt (rise6 k) (rise6 u) 5 4 3 2 1 0 := by rfl
  rw [←he]
  simp only [realize_relabel]
  apply exists_congr; intro t
  apply exists_congr; intro b
  apply exists_congr; intro q
  apply exists_congr; intro r
  apply exists_congr; intro f
  apply exists_congr; intro T
  have hρ : (extend T (extend f (extend r (extend q (extend b (extend t ρ)))))) ∘ rnm =
      ![T,f,r,q,b,t,ρ k,ρ u] := by
    funext i
    fin_cases i <;> rfl
  rw [hρ]
  rfl

def UnionExists (R : A → A → Prop) : Prop :=
  ∀ a, ∃ b, ∀ y, R y b ↔ ∃ x, R x a ∧ R y x

theorem union_exists_of_zf (M : ZFSyntax.WModelOfZF R) : UnionExists R :=
  (Axioms.realize_axUnion R).mp (M _ .union)

theorem graphFor_of_GraphOn {w i : A} (hu : UnionExists R) (h : GraphOn R i w) :
    realize R (graphForAt (n:=2) 0 1) ![i,w] := by
  obtain ⟨v,hv⟩ := hu w
  obtain ⟨z,hz⟩ := hu v
  have memZ (p x y : A) (hp : R p w) (hxy : NativePair R p x y) : R y z := by
    obtain ⟨_,d,_,hd,hp'⟩ := hxy
    exact (hz y).mpr ⟨d,(hv d).mpr ⟨p,hp,(hp' d).mpr (.inr rfl)⟩,(hd y).mpr (.inr rfl)⟩
  simp only [graphForAt,realize,CriticalSentenceParts.arrowAt,Axioms.realize_all,
    Axioms.realize_imp,realize_edge,realize_pair]
  refine ⟨z,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := h.total x hx
    obtain ⟨p,hp,hp'⟩ := hy
    exact ⟨y,memZ p x y hp hp',p,hp,hp'⟩
  · intro p hp
    obtain ⟨x,y,hx,hxy⟩ := h.entries p hp
    exact ⟨x,y,hx,memZ p x y hp hxy,hxy⟩
  · intro x y1 y2 hh
    exact h.functional x y1 y2 hh.1 hh.2

theorem realize_graphForOfGraphOn {n} (x y : Fin n) (ρ : Fin n → A)
    (hU : UnionExists R) (h : GraphOn R (ρ x) (ρ y)) :
    realize R (graphForAt x y) ρ := by
  let rnm : Fin 2 → Fin n := ![x,y]
  have he : relabel rnm (graphForAt (n:=2) 0 1) = graphForAt x y := by rfl
  rw [←he,realize_relabel]
  have hρ : ρ ∘ rnm = ![ρ x,ρ y] := by
    funext j
    fin_cases j <;> rfl
  rw [hρ]
  exact graphFor_of_GraphOn R hU h

theorem realize_valuedInRange {n} (k u α f : Fin n) (ρ : Fin n → A) :
    realize R (valuedInRangeAt k u α f) ρ ↔
      ∀ i, R i (ρ α) → ∀ y, Edge R (ρ f) i y → Range R (ρ k) (ρ u) y := by
  simp only [valuedInRangeAt,UltrapowerSentence.boundedAll,
    Axioms.realize_all,Axioms.realize_imp,realize,realize_edge,realize_range]
  rfl

/-- The literal closure subformula of Φ implies closure for the
model's own sequence graphs indexed by its actual internal ω. -/
theorem literal_successorClosed_gives_closedAt {n} (κ k u ω : Fin n) (ρ : Fin n → A)
    (hUnion : UnionExists R) (h : realize R (successorClosedAt κ k u ω) ρ) :
    ClosedAt R (Range R (ρ k) (ρ u)) (ρ ω) := by
  obtain ⟨θ,_,hω,hC⟩ := h
  intro w hw hValues
  have hC' := (realize_ba R _ _ _).mp hC (ρ ω) hω
  have hC'' := (Axioms.realize_all R _ _).mp hC' w
  let σ := extend w (extend (ρ ω) (extend θ ρ))
  apply (realize_range R k.succ.succ.succ u.succ.succ.succ 0 σ).mp
  refine (Axioms.realize_imp R _ _ σ).mp hC'' ⟨?_,?_⟩
  · exact realize_graphForOfGraphOn R 1 0 σ hUnion hw
  · exact (realize_valuedInRange R k.succ.succ.succ u.succ.succ.succ 1 0 σ).mpr
      (fun i _ y hi => hValues i y hi)

theorem not_literal_successorClosed_of_orbit {n} (κ k u i : Fin n) (ρ : Fin n → A)
    (M : ZFSyntax.WModelOfZF R)
    {e : A → Subtype (Range R (ρ k) (ρ u))}
    (tN : Transitive R (Range R (ρ k) (ρ u))) (h : Preserves R (On R) e)
    {a c w : A} {η d : Subtype (Range R (ρ k) (ρ u))}
    {f : Index R (ρ i) → A}
    (hη : R η.val (e a).val) (hd : Edge R (e c).val η.val d.val)
    (hω : (e (ρ i)).val=ρ i) (hfix : ∀ j : Index R (ρ i), (e j.val).val=j.val)
    (hf : ∀ j, Functional R (f j)) (hc : Functional R c)
    (hs : ∀ j, Selector R a c (f j) j.val)
    (hr : AllRows R a c (ρ i)) (G : LiteralOrbit R _ e a (ρ i) w η f) :
    ¬ realize R (successorClosedAt κ k u i) ρ :=
  fun hC => not_closed_of_literal_orbit tN h hη hd hω hfix hf hc hs hr G
    (literal_successorClosed_gives_closedAt R κ k u i ρ (union_exists_of_zf R M) hC)

#print axioms literal_successorClosed_gives_closedAt
#print axioms not_literal_successorClosed_of_orbit

end KYGroundModel.FiniteRowTransfer
