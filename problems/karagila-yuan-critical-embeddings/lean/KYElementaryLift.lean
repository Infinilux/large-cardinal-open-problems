import KYFirstOrderForcing
import KYTailedNames

/-! Elementary lifting after the ground elementary embedding carries
the definitions of forcing across. This theorem proves well-definedness
of the value map and full elementarity; it does not postulate the lifted
embedding. -/
namespace KYForcingNames.FirstOrder

open Set Name Atomic
universe u
variable {P R : Type u} [Preorder P] [Preorder R]

structure LiftData where
  headNames : Set (Name P)
  productNames : Set (Name (P × R))
  headFilter : Set P
  tailFilter : Set R
  tailOne : R
  tailOne_mem : tailOne ∈ tailFilter
  jName : Name P → Name (P × R)
  mapsPool : ∀ {x}, x ∈ headNames → jName x ∈ productNames
  childHead : ∀ ⦃x y⦄, x ∈ headNames → Child y x → y ∈ headNames
  childProduct : ∀ ⦃x y⦄, x ∈ productNames → Child y x → y ∈ productNames
  genericHead : GenericOver (obligations headNames headNames) headFilter
  genericProduct : GenericOver (obligations productNames productNames) (headFilter ×ˢ tailFilter)
  mapsForcing : ∀ {n} (φ : Formula n) (p : P) (ρ : Fin n → Name P),
    EnvIn headNames ρ → Forces headNames φ p ρ →
      Forces productNames φ (p, tailOne) (jName ∘ ρ)

namespace LiftData

variable (d : LiftData (P := P) (R := R))

/-- Truth transfers positively. The reverse direction comes from applying
the same argument to the negation in the source. It does not require that
arbitrary target conditions or names lie in the image. -/
theorem sat_lift_iff {n : ℕ} (φ : Formula n) (ρ : Fin n → Name P)
    (hρ : EnvIn d.headNames ρ) :
    Sat (values d.headNames d.headFilter) φ (val d.headFilter ∘ ρ) ↔
      Sat (values d.productNames (d.headFilter ×ˢ d.tailFilter)) φ
        (val (d.headFilter ×ˢ d.tailFilter) ∘ d.jName ∘ ρ) := by
  have transfer (ψ : Formula n) :
      Sat (values d.headNames d.headFilter) ψ (val d.headFilter ∘ ρ) →
        Sat (values d.productNames (d.headFilter ×ˢ d.tailFilter)) ψ
          (val (d.headFilter ×ˢ d.tailFilter) ∘ d.jName ∘ ρ) := by
    intro h
    obtain ⟨p, hp, hf⟩ :=
      (truth_childClosed _ _ d.genericHead d.childHead ψ ρ hρ).2 h
    refine (truth_childClosed _ _ d.genericProduct d.childProduct ψ (d.jName ∘ ρ)
      (fun i => d.mapsPool (hρ i))).1 ?_
    exact ⟨(p, d.tailOne), ⟨hp, d.tailOne_mem⟩, d.mapsForcing ψ p ρ hρ hf⟩
  refine ⟨transfer φ, ?_⟩
  intro h
  by_contra no
  exact transfer (.neg φ) no h

theorem val_lift_eq_iff {x y : Name P} (hx : x ∈ d.headNames) (hy : y ∈ d.headNames) :
    val d.headFilter x = val d.headFilter y ↔
      val (d.headFilter ×ˢ d.tailFilter) (d.jName x) =
      val (d.headFilter ×ˢ d.tailFilter) (d.jName y) := by
  let ρ : Fin 2 → Name P := ![x,y]
  have hr : EnvIn d.headNames ρ := by
    intro i
    refine Fin.cases hx (fun j => ?_) i
    exact Fin.cases hy (fun k => Fin.elim0 k) j
  exact d.sat_lift_iff (.equal (0 : Fin 2) 1) ρ hr

noncomputable def elementaryLift (x : values d.headNames d.headFilter) :
    values d.productNames (d.headFilter ×ˢ d.tailFilter) :=
  ⟨val (d.headFilter ×ˢ d.tailFilter) (d.jName (Classical.choose x.2)),
    ⟨d.jName (Classical.choose x.2), d.mapsPool (Classical.choose_spec x.2).1, rfl⟩⟩

theorem elementaryLift_val (x : Name P) (hx : x ∈ d.headNames) :
    (d.elementaryLift ⟨val d.headFilter x, ⟨x, hx, rfl⟩⟩).1 =
      val (d.headFilter ×ˢ d.tailFilter) (d.jName x) := by
  let a : values d.headNames d.headFilter := ⟨val d.headFilter x, ⟨x, hx, rfl⟩⟩
  exact (d.val_lift_eq_iff (Classical.choose_spec a.2).1 hx).1
    (Classical.choose_spec a.2).2

theorem elementaryLift_elementary {n : ℕ} (φ : Formula n)
    (a : Fin n → values d.headNames d.headFilter) :
    Sat (values d.headNames d.headFilter) φ (fun i => (a i).1) ↔
      Sat (values d.productNames (d.headFilter ×ˢ d.tailFilter)) φ
         (fun i => (d.elementaryLift (a i)).1) := by
  let ρ : Fin n → Name P := fun i => Classical.choose (a i).2
  have hρ : EnvIn d.headNames ρ := fun i => (Classical.choose_spec (a i).2).1
  have he : val d.headFilter ∘ ρ = fun i => (a i).1 := by
    funext i
    exact (Classical.choose_spec (a i).2).2
  rw [← he]
  exact d.sat_lift_iff φ ρ hρ

/-- The elementary lift's actual value is computed by first slicing the
target name in the tail, and then evaluating in the head generic. -/
theorem elementaryLift_val_head (x : Name P) (hx : x ∈ d.headNames) :
    (d.elementaryLift ⟨val d.headFilter x, ⟨x, hx, rfl⟩⟩).1 =
      val d.headFilter (tailSlice d.tailFilter (d.jName x)) := by
  exact (d.elementaryLift_val x hx).trans (val_tailSlice d.headFilter d.tailFilter (d.jName x)).symm

#print axioms sat_lift_iff
#print axioms elementaryLift_elementary
#print axioms elementaryLift_val_head

end LiftData

end KYForcingNames.FirstOrder
