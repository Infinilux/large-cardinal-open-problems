import KYSeedCountable
import KYCodedPositiveZF

/-! The usual regressive-function normality argument for a seed measure.
The measured sets and their fiber are objects of the same source ZF. -/
namespace KYGroundModel.WBaseClosure

open KaragilaYuan.InternalLos
open KYGroundModel.BoundedUltrapower
open GroundDischarge
open scoped Classical

universe u
variable {X Y : Set ZFSet.{u}}

private theorem mapVec2 {S T : Type*} (f : S → T) (a b : S) :
    (fun i => f (vec2 a b i)) = vec2 (f a) (f b) := by
  simp only [vec2,map_extend,map_empty]

def hasLowerValue (app : Formula 3) : Formula 2 :=
  .ex ((Formula.mem 0 1).and (app.rename (vec3 0 1 2)))

theorem realize_hasLowerValue (app : Formula 3) (x f : Elem X) :
    realize Mem (hasLowerValue app) (vec2 x f) ↔
      ∃ y : Elem X, Mem y x ∧ applicationAt Mem app f x y := by
  simp only [hasLowerValue,realize,realize_rename,map_vec3,applicationAt]
  rfl

def allLowerValues (app : Formula 3) : Formula 2 :=
  Formula.all ((Formula.mem 0 1).imp ((hasLowerValue app).rename (vec2 0 2)))

theorem realize_allLowerValues (app : Formula 3) (a f : Elem X) :
    realize Mem (allLowerValues app) (vec2 a f) ↔
      ∀ x : Elem X, Mem x a → ∃ y : Elem X, Mem y x ∧ applicationAt Mem app f x y := by
  simp only [allLowerValues,realize_all,realize_imp,realize_rename,mapVec2]
  exact forall_congr' fun x => imp_congr_right fun _ => realize_hasLowerValue app x f

def exactFiber (app : Formula 3) : Formula 4 :=
  Formula.all ((Formula.mem 0 1).iff ((Formula.mem 0 2).and (app.rename (vec3 4 0 3))))

theorem realize_exactFiber (app : Formula 3) (b a f y : Elem X) :
    realize Mem (exactFiber app) (vec4 b a f y) ↔
      ∀ x : Elem X, Mem x b ↔ Mem x a ∧ applicationAt Mem app f x y := by
  simp only [exactFiber,realize_all,realize_iff,realize,realize_rename,map_vec3,applicationAt]
  rfl

theorem derived_measure_normal_fiber (hModel : ZFSyntax.WModelOfZF (@Mem X))
    (j : Elem X → Elem Y) (seed : Elem Y) (index M : Elem X)
    (seedValue : seed.val = index.val)
    (fix : ∀ a : Elem X, a.val ∈ index.val → (j a).val = a.val)
    (elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → Elem X),
      realize Mem φ (fun i => j (ρ i)) ↔ realize Mem φ ρ)
    (hX : Tr X)
    (derived : ∀ a : Elem X, a.val ∈ M.val ↔ a.val ⊆ index.val ∧ seed.val ∈ (j a).val)
    (app : Formula 3) (a f : Elem X) (hA : a.val ∈ M.val)
    (regressive : ∀ x : Elem X, x.val ∈ a.val →
      ∃ y : Elem X, y.val ∈ x.val ∧ applicationAt Mem app f x y) :
    ∃ y b : Elem X, y.val ∈ index.val ∧ b.val ∈ M.val ∧
      ∀ x : Elem X, x.val ∈ b.val ↔ x.val ∈ a.val ∧ applicationAt Mem app f x y := by
  have targetRegressive : realize Mem (allLowerValues app) (vec2 (j a) (j f)) := by
    rw [← mapVec2 j a f]
    exact (elementary _ _).mpr ((realize_allLowerValues app a f).mpr regressive)
  obtain ⟨y',hy',happ⟩ := (realize_allLowerValues app (j a) (j f)).mp targetRegressive seed
    ((derived a).mp hA).2
  have hy : y'.val ∈ index.val := seedValue ▸ hy'
  let y : Elem X := ⟨y'.val,hX hy index.property⟩
  have eq : j y = y' := Subtype.ext (fix y hy)
  obtain ⟨b,hb⟩ := sep_of_zf hModel (app.rename (vec3 1 0 2)) (vec2 y f) a
  have hB (x : Elem X) : x.val ∈ b.val ↔ x.val ∈ a.val ∧ applicationAt Mem app f x y := by
    change Mem x b ↔ Mem x a ∧ applicationAt Mem app f x y
    rw [hb x,realize_rename,map_vec3]
    rfl
  have sourceFiber : realize Mem (exactFiber app) (vec4 b a f y) :=
    (realize_exactFiber app b a f y).mpr hB
  have targetFiber : realize Mem (exactFiber app) (vec4 (j b) (j a) (j f) (j y)) := by
    rw [← map_vec4 j b a f y]
    exact (elementary _ _).mpr sourceFiber
  have hSeed : seed.val ∈ (j b).val :=
    (realize_exactFiber app (j b) (j a) (j f) (j y)).mp targetFiber seed |>.mpr
      ⟨((derived a).mp hA).2,eq.symm ▸ happ⟩
  have hSub : b.val ⊆ index.val := by
    intro x hx
    let x' : Elem X := ⟨x,hX hx b.property⟩
    exact ((derived a).mp hA).1 ((hB x').mp hx).1
  exact ⟨y,b,hy,(derived b).mpr ⟨hSub,hSeed⟩,hB⟩

#print axioms derived_measure_normal_fiber
end KYGroundModel.WBaseClosure
