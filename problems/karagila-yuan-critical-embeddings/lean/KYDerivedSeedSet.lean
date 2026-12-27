import KYLosForcingBridge
import InternalFactorCollapse

/-! An amenable restriction graph and internal Separation yield the
actual set U of internal subsets passing the seed-membership test. This
module does not yet derive all the measure laws for the actual lift. -/
namespace KYGroundModel

open KYForcingNames
open KYForcingNames.Atomic (GenericOver)
open KaragilaYuan InternalLos
universe u v

def derivedSeedFormula (app : Formula 3) : Formula 3 :=
  .ex ((app.rename (vec3 0 1 3)).and (.mem 2 0))

theorem realize_derivedSeedFormula {M : Type*} (R : M → M → Prop)
    (app : Formula 3) (a seed graph : M) :
    realize R (derivedSeedFormula app) (vec3 a seed graph) ↔
      ∃ y, applicationAt R app graph a y ∧ R seed y := by
  simp only [derivedSeedFormula, realize, realize_rename, map_vec3, applicationAt]
  rfl

variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

/-- The set of seed-positive members of the specified internal power set
belongs to W, by applying the proved internal Separation schema to the
graph of the amenable restriction. -/
theorem derivedSeedSet_internal (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    (generic : GenericOver
       (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    (app : Formula 3) (power seed graph : WType V (Generated H) F) :
    ∃ U : WType V (Generated H) F, ∀ a : WType V (Generated H) F,
      WMem a U ↔ WMem a power ∧ ∃ y, applicationAt WMem app graph a y ∧ WMem seed y := by
  obtain ⟨U,hU⟩ := separation_los_internal V H F hH normal groundAction ord groundSep generic
    (derivedSeedFormula app) (vec2 seed graph) power
  refine ⟨U, ?_⟩
  intro a
  exact (hU a).trans (Iff.rfl.and (realize_derivedSeedFormula WMem app a seed graph))

/-- If the graph is total and its values agree with the lift on power,
the constructed set has precisely the usual derived seed criterion. -/
theorem derivedSeedSet_iff (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    (hH : Antitone H) (normal : ∀ n, (H n).Normal)
    (groundAction : ∀ (g : G) x, V.admits x → V.admits (g • x))
    (ord : ∀ (g : G) (p q : P), g • p ≤ g • q ↔ p ≤ q)
    (groundSep : GroundSeparation V (Generated H))
    (generic : GenericOver
       (FirstOrder.obligations (admittedHS V (Generated H)) (admittedHS V (Generated H))) F)
    (app : Formula 3) (power seed graph : WType V (Generated H) F)
    (j : WType V (Generated H) F → WType V (Generated H) F)
    (correct : ∀ a, WMem a power → ∀ y, applicationAt WMem app graph a y ↔ y = j a) :
    ∃ U : WType V (Generated H) F, ∀ a : WType V (Generated H) F,
      WMem a U ↔ WMem a power ∧ WMem seed (j a) := by
  obtain ⟨U,hU⟩ := derivedSeedSet_internal V H F hH normal groundAction ord groundSep
    generic app power seed graph
  refine ⟨U, fun a => (hU a).trans ?_⟩
  constructor
  · rintro ⟨ha,y,hy,hs⟩
    exact ⟨ha,(correct a ha y).mp hy ▸ hs⟩
  · rintro ⟨ha,hs⟩
    exact ⟨ha,j a,(correct a ha (j a)).2 rfl,hs⟩

#print axioms derivedSeedSet_internal
#print axioms derivedSeedSet_iff

end KYGroundModel
