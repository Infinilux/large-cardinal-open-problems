import KY.Generic

namespace KY.Order
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (P : Order M)

/-- Splitting below every condition into incompatible refinements. -/
def Atomless : Prop := ∀ p : P.Pos, ∃ a b : P.Pos,
  P.pre.le a p ∧ P.pre.le b p ∧ ¬ ∃ c : P.Pos, P.pre.le c a ∧ P.pre.le c b

/-- A relative generic for an atomless order cannot itself have a code
in the ground, even just on the positive conditions. -/
theorem outside (Z : M.Models ZF) (split : P.Atomless)
    {G : M.Domain → Prop} (gen : Generic_d M P.B P.R P.z G) :
    ¬ ∃ F : M.Domain, ∀ p : P.Pos, G p.val ↔ M.mem p.val F := by
  rintro ⟨F,codes⟩
  let B := P.B
  obtainₛ D,hd := ⟪q ∈ B | ¬ q ∈ F⟫
  obtain ⟨p,hp⟩ := gen.inhabited
  have dense : Dense_d M P.B P.R P.z (fun q => M.mem q D) p := by
    intro q hq
    let t : P.Pos := ⟨q,hq.1,hq.2.1⟩
    obtain ⟨a,b,aq,bq,apart⟩ := split t
    by_cases ha : M.mem a.val F
    · have nb : ¬ M.mem b.val F := by
        intro hb
        obtain ⟨r,hr,ra,rb⟩ := gen.directed _ _ ((codes a).mpr ha) ((codes b).mpr hb)
        exact apart ⟨⟨r,gen.proper r hr⟩,ra,rb⟩
      exact ⟨b.val,⟨b.property.1,b.property.2,bq⟩,(hd _).mpr ⟨b.property.1,nb⟩⟩
    · exact ⟨a.val,⟨a.property.1,a.property.2,aq⟩,(hd _).mpr ⟨a.property.1,ha⟩⟩
  obtain ⟨r,hr,hit⟩ := gen.meets p hp D dense
  exact ((hd r).mp hit).2 ((codes ⟨r,gen.proper r hr⟩).mp hr)
end KY.Order
