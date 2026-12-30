import Mitchell.Membership
import Mitchell.Realization

/-! # The induced order on extenders in the full universe -/
namespace Mitchell
open V
universe u v
variable {X : Type u} [Rank X] {f : X → X} (w : Founded X)

/-- The complete system of membership tests at bounded seeds, as a set. -/
noncomputable def extender (f : X → X) := pack w (Ext f)

/-- A rank-to-rank system on this segment. The underlying V-valued
ultrapower is well-founded, its transitive target contains the segment,
and the induced elementary embedding fixes the segment as a set. -/
structure FullSystem (hf : Good f) : Prop where
  wellFounded : WellFounded (Rep.Mem f)
  trans : ∀ {x y}, Ult hf x → y ∈ᵥ x → Ult hf y
  elementary : IsElementary (J hf) (Ult hf)
  contains : ∀ z, z ∈ᵥ segment w → Ult hf z
  height : J hf (segment w) = segment w
  restrict (x) : J hf (base w x) = base w (f x)
  movement : ∃ n, AtLevel f n

theorem fullSystem (hf : Good f) (hm : ∃ n, AtLevel f n) : FullSystem w hf :=
  ⟨Rep.wellFounded hf, transitive hf, elementary_J hf, segment_in_target w hf,
    J_segment w hf, J_base w hf, hm⟩

variable {P : Type v} {r : P → P → Prop} {j : X → X}

/-- The relation in the last line is literal membership of a set in a
transitive class. Every ultrapower is formed over the same V. -/
theorem full_mitchell (hj : Start j) (hc : AtMostCountable P) (hr : Strict r) :
    ∃ (F : P → X → X) (H : ∀ s, Good (F s)),
      (∀ s, FullSystem w (H s)) ∧
      Function.Injective (fun s => extender w (F s)) ∧
      (∀ s t, Ult (H t) (extender w (F s)) ↔ r s t) ∧
      (∀ s t, Ult (H t) (pack w (Graph (F s))) ↔ r s t) ∧
      Realizes r F := by
  obtain ⟨F, h⟩ := universal hj hc hr
  let H := fun s => (h.valid s).1
  exact ⟨F, H, fun s => fullSystem w (H s) (h.valid s).2,
    fun _ _ e => h.distinct (pack_inj w e),
    fun s t => (membership_iff w (H t) _).trans (h.order s t),
    fun s t => (membership_iff w (H t) _).trans (h.graphs s t), h⟩

end Mitchell
