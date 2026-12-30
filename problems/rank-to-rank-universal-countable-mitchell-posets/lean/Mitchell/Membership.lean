import Mitchell.Segment

/-! # Actual set membership in the collapsed ultrapower -/
namespace Mitchell
open V
universe u
variable {X : Type u} [Rank X] {f : X → X} (w : Founded X)

/-- Package the pairs in a relation as one element of V. -/
noncomputable def pack (P : X → X → Prop) : V.{u} :=
  collect (fun i : {i : X × X // P i.1 i.2} => base w ⟪i.val.1, i.val.2⟫)

theorem mem_pack {z : V.{u}} {P : X → X → Prop} :
    z ∈ᵥ pack w P ↔ ∃ x y, P x y ∧ base w ⟪x, y⟫ = z := by
  rw [pack, mem_collect]
  constructor
  · rintro ⟨⟨⟨x,y⟩, h⟩, rfl⟩
    exact ⟨x, y, h, rfl⟩
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨⟨(x,y), h⟩, rfl⟩

theorem pair_pack {P : X → X → Prop} {x y : X} :
    base w ⟪x, y⟫ ∈ᵥ pack w P ↔ P x y := by
  rw [mem_pack]
  constructor
  · rintro ⟨a, b, h, e⟩
    obtain ⟨rfl, rfl⟩ := pair_inj (base_inj w e)
    exact h
  · exact fun h => ⟨_, _, h, rfl⟩

theorem pack_inj : Function.Injective (pack w) := by
  intro P Q h
  funext x y
  apply propext
  rw [← pair_pack w (P := P) (x := x) (y := y), h, pair_pack]

variable (hf : Good f)

theorem pair_test (a : Rep X) {x y : X} {n : Nat} (hb : a.seed ∈ᵣ f L[n])
    (hx : x ∈ᵣ f L[n]) (hy : y ∈ᵣ f L[n]) :
    base w ⟪x, y⟫ ∈ᵥ Rep.collapse hf a ↔
      ⟪⟪a.seed, x⟫, y⟫ ∈ᵣ f (box (fun b u v => base w ⟪u, v⟫ ∈ᵥ a.val b) n) := by
  rw [Rep.point_test]
  have hp : Term (fun z : X => ⟪π₂ (π₁ z), π₂ z⟫) := by first_order
  have hq : Term (fun z : X => π₁ (π₁ z)) := by first_order
  exact (Rep.common hf.toMap hp hq ⟪⟪a.seed, x⟫, y⟫
    (by simp [Rep.point]) (by simp)).trans (hf.toMap.paired
      (fun b u v => base w ⟪u, v⟫ ∈ᵥ a.val b) hb hx hy)

theorem pairs_only (b : X) (H : X → X → X → Prop) {z : V.{u}}
    (hz : z ∈ᵥ Rep.collapse hf ⟨b, fun t => pack w (H t)⟩) :
    ∃ x y, base w ⟪x, y⟫ = z := by
  have hs : Rep.Supported w ⟨b, fun t => pack w (H t)⟩ := by
    intro t y hy
    obtain ⟨x, v, _, he⟩ := (mem_pack w).mp hy
    exact ⟨_, he⟩
  obtain ⟨a, rfl⟩ := Rep.support_range w hf hs hz
  rw [Rep.point_test] at hz
  have he : Star f (fun t => ∃ x y, ⟪x, y⟫ = π₁ t) ⟪a, b⟫ := by
    apply Star.mono hf.toMap hz
    intro t ht
    obtain ⟨x, y, _, h⟩ := (mem_pack w).mp ht
    exact ⟨x, y, base_inj w h⟩
  have hp : FO (fun z : X => ∃ x y, ⟪x, y⟫ = π₁ (π₂ z)) := by first_order
  have h := (hf.toMap.fo (R := fun _ z => ∃ x y, ⟪x, y⟫ = π₁ z) hp b _).mp he
  rw [Rank.left_pair] at h
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨x, y, rfl⟩

/-- The uniform seed definition is exactly membership of the entire
coded relation, in either direction. No closure of the target under
externally countable sequences appears in the proof. -/
theorem membership_iff (P : X → X → Prop) : Ult hf (pack w P) ↔ InUlt f P := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a.seed, fun b u v => base w ⟪u, v⟫ ∈ᵥ a.val b, fun n hb x y hx hy => ?_⟩
    rw [← pair_test w hf a hb hx hy, h, pair_pack]
  · rintro ⟨b, H, hH⟩
    let a : Rep X := ⟨b, fun t => pack w (H t)⟩
    have he : (fun t u v => base w ⟪u, v⟫ ∈ᵥ a.val t) = H := by
      funext t u v
      exact propext (pair_pack w)
    have e (x y : X) : base w ⟪x, y⟫ ∈ᵥ Rep.collapse hf a ↔ P x y := by
      obtain ⟨n, hb, hx, hy⟩ := hf.cover3 b x y
      rw [pair_test w hf a hb hx hy, he]
      exact hH n hb x y hx hy
    refine ⟨a, V.ext fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨x, y, rfl⟩ := pairs_only w hf b H hz
      exact (pair_pack w).mpr ((e _ _).mp hz)
    · intro hz
      obtain ⟨x, y, h, rfl⟩ := (mem_pack w).mp hz
      exact (e x y).mpr h

end Mitchell
