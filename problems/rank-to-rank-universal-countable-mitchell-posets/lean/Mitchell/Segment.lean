import Mitchell.Los

/-! # Exact agreement on the original transitive segment -/
namespace Mitchell
open V
universe u
variable {X : Type u} [Rank X] {f : X → X}

abbrev Founded (X : Type u) [Rank X] := WellFounded (@Rank.mem X _)

variable (w : Founded X)

/-- The canonical transitive realization of the carrier in V. -/
noncomputable def base : X → V.{u} :=
  w.fix (C := fun _ => V.{u}) (fun x r => collect (fun y : {y // y ∈ᵣ x} => r y.val y.property))

noncomputable def segment := collect (base w)

theorem mem_base {x : X} {z : V.{u}} :
    z ∈ᵥ base w x ↔ ∃ y, y ∈ᵣ x ∧ base w y = z := by
  conv => lhs; rhs; unfold base; rw [WellFounded.fix_eq]
  rw [mem_collect]
  exact ⟨fun ⟨y, h⟩ => ⟨_, y.property, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

theorem base_inj : Function.Injective (base w) := by
  intro a b h
  induction a using w.induction generalizing b with
  | h a ih =>
    apply Rank.ext
    intro c
    constructor
    · intro hc
      have e : base w c ∈ᵥ base w b := h ▸ (mem_base w).mpr ⟨_, hc, rfl⟩
      obtain ⟨d, hd, he⟩ := (mem_base w).mp e
      rwa [ih _ hc he.symm]
    · intro hc
      have e : base w c ∈ᵥ base w a := h.symm ▸ (mem_base w).mpr ⟨_, hc, rfl⟩
      obtain ⟨d, hd, he⟩ := (mem_base w).mp e
      rwa [← ih _ hd he]

theorem base_mem {x y : X} : base w x ∈ᵥ base w y ↔ x ∈ᵣ y := by
  rw [mem_base]
  constructor
  · rintro ⟨z, hz, he⟩
    rwa [← base_inj w he]
  · exact fun h => ⟨_, h, rfl⟩

theorem base_in (x : X) : base w x ∈ᵥ segment w := mem_collect.mpr ⟨x, rfl⟩

theorem mem_segment {z : V.{u}} : z ∈ᵥ segment w ↔ ∃ x, base w x = z := mem_collect

namespace Rep

def Supported (a : Rep X) : Prop :=
  ∀ x y, y ∈ᵥ a.val x → ∃ z, base w z = y

noncomputable def point (x : X) : Rep X := ⟨x, base w⟩

variable (hf : Good f)
include hf

/-- The equivalence class of every X-valued function is an actual seed. -/
theorem normalize (s : X) (v : X → X) :
    ∃ y, Eqv f ⟨s, fun z => base w (v z)⟩ (point w y) := by
  obtain ⟨F, hF⟩ := hf.restrict s v
  refine ⟨f F •ᵣ s, ?_⟩
  change Star f (fun z => base w (v (π₁ z)) = base w (π₂ z)) ⟪s, f F •ᵣ s⟫
  have ht : Term (fun z : X => ⟪π₂ z, π₁ z •ᵣ π₂ z⟫) := by first_order
  have e := hf.toMap.reindex ht F s (fun z => base w (v (π₁ z)) = base w (π₂ z))
  simp only [Rank.left_pair, Rank.right_pair] at e
  exact e.mpr (hF.mono hf.toMap (fun _ h => congrArg _ h))

theorem member_point {a b : Rep X} (ha : Supported w a) (h : Mem f b a) :
    ∃ y, Eqv f b (point w y) := by
  let s := ⟪b.seed, a.seed⟫
  letI : Nonempty X := ⟨s⟩
  let v := fun z : X => Classical.epsilon (α := X) (fun y => base w y = b.val (π₁ z))
  have he : Eqv f b ⟨s, fun z => base w (v z)⟩ := by
    apply (common hf.toMap (.left .var) .var s (by simp [s]) rfl).mpr
    exact Star.mono hf.toMap h (fun z hz =>
      (Classical.epsilon_spec (p := fun y => base w y = b.val (π₁ z))
        (ha _ _ hz)).symm)
  obtain ⟨y, hy⟩ := normalize w hf s v
  exact ⟨y, trans hf.toMap he hy⟩

theorem point_el (x y : X) : Mem f (point w x) (point w y) ↔ x ∈ᵣ y := by
  change Star f (fun z => base w (π₁ z) ∈ᵥ base w (π₂ z)) ⟪x, y⟫ ↔ _
  simp only [base_mem]
  have hp : FO (fun z : X => π₁ (π₂ z) ∈ᵣ π₂ (π₂ z)) := by first_order
  simpa only [Rank.left_pair, Rank.right_pair] using
    hf.toMap.fo (R := fun _ z => π₁ z ∈ᵣ π₂ z) hp x ⟪x, y⟫

theorem collapse_point (x : X) : collapse hf (point w x) = base w x := by
  induction x using w.induction with
  | h x ih =>
    have hs : Supported w (point w x) := by
      intro z y hy
      obtain ⟨a, _, ha⟩ := (mem_base w).mp hy
      exact ⟨a, ha⟩
    apply V.ext
    intro z
    rw [mem_collapse, mem_base]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨y, hy⟩ := member_point w hf hs hb
      have hxy := (point_el w hf y x).mp ((congr hf.toMap hy (refl hf.toMap _)).mp hb)
      exact ⟨y, hxy, ((collapse_sound hf hy).trans (ih y hxy)).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨point w y, (point_el w hf y x).mpr hy, ih y hy⟩

theorem support_range {a : Rep X} (ha : Supported w a) {z : V.{u}}
    (hz : z ∈ᵥ collapse hf a) : ∃ x, base w x = z := by
  obtain ⟨b, hb, rfl⟩ := (mem_collapse hf).mp hz
  obtain ⟨x, hx⟩ := member_point w hf ha hb
  exact ⟨x, ((collapse_sound hf hx).trans (collapse_point w hf x)).symm⟩

theorem point_test {a : Rep X} (x : X) :
    base w x ∈ᵥ collapse hf a ↔ Mem f (point w x) a := by
  rw [← collapse_point w hf, collapse_el]

end Rep

variable (hf : Good f)

theorem segment_in_target (z : V.{u}) (hz : z ∈ᵥ segment w) : Ult hf z := by
  obtain ⟨x, rfl⟩ := (mem_segment w).mp hz
  exact ⟨_, Rep.collapse_point w hf x⟩

theorem J_segment : J hf (segment w) = segment w := by
  have hs : Rep.Supported w ⟨L[0], fun _ => segment w⟩ :=
    fun _ _ h => (mem_segment w).mp h
  apply V.ext
  intro z
  constructor
  · exact fun hz => (mem_segment w).mpr (Rep.support_range w hf hs hz)
  · intro hz
    obtain ⟨x, rfl⟩ := (mem_segment w).mp hz
    apply (Rep.point_test w hf x).mpr
    exact (hf.toMap.top _).mono hf.toMap (fun _ _ => base_in w _)

theorem J_base (a : X) : J hf (base w a) = base w (f a) := by
  have hs : Rep.Supported w ⟨L[0], fun _ => base w a⟩ := by
    intro z y h
    obtain ⟨x, _, hx⟩ := (mem_base w).mp h
    exact ⟨x, hx⟩
  have e (x : X) : base w x ∈ᵥ J hf (base w a) ↔ x ∈ᵣ f a := by
    unfold J
    rw [Rep.point_test]
    change Star f (fun z => base w (π₁ z) ∈ᵥ base w a) ⟪x, L[0]⟫ ↔ _
    simp only [base_mem]
    have hp : FO (fun z : X => π₁ (π₂ z) ∈ᵣ π₁ z) := by first_order
    simpa only [Rank.left_pair] using hf.toMap.fo (R := fun b z => π₁ z ∈ᵣ b) hp a ⟪x, L[0]⟫
  apply V.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := Rep.support_range w hf hs hz
    exact (base_mem w).mpr ((e x).mp hz)
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (mem_base w).mp hz
    exact (e x).mpr hx

end Mitchell
