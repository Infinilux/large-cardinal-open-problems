import Mitchell.Representatives

/-! # Small predecessor families and the transitive collapse -/
namespace Mitchell
open V
universe u
variable {X : Type u} [Rank X] {f : X → X}

namespace Rep

/-- Representatives themselves form a large type. For each predecessor
we can choose an equivalent function taking only indexed member values
or one dummy value. This gives a small family on which to recurse. -/
def Index (a : Rep X) : Type u :=
  X × ((z : X) → Option (V.repr (a.val (π₂ z))).index)

noncomputable def pred (a : Rep X) (i : Index a) : Rep X :=
  ⟨⟪i.1, a.seed⟫, fun z => match i.2 z with
    | some k => V.mk ((V.repr (a.val (π₂ z))).child k)
    | none => a.val (π₂ z)⟩

theorem pred_cover (hf : Map f) {a b : Rep X} (h : Mem f b a) :
    ∃ i : Index a, Eqv f b (pred a i) := by
  open Classical in
    let j : (z : X) → Option (V.repr (a.val (π₂ z))).index := fun z =>
      if e : b.val (π₁ z) ∈ᵥ a.val (π₂ z) then some (Exists.choose e) else none
    refine ⟨(b.seed, j), ?_⟩
    apply (common hf (.left .var) .var ⟪b.seed, a.seed⟫ (by simp) rfl).mpr
    apply Star.mono hf h
    intro z hz
    change b.val (π₁ z) = (match j z with
      | some k => V.mk ((V.repr (a.val (π₂ z))).child k)
      | none => a.val (π₂ z))
    rw [show j z = some (Exists.choose hz) from dite_eq_left hz]
    exact (Exists.choose_spec hz).symm

def Children (f : X → X) (a : Rep X) : Type u := {i : Index a // Mem f (pred a i) a}

noncomputable def collapse (hf : Good f) : Rep X → V.{u} :=
  (wellFounded hf).fix (C := fun _ => V.{u}) (fun a recu =>
    V.collect (fun i : Children f a => recu (pred a i.val) i.property))

variable (hf : Good f) {a b : Rep X}

theorem mem_step {x : V.{u}} :
    x ∈ᵥ collapse hf a ↔ ∃ i : Children f a, collapse hf (pred a i.val) = x := by
  conv => lhs; rhs; unfold collapse; rw [WellFounded.fix_eq]
  exact mem_collect

include hf in
theorem match_pred (h : Eqv f a b) (i : Children f a) :
    ∃ j : Children f b, Eqv f (pred a i.val) (pred b j.val) := by
  have e : Mem f (pred a i.val) b :=
    (congr hf.toMap (refl hf.toMap _) h).mp i.property
  obtain ⟨j, hj⟩ := pred_cover hf.toMap e
  exact ⟨⟨j, (congr hf.toMap hj (refl hf.toMap _)).mp e⟩, hj⟩

theorem collapse_sound (h : Eqv f a b) : collapse hf a = collapse hf b := by
  induction a using (wellFounded hf).induction generalizing b with
  | h a ih =>
    apply V.ext
    intro x
    rw [mem_step, mem_step]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := match_pred hf h i
      exact ⟨j, (ih _ i.property hj).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := match_pred hf (symm hf.toMap h) j
      exact ⟨i, ih _ i.property (symm hf.toMap hi)⟩

theorem mem_collapse {x : V.{u}} : x ∈ᵥ collapse hf a ↔
    ∃ b, Mem f b a ∧ collapse hf b = x := by
  rw [mem_step]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, i.property, hi⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi⟩ := pred_cover hf.toMap hb
    exact ⟨⟨i, (congr hf.toMap hi (refl hf.toMap _)).mp hb⟩, (collapse_sound hf hi).symm⟩

theorem collapse_exact (h : collapse hf a = collapse hf b) : Eqv f a b := by
  induction a using (wellFounded hf).induction generalizing b with
  | h a ih =>
    apply ext hf.toMap
    intro c
    constructor
    · intro hca
      have e : collapse hf c ∈ᵥ collapse hf b := h ▸ (mem_collapse hf).mpr ⟨c, hca, rfl⟩
      obtain ⟨d, hd, he⟩ := (mem_collapse hf).mp e
      exact (congr hf.toMap (ih _ hca he.symm) (refl hf.toMap _)).mpr hd
    · intro hcb
      have e : collapse hf c ∈ᵥ collapse hf a := h.symm ▸ (mem_collapse hf).mpr ⟨c, hcb, rfl⟩
      obtain ⟨d, hd, he⟩ := (mem_collapse hf).mp e
      exact (congr hf.toMap (ih _ hd he) (refl hf.toMap _)).mp hd

theorem collapse_eq : collapse hf a = collapse hf b ↔ Eqv f a b :=
  ⟨collapse_exact hf, collapse_sound hf⟩

theorem collapse_el : collapse hf a ∈ᵥ collapse hf b ↔ Mem f a b := by
  rw [mem_collapse]
  constructor
  · rintro ⟨c, hc, he⟩
    exact (congr hf.toMap (collapse_exact hf he) (refl hf.toMap _)).mp hc
  · exact fun h => ⟨a, h, rfl⟩

end Rep

/-- The transitive target of the full ultrapower. -/
def Ult (hf : Good f) (x : V.{u}) : Prop := ∃ a, Rep.collapse hf a = x

theorem transitive (hf : Good f) {x y : V.{u}} (hx : Ult hf x) (hy : y ∈ᵥ x) : Ult hf y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, _, e⟩ := (Rep.mem_collapse hf).mp hy
  exact ⟨b, e⟩

/-- The full ultrapower embedding, given by constant representatives. -/
noncomputable def J (hf : Good f) (x : V.{u}) : V.{u} :=
  Rep.collapse hf ⟨L[0], fun _ => x⟩

end Mitchell
