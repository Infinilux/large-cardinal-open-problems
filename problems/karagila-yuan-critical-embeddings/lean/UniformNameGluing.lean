import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Set.Lattice.Image

/-! The uniform-support gluing of forcing names (Karagila–Yuan §5).
The type of constituent names and their evaluation are parameters. -/
namespace UniformNameGluing

open Set Classical

variable {P A V G : Type*} [Preorder P] [Group G] [MulAction G P] [MulAction G A]

def restrict (z : Set (P × A)) (p : P) : Set (P × A) :=
  {x | ∃ r, (r, x.2) ∈ z ∧ x.1 ≤ r ∧ x.1 ≤ p}

def interpret (z : Set (P × A)) (F : Set P) (ev : A → V) : Set V :=
  {v | ∃ (q : P) (a : A), (q, a) ∈ z ∧ q ∈ F ∧ ev a = v}

def translate (g : G) (z : Set (P × A)) : Set (P × A) :=
  (fun x : P × A => (g • x.1, g • x.2)) '' z

def glue (H : Subgroup G) (z : Set (P × A)) (p : P) : Set (P × A) :=
  ⋃ g : H, translate (g : G) (restrict z p)

theorem interpret_restrict
    (F : Set P) (ev : A → V)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (z : Set (P × A)) (p : P) :
    interpret (restrict z p) F ev = if p ∈ F then interpret z F ev else ∅ := by
  classical
  ext v
  by_cases hp : p ∈ F
  · simp only [ite_eq_left hp]
    constructor
    · rintro ⟨q, a, ⟨r, hr, hqr, _⟩, hq, ha⟩
      exact ⟨r, a, hr, up hq hqr, ha⟩
    · rintro ⟨q, a, hqa, hq, ha⟩
      obtain ⟨r, hr, hrq, hrp⟩ := dir hq hp
      exact ⟨r, a, ⟨q, hqa, hrq, hrp⟩, hr, ha⟩
  · simp only [ite_eq_right hp, mem_empty_iff_false, iff_false]
    rintro ⟨q, a, ⟨r, hr, _, hqp⟩, hq, ha⟩
    exact hp (up hq hqp)

omit [Preorder P] in
theorem translate_one (z : Set (P × A)) : translate (1 : G) z = z := by
  simp [translate]

omit [Preorder P] in
theorem translate_mul (g h : G) (z : Set (P × A)) :
    translate g (translate h z) = translate (g * h) z := by
  rw [translate, translate, image_image]
  simp only [translate, mul_smul]

theorem translate_glue (H : Subgroup G) (h : H) (z : Set (P × A)) (p : P) :
    translate (h : G) (glue H z p) = glue H z p := by
  ext x
  rw [show translate (h : G) (glue H z p) =
      ⋃ g : H, translate (h : G) (translate (g : G) (restrict z p)) by
        simp only [glue, translate, image_iUnion]]
  change x ∈ (⋃ g : H, translate (h : G) (translate (g : G) (restrict z p))) ↔
    x ∈ (⋃ g : H, translate (g : G) (restrict z p))
  simp only [mem_iUnion, translate_mul]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨h * g, hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨h⁻¹ * g, ?_⟩
    simpa [← mul_assoc] using hg

theorem constituent_glue
    (HS : A → Prop) (stable : ∀ (g : G) (a : A), HS a → HS (g • a))
    (H : Subgroup G) (z : Set (P × A)) (p : P)
    (hz : ∀ ⦃q a⦄, (q, a) ∈ z → HS a) :
    ∀ ⦃q a⦄, (q, a) ∈ glue H z p → HS a := by
  intro q a hqa
  obtain ⟨g, hg⟩ := mem_iUnion.mp hqa
  obtain ⟨⟨u, b⟩, ⟨r, hr, _, _⟩, heq⟩ := hg
  have hab : (g : G) • b = a := congrArg Prod.snd heq
  rw [← hab]
  exact stable _ _ (hz hr)

/-- When a branch is enabled its value is the same as the identity branch;
disabled branches are empty. Hence one support suffices for all glued values. -/
theorem interpret_glue (H : Subgroup G) (z : Set (P × A)) {p : P}
    {F : Set P} (ev : A → V) (v : Set V) (hp : p ∈ F)
    (branch : ∀ g : H, interpret (translate (g : G) (restrict z p)) F ev =
        if (g : G) • p ∈ F then v else ∅) :
    interpret (glue H z p) F ev = v := by
  classical
  ext x
  change (∃ (q : P) (a : A), (q, a) ∈ glue H z p ∧ q ∈ F ∧ ev a = x) ↔ x ∈ v
  constructor
  · rintro ⟨q, a, hqa, hq, ha⟩
    obtain ⟨g, hg⟩ := mem_iUnion.mp hqa
    have hx : x ∈ interpret (translate (g : G) (restrict z p)) F ev := ⟨q, a, hg, hq, ha⟩
    by_cases h : (g : G) • p ∈ F
    · simpa [branch g, h] using hx
    · simp [branch g, h] at hx
  · intro hx
    have h : ((1 : H) : G) • p ∈ F := by simpa using hp
    have he : x ∈ interpret (translate ((1 : H) : G) (restrict z p)) F ev := by
      rw [branch (1 : H), ite_eq_left h]
      exact hx
    obtain ⟨q, a, hqa, hq, ha⟩ := he
    exact ⟨q, a, mem_iUnion.mpr ⟨1, hqa⟩, hq, ha⟩

theorem translate_restrict (g : G) (z : Set (P × A)) (p : P)
    (ord : ∀ (x y : P), g • x ≤ g • y ↔ x ≤ y) :
    translate g (restrict z p) = restrict (translate g z) (g • p) := by
  ext x
  rcases x with ⟨q, a⟩
  constructor
  · rintro ⟨⟨u, b⟩, ⟨r, hr, hur, hup⟩, heq⟩
    cases heq
    exact ⟨g • r, ⟨(r, b), hr, rfl⟩, (ord u r).2 hur, (ord u p).2 hup⟩
  · rintro ⟨r, ⟨⟨u, b⟩, hu, heq⟩, hqr, hqp⟩
    have hr : g • u = r := congrArg Prod.fst heq
    have ha : g • b = a := congrArg Prod.snd heq
    rw [← hr] at hqr
    have hq : g • (g⁻¹ • q) = q := by simp [smul_smul]
    change q ≤ g • u at hqr
    change q ≤ g • p at hqp
    exact ⟨(g⁻¹ • q, b), ⟨u, hu, (ord _ _).1 (by simpa only [hq] using hqr),
      (ord _ _).1 (by simpa only [hq] using hqp)⟩, Prod.ext hq ha⟩

/-- Apply condition restriction before evaluation; when the translated
condition is active, only its evaluation relative to the unshifted
high-coordinate value is needed. -/
theorem interpret_glue_of_active (H : Subgroup G) (z : Set (P × A)) (p : P)
    (F : Set P) (ev : A → V) (v : Set V)
    (hp : p ∈ F)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (ord : ∀ (g : H) (x y : P), (g : G) • x ≤ (g : G) • y ↔ x ≤ y)
    (active : ∀ g : H, (g : G) • p ∈ F → interpret (translate (g : G) z) F ev = v) :
    interpret (glue H z p) F ev = v := by
  apply interpret_glue H z ev v hp
  intro g
  rw [translate_restrict _ _ _ (ord g), interpret_restrict F ev up dir]
  by_cases hg : (g : G) • p ∈ F
  · simpa [hg] using active g hg
  · simp [hg]

/-- All rows of a countable family of glued names have the same support,
even if the unglued names need different supports. -/
theorem uniform_countable_support (H : Subgroup G) (z : Nat → Set (P × A)) (p : P)
    (h : H) :
    (fun n => translate (h : G) (glue H (z n) p)) = fun n => glue H (z n) p := by
  funext n
  exact translate_glue H h (z n) p

#print axioms interpret_restrict
#print axioms translate_glue
#print axioms constituent_glue
#print axioms interpret_glue_of_active
#print axioms uniform_countable_support

end UniformNameGluing
