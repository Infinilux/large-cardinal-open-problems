import Mitchell.Tests
import Mitchell.Sets

/-!
# Representatives in the full V-ultrapower

The functions here take values in V, with no bound on their ranks.
All seeds and all *tests* live below the rank height. An ordered pair
is the common support of two representatives.
-/
namespace Mitchell
open V
universe u
variable {X : Type u} [Rank X] {f : X → X}

structure Rep (X : Type u) where
  seed : X
  val : X → V.{u}

namespace Rep

def test (f : X → X) (R : V.{u} → V.{u} → Prop) (a b : Rep X) : Prop :=
  Star f (fun z => R (a.val (π₁ z)) (b.val (π₂ z))) ⟪a.seed, b.seed⟫

abbrev Eqv (f : X → X) := test f Eq
abbrev Mem (f : X → X) := test f V.el

variable {a b c : Rep X}

/-- Compare two representatives at any common support. -/
theorem common (hf : Map f) {R : V.{u} → V.{u} → Prop}
    {p q : X → X} (hp : Term p) (hq : Term q) (s : X)
    (ha : p s = a.seed) (hb : q s = b.seed) :
    test f R a b ↔ Star f (fun x => R (a.val (p x)) (b.val (q x))) s := by
  unfold test
  rw [← ha, ← hb, hf.subst (hp.pair hq)]
  simp only [Rank.left_pair, Rank.right_pair]

theorem same_seed (hf : Map f) (s : X) (F G : X → V.{u}) (R : V.{u} → V.{u} → Prop) :
    test f R ⟨s,F⟩ ⟨s,G⟩ ↔ Star f (fun x => R (F x) (G x)) s :=
  common hf .var .var s rfl rfl

theorem refl (hf : Map f) (a : Rep X) : Eqv f a a :=
  (common hf .var .var a.seed (a := a) (b := a) rfl rfl).mpr
    ((hf.top _).mono hf (fun _ _ => rfl))

theorem symm (hf : Map f) (h : Eqv f a b) : Eqv f b a := by
  apply (common hf (.right .var) (.left .var) ⟪a.seed, b.seed⟫ (by simp) (by simp)).mpr
  exact Star.mono hf h (fun _ => Eq.symm)

theorem combine (hf : Map f) {R S T : V.{u} → V.{u} → Prop}
    (e : ∀ {x y z}, R x y → S y z → T x z)
    (h : test f R a b) (k : test f S b c) : test f T a c := by
  let s := ⟪⟪a.seed, b.seed⟫, c.seed⟫
  have ha : π₁ (π₁ s) = a.seed := by simp [s]
  have hb : π₂ (π₁ s) = b.seed := by simp [s]
  have hc : π₂ s = c.seed := by simp [s]
  rw [common hf (.left (.left .var)) (.right (.left .var)) s ha hb] at h
  rw [common hf (.right (.left .var)) (.right .var) s hb hc] at k
  rw [common hf (.left (.left .var)) (.right .var) s ha hc]
  exact (h.both hf k).mono hf (fun _ hx => e hx.1 hx.2)

theorem trans (hf : Map f) (h : Eqv f a b) (k : Eqv f b c) : Eqv f a c :=
  combine hf (R := Eq) (S := Eq) (T := Eq) (fun he hk => he.trans hk) h k

theorem congr (hf : Map f) {a' b' : Rep X} {R : V.{u} → V.{u} → Prop}
    (ha : Eqv f a a') (hb : Eqv f b b') : test f R a b ↔ test f R a' b' := by
  have step {d d' e e' : Rep X} (hd : Eqv f d d') (he : Eqv f e e')
      (h : test f R d e) : test f R d' e' := by
    have k : test f R d' e := combine hf (by rintro x y z rfl hx; exact hx) (symm hf hd) h
    exact combine hf (by rintro x y z hx rfl; exact hx) k he
  exact ⟨step ha hb, step (symm hf ha) (symm hf hb)⟩

/-- Moving to a larger support by projections. -/
theorem rebase (hf : Map f) {p : X → X} (hp : Term p) (s : X) (ha : p s = a.seed) :
    Eqv f a ⟨s, fun z => a.val (p z)⟩ := by
  apply (common hf hp .var s ha rfl).mpr
  exact (hf.top _).mono hf (fun _ _ => rfl)

/-- Extensionality before the collapse. At coordinates of disagreement
choose a separating member, in either direction. -/
theorem ext (hf : Map f) (h : ∀ c, Mem f c a ↔ Mem f c b) : Eqv f a b := by
  let s := ⟪a.seed, b.seed⟫
  let A := fun x : X => a.val (π₁ x)
  let B := fun x : X => b.val (π₂ x)
  have sep (x : X) : ∃ y : V.{u}, (y ∈ᵥ A x ↔ y ∈ᵥ B x) → A x = B x := by
    by_cases he : A x = B x
    · exact ⟨A x, fun _ => he⟩
    · have hd := Classical.not_forall.mp (fun e => he (V.ext e))
      exact ⟨hd.choose, fun e => False.elim (hd.choose_spec e)⟩
  let F := fun x => (sep x).choose
  have hx := h ⟨s, F⟩
  unfold Mem at hx
  rw [common hf .var (.left .var) s rfl (by simp [s]),
    common hf .var (.right .var) s rfl (by simp [s])] at hx
  change Star f (fun z => F z ∈ᵥ A z) s ↔ Star f (fun z => F z ∈ᵥ B z) s at hx
  change Star f (fun z => A z = B z) s
  by_cases ha : Star f (fun z => F z ∈ᵥ A z) s
  · exact (ha.both hf (hx.mp ha)).mono hf (fun x he =>
      (sep x).choose_spec ⟨fun _ => he.2, fun _ => he.1⟩)
  · have hn := (hf.neg _ _).mpr ha
    have hm := (hf.neg _ _).mpr (mt hx.mpr ha)
    exact (hn.both hf hm).mono hf (fun x he =>
      (sep x).choose_spec ⟨fun h' => False.elim (he.1 h'), fun h' => False.elim (he.2 h')⟩)

/-- Countable completeness applied to the *ordinary bounded relations*
obtained by comparing successive V-valued representatives. -/
theorem wellFounded (hf : Good f) : WellFounded (Mem f) := by
  apply wf_of_no_chain
  intro r hr
  let P := fun n (z : X) => (r (n+1)).val (π₂ z) ∈ᵥ (r n).val (π₁ z)
  have he (n) : Star f (P n) ⟪(r n).seed, (r (n+1)).seed⟫ := by
    exact (common hf.toMap (.right .var) (.left .var) ⟪(r n).seed, (r (n+1)).seed⟫
      (by simp) (by simp)).mp (hr n)
  let R := fun n => cut (P n) (he n).choose
  obtain ⟨w, hw⟩ := hf.cc R ⟨fun n => (r n).seed, fun n => (he n).choose_spec⟩
  apply no_chain V.wf (fun n => (r n).val (w n))
  intro n
  simpa only [P, Rank.left_pair, Rank.right_pair] using ((mem_cut _ _ _).mp (hw n)).2

end Rep
end Mitchell
