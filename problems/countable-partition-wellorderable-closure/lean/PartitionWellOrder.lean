import PartitionNormalGeneration
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Group.Action.Prod

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u v
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]

/-- The support of a well-order graph is the ordinary setwise stabilizer
of its carrier and its actual relation, not pointwise fixation assumed in advance. -/
def SupportedWO (θ : Cardinal.{u}) (S : Set X) : Prop :=
  ∃ P : Support α θ, ∃ R : Set (X×X), R⊆S×ˢS ∧
    IsWellOrder S (fun x y => (x.val,y.val)∈R) ∧
    ∀ g : Perm α, Preserves P.lab g → g • S=S ∧ g • R=R

def PointwiseSupported (θ : Cardinal.{u}) (S : Set X) : Prop :=
  ∃ P : Support α θ, ∀ g : Perm α, Preserves P.lab g → ∀ x∈S, g • x=x

theorem wellorder_rigid {Y : Type v} {r : Y→Y→Prop} (hr : IsWellOrder Y r)
    (e : Equiv.Perm Y) (he : ∀ x y, r (e x) (e y) ↔ r x y) : ∀ x, e x=x := by
  let _ := hr
  intro x
  induction x using hr.wf.induction with
  | h x ih =>
    rcases trichotomous_of r (e x) x with h|h|h
    · exact e.injective (ih _ h)
    · exact h
    · have h' : r (e.symm x) x := (he _ _).mp (by simpa using h)
      have h₁ := ih _ h'
      rw [Equiv.apply_symm_apply] at h₁
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact h₁

theorem pointwise_smul_eq {g : Perm α} {S : Set X} (h : ∀x∈S, g • x=x) : g • S=S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,ey⟩ := Set.mem_smul_set.mp hx
    rw [h y hy] at ey
    exact ey ▸ hy
  · intro hx
    exact Set.mem_smul_set.mpr ⟨x,hx,h x hx⟩

/-- Support characterization of internal well-orderability, with the
well-order supplied as an explicit relation and its rigidity verified. -/
theorem supportedWO_iff_pointwise (θ : Cardinal.{u}) (S : Set X) :
    SupportedWO (α:=α) θ S ↔ PointwiseSupported (α:=α) θ S := by
  constructor
  · rintro ⟨P,R,hRS,hWO,hInv⟩
    refine ⟨P,?_⟩
    intro g hg x hx
    have hs (g : Perm α) (hg : Preserves P.lab g) : ∀ a∈S, g•a∈S := by
      intro a ha
      rw [← (hInv g hg).1]
      exact Set.smul_mem_smul_set ha
    let e : Perm S := {
      toFun := fun a => ⟨g•a.val,hs g hg _ a.property⟩
      invFun := fun a => ⟨g⁻¹•a.val,hs g⁻¹ (preserves_inv hg) _ a.property⟩
      left_inv := fun a => Subtype.ext (inv_smul_smul g a.val)
      right_inv := fun a => Subtype.ext (smul_inv_smul g a.val) }
    have hR (a b : S) : (((e a).val,(e b).val)∈R) ↔ (a.val,b.val)∈R := by
      change (g•a.val,g•b.val)∈R ↔ (a.val,b.val)∈R
      constructor
      · intro h
        have hh : g⁻¹ • (g•a.val,g•b.val) ∈ g⁻¹ • R := Set.smul_mem_smul_set h
        rw [(hInv g⁻¹ (preserves_inv hg)).2] at hh
        simpa using hh
      · intro h
        have hh : g • (a.val,b.val) ∈ g • R := Set.smul_mem_smul_set h
        rw [(hInv g hg).2] at hh
        exact hh
    have hf := wellorder_rigid hWO e hR ⟨x,hx⟩
    exact congrArg Subtype.val hf
  · rintro ⟨P,hP⟩
    let R : Set (X×X) := {p | ∃ h1 : p.1∈S, ∃ h2 : p.2∈S, WellOrderingRel (⟨p.1,h1⟩ : S) ⟨p.2,h2⟩}
    have hRS : R⊆S×ˢS := by rintro p ⟨h1,h2,_⟩; exact ⟨h1,h2⟩
    have hr : (fun x y : S => (x.val,y.val)∈R) = WellOrderingRel := by
      funext x y
      apply propext
      exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨x.property,y.property,h⟩⟩
    refine ⟨P,R,hRS,by rw [hr]; infer_instance,?_⟩
    intro g hg
    refine ⟨pointwise_smul_eq (hP g hg),pointwise_smul_eq ?_⟩
    intro p hp
    have hpS := hRS hp
    exact Prod.ext (hP g hg _ hpS.1) (hP g hg _ hpS.2)

/-- If a support fixes a set setwise, every conjugate of any pointwise
fixer in that setwise stabilizer fixes every element of the set. -/
theorem conjugate_fixed {S : Set X} {t a : Perm α}
    (ha : a⁻¹ • S=S) (ht : ∀ x∈S, t • x=x) (x : X) (hx : x∈S) :
    (a*t*a⁻¹) • x=x := by
  have h : a⁻¹•x∈S := by rw [←ha]; exact Set.smul_mem_smul_set hx
  simp only [mul_smul,ht _ h,smul_inv_smul]

/-- The uniform support of the union, namely refineSingletons P, works
for all members of W independently of their individual support sizes. -/
theorem partition_pointwise_union (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (W : Set (Set X))
    (hW : PointwiseSupported (α:=α) θ W) (hEach : ∀ S∈W, PointwiseSupported (α:=α) θ S) :
    PointwiseSupported (α:=α) θ (⋃₀ W) := by
  obtain ⟨P,hP⟩ := hW
  refine ⟨refineSingletons P hθ,?_⟩
  intro g hg x hx
  obtain ⟨S,hSW,hxS⟩ := Set.mem_sUnion.mp hx
  obtain ⟨Q,hQ⟩ := hEach S hSW
  obtain ⟨t,ht,_,hgen⟩ := normal_four P Q hθ
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := hgen g hg
  have htc := hQ t ht
  have h₁ := conjugate_fixed (hP a⁻¹ (preserves_inv ha) S hSW) htc x hxS
  have h₂ := conjugate_fixed (hP b⁻¹ (preserves_inv hb) S hSW) htc x hxS
  have h₃ := conjugate_fixed (hP c⁻¹ (preserves_inv hc) S hSW) htc x hxS
  have h₄ := conjugate_fixed (hP d⁻¹ (preserves_inv hd) S hSW) htc x hxS
  rw [he]
  simp only [mul_smul, h₄,h₃,h₂,h₁]

/-- Exact union closure for supported well-order graphs in the partition
model, with arbitrary ambient atom cardinal and arbitrary infinite θ. -/
theorem wellorderable_closure (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (W : Set (Set X))
    (hW : SupportedWO (α:=α) θ W) (hEach : ∀ S∈W, SupportedWO (α:=α) θ S) :
    SupportedWO (α:=α) θ (⋃₀ W) := by
  apply (supportedWO_iff_pointwise _ _).mpr
  exact partition_pointwise_union θ hθ W ((supportedWO_iff_pointwise _ _).mp hW)
    (fun S hS => (supportedWO_iff_pointwise _ _).mp (hEach S hS))

/-- Venkataramani Q10.2: no restriction on the cardinality of the atoms.
Setting θ=ℵ₀ is exactly the countable partition support family. -/
theorem question10_2 (W : Set (Set X)) (hW : SupportedWO (α:=α) ℵ₀ W)
    (hEach : ∀ S∈W, SupportedWO (α:=α) ℵ₀ S) : SupportedWO (α:=α) ℵ₀ (⋃₀ W) :=
  wellorderable_closure ℵ₀ le_rfl W hW hEach

end Venkataramani

#print axioms Venkataramani.question10_2
