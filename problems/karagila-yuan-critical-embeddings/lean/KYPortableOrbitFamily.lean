import KYPortableSelectorOrbitModel
import KYFiniteOrbitReplacement

set_option Elab.async false
set_option maxHeartbeats 1750000

/-! Assemble the exact admitted set of all translations into the
source hypothesis of the literal §5 negative conclusion. No orbit
graph or common tail bound is an input. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove

open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundNameAction
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem identity_moves_bounded (D Q Act g z : A) (hD : ChildClosed R M Q D)
    (hid : ∀ p, R p Q → CondMove R M Act g p p) :
    ∀ a, R a D → Moves R M Q Act g z a a := by
  apply inductionOn_def R M (child_setWF R M Q D)
    (show InternalZF.Def R (fun a => ¬ Moves R M Q Act g z a a) from
      ⟨4,.not (moveQueryAt 0 0 1 2 3 4),![Q,Act,g,z],fun a =>
        not_congr (realize_moveQuery R M 0 0 1 2 3 4 (extend a ![Q,Act,g,z]))⟩)
  intro a ha ih
  apply (moves_iff_steps R M Q Act g z a a).mpr
  constructor <;> intro p c hp hpc <;>
    exact ⟨p,c,hp,hpc,hid p hp,ih c (hD a ha c ⟨p,hp,hpc⟩) ⟨p,hp,hpc⟩⟩

theorem identity_moves (Q Act g z a : A) (hid : ∀ p, R p Q → CondMove R M Act g p p) :
    Moves R M Q Act g z a a := by
  obtain ⟨D,hD,ha,_⟩ := childCover_of_ZF R M Q a a
  exact identity_moves_bounded R M D Q Act g z hD hid a ha

variable (Q G I Inc Act Ω top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

/-- The output W-set is the orbit root's actual value; each tail
property is derived from the exact occurrence of a translated
selector. The identity condition action puts the base selectors in S. -/
theorem selectorOrbit_family {n : ℕ} (selector : Formula (n+2)) (ρ : Fin n → A)
    (system : OrbitAction R M Q G I Inc Act top)
    (one : A) (hOne : R one G) (hId : ∀ p, R p Q → CondMove R M Act one p p)
    (base : {i : A // R i Ω} → A₀)
    (hs : ∀ i (hi : R i Ω) a, realize R selector (extend a (extend i ρ)) ↔ a=(base ⟨i,hi⟩).val)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (a c κ ω : GenericModel B₀ F hF)
    (indices : {i : A // R i Ω} ≃ FiniteRowTransfer.Index (genericMem B₀ F hF) ω)
    (hBranch : ∀ i g (y : A₀), R g G → Moves R M Q Act g z₀ (base i).val y.val →
      FiniteRowTransfer.Functional (genericMem B₀ F hF) (classOf B₀ F hF y) ∧
      FiniteRowTransfer.Selector (genericMem B₀ F hF) a c (classOf B₀ F hF y) (indices i).val ∧
      ∃ b, genericMem B₀ F hF b κ ∧ FiniteRowTransfer.Tail (genericMem B₀ F hF)
        (classOf B₀ F hF (base i)) (classOf B₀ F hF y) a b) :
    ∃ S, FiniteRowTransfer.OrbitFamily (genericMem B₀ F hF) a c κ ω S
      (fun i => classOf B₀ F hF (base (indices.symm i))) := by
  have hBase (i : {i : A // R i Ω}) : ClosedHS R M (base i).val Q G I Inc Act z₀ :=
    (realize_admittedHSAt_any R M 0 1 5 6 7 8 9 (extend (base i).val d)).mp (base i).property
  obtain ⟨S,hS⟩ := exists_selector_orbit_value R M Q G I Inc Act Ω top selector ρ system
    (fun i => (base i).val) hBase hs F hF meet
  refine ⟨S,⟨?_ ,?_⟩⟩
  · intro i
    let j := indices.symm i
    exact (hS (classOf B₀ F hF (base j))).mpr
      ⟨j,one,base j,hOne,identity_moves R M Q Act one z₀ (base j).val hId,rfl⟩
  · intro u hu
    obtain ⟨i,g,y,hg,hm,he⟩ := (hS u).mp hu
    refine ⟨indices i,?_⟩
    rw [he]
    simpa only [Equiv.symm_apply_apply] using hBranch i g y hg hm

#print axioms selectorOrbit_family
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableMove
