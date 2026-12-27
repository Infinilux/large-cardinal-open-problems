import KY.Amenable
import KY.Construction
import KY.LiftGeneric
import YesMetaZFC.Model.SetTheory.Embedding.Reflect
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)

/-! No decoding of nonstandard formulas into external Lean syntax.
The elementary target is presented by a membership-full injection
into the source. Amenability is needed later, not to fix syntax. -/
structure RealLift (Z : M.Models ZF) (W : N.Models ZF) where
  j : M.Domain → N.Domain
  elem : Pe_d j
  i : N.Domain → M.Domain
  inj : Function.Injective i
  full : ∀ a y, M.mem y (i a) ↔ ∃ x, N.mem x a ∧ i x = y

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
include Z in
theorem graphEq {A B C f g : M.Domain} (f₁ : M.IsSetFunctionFromTo I f A B)
    (g₁ : M.IsSetFunctionFromTo I g A C)
    (incl : ∀ a b, Rd_entry_d a b f → Rd_entry_d a b g) : f = g := by
  have rev (a b) (h : Rd_entry_d a b g) : Rd_entry_d a b f := by
    obtain ⟨x,_,hx⟩ := f₁.2.2 a (g₁.input_mem_of_pairMember h)
    exact (g₁.1.2 _ _ _ (incl a x hx) h) ▸ hx
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro hp
    obtain ⟨a,b,pair⟩ := f₁.1.1 p hp
    obtain ⟨q,hq,h⟩ := incl a b ⟨p,pair,hp⟩
    exact I.unique hq pair ▸ h
  · intro hp
    obtain ⟨a,b,pair⟩ := g₁.1.1 p hp
    obtain ⟨q,hq,h⟩ := rev a b ⟨p,pair,hp⟩
    exact I.unique hq pair ▸ h

namespace RealLift
variable {Z W} (L : RealLift Z W)
def π (x : M.Domain) := L.i (L.j x)

theorem bounded : BoundedMap (M := M) L.π := by
  intro n φ fc d ρ
  exact (L.elem φ fc ρ).trans (delta0_image_l L.i L.inj L.full d (image_env_l L.j ρ))

theorem edge {x y f : M.Domain} (h : Rd_entry_d x y f) :
    Rd_entry_d (L.π x) (L.π y) (L.π f) :=
  (image_entry_iff_l L.i L.inj L.full (KP.exists_pair (ZF.modelsKP W)) Z.1 _ _ _).mp
    ((em_entry_l Z.1 W.1 L.j L.elem _ _ _).mp h)

theorem fn {f A B : M.Domain} (h : M.IsSetFunctionFromTo I f A B) :
    M.IsSetFunctionFromTo I (L.π f) (L.π A) (L.π B) := by
  let ρ : Env M 3 := ⟨fun i => [f,B,A].get i,fun _ => f⟩
  have tr := L.bounded (fn0_m (.bound 2) (.bound 1) .newest)
    (by simp -implicitDefEqProofs) (fn0_delta_l ..) ρ
  simp only [fn0_sat_l Z.1] at tr
  exact fn0_function_l (ZF.modelsKP Z) (tr.mp (fn0_of_function_l (ZF.modelsKP Z) h))

theorem pairFix {p a b : M.Domain} (h : KPair_d M p a b)
    (ha : L.π a = a) (hb : L.π b = b) : L.π p = p := by
  let ρ : Env M 3 := ⟨fun i => [b,a,p].get i,fun _ => p⟩
  have tr := L.bounded (kpair0_m (.bound 2) (.bound 1) .newest)
    (by simp -implicitDefEqProofs) (kpair0_delta_l ..) ρ
  simp only [kpair0_sat_l Z.1] at tr
  have moved : KPair_d M (L.π p) (L.π a) (L.π b) := tr.mp h
  rw [ha,hb] at moved
  exact kpair_unique_l M Z.1 moved h

variable {ω : M.Domain} (hw : M.IsOmega ω) (fixed : ∀ n, M.mem n ω → L.π n = n)
include hw fixed
theorem codeFix {a n F r : M.Domain} (form : Sformula_d I ω a n F r) :
    L.π a = a := by
  obtain ⟨pair,prog,hr⟩ := form
  have sub := hw.transitive (ZF.modelsKP Z) n prog.1
  obtainₛ P, prod := ⟪ω ×ₖ ω⟫
  obtainₛ Q, letters := ⟪ω ×ₖ P⟫
  have hf := sfm_letter_function_l (ZF.modelsKP Z) hw prog prod letters
  have tgt := L.fn hf
  rw [fixed n prog.1] at tgt
  have eq : F = L.π F := by
    apply graphEq Z hf tgt
    intro i t hit
    obtain ⟨x,hx,y,hy,hp⟩ := (letters t).mp (hf.output_mem_of_pairMember hit)
    obtain ⟨v,hv,w,hw',yp⟩ := (prod y).mp hy
    have ty := L.pairFix hp (fixed x hx) (L.pairFix yp (fixed v hv) (fixed w hw'))
    have old := L.edge hit
    rw [fixed i (sub i (hf.input_mem_of_pairMember hit)),ty] at old
    exact old
  exact L.pairFix pair eq.symm (fixed r (sub _ hr))
end RealLift
end KY
