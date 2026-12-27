import KY.Layers
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A total graph in the model which satisfies the formula on a large set. -/
def ModChoice (κ : M.Domain) (D : M.Domain → Prop) : Prop :=
  ∀ {n} (φ : BinarySchema n) (ρ : Env M n),
    (∀ x, M.mem x κ → ∃ y, φ.denote ρ x y) →
    ∃ A Y f, D A ∧ M.IsSetFunctionFromTo I f κ Y ∧
      ∀ x y, M.mem x A → Rd_entry_d x y f → φ.denote ρ x y

theorem modChoice {ω κ U : M.Domain} (ul : FilterZF.Maximal_d (ℳ := M) κ U)
    (cc : ClosedAt ω κ U) (lay : Layers ω) : ModChoice Z κ (fun A => M.mem A U) := by
  intro n φ ρ total
  obtain ⟨Y,hy⟩ := ZF.collection_exists_d Z φ ρ κ total
  obtainₛ P, hp := ⟪{κ, Y}⟫
  obtainₛ W, hw := ⟪⋃P⟫
  have left x (hx : M.mem x κ) := (hw x).mpr ⟨κ,(hp κ).mpr (Or.inl rfl),hx⟩
  have right y (h : M.mem y Y) := (hw y).mpr ⟨Y,(hp Y).mpr (Or.inr rfl),h⟩
  obtain ⟨R,_,hr⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ W
  obtain ⟨A,g,ha,hg,spec⟩ := pick Z ul cc lay R Y (by
    intro x hx
    obtain ⟨y,h,ok⟩ := hy x hx
    exact ⟨y,h,(hr x y).mpr ⟨left x hx,right y h,ok⟩⟩)
  obtain ⟨a,h⟩ := ul.2.1 A ha
  obtain ⟨o,ho,_⟩ := hg.2.1 a h
  obtainₛ (point) f, hf, gr := ⟪x ∈ κ ↦ y ∈ Y |
    Rd_entry_d(x,y,g) ∨ (x ∉ A ∧ y = o)⟫ using I
  case value =>
    intro x _
    by_cases hx : M.mem x A
    · obtain ⟨y,hY,xy⟩ := hg.2.1 x hx
      refine ⟨y,hY,.inl xy,fun z hz => ?_⟩
      exact hz.elim (fun xz => hg.2.2 x hx y hY z (hg.bound_l xz).2 xy xz)
        (fun h => (h.1 hx).elim)
    · exact ⟨o,ho,.inr ⟨hx,rfl⟩,fun z hz => hz.elim (fun h => (hx (hg.bound_l h).1).elim)
        (fun h => h.2.symm)⟩
  refine ⟨A,Y,f,ha,hf,fun x y hx hxy => ?_⟩
  have xy := ((gr x y).mp hxy).2.resolve_right (fun h => h.1 hx)
  exact ((hr x y).mp (spec x y xy)).2.2
end KY
