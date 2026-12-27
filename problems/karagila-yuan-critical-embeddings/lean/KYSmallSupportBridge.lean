import KYPriorEastonRowAction
import KYGroundGenericity
import Mathlib.Algebra.Group.Shrink

set_option maxHeartbeats 850000
set_option Elab.async false

/-! A small reindexing of an actual native row group, preserving
precisely the same action on conditions and names, the same support
chain, and the same evaluated symmetric model. -/
namespace KYGroundModel.SmallSupportBridge

open KYForcingNames GroundDischarge GroundHS GroundNameAction GroundForcing
open PriorEastonConditions PriorEastonForcingCodes PriorEastonRowAction
open scoped Classical
noncomputable section
universe u v q
variable {P : Type u} {G : Type v} [Group G] [MulAction G P] [Small.{u} G]

scoped instance shrinkMulAction : MulAction (Shrink.{u} G) P where
  smul g p := Shrink.mulEquiv g • p
  one_smul p := by change Shrink.mulEquiv (1 : Shrink.{u} G) • p=p; rw [map_one,one_smul]
  mul_smul g h p := by
    change Shrink.mulEquiv (g*h) • p=Shrink.mulEquiv g • (Shrink.mulEquiv h • p)
    rw [map_mul,mul_smul]

@[simp] theorem shrink_smul (g : Shrink.{u} G) (p : P) : g • p=Shrink.mulEquiv g • p := rfl

@[simp] theorem shrink_smul_name (g : Shrink.{u} G) (x : Name P) : g • x=Shrink.mulEquiv g • x := rfl

def smallH (H : ℕ → Subgroup G) (n : ℕ) : Subgroup (Shrink.{u} G) :=
  (H n).comap (Shrink.mulEquiv : Shrink.{u} G ≃* G).toMonoidHom

theorem smallH_mem (H : ℕ → Subgroup G) (m : ℕ) (g : Shrink.{u} G) :
    g∈smallH H m ↔ Shrink.mulEquiv g∈H m := Iff.rfl

theorem smallH_antitone (H : ℕ → Subgroup G) (hH : Antitone H) : Antitone (smallH H) :=
  fun _ _ h _ hg => hH h hg

theorem smallH_normal (H : ℕ → Subgroup G) (hH : ∀ n, (H n).Normal) :
    ∀ n, (smallH H n).Normal := fun n => (hH n).comap _

theorem symmetric_iff_small (H : ℕ → Subgroup G) (x : Name P) :
    Name.Symmetric (Generated (smallH H)) x ↔ Name.Symmetric (Generated H) x := by
  rw [symmetric_iff,symmetric_iff]
  apply exists_congr
  intro m
  constructor
  · intro h g hg
    let g' : Shrink.{u} G := (Shrink.mulEquiv : Shrink.{u} G ≃* G).symm g
    have he : (Shrink.mulEquiv : Shrink.{u} G ≃* G) g'=g := MulEquiv.apply_symm_apply _ _
    have hmem : g'∈smallH H m := (smallH_mem H m g').mpr (he.symm ▸ hg)
    have he' := h g' hmem
    rwa [shrink_smul_name,he] at he'
  · intro h g hg
    exact h _ ((smallH_mem H m g).mp hg)

theorem hs_iff_small (H : ℕ → Subgroup G) (x : Name P) :
    Name.HS (Generated (smallH H)) x ↔ Name.HS (Generated H) x := by
  induction x using Name.child_wf.induction with
  | h x ih =>
    rw [Name.hs_iff,Name.hs_iff,symmetric_iff_small]
    exact Iff.rfl.and
      ⟨fun h y hy => (ih y hy).mp (h y hy),fun h y hy => (ih y hy).mpr (h y hy)⟩

theorem inW_iff_small (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P) (x : ZFSet.{u}) :
    InW V (Generated (smallH H)) F x ↔ InW V (Generated H) F x := by
  exact ⟨fun ⟨n,hn,hhs,hy⟩ => ⟨n,hn,(hs_iff_small H n).mp hhs,hy⟩,
    fun ⟨n,hn,hhs,hy⟩ => ⟨n,hn,(hs_iff_small H n).mpr hhs,hy⟩⟩

theorem admittedHS_eq_small (V : GroundArena P) (H : ℕ → Subgroup G) :
    admittedHS V (Generated (smallH H))=admittedHS V (Generated H) := by
  ext x
  exact Iff.rfl.and (hs_iff_small H x)

def smallContext [Preorder P] {C : CodedGround P} {enc : P → ZFSet.{u}}
    (H : ℕ → Subgroup G) (D : Context C enc H) :
    Context C enc (smallH H) where
  poset := D.poset
  supports :=
    { groupCode := fun g => D.supports.groupCode (Shrink.mulEquiv g)
      indexCode := D.supports.indexCode
      groups := D.supports.groups
      indices := D.supports.indices
      incidence := D.supports.incidence
      group_mem := fun g => D.supports.group_mem (Shrink.mulEquiv g)
      group_exact := fun c hc => by
        obtain ⟨g,hg⟩ := D.supports.group_exact c hc
        exact ⟨Shrink.mulEquiv.symm g,by rwa [MulEquiv.apply_symm_apply]⟩
      index_mem := D.supports.index_mem
      index_exact := D.supports.index_exact
      incidence_correct := fun n g => D.supports.incidence_correct n (Shrink.mulEquiv g) }
  actions :=
    { conditions := D.actions.conditions
      actions := D.actions.actions
      complete := D.actions.complete
      exactCode := D.actions.exactCode
      actionCorrect := fun g => D.actions.actionCorrect (Shrink.mulEquiv g) }
  conditions_agree := D.conditions_agree

theorem smallContext_group_inj [Preorder P] {C : CodedGround P} {enc : P → ZFSet.{u}}
    (H : ℕ → Subgroup G) (D : Context C enc H) (hD : Function.Injective D.supports.groupCode) :
    Function.Injective (smallContext H D).supports.groupCode :=
  hD.comp (Shrink.mulEquiv : Shrink.{u} G ≃* G).injective

#print axioms inW_iff_small
#print axioms smallContext

end
end KYGroundModel.SmallSupportBridge
