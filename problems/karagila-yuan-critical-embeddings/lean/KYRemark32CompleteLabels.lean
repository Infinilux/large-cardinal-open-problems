import KYRemark32OrdinalPack
import KYRemark32LabelAssembly
import KYRemark32LabelUnion

/-! The actual short row-key support base is λ-complete, with no
ordinal packing hypothesis. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax
open InternalAtomic.Remark32 (CommonSupportOfLength ordinal_product_pack_below)
open KYGroundModel.PortableMeasure (NamedChoice)
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem short_ordinal_packing {lam : A} (hlam : CodedOrdinal R lam)
    (hω : sub R (InternalOmega.omega R M) lam) : ShortOrdinalPacking R M lam := by
  intro a b ha hb
  obtain ⟨ξ,hξ,F,hF⟩ := ordinal_product_pack_below R M hlam hω ha hb
  exact ⟨ξ,F,hξ,hF⟩

theorem actual_short_label_completeness {B I G Inc lam : A}
    (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hω : sub R (InternalOmega.omega R M) lam)
    (hI : ∀ m, R m I ↔ ShortRowKeys R M B lam m)
    (inc : OriginalIncidence R M I G Inc) :
    ∀ μ, R μ lam → CommonSupportOfLength R M μ G I Inc :=
  fun _ hμ => common_support_of_short_labels R M AC reg hμ
    (short_ordinal_packing R M reg.1.1 hω) hI inc

theorem exists_complete_short_label_base (B G lam : A)
    (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hω : sub R (InternalOmega.omega R M) lam) :
    ∃ I Inc, (∀ m, R m I ↔ ShortRowKeys R M B lam m) ∧
      OriginalIncidence R M I G Inc ∧
      ∀ μ, R μ lam → CommonSupportOfLength R M μ G I Inc := by
  obtain ⟨I,hI⟩ := exists_short_label_pool R M B lam
  obtain ⟨Inc,hInc⟩ := exists_original_incidence R M I G
  exact ⟨I,Inc,hI,hInc,actual_short_label_completeness R M AC reg hω hI hInc⟩

local notation "z" => InternalOmega.zero R M
local notation "ω" => InternalOmega.omega R M

theorem OriginalAction.exists_actual_complete_short_support_tables {D Cuts lam : A}
    (X : OriginalAction R M D Cuts) (AC : NamedChoice R M) (reg : LiteralRegular R M lam)
    (hω : R ω lam)
    (merge : PortableCohen.CompatibleMerge R M X.Q) :
    ∃ B I Inc, RowKeyPool R M D B ∧
      (∀ e, R e I ↔ ShortRowKeys R M B lam e) ∧ OriginalIncidence R M I X.G Inc ∧
      R z I ∧ (∀ a ξ, R a D → R ξ a → R (single R M (pair R M a ξ)) I) ∧
      PortableCohen.LiteralGroupLaws R M X.Q X.G I Inc X.Act ∧
      PortableSlice.MeetSupports R M X.G I Inc ∧
      ∀ μ, R μ lam → CommonSupportOfLength R M μ X.G I Inc :=
  X.exists_short_support_tables R M AC reg hω
    (short_ordinal_packing R M reg.1.1 (fun x hx => reg.1.1.1 x _ hx hω)) merge

#print axioms OriginalAction.exists_actual_complete_short_support_tables
#print axioms exists_complete_short_label_base
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
