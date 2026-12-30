import KYSyntacticActualSourceNormalSupport
import KYPortableBucketSequence

/-! The actual source fills the actions of the literal §3 buckets. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalZF PortableMove
open KYGroundModel ZFSyntax

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)

theorem ActualSource.bucketActions :
    PortableBucket.BucketActions R M S.Q S.G (InternalOmega.omega R M) S.Inc S.Act
      (InternalOmega.zero R M) (InternalOmega.omega R M) where
  groupLaws := ActualSource.literalGroup R M S
  normal := by
    intro g hg n hn h hh hnh
    obtain ⟨f,k,hf,_,hfn,hfg,hgh⟩ := ActualSource.same_index_conjugates R M S hg n hn h hh hnh
    exact ⟨f,k,hf,hfn,hfg,hgh⟩
  index_exact := rfl
  topCondition := (ActualSource.orbitAction R M S).topCondition
  topLargest := (ActualSource.orbitAction R M S).topLargest
  topFixed := (ActualSource.orbitAction R M S).topFixed
  nonempty := (ActualSource.orbitAction R M S).supportsNonempty
  meet := incidence_meet R M S.supports S.geometry.omegaOrdinal

#print axioms ActualSource.bucketActions

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
