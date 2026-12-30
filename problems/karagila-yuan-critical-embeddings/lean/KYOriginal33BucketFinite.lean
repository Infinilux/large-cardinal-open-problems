import KYOriginal33OrdinalBucket

namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos KYGroundModel ZFSyntax
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- A covered support bucket is actually finite unless it has an
internally owned ω-injection. No ordinary ambient extension is needed. -/
theorem ordinal_bucket_finite_of_no_omega {D F B : A}
    (hD : CodedOrdinal R D)
    (single : ∀ i x y, ordEdge R M F i x → ordEdge R M F i y → x=y)
    (onto : ∀ x, R x B → ∃ i, R i D ∧ ordEdge R M F i x)
    (noω : ¬∃ f, CodedInjection R M (InternalOmega.omega R M) B f) :
    ∃ n, R n (InternalOmega.omega R M) ∧ ∃ g, CodedBijection R M n B g := by
  obtain ⟨n,g,hn,_,hg⟩ := ordinal_bijection_of_partial_cover R M hD single onto
  by_cases hf : R n (InternalOmega.omega R M)
  · exact ⟨n,hf,g,hg⟩
  have subω : sub R (InternalOmega.omega R M) n :=
    CodedOrdinal.sub_of_not_mem R M (NativeTarski.coded_omega R M) hn hf
  obtain ⟨f,hf'⟩ := coded_inclusion R M subω
  exact (noω (coded_compose R M hf' hg.toCodedInjection)).elim

#print axioms ordinal_bucket_finite_of_no_omega
end KaragilaYuan.SyntacticForcingModel.InternalZF
