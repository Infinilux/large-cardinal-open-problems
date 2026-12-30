import KYPortableTailDenseCompression

/-! Internal local-GCH enumeration of the high-tail representative pool. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundOrbit (relabel realize_relabel)
open KYGroundModel.CriticalSentenceParts (arrowAt)
open InternalSeed (FunctionCode Edge realize_arrowAt_any)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1300000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

/-- A literal, old surjection: extra inputs of the old GCH enumeration
are sent to a fixed member. No external choice of representatives. -/
structure ModelCodedSurjection (d b F : A) : Prop extends FunctionCode R M F d b where
  onto : ∀ y, R y b → ∃ x, R x d ∧ Edge R M F x y

private def paddedInverseF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and (.ex ((pairMemAt 4 2 0).and
    (Axioms.disj (pairMemAt 5 1 0) ((Formula.eq 1 6).and
      (.not (.ex (pairMemAt 6 0 1)))))))))

/-- Reverse an old injection using old Separation, and compose with a
given old bijection to its codomain, padding outside the image. -/
theorem coded_surjection_from_injection {d b a F G z : A}
    (hF : CodedInjection R M b a F) (hG : CodedBijection R M d a G) (hz : R z b) :
    ∃ E, ModelCodedSurjection R M d b E := by
  let P x y := ∃ t, Edge R M G x t ∧ (Edge R M F y t ∨
    (y = z ∧ ¬ ∃ v, Edge R M F v t))
  have hP : Def R (fun p => ∃ x y, p = pair R M x y ∧ P x y) := by
    refine ⟨3,paddedInverseF,![G,F,z],?_⟩
    intro p
    simp only [paddedInverseF,P,realize,Edge,Axioms.realize_disj,realize_pairAt_any R M,realize_pairMemAt_any R M]
    rfl
  obtain ⟨E,hE,hEnt⟩ := owned_graph_trace R M d b P hP
  refine ⟨E,⟨⟨?_,hEnt,?_⟩,?_⟩⟩
  · intro x hx
    obtain ⟨t,_,ht⟩ := hG.total x hx
    by_cases he : ∃ v, Edge R M F v t
    · obtain ⟨y,hy⟩ := he
      obtain ⟨hyb,_⟩ := CodedInjection.read R M hF hy
      exact ⟨y,hyb,(hE _ _).2 ⟨hx,hyb,t,ht,Or.inl hy⟩⟩
    · exact ⟨z,hz,(hE _ _).2 ⟨hx,hz,t,ht,Or.inr ⟨rfl,he⟩⟩⟩
  · intro x y y' e e'
    obtain ⟨_,_,t,ht,hyt⟩ := (hE _ _).1 e
    obtain ⟨_,_,t',ht',hy't⟩ := (hE _ _).1 e'
    have et := hG.single _ _ _ ht ht'
    subst t'
    rcases hyt with hy | ⟨rfl,hn⟩ <;> rcases hy't with hy' | ⟨rfl,hn'⟩
    · exact hF.one _ _ _ hy hy'
    · exact (hn' ⟨_,hy⟩).elim
    · exact (hn ⟨_,hy'⟩).elim
    · rfl
  · intro y hy
    obtain ⟨t,ht,e⟩ := hF.total y hy
    obtain ⟨x,hx,ex⟩ := hG.onto t ht
    exact ⟨x,hx,(hE _ _).2 ⟨hx,hy,t,ex,Or.inl e⟩⟩

theorem exists_empty_valued_functionPool_member {K Q F : A}
    (pool : SubsetFunctionPool R M K Q F) : ∃ f, R f F := by
  let z := InternalOmega.zero R M
  have hz : R z (power R M Q) := (mem_power R M Q z).2
    (fun x hx => (InternalOmega.not_mem_zero R M x hx).elim)
  let φ : Formula 2 := .ex (pairAt 1 0 2)
  have hφ : Def R (fun p => ∃ x y, p = pair R M x y ∧ y = z) := by
    refine ⟨1,φ,![z],?_⟩
    intro p
    simp only [φ,realize,realize_pairAt_any R M]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,z,hx,rfl⟩,fun ⟨x,y,hx,hy⟩ => ⟨x,hy ▸ hx⟩⟩
  obtain ⟨E,hE,hEnt⟩ := owned_graph_trace R M K (power R M Q) (fun _ y => y=z) hφ
  refine ⟨E,(pool E).2 ⟨?_,hEnt,?_⟩⟩
  · intro x hx
    exact ⟨z,hz,(hE _ _).2 ⟨hx,hz,rfl⟩⟩
  · intro x y y' hy hy'
    exact ((hE _ _).1 hy).2.2.trans (((hE _ _).1 hy').2.2.symm)

/-- The old local GCH graph already enumerates the *entire* internal
function pool, not just ambiently one chosen representative per dense
set. Passing from functions to target dense sets is separate. -/
theorem coded_subsetFunction_enumeration_of_GCH {K Q Θ I J G : A}
    (hI : CodedInjection R M Q K I) (hJ : CodedInjection R M (product R M K K) K J)
    (hG : CodedBijection R M Θ (power R M K) G) :
    ∃ F E, SubsetFunctionPool R M K Q F ∧ ModelCodedSurjection R M Θ F E := by
  obtain ⟨F,hF⟩ := exists_subsetFunctionPool R M K Q
  obtain ⟨F',hF'⟩ := coded_subsetFunction_upper_bound R M hF hI hJ
  obtain ⟨z,hz⟩ := exists_empty_valued_functionPool_member R M hF
  obtain ⟨E,hE⟩ := coded_surjection_from_injection R M hF' hG hz
  exact ⟨F,E,hF,hE⟩

#print axioms coded_surjection_from_injection
#print axioms coded_subsetFunction_enumeration_of_GCH

end KaragilaYuan.SyntacticForcingModel.InternalZF
