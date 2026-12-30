import KYSyntacticSuccessorSmallness
import KYSyntacticSeedMeasure

/-! The dense-candidate exponent in the paper's §2, computed inside an
arbitrary prepared model. Encode a function K → P(Q) by its actual
incidence set and the old injections Q → K and K×K → K. Both the
function collection and the injection graph are objects of the model. -/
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

def SubsetFunctionPool (K Q F : A) : Prop :=
  ∀ f, R f F ↔ FunctionCode R M f K (power R M Q)

theorem exists_subsetFunctionPool (K Q : A) :
    ∃ F, SubsetFunctionPool R M K Q F := by
  let P := power R M Q
  obtain ⟨F,hF⟩ := sepExists R M (power R M (product R M K P))
    ⟨2,arrowAt 0 1 2,![K,P],fun f => realize_arrowAt_any R M 0 1 2 (extend f ![K,P])⟩
  refine ⟨F,fun f => (hF f).trans ⟨And.right,?_⟩⟩
  intro hf
  refine ⟨(mem_power R M (product R M K P) f).2 ?_,hf⟩
  intro z hz
  obtain ⟨i,v,hi,hv,he⟩ := hf.entries z hz
  exact he.symm ▸ (pair_mem_product R M K P i v).2 ⟨hi,hv⟩

def IncidenceBit (F I J n : A) : Prop :=
  ∃ i v q k, Edge R M F i v ∧ R q v ∧
    ordEdge R M I q k ∧ ordEdge R M J (pair R M i k) n

private def incidenceBitF : Formula 4 :=
  .ex (.ex (.ex (.ex ((pairMemAt 5 3 2).and ((Formula.mem 1 2).and
    ((pairMemAt 6 1 0).and (.ex ((pairAt 0 4 1).and (pairMemAt 8 0 5)))))))))

private theorem realize_incidenceBitF (n F I J : A) :
    realize R incidenceBitF (extend n ![F,I,J]) ↔ IncidenceBit R M F I J n := by
  simp only [incidenceBitF,realize,IncidenceBit,Edge,ordEdge,
    realize_pairAt_any R M,realize_pairMemAt_any R M]
  constructor
  · rintro ⟨i,v,q,k,hF,hq,hI,p,hp,hJ⟩
    exact ⟨i,v,q,k,hF,hq,hI,hp ▸ hJ⟩
  · rintro ⟨i,v,q,k,hF,hq,hI,hJ⟩
    exact ⟨i,v,q,k,hF,hq,hI,_,rfl,hJ⟩

def IncidenceFootprint (K I J F X : A) : Prop :=
  ∀ n, R n X ↔ R n K ∧ IncidenceBit R M F I J n

theorem exists_incidence_footprint (K I J F : A) :
    ∃ X, IncidenceFootprint R M K I J F X :=
  sepExists R M K ⟨3,incidenceBitF,![F,I,J],fun n => realize_incidenceBitF R M n F I J⟩

private def footprintAt {m} (K I J F X : Fin m) : Formula m :=
  Axioms.all (Axioms.equiv (.mem 0 X.succ)
    ((Formula.mem 0 K.succ).and (relabel ![0,F.succ,I.succ,J.succ] incidenceBitF)))

private theorem realize_footprintAt {m} (K I J F X : Fin m) (ρ : Fin m → A) :
    realize R (footprintAt K I J F X) ρ ↔ IncidenceFootprint R M (ρ K) (ρ I) (ρ J) (ρ F) (ρ X) := by
  simp only [footprintAt,IncidenceFootprint,Axioms.realize_all,Axioms.realize_equiv,realize,realize_relabel]
  apply forall_congr'
  intro n
  have env : (extend n ρ ∘ ![0,F.succ,I.succ,J.succ])=extend n ![ρ F,ρ I,ρ J] := by
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) j
  rw [env,realize_incidenceBitF R M]
  rfl

private def mapFootprintF : Formula 4 :=
  .ex (.ex ((pairAt 2 1 0).and (footprintAt 3 4 5 1 0)))

private theorem realize_mapFootprintF (z K I J : A) :
    realize R mapFootprintF (extend z ![K,I,J]) ↔
      ∃ F X, z=pair R M F X ∧ IncidenceFootprint R M K I J F X := by
  simp only [mapFootprintF,realize,realize_pairAt_any R M,realize_footprintAt R M]
  rfl

theorem footprint_recovers_coded_row {K Q I J F G X i v w : A}
    (hI : CodedInjection R M Q K I) (hJ : CodedInjection R M (product R M K K) K J)
    (hG : FunctionCode R M G K (power R M Q))
    (hF' : IncidenceFootprint R M K I J F X) (hG' : IncidenceFootprint R M K I J G X)
    (hi : R i K) (hv : R v (power R M Q)) (heF : Edge R M F i v) (heG : Edge R M G i w) :
    sub R v w := by
  intro x hx
  have hxQ := (mem_power R M Q v).1 hv x hx
  obtain ⟨k,hk,eI⟩ := hI.total x hxQ
  obtain ⟨n,hn,eJ⟩ := hJ.total (pair R M i k) ((pair_mem_product R M K K i k).2 ⟨hi,hk⟩)
  have nX := (hF' n).2 ⟨hn,i,v,x,k,heF,hx,eI,eJ⟩
  obtain ⟨_,j,v',x',k',eG,hx',eI',eJ'⟩ := (hG' n).1 nX
  obtain ⟨eij,ekk'⟩ := pair_inj R M (hJ.one _ _ _ eJ eJ')
  subst j
  subst k'
  exact (hI.one x x' k eI eI').symm ▸ (hG.single i v' w eG heG) ▸ hx'

theorem footprint_recovers_graph {K Q I J F G X : A}
    (hI : CodedInjection R M Q K I) (hJ : CodedInjection R M (product R M K K) K J)
    (hF : FunctionCode R M F K (power R M Q)) (hG : FunctionCode R M G K (power R M Q))
    (hF' : IncidenceFootprint R M K I J F X) (hG' : IncidenceFootprint R M K I J G X) : F=G := by
  have incl {f g : A} (hf : FunctionCode R M f K (power R M Q))
      (hg : FunctionCode R M g K (power R M Q))
      (hf' : IncidenceFootprint R M K I J f X) (hg' : IncidenceFootprint R M K I J g X) :
      sub R f g := by
    intro z hz
    obtain ⟨i,v,hi,hv,he⟩ := hf.entries z hz
    have eF : Edge R M f i v := by
      change R (pair R M i v) f
      rw [← he]
      exact hz
    obtain ⟨w,hw,eG⟩ := hg.total i hi
    have sub₁ := footprint_recovers_coded_row R M hI hJ hg hf' hg' hi hv eF eG
    have sub₂ := footprint_recovers_coded_row R M hI hJ hf hg' hf' hi hw eG eF
    have evw := ext R M v w (fun x => ⟨sub₁ x,sub₂ x⟩)
    exact he.symm ▸ evw.symm ▸ eG
  exact ext R M F G (fun z => ⟨incl hF hG hF' hG' z,incl hG hF hG' hF' z⟩)

/-- Internal compression of the real representative pool into old P(K). -/
theorem coded_subsetFunction_upper_bound {K Q I J F : A} (pool : SubsetFunctionPool R M K Q F)
    (hI : CodedInjection R M Q K I) (hJ : CodedInjection R M (product R M K K) K J) :
    ∃ I', CodedInjection R M F (power R M K) I' := by
  obtain ⟨I',hI',hEnt⟩ := owned_graph_trace R M F (power R M K)
    (fun f x => IncidenceFootprint R M K I J f x)
    ⟨3,mapFootprintF,![K,I,J],fun z => realize_mapFootprintF R M z K I J⟩
  refine ⟨I',CodedInjection.of_trace R M hI' hEnt ?_ ?_ ?_⟩
  · intro f _
    obtain ⟨x,hx⟩ := exists_incidence_footprint R M K I J f
    exact ⟨x,(mem_power R M K x).2 (fun i hi => ((hx i).1 hi).1),hx⟩
  · intro f x y _ _ _ hx hy
    exact ext R M x y (fun n => (hx n).trans (hy n).symm)
  · intro f g x hf hg _ hi hj
    exact footprint_recovers_graph R M hI hJ ((pool f).1 hf) ((pool g).1 hg) hi hj

#print axioms exists_subsetFunctionPool
#print axioms footprint_recovers_graph
#print axioms coded_subsetFunction_upper_bound
end KaragilaYuan.SyntacticForcingModel.InternalZF
