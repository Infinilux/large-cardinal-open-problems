import FiniteLocalLemma
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.Discrete

/-! Fair independent bits on an arbitrary coordinate set, with
finite cylinder support. The measure is Mathlib's actual product measure. -/
namespace InfiniteGroupRamsey
open Set Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

def coin : Measure Bool := bernoulliMeasure true false ⟨1/2,by constructor <;> norm_num⟩
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def bits (V : Type*) : Measure (V→Bool) := Measure.infinitePi (fun _ : V => coin)
instance (V : Type*) : IsProbabilityMeasure (bits V) := by unfold bits; infer_instance

lemma coin_singleton_real (b : Bool) : coin.real {b}=1/2 := by
  cases b <;> simp [coin]; norm_num

lemma coordinate_indep (V : Type*) :
    iIndepFun (fun i : V => fun z : V→Bool => z i) (bits V) :=
  iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)

def Supported {V : Type*} (F : Finset V) (E : Set (V→Bool)) : Prop :=
  ∀ z z', (∀ i∈F,z i=z' i) → (z∈E ↔ z'∈E)

lemma Supported.mono {V : Type*} {F H : Finset V} {E : Set (V→Bool)}
    (h : Supported F E) (hF : F⊆H) : Supported H E :=
  fun z z' he => h z z' (fun i hi => he i (hF hi))

lemma Supported.compl {V : Type*} {F : Finset V} {E : Set (V→Bool)}
    (h : Supported F E) : Supported F Eᶜ := fun z z' he => not_congr (h z z' he)

lemma Supported.good {V I : Type*} [DecidableEq V]
    {F : I→Finset V} {A : I→Set (V→Bool)} (h : ∀ i, Supported (F i) (A i))
    (S : Finset I) : Supported (S.biUnion F) (good A S) := by
  intro z z' he
  constructor
  · intro hz i hi
    exact ((h i z z' (fun j hj => he j (Finset.mem_biUnion.2 ⟨i,hi,hj⟩))).not).1 (hz i hi)
  · intro hz i hi
    exact ((h i z z' (fun j hj => he j (Finset.mem_biUnion.2 ⟨i,hi,hj⟩))).not).2 (hz i hi)

lemma Supported.cylinder {V : Type*} {F : Finset V} {E : Set (V→Bool)}
    (h : Supported F E) :
    E= (fun z : V→Bool => fun i : F => z i.val) ⁻¹'
      ((fun z : V→Bool => fun i : F => z i.val) '' E) := by
  ext z
  constructor
  · exact fun hz => ⟨z,hz,rfl⟩
  · rintro ⟨w,hw,he⟩
    exact (h w z (fun i hi => congrFun he ⟨i,hi⟩)).1 hw

lemma supported_measurable {V : Type*} {F : Finset V} {E : Set (V→Bool)}
    (h : Supported F E) : MeasurableSet E := by
  rw [h.cylinder]
  exact (Set.toFinite _).measurableSet.preimage (by fun_prop)

lemma supported_independent {V : Type*} {F H : Finset V} {E K : Set (V→Bool)}
    (hE : Supported F E) (hK : Supported H K) (hdis : Disjoint F H) :
    (bits V).real (E∩K)=(bits V).real E*(bits V).real K := by
  classical
  have h := (coordinate_indep V).indepFun_finset F H hdis (fun _ => measurable_pi_apply _)
  have hh := (indepFun_iff_indepSet_preimage (by fun_prop) (by fun_prop)).1 h
    ((fun z : V→Bool => fun i : F => z i.val) '' E)
    ((fun z : V→Bool => fun i : H => z i.val) '' K)
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rw [← hE.cylinder,← hK.cylinder] at hh
  have he := (indepSet_iff_measure_inter_eq_mul (supported_measurable hE) (supported_measurable hK) _).1 hh
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

def edgeSuccess {V : Type*} (u v : V) : Set (V→Bool) := {z | z u=true ∧ z v=false}
def edgeFailure {V : Type*} (u v : V) : Set (V→Bool) := (edgeSuccess u v)ᶜ

lemma edge_supported {V : Type*} [DecidableEq V] (u v : V) :
    Supported {u,v} (edgeSuccess u v) := by
  intro z w he
  simp only [edgeSuccess,Set.mem_ofPred_eq]
  rw [he u (by simp),he v (by simp)]

lemma edge_success_probability {V : Type*} {u v : V} (hne : u≠v) :
    (bits V).real (edgeSuccess u v)=1/4 := by
  have hmap := Measure.infinitePi_map_eval_prod (P:=fun _ : V => coin) hne
  have hset : MeasurableSet (({true}:Set Bool) ×ˢ ({false}:Set Bool)) := by
    exact (measurableSet_singleton true).prod (measurableSet_singleton false)
  have hh := congrArg (fun μ : Measure (Bool×Bool) => μ ({true}×ˢ{false})) hmap
  rw [Measure.map_apply (by fun_prop) hset,Measure.prod_prod] at hh
  change bits V (edgeSuccess u v) = coin {true} * coin {false} at hh
  change ENNReal.toReal (bits V (edgeSuccess u v))=_
  rw [hh,ENNReal.toReal_mul]
  change coin.real {true} * coin.real {false} = _
  rw [coin_singleton_real,coin_singleton_real]
  norm_num

lemma edge_failure_probability {V : Type*} {u v : V} (hne : u≠v) :
    (bits V).real (edgeFailure u v)=3/4 := by
  classical
  rw [edgeFailure,measureReal_compl (supported_measurable (edge_supported u v)),
    probReal_univ,edge_success_probability hne]
  norm_num

#print axioms coordinate_indep
#print axioms supported_independent
#print axioms edge_failure_probability
end
end InfiniteGroupRamsey
