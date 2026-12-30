import GenericRequirements
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

def finiteSums {ι : Type*} (x : ι → K) : Set K :=
  range (fun F : Finset ι => ∑ j∈F, x j)

theorem finiteSums_countable {ι : Type*} [Countable ι] (x : ι → K) :
    (finiteSums x).Countable := countable_range _

theorem finiteSums_singleton {ι : Type*} (x : ι→K) (i : ι) : x i ∈ finiteSums x :=
  ⟨{i},by simp⟩

theorem dense_compl_point (p : K) : Dense ({p}ᶜ : Set K) := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  by_cases h : x=p
  · obtain ⟨W,⟨z,m,rfl⟩,hxW,hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bit)).exists_subset_of_mem_open hx hU
    let y := Function.update x m (x m+1)
    refine ⟨y,hsub (PiNat.mem_cylinder_iff.mpr ?_),?_⟩
    · intro j hj
      exact (Function.update_of_ne (ne_of_lt hj) _ _).trans (PiNat.mem_cylinder_iff.mp hxW j hj)
    · intro hy
      have hy' : y=x := hy.trans h.symm
      have he := congrFun hy' m
      simp [y] at he
  · exact ⟨x,hx,h⟩

theorem countable_compl_residual {S : Set K} (hS : S.Countable) : Sᶜ ∈ residual K := by
  have : Countable S := hS
  have hr : (⋂ p : S, ({p.val}ᶜ : Set K)) ∈ residual K := by
    rw [countable_iInter_mem]
    intro p
    exact residual_of_dense_open isOpen_compl_singleton (dense_compl_point _)
  apply mem_of_superset hr
  intro x hx h
  exact (mem_iInter.mp hx ⟨x,h⟩) rfl

def badPoints {ι : Type*} (p : ι → K) (B : Set K) : Set K :=
  finiteSums p ∪ (fun z : finiteSums p × B => z.1.val+z.2.val) '' univ

theorem badPoints_countable {ι : Type*} [Countable ι] (p : ι → K) {B : Set K} (hB : B.Countable) :
    (badPoints p B).Countable := by
  have : Countable (finiteSums p) := finiteSums_countable p
  have : Countable B := hB
  exact (finiteSums_countable p).union ((Set.to_countable _).image _)

abbrev CylinderCode := Σ m : ℕ, Fin m → Bit

instance : Nonempty CylinderCode := ⟨⟨0,fun i => i.elim0⟩⟩

def CylinderCode.center (c : CylinderCode) : K :=
  fun k => if h : k<c.1 then c.2 ⟨k,h⟩ else 0

def CylinderCode.openSet (c : CylinderCode) : Set K :=
  PiNat.cylinder c.center c.1

theorem CylinderCode.isOpen (c : CylinderCode) : IsOpen c.openSet :=
  PiNat.isOpen_cylinder _ _ _

theorem CylinderCode.nonempty (c : CylinderCode) : c.openSet.Nonempty :=
  ⟨_,PiNat.self_mem_cylinder _ _⟩

theorem exists_cylinderCode {U : Set K} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ c : CylinderCode, c.openSet⊆U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨W,⟨z,m,rfl⟩,hxW,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bit)).exists_subset_of_mem_open hx ho
  let c : CylinderCode := ⟨m,fun i => z i⟩
  refine ⟨c,?_⟩
  have he : c.openSet=PiNat.cylinder z m := by
    ext y
    simp only [CylinderCode.openSet,PiNat.mem_cylinder_iff]
    constructor
    · intro h k hk
      simpa [c,CylinderCode.center,hk] using h k hk
    · intro h k hk
      simpa [c,CylinderCode.center,hk] using h k hk
  rw [he]
  exact hsub

theorem exists_visits : ∃ f : Index → CylinderCode, Surjective f := by
  have hc : #CylinderCode≤#Index := by
    rw [index_card]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_aleph_one.le
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hc
  exact ⟨invFun g,(leftInverse_invFun g.injective).surjective⟩

/-- At stage α, all previously enumerated requirements and all initial ones
are tested, together with sections along every finite tuple of earlier choices. -/
def available {J : Type*} (initial : J→DenseReq) (enum : Index→DenseReq) (α : Index) :
    DenseReq → Prop :=
  fun D => D ∈ range initial ∨ ∃ β≤α, enum β=D

def atStage {J : Type} (initial : J→DenseReq) (enum : Index→DenseReq) (α : Index)
    (p : Set.Iio α → K) (x : K) : Prop :=
  ∀ D : DenseReq, available initial enum α D →
    ∀ l : List (Set.Iio α), (D.val.sections (l.map p)).OD →
      ((D.val.sections (l.map p)).section x).OD

theorem exists_next {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (α : Index) (p : Set.Iio α→K) {B : Set K} (hB : B.Countable)
    (C : CylinderCode) :
    ∃ x∈C.openSet, x∉badPoints p B ∧ atStage initial enum α p x := by
  classical
  let A : J ⊕ Set.Iic α → DenseReq := Sum.elim initial (fun β => enum β)
  let test : (J ⊕ Set.Iic α) × List (Set.Iio α) → Req :=
    fun z => (A z.1).val.sections (z.2.map p)
  let S : (J ⊕ Set.Iic α) × List (Set.Iio α) → Set K :=
    fun z => if (test z).OD then {x | ((test z).section x).OD} else univ
  have hS : (⋂ z, S z) ∈ residual K := by
    rw [countable_iInter_mem]
    intro z
    by_cases h : (test z).OD
    · simpa only [S,ite_eq_left h] using (test z).section_residual h
    · simp [S,h]
  have hr := inter_mem (countable_compl_residual (badPoints_countable p hB)) hS
  obtain ⟨x,hx,hbad,hgood⟩ := (dense_iff_inter_open.mp (dense_of_mem_residual hr))
    C.openSet C.isOpen C.nonempty
  refine ⟨x,hx,hbad,?_⟩
  intro D hD l ht
  obtain ⟨z,hz⟩ : ∃ z, A z=D := by
    rcases hD with ⟨j,hj⟩|⟨β,hβ,hD⟩
    · exact ⟨Sum.inl j,hj⟩
    · exact ⟨Sum.inr ⟨β,hβ⟩,hD⟩
  have he : test (z,l)=D.val.sections (l.map p) := by simp [test,hz]
  have hg := mem_iInter.mp hgood (z,l)
  simpa [S,he,ht] using hg

def selectNext {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode)
    (α : Index) (p : Set.Iio α→K) : K :=
  (exists_next initial enum α p hB (visit α)).choose

def construct {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode) : Index→K :=
  WellFoundedLT.fix (fun α p => selectNext initial enum B hB visit α (fun β => p β.val β.property))

theorem construct_spec {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode) (α : Index) :
    let x := construct initial enum B hB visit
    x α ∈ (visit α).openSet ∧
      x α ∉ badPoints (fun β : Set.Iio α => x β.val) B ∧
      atStage initial enum α (fun β => x β.val) (x α) := by
  let x := construct initial enum B hB visit
  have he : x α=selectNext initial enum B hB visit α (fun β => x β.val) := by
    unfold x construct
    rw [WellFoundedLT.fix_eq]
  change x α∈_ ∧ x α∉_ ∧ atStage _ _ _ _ (x α)
  rw [he]
  exact (exists_next initial enum α (fun β : Set.Iio α => x β.val) hB (visit α)).choose_spec

theorem construct_injective {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode) :
    Injective (construct initial enum B hB visit) := by
  let x := construct initial enum B hB visit
  intro α β he
  rcases lt_trichotomy α β with h|rfl|h
  · have hb := (construct_spec initial enum B hB visit β).2.1
    have ha : x α ∈ finiteSums (fun j : Set.Iio β => x j.val) :=
      finiteSums_singleton _ (⟨α,h⟩ : Set.Iio β)
    exact False.elim (hb (Or.inl (he ▸ ha)))
  · rfl
  · have hb := (construct_spec initial enum B hB visit α).2.1
    have ha : x β ∈ finiteSums (fun j : Set.Iio α => x j.val) :=
      finiteSums_singleton _ (⟨β,h⟩ : Set.Iio α)
    exact False.elim (hb (Or.inl (he.symm ▸ ha)))

theorem construct_sections {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode) (D : DenseReq)
    (l : List Index) (hl : l.Pairwise (· < ·))
    (hD : ∀ α∈l, available initial enum α D) :
    (D.val.sections (l.map (construct initial enum B hB visit))).OD := by
  let x := construct initial enum B hB visit
  induction l using List.reverseRecOn with
  | nil => exact D.property
  | append_singleton l α ih =>
    have hp := List.pairwise_append.mp hl
    have hlt : ∀ β∈l, β<α := fun β hβ => hp.2.2 β hβ α (by simp)
    have hD' : ∀ β∈l, available initial enum β D :=
      fun β hβ => hD β (List.mem_append_left _ hβ)
    have hi := ih hp.1 hD'
    let l' : List (Set.Iio α) := l.attach.map (fun β => ⟨β.val,hlt β.val β.property⟩)
    have he : l'.map (fun β => x β.val) = l.map x := by
      simp [l',List.map_map,Function.comp_def]
    have hs := (construct_spec initial enum B hB visit α).2.2 D (hD α (by simp)) l'
    have hsec : ((D.val.sections (l.map x)).section (x α)).OD := by
      rw [he] at hs
      exact hs hi
    change (D.val.sections ((l++[α]).map x)).OD
    simpa [List.map_append,Req.sections_append,Req.sections] using hsec

theorem construct_tuple {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode) (D : DenseReq)
    (a : Fin D.val.n→Index) (ha : StrictMono a)
    (hD : ∀ i, available initial enum (a i) D) :
    (fun i => construct initial enum B hB visit (a i)) ∈ D.val.val := by
  let l := List.ofFn a
  have hl : l.Pairwise (· < ·) := List.pairwise_ofFn.mpr ha
  have hb : ∀ α∈l, available initial enum α D := by
    intro α hα
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hα
    exact hi ▸ hD i
  have hs := construct_sections initial enum B hB visit D l hl hb
  let x := construct initial enum B hB visit
  have hn : D.val.n=(l.map x).length := by simp [l]
  have hm := Req.sections_mem (l.map x) D.val hn hs
  simpa [l,List.getElem_map,List.getElem_ofFn] using hm

theorem sum_prior {α : Index} (x : Index→K) (F : Finset Index) (hF : ∀ j∈F,j<α) :
    (∑ j∈F,x j) ∈ finiteSums (fun β : Set.Iio α => x β.val) := by
  classical
  let f : F → Set.Iio α := fun j => ⟨j.val,hF j.val j.property⟩
  have hf : Injective f := fun a b h => Subtype.ext (congrArg (fun z : Set.Iio α => z.val) h)
  refine ⟨F.attach.map ⟨f,hf⟩,?_⟩
  change (∑ j ∈ F.attach.map ⟨f,hf⟩, x j.val) = ∑ j∈F,x j
  rw [Finset.sum_map]
  exact Finset.sum_attach _ _

theorem construct_avoid {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (hB0 : (0:K)∉B) (visit : Index→CylinderCode) :
    Disjoint (finiteSums (construct initial enum B hB visit)) B := by
  classical
  let x := construct initial enum B hB visit
  rw [Set.disjoint_left]
  rintro z ⟨F,rfl⟩ hz
  induction F using Finset.induction_on_max with
  | empty => simpa using (hB0 hz)
  | insert α F hF ih =>
    have hnot : α∉F := fun h => lt_irrefl _ (hF _ h)
    have hsum : ∑ j∈insert α F,x j=x α+∑ j∈F,x j := Finset.sum_insert hnot
    have hbad := (construct_spec initial enum B hB visit α).2.1
    have hp := sum_prior x F hF
    have he : (∑ j∈F,x j)+(∑ j∈insert α F,x j)=x α := by
      rw [hsum,add_left_comm,add_self_K,add_zero]
    exact hbad (Or.inr ⟨(⟨_,hp⟩,⟨_,hz⟩),mem_univ _,he⟩)

theorem construct_dense {J : Type} [Countable J] (initial : J→DenseReq) (enum : Index→DenseReq)
    (B : Set K) (hB : B.Countable) (visit : Index→CylinderCode) (hv : Surjective visit) :
    Dense (finiteSums (construct initial enum B hB visit)) := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨C,hCU⟩ := exists_cylinderCode hU hne
  obtain ⟨α,rfl⟩ := hv C
  let x := construct initial enum B hB visit
  exact ⟨x α,hCU (construct_spec initial enum B hB visit α).1,finiteSums_singleton _ _⟩

#print axioms construct_tuple
#print axioms construct_avoid
#print axioms construct_dense

end HomogeneousEntanglement
