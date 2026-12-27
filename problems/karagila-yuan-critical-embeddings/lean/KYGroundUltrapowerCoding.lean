import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.SetTheory.Cardinal.Regular
import UniformSupportTail

/-! Ground ultrapower diagonal sequence coding and powerset codes for internal subsets.
The model-specific ground set representations and the transitive collapse are separate. -/

namespace KaragilaYuan.GroundUltrapower
open Cardinal Ordinal Order Filter Set
open scoped Classical

universe u v

section Index

variable {ι : Type u} [LinearOrder ι] (U : Ultrafilter ι)

/-- Every strict final segment belongs to the measure. -/
def ContainsTails : Prop :=
  ∀ i : ι, ∀ᶠ a in (U : Filter ι), i < a

/-- Normality in its pressing-down form, for functions that are regressive on a
measure-one set. This is a property of the ground measure, not of the ultrapower. -/
def PressingDown : Prop :=
  ∀ f : ι → ι, (∀ᶠ a in (U : Filter ι), f a < a) →
    ∃ i : ι, ∀ᶠ a in (U : Filter ι), f a = i

/-- Closure under intersections indexed by sets of cardinality less than κ. -/
def CompleteBelow (κ : Cardinal.{u}) : Prop :=
  ∀ (J : Type u), #J < κ → ∀ S : J → Set ι,
    (∀ j, S j ∈ (U : Filter ι)) → (⋂ j, S j) ∈ (U : Filter ι)

/-- In the standard index type κ.ord.ToType, completeness and nonprincipality give
the tail assumption, since each closed initial segment has size below κ. -/
theorem containsTails_of_completeBelow {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (U : Ultrafilter κ.ord.ToType) (hcomplete : CompleteBelow U κ)
    (hnonprincipal : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType)) :
    ContainsTails U := by
  intro i
  have hIio : #(Iio i) < κ := by
    have h := Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rwa [Cardinal.mk_ord_toType] at h
  have hIic : #(Iic i) < κ := by
    have he : Iic i = insert i (Iio i) := by
      ext j
      simp only [mem_Iic, mem_insert_iff, mem_Iio]
      exact le_iff_eq_or_lt
    rw [he]
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt hκ hIio (Cardinal.one_lt_aleph0.trans_le hκ))
  have hmem : (⋂ j : Iic i, ({j.1} : Set κ.ord.ToType)ᶜ) ∈ (U : Filter κ.ord.ToType) :=
    hcomplete _ hIic _ (fun j => U.compl_mem_iff_notMem.mpr (hnonprincipal j.1))
  filter_upwards [hmem] with a ha
  by_contra! hai
  exact (mem_iInter.mp ha ⟨a, hai⟩) rfl

/-- The index class [id] in the actual reduced product. -/
def seed : Germ (U : Filter ι) ι := Germ.ofFun id

omit [LinearOrder ι] in
private theorem germ_lt_repr {Z : Type v} [LinearOrder Z] (f g : ι → Z) :
    (Germ.ofFun f : Germ (U : Filter ι) Z) < Germ.ofFun g ↔
      ∀ᶠ a in (U : Filter ι), f a < g a := by
  rw [lt_iff_le_not_ge, Germ.coe_le, Germ.coe_le]
  constructor
  · intro h
    have hn : ∀ᶠ a in (U : Filter ι), ¬ g a ≤ f a := U.eventually_not.mpr h.2
    exact hn.mono (fun _ ha => lt_of_not_ge ha)
  · intro h
    have hn : ∀ᶠ a in (U : Filter ι), ¬ g a ≤ f a :=
      h.mono (fun _ ha => not_le_of_gt ha)
    exact ⟨h.mono (fun _ ha => ha.le), U.eventually_not.mp hn⟩

/-- Every ground index enters the initial segment below [id] as a constant class. -/
def constBelow (ht : ContainsTails U) (i : ι) : Iio (seed U) :=
  ⟨Germ.const i, (germ_lt_repr U (fun _ => i) id).mpr (ht i)⟩

/-- Normality makes the constant classes exhaustive below [id]. -/
theorem constBelow_surjective (ht : ContainsTails U) (hn : PressingDown U) :
    Function.Surjective (constBelow U ht) := by
  rintro ⟨g, hg⟩
  obtain ⟨f, rfl⟩ : ∃ f : ι → ι, Germ.ofFun f = g :=
    Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  have hf : ∀ᶠ a in (U : Filter ι), f a < a :=
    (germ_lt_repr U f id).mp (show Germ.ofFun f < seed U from hg)
  obtain ⟨i, hi⟩ := hn f hf
  exact ⟨i, Subtype.ext ((Germ.coe_eq.mpr hi).symm)⟩

/-- Thus [id] has ground order type κ below it; in a transitive collapse of
the ordinal ultrapower it is the ordinal κ, not the constant class j(κ). -/
noncomputable def seedInitialIso (ht : ContainsTails U) (hn : PressingDown U) :
    ι ≃o Iio (seed U) where
  toEquiv := Equiv.ofBijective (constBelow U ht)
    ⟨fun _ _ h => Germ.const_inj.mp (congrArg Subtype.val h), constBelow_surjective U ht hn⟩
  map_rel_iff' := by
    intro i j
    exact Germ.const_le_iff

/-- In the endpoint model, j(κ) is the constant added top and [id] lies
strictly below it. This uses the actual germ order. -/
theorem seed_below_moved_endpoint :
    ((seed U).map (fun i : ι => (i : WithTop ι))) <
      (Germ.const (⊤ : WithTop ι) : Germ (U : Filter ι) (WithTop ι)) := by
  change (Germ.ofFun (fun i : ι => (i : WithTop ι)) : Germ (U : Filter ι) (WithTop ι)) <
    Germ.ofFun (fun _ => ⊤)
  rw [lt_iff_le_not_ge, Germ.coe_le, Germ.coe_le]
  have hn : ∀ᶠ (i : ι) in (U : Filter ι), ¬ (⊤ : WithTop ι) ≤ (i : WithTop ι) :=
    Eventually.of_forall (fun i => not_le_of_gt (WithTop.coe_lt_top i))
  exact ⟨Eventually.of_forall (fun _ => le_top), U.eventually_not.mp hn⟩

variable {Ω : Type v} [LinearOrder Ω]

/-- The same identity index viewed in an ambient order containing the whole initial
segment as well as its upper endpoint. -/
def ambientSeed {k : Ω} (e : ι ≃o Iio k) : Germ (U : Filter ι) Ω :=
  Germ.ofFun (fun a => (e a).1)

theorem ambientSeed_lt_constant_endpoint {k : Ω} (e : ι ≃o Iio k) :
    ambientSeed U e < Germ.const k :=
  (germ_lt_repr U (fun a => (e a).1) (fun _ => k)).mpr
    (Eventually.of_forall (fun a => (e a).2))

private def ambientConstBelow {k : Ω} (e : ι ≃o Iio k)
    (ht : ContainsTails U) (i : ι) : Iio (ambientSeed U e) :=
  ⟨Germ.const (e i).1, (germ_lt_repr U (fun _ => (e i).1) (fun a => (e a).1)).mpr
    ((ht i).mono fun _ h => e.strictMono h)⟩

/-- The computed segment below [id] is unchanged even in the full ambient ordinal
germ, not only in the germ of indices below κ. A representative below [id] is
truncated on the small set where it falls outside the original index type. -/
noncomputable def ambientSeedInitialIso [Nonempty ι] {k : Ω} (e : ι ≃o Iio k)
    (ht : ContainsTails U) (hn : PressingDown U) :
    ι ≃o Iio (ambientSeed U e) where
  toEquiv := Equiv.ofBijective (ambientConstBelow U e ht) (by
    constructor
    · intro i j h
      apply e.injective
      apply Subtype.ext
      exact Germ.const_inj.mp (congrArg Subtype.val h)
    · rintro ⟨g, hg⟩
      obtain ⟨f, rfl⟩ : ∃ f : ι → Ω, Germ.ofFun f = g :=
        Germ.inductionOn g (fun f => ⟨f, rfl⟩)
      have hlarge := (germ_lt_repr U f (fun a => (e a).1)).mp
        (show Germ.ofFun f < ambientSeed U e from hg)
      let lower (x : Ω) : ι :=
        if h : x < k then e.symm ⟨x, h⟩ else Classical.arbitrary ι
      have hback (x : Ω) (hx : x < k) : (e (lower x)).1 = x := by
        change (e (if h : x < k then e.symm ⟨x, h⟩ else Classical.arbitrary ι)).1 = x
        rw [dite_eq_left hx, e.apply_symm_apply]
      have hreg : ∀ᶠ a in (U : Filter ι), lower (f a) < a := by
        filter_upwards [hlarge] with a ha
        apply e.strictMono.lt_iff_lt.mp
        change (e (lower (f a))).1 < (e a).1
        rwa [hback _ (ha.trans (e a).2)]
      obtain ⟨i, hi⟩ := hn (lower ∘ f) hreg
      refine ⟨i, Subtype.ext (Germ.coe_eq.mpr ?_).symm⟩
      filter_upwards [hlarge, hi] with a hfa hia
      calc
        f a = (e (lower (f a))).1 := (hback _ (hfa.trans (e a).2)).symm
        _ = (e i).1 := congrArg (fun x => (e x).1) hia)
  map_rel_iff' := by
    intro i j
    change (Germ.const (e i).1 : Germ (U : Filter ι) Ω) ≤ Germ.const (e j).1 ↔ i ≤ j
    exact Germ.const_le_iff.trans e.le_iff_le

end Index

section Sequences

variable {ι : Type u} [LinearOrder ι] {A : Type v} (U : Ultrafilter ι)

/-- Ground sequence data of length α<κ, varying with the index α. -/
structure SeqCode where
  len : ι
  get : Set.Iio len → A

/-- Ground-universe representation by set objects of a sequence, length and evaluation.
The laws are on each ground coded sequence (not on arbitrary ultrapower sequences).
In the ordinary ZFC implementation the encoder is the function graph. -/
structure GroundSequenceCoding (ι : Type u) [LinearOrder ι] (A : Type v) where
  encode : SeqCode (ι := ι) (A := A) → A
  length : A → ι
  value : A → ι → A
  length_encode : ∀ s, length (encode s) = s.len
  value_encode : ∀ s i (hi : i < s.len), value (encode s) i = s.get ⟨i, hi⟩

/-- Diagonal sequence closure: for an arbitrary external κ-sequence of quotient elements,
first choose representatives fᵢ, then at α encode only the α-sequence
of fᵢ(α) for i<α. Its class has domain [id] and all required evaluations. -/
theorem diagonal_sequence_coding (ht : ContainsTails U) (C : GroundSequenceCoding ι A)
    (s : ι → Germ (U : Filter ι) A) :
    ∃ w : Germ (U : Filter ι) A, w.map C.length = seed U ∧
      ∀ i : ι, Germ.map₂ C.value w (Germ.const i) = s i := by
  have hRep (i : ι) : ∃ f : ι → A, Germ.ofFun f = s i :=
    Germ.inductionOn (s i) (fun f => ⟨f, rfl⟩)
  choose f hf using hRep
  let d (a : ι) : SeqCode (ι := ι) (A := A) := ⟨a, fun i => f i.1 a⟩
  let w (a : ι) := C.encode (d a)
  refine ⟨Germ.ofFun w, ?_, fun i => ?_⟩
  · apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun a => C.length_encode (d a))
  · rw [← hf i]
    apply Germ.coe_eq.mpr
    filter_upwards [ht i] with a ha
    exact C.value_encode (d a) i ha

/-- The entire domain, not merely a selected set of its points, is accounted for
by the diagonal sequence under normality. -/
theorem normal_diagonal_sequence_coding (ht : ContainsTails U) (hn : PressingDown U)
    (C : GroundSequenceCoding ι A) (s : Iio (seed U) → Germ (U : Filter ι) A) :
    ∃ w : Germ (U : Filter ι) A, w.map C.length = seed U ∧
      ∀ i : Iio (seed U), Germ.map₂ C.value w i.1 = s i := by
  obtain ⟨w, hw, hv⟩ := diagonal_sequence_coding U ht C (s ∘ constBelow U ht)
  refine ⟨w, hw, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := constBelow_surjective U ht hn i
  exact hv j

/-- The standard κ index, with the tail property derived from completeness and
nonprincipality. The sole normality input is the ground pressing-down axiom. -/
theorem standard_ground_normal_sequence_coding {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (V : Ultrafilter κ.ord.ToType) (hcomplete : CompleteBelow V κ)
    (hnonprincipal : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (V : Filter κ.ord.ToType))
    (hnormal : PressingDown V) (C : GroundSequenceCoding κ.ord.ToType A)
    (s : Iio (seed V) → Germ (V : Filter κ.ord.ToType) A) :
    ∃ w : Germ (V : Filter κ.ord.ToType) A, w.map C.length = seed V ∧
      ∀ i : Iio (seed V), Germ.map₂ C.value w i.1 = s i :=
  normal_diagonal_sequence_coding V (containsTails_of_completeBelow hκ V hcomplete hnonprincipal)
    hnormal C s

end Sequences

section PowersetCodes

variable {ι A : Type u} (U : Ultrafilter ι) (mem : A → A → Prop)
local notation "G" => Germ (U : Filter ι) A

/-- Ground membership lifted by the actual ultrafilter equivalence. -/
def internalMem : G → G → Prop := Germ.LiftRel mem

/-- A target object is a subset of another iff every target object belonging to
the first also belongs to the second. -/
def internalSubset (S P : G) : Prop :=
  ∀ x : G, internalMem U mem x S → internalMem U mem x P

/-- The subset step of Łoś, proved directly by selecting representatives of
counterexamples on a measure-one set. The implication is not assumed. -/
theorem eventually_subset_of_internalSubset (a₀ : A) {s p : ι → A}
    (h : internalSubset U mem (Germ.ofFun s) (Germ.ofFun p)) :
    ∀ᶠ i in (U : Filter ι), ∀ x : A, mem x (s i) → mem x (p i) := by
  by_contra hn
  have hb : ∀ᶠ i in (U : Filter ι), ∃ x : A, mem x (s i) ∧ ¬ mem x (p i) := by
    have hbad := U.eventually_not.mpr hn
    refine hbad.mono fun i hi => ?_
    push Not at hi
    exact hi
  let r (i : ι) : A :=
    if hi : ∃ x : A, mem x (s i) ∧ ¬ mem x (p i) then hi.choose else a₀
  have hr (i : ι) (hi : ∃ x : A, mem x (s i) ∧ ¬ mem x (p i)) :
      mem (r i) (s i) ∧ ¬ mem (r i) (p i) := by
    change mem (if h : ∃ x : A, mem x (s i) ∧ ¬ mem x (p i) then h.choose else a₀) (s i) ∧
      ¬ mem (if h : ∃ x : A, mem x (s i) ∧ ¬ mem x (p i) then h.choose else a₀) (p i)
    rw [dite_eq_left hi]
    exact hi.choose_spec
  have hS : internalMem U mem (Germ.ofFun r) (Germ.ofFun s) :=
    hb.mono (fun i hi => (hr i hi).1)
  have hP : ∀ᶠ i in (U : Filter ι), mem (r i) (p i) := h _ hS
  exact (U.eventually_not.mp (hb.mono (fun i hi => (hr i hi).2))) hP

/-- Precise subset interpretation for represented objects. -/
theorem internalSubset_iff_eventually (a₀ : A) (s p : ι → A) :
    internalSubset U mem (Germ.ofFun s) (Germ.ofFun p) ↔
      ∀ᶠ i in (U : Filter ι), ∀ x : A, mem x (s i) → mem x (p i) := by
  refine ⟨eventually_subset_of_internalSubset U mem a₀, fun h x => ?_⟩
  refine Germ.inductionOn x (fun f hf => ?_)
  exact (h.and hf).mono (fun i hi => hi.1 (f i) hi.2)

/-- Countable completeness of the ground measure makes the ultrapower relation
well-founded whenever ground membership is well-founded. This is the diagonal
intersection argument on the representatives of a hypothetical descending sequence. -/
theorem wellFounded_internalMem (hground : WellFounded mem) {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hcomplete : CompleteBelow U κ) : WellFounded (internalMem U mem) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  have hRep (n : ℕ) : ∃ f : ι → A, Germ.ofFun f = x n :=
    Germ.inductionOn (x n) (fun f => ⟨f, rfl⟩)
  choose r hr using hRep
  let S (n : ℕ) : Set ι := {i | mem (r (n+1) i) (r n i)}
  have hS (n : ℕ) : S n ∈ (U : Filter ι) := by
    have hn := hx n
    rw [← hr (n+1), ← hr n] at hn
    exact hn
  have hsmall : #(ULift.{u} ℕ) < κ := by simpa using hκ
  have hSm := hcomplete (ULift.{u} ℕ) hsmall (fun n => S n.down) (fun n => hS n.down)
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem hSm
  exact (wellFounded_iff_isEmpty_descending_chain.mp hground).false
    ⟨fun n => r n i, fun n => mem_iInter.mp hi ⟨n⟩⟩

/-- If ground membership is extensional, so is the target membership relation.
This follows from the actual subset calculation in both directions. -/
theorem internalMem_extensional (a₀ : A)
    (hExt : ∀ {x y : A}, (∀ z, mem z x ↔ mem z y) → x = y)
    {S T : G} (h : ∀ x : G, internalMem U mem x S ↔ internalMem U mem x T) :
    S = T := by
  obtain ⟨s, rfl⟩ : ∃ f : ι → A, Germ.ofFun f = S :=
    Germ.inductionOn S (fun f => ⟨f, rfl⟩)
  obtain ⟨t, rfl⟩ : ∃ f : ι → A, Germ.ofFun f = T :=
    Germ.inductionOn T (fun f => ⟨f, rfl⟩)
  have hst := eventually_subset_of_internalSubset U mem a₀ (s := s) (p := t)
    (fun x => (h x).mp)
  have hts := eventually_subset_of_internalSubset U mem a₀ (s := t) (p := s)
    (fun x => (h x).mpr)
  apply Germ.coe_eq.mpr
  filter_upwards [hst, hts] with i hi hj
  exact hExt (fun y => ⟨hi y, hj y⟩)

/-- Explicit ground set representation of the powerset of P. The encoder is
assumed only in the ground object type; target powerset coding is derived. -/
structure GroundPowersetCoding (mem : A → A → Prop) (P : A) where
  encode : Set {x : A // mem x P} → A
  encodes : ∀ S x, mem x (encode S) ↔ ∃ hx : mem x P, (⟨x, hx⟩ : {x : A // mem x P}) ∈ S
  extensional : ∀ {x y : A}, (∀ z : A, mem z x ↔ mem z y) → x = y

/-- Every target subset of j(P) is represented by a function into the ground
powerset of P. Bad coordinates may be trimmed, because they are measure-zero. -/
theorem internalSubset_has_powerset_code (a₀ : A) (P : A)
    (C : GroundPowersetCoding mem P) {S : G}
    (hS : internalSubset U mem S (Germ.const P)) :
    ∃ c : ι → Set {x : A // mem x P}, S = Germ.ofFun (fun i => C.encode (c i)) := by
  obtain ⟨s, rfl⟩ : ∃ f : ι → A, Germ.ofFun f = S :=
    Germ.inductionOn S (fun f => ⟨f, rfl⟩)
  let c (i : ι) : Set {x : A // mem x P} := {x | mem x.1 (s i)}
  have hsub := eventually_subset_of_internalSubset U mem a₀ hS
  refine ⟨c, Germ.coe_eq.mpr ?_⟩
  filter_upwards [hsub] with i hi
  apply C.extensional
  intro x
  rw [C.encodes]
  exact ⟨fun hx => ⟨hi x hx, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- Choosing powerset codes produces an injection, since a code has a unique quotient value.
This supplies the cardinal argument for internal subsets of j(P). -/
theorem exists_internalSubset_code_injection (a₀ : A) (P : A)
    (C : GroundPowersetCoding mem P) :
    Nonempty ({S : G // internalSubset U mem S (Germ.const P)} ↪
      (ι → Set {x : A // mem x P})) := by
  choose c hc using fun S : {S : G // internalSubset U mem S (Germ.const P)} =>
    internalSubset_has_powerset_code U mem a₀ P C S.2
  refine ⟨⟨c, ?_⟩⟩
  intro S T h
  exact Subtype.ext ((hc S).trans (h.symm ▸ (hc T).symm))

/-- The dense-subset counting bound, once the designated dense family is
inserted into the internal powerset (e.g. via inverse image along tail projection). -/
theorem dense_family_bound_from_ground_powerset {DenseFamily : Type u} (a₀ : A) (P : A)
    (C : GroundPowersetCoding mem P) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hGCH : (2 : Cardinal) ^ κ = succ κ)
    (hι : #ι = κ) (hP : #({x : A // mem x P}) = κ)
    (denseToSubset : DenseFamily ↪ {S : G // internalSubset U mem S (Germ.const P)}) :
    #DenseFamily ≤ succ κ := by
  obtain ⟨e⟩ := exists_internalSubset_code_injection U mem a₀ P C
  exact Tail.dense_family_cardinal_bound_succ hκ hGCH hι hP (denseToSubset.trans e)

end PowersetCodes

#print axioms KaragilaYuan.GroundUltrapower.seedInitialIso
#print axioms KaragilaYuan.GroundUltrapower.ambientSeedInitialIso
#print axioms KaragilaYuan.GroundUltrapower.ambientSeed_lt_constant_endpoint
#print axioms KaragilaYuan.GroundUltrapower.standard_ground_normal_sequence_coding
#print axioms KaragilaYuan.GroundUltrapower.wellFounded_internalMem
#print axioms KaragilaYuan.GroundUltrapower.internalMem_extensional
#print axioms KaragilaYuan.GroundUltrapower.internalSubset_has_powerset_code
#print axioms KaragilaYuan.GroundUltrapower.dense_family_bound_from_ground_powerset

end KaragilaYuan.GroundUltrapower
