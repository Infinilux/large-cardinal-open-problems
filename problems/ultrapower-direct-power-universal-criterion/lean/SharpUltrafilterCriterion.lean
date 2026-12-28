/-
Formalizes the uniform ultrafilter criterion in SharpUltrafilterCriterion.md.
The strict-order witness rules out every structure embedding, not merely
embeddings choosing representatives.
-/
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic

open FirstOrder Filter Set Cardinal Ordinal
open FirstOrder.Language FirstOrder.Language.Structure

universe u v w w'

namespace Yago

abbrev Ultrapower {I : Type u} (U : Ultrafilter I) (A : Type v) :=
  (U : Filter I).Product (fun _ => A)

def DirectPower (I : Type u) (A : Type v) := I → A

instance directPowerStructure {I : Type u} {A : Type v} (L : Language.{w,w'})
    [L.Structure A] : L.Structure (DirectPower I A) where
  funMap f x := fun i => funMap f (fun j => x j i)
  RelMap r x := ∀ i, RelMap r (fun j => x j i)

def Embeds {I : Type u} (U : Ultrafilter I) (L : Language.{w,w'}) (A : Type v)
    [L.Structure A] : Prop :=
  Nonempty (Ultrapower U A ↪[L] DirectPower I A)

def FiberLarge {I : Type u} (U : Ultrafilter I) (A : Type v) : Prop :=
  ∀ f : I → A, ∃ a : A, ∀ᶠ i in (U : Filter I), f i = a

def qconst {I : Type u} {A : Type v} (U : Ultrafilter I) (a : A) :
    Ultrapower U A := ((fun _ : I => a) : I → A)

theorem qconst_injective {I : Type u} {A : Type v} (U : Ultrafilter I) :
    Function.Injective (qconst (A := A) U) := by
  intro a b h
  have he : ∀ᶠ _ : I in (U : Filter I), a = b := Quotient.exact h
  exact Filter.eventually_const.mp he

theorem qconst_surjective {I : Type u} {A : Type v} (U : Ultrafilter I)
    (h : FiberLarge U A) : Function.Surjective (qconst (A := A) U) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ f =>
    obtain ⟨a, ha⟩ := h f
    exact ⟨a, Quotient.sound (ha.mono fun _ e => e.symm)⟩

noncomputable def diagonalIso {I : Type u} {A : Type v} (U : Ultrafilter I)
    (L : Language.{w,w'}) [L.Structure A] (h : FiberLarge U A) :
    A ≃[L] Ultrapower U A where
  toEquiv := Equiv.ofBijective (qconst U) ⟨qconst_injective U, qconst_surjective U h⟩
  map_fun' := by
    intro n f x
    change qconst U (funMap f x) = funMap f (qconst U ∘ x)
    symm
    exact Ultraproduct.funMap_cast (u := U) f (fun j _ => x j)
  map_rel' := by
    intro n r x
    change RelMap r (qconst U ∘ x) ↔ RelMap r x
    rw [show (qconst U ∘ x) =
      (fun j => (((fun _ : I => x j) : I → A) : Ultrapower U A)) from rfl]
    exact (relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ => A)) r
      (fun j _ => x j)).trans Filter.eventually_const

noncomputable def diagonalPower {I : Type u} {A : Type v}
    (U : Ultrafilter I) (L : Language.{w,w'}) [L.Structure A] :
    A ↪[L] DirectPower I A where
  toFun a := fun _ => a
  inj' := by
    intro a b h
    let i := Classical.choice (Filter.nonempty_of_neBot (U : Filter I))
    exact congrFun h i
  map_fun' := by intros; rfl
  map_rel' := by
    intro n r x
    change (∀ _ : I, RelMap r x) ↔ RelMap r x
    let i := Classical.choice (Filter.nonempty_of_neBot (U : Filter I))
    exact ⟨fun h => h i, fun h _ => h⟩

theorem embeds_of_fiberLarge {I : Type u} {A : Type v} (U : Ultrafilter I)
    (L : Language.{w,w'}) [L.Structure A] (h : FiberLarge U A) :
    Embeds U L A :=
  ⟨(diagonalPower U L).comp (diagonalIso U L h).symm.toEmbedding⟩

inductive StrictRel : ℕ → Type
  | lt : StrictRel 2

def strictLanguage : Language.{w,w'} := ⟨fun _ => PEmpty, fun n => ULift.{w'} (StrictRel n)⟩

abbrev strictLt : strictLanguage.{w,w'}.Relations 2 := ULift.up StrictRel.lt

instance strictStructure (A : Type v) [LT A] : strictLanguage.{w,w'}.Structure A where
  funMap f _ := PEmpty.elim f
  RelMap r x := match r.down with
    | .lt => x 0 < x 1

def pair {A : Type v} (a b : A) : Fin 2 → A := ![a,b]

theorem lt_ultrapower_cast {I : Type u} {A : Type v} [LT A] (U : Ultrafilter I)
    (f g : I → A) :
    RelMap (L := strictLanguage.{w,w'}) strictLt
      (pair (↑f : Ultrapower U A) (↑g : Ultrapower U A)) ↔
      ∀ᶠ i in (U : Filter I), f i < g i := by
  have hp : pair (↑f : Ultrapower U A) (↑g : Ultrapower U A) =
      (fun j => (↑(pair f g j) : Ultrapower U A)) := by
    funext j
    fin_cases j <;> rfl
  rw [hp]
  exact (relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ => A))
    (L := strictLanguage.{w,w'}) strictLt (pair f g))

theorem no_embedding_of_above_constants {I : Type u} {A : Type v}
    [LinearOrder A] [WellFoundedLT A] (U : Ultrafilter I)
    (g : I → A) (hg : ∀ a : A, ∀ᶠ i in (U : Filter I), a < g i) :
    ¬ Embeds U strictLanguage.{w,w'} A := by
  rintro ⟨e⟩
  let i := Classical.choice (Filter.nonempty_of_neBot (U : Filter I))
  let t : A → A := fun a => e (qconst U a) i
  have ht : StrictMono t := by
    intro a b hab
    have h := (lt_ultrapower_cast.{u,v,w,w'} U (fun _ => a) (fun _ => b)).2
      (Filter.Eventually.of_forall fun _ => hab)
    have h' := (e.map_rel strictLt (pair (qconst U a) (qconst U b))).2 h
    exact h' i
  let b : A := e (↑g : Ultrapower U A) i
  have h := (lt_ultrapower_cast.{u,v,w,w'} U (fun _ => b) g).2 (hg b)
  have h' := (e.map_rel strictLt (pair (qconst U b) (↑g : Ultrapower U A))).2 h
  have hh : t b < b := h' i
  exact not_lt_of_ge (ht.id_le b) hh

/-- Any function without a large fiber yields a bad ordinal of no larger cardinality. -/
theorem bad_ordinal {I : Type u} {A : Type v} (U : Ultrafilter I) (f : I → A)
    (hf : ¬ ∃ a : A, ∀ᶠ i in (U : Filter I), f i = a) :
    ∃ o : Ordinal.{v}, o.card ≤ #A ∧ ¬ Embeds U strictLanguage.{w,w'} o.ToType := by
  classical
  let r := fun i : I => Ordinal.typein (WellOrderingRel : A → A → Prop) (f i)
  let O := Ordinal.type (WellOrderingRel : A → A → Prop)
  let S : Set Ordinal.{v} := {o | ∀ᶠ i in (U : Filter I), r i < o}
  have hO : O ∈ S := Filter.Eventually.of_forall fun i =>
    Ordinal.typein_lt_type WellOrderingRel (f i)
  obtain ⟨o, ho, hmin⟩ := wellFounded_lt.has_min S ⟨O,hO⟩
  have hoO : o ≤ O := le_of_not_gt (hmin O hO)
  have holarge : ∀ᶠ i in (U : Filter I), r i < o := ho
  have ho0 : 0 < o := by
    obtain ⟨i, hi⟩ := holarge.exists
    exact (zero_le : 0 ≤ r i).trans_lt hi
  let g : I → o.ToType := fun i =>
    if hi : r i < o then Ordinal.ToType.mk ⟨r i,hi⟩
    else Ordinal.ToType.mk ⟨0,ho0⟩
  have hg (a : o.ToType) : ∀ᶠ i in (U : Filter I), a < g i := by
    let b : Set.Iio o := Ordinal.ToType.mk.symm a
    have hb : ¬ ∀ᶠ i in (U : Filter I), r i < b.val :=
      fun h => hmin b.val h b.property
    have hge : ∀ᶠ i in (U : Filter I), b.val ≤ r i :=
      (Ultrafilter.eventually_not.mpr hb).mono fun _ h => le_of_not_gt h
    have hne : ∀ᶠ i in (U : Filter I), r i ≠ b.val := by
      apply Ultrafilter.eventually_not.mpr
      intro h
      obtain ⟨i0, hi0⟩ := h.exists
      apply hf
      refine ⟨f i0, h.mono fun i hi => ?_⟩
      exact Ordinal.typein_injective WellOrderingRel (hi.trans hi0.symm)
    filter_upwards [holarge, hge, hne] with i hi hgei hnei
    have hsub : b < (⟨r i,hi⟩ : Set.Iio o) := by
      change b.val < r i
      exact lt_of_le_of_ne hgei hnei.symm
    have hlt := Ordinal.ToType.mk.strictMono hsub
    simpa [b,g,hi] using hlt
  refine ⟨o, ?_, no_embedding_of_above_constants U g hg⟩
  exact (Ordinal.card_le_card hoO).trans_eq (Ordinal.card_type WellOrderingRel)

/-- The bounded-cardinality partition formulation, working with the index type,
carrier types and the cardinal κ in the same universe. The language universes
are independent and can be arbitrarily large. -/
def PartitionComplete {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ A : Type u, #A ≤ κ → FiberLarge U A

def UniformEmbeds {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A ≤ κ → ∀ (L : Language.{w,w'}) (S : L.Structure A),
    @Embeds I U L A S

def OrdinalEmbeds {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ o : Ordinal.{u}, o.card ≤ κ → Embeds U strictLanguage.{w,w'} o.ToType

theorem partitionComplete_implies_uniformEmbeds {I : Type u} (U : Ultrafilter I)
    (κ : Cardinal.{u}) (h : PartitionComplete U κ) : UniformEmbeds.{u,w,w'} U κ := by
  intro A hA L S
  let : L.Structure A := S
  exact embeds_of_fiberLarge U L (h A hA)

theorem uniformEmbeds_implies_ordinalEmbeds {I : Type u} (U : Ultrafilter I)
    (κ : Cardinal.{u}) (h : UniformEmbeds.{u,w,w'} U κ) : OrdinalEmbeds.{u,w,w'} U κ := by
  intro o ho
  exact h o.ToType (by simpa using ho) strictLanguage.{w,w'} (strictStructure o.ToType)

theorem ordinalEmbeds_implies_partitionComplete {I : Type u} (U : Ultrafilter I)
    (κ : Cardinal.{u}) (h : OrdinalEmbeds.{u,w,w'} U κ) : PartitionComplete U κ := by
  intro A hA f
  by_contra hf
  obtain ⟨o, ho, hn⟩ := bad_ordinal U f hf
  exact hn (h o (ho.trans hA))

theorem boundedCriterion {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) :
    (UniformEmbeds.{u,w,w'} U κ ↔ PartitionComplete U κ) ∧
    (OrdinalEmbeds.{u,w,w'} U κ ↔ PartitionComplete U κ) :=
  ⟨⟨fun h => ordinalEmbeds_implies_partitionComplete.{u,w,w'} U κ
      (uniformEmbeds_implies_ordinalEmbeds.{u,w,w'} U κ h),
    partitionComplete_implies_uniformEmbeds.{u,w,w'} U κ⟩,
    ⟨ordinalEmbeds_implies_partitionComplete.{u,w,w'} U κ, fun h =>
      uniformEmbeds_implies_ordinalEmbeds.{u,w,w'} U κ
        (partitionComplete_implies_uniformEmbeds.{u,w,w'} U κ h)⟩⟩

/-- Intersection formulation of cardinal completeness. -/
def IntersectionComplete {I : Type u} (U : Ultrafilter I) (κ : Cardinal.{u}) : Prop :=
  ∀ (B : Type u), #B ≤ κ → ∀ s : B → Set I,
    (∀ b, s b ∈ (U : Filter I)) → (⋂ b, s b) ∈ (U : Filter I)

theorem partitionComplete_iff_intersectionComplete {I : Type u}
    (U : Ultrafilter I) (κ : Cardinal.{u}) :
    PartitionComplete U κ ↔ IntersectionComplete U κ := by
  classical
  constructor
  · intro h B hB s hs
    by_contra hnot
    have hbad : ∀ᶠ i in (U : Filter I), ∃ b, i ∉ s b := by
      have := Ultrafilter.eventually_not (f := U) (p := fun i => i ∈ ⋂ b, s b) |>.mpr hnot
      exact this.mono fun i hi => by simpa using hi
    obtain ⟨i0,b0,hb0⟩ := hbad.exists
    let f : I → B := fun i => if hi : ∃ b, i ∉ s b then Classical.choose hi else b0
    obtain ⟨b, hb⟩ := h B hB f
    have hn : ∀ᶠ i in (U : Filter I), i ∉ s b := by
      filter_upwards [hbad,hb] with i hi he
      have heq : Classical.choose hi = b := by simpa [f,hi] using he
      rw [← heq]
      exact Classical.choose_spec hi
    exact (Ultrafilter.eventually_not.mp hn) (hs b)
  · intro h A hA f
    by_contra hn
    have hlarge (a : A) : {i | f i ≠ a} ∈ (U : Filter I) :=
      Ultrafilter.eventually_not.mpr (fun ha => hn ⟨a,ha⟩)
    have hbad := h A hA (fun a => {i | f i ≠ a}) hlarge
    have he : (⋂ a : A, {i : I | f i ≠ a}) = ∅ := by
      ext i
      simp
    rw [he] at hbad
    exact Filter.empty_notMem (U : Filter I) hbad

def AllEmbeds {I : Type u} (U : Ultrafilter I) : Prop :=
  ∀ (A : Type u) (L : Language.{w,w'}) (S : L.Structure A), @Embeds I U L A S

theorem fiberLarge_pure {I : Type u} {A : Type v} (i : I) :
    FiberLarge (pure i : Ultrafilter I) A := by
  intro f
  refine ⟨f i, ?_⟩
  change {j | f j = f i} ∈ (pure i : Ultrafilter I)
  exact Ultrafilter.mem_pure.mpr rfl

theorem allEmbeds_iff_principal {I : Type u} (U : Ultrafilter I) :
    AllEmbeds.{u,w,w'} U ↔ ∃ i : I, U = pure i := by
  constructor
  · intro h
    have hb : UniformEmbeds.{u,w,w'} U (#I) := fun A _ L S => h A L S
    have hp := (boundedCriterion.{u,w,w'} U (#I)).1.mp hb
    obtain ⟨i, hi⟩ := hp I le_rfl id
    refine ⟨i, Ultrafilter.coe_injective ?_⟩
    rw [Ultrafilter.coe_pure]
    exact (U.neBot.eq_pure_iff).mpr hi
  · rintro ⟨i,rfl⟩ A L S
    let : L.Structure A := S
    exact embeds_of_fiberLarge (pure i) L (fiberLarge_pure i)

/-- The precise bounded criterion stated using intersections of at most κ many
sets (the usual κ⁺-completeness condition). -/
theorem boundedCriterion_complete {I : Type u} (U : Ultrafilter I)
    (κ : Cardinal.{u}) :
    (UniformEmbeds.{u,w,w'} U κ ↔ IntersectionComplete U κ) ∧
    (OrdinalEmbeds.{u,w,w'} U κ ↔ IntersectionComplete U κ) :=
  ⟨(boundedCriterion.{u,w,w'} U κ).1.trans (partitionComplete_iff_intersectionComplete U κ),
    (boundedCriterion.{u,w,w'} U κ).2.trans (partitionComplete_iff_intersectionComplete U κ)⟩

/-- The sufficient direction is polymorphic in both universes of the language. -/
theorem embeds_of_intersectionComplete {I A : Type u} (U : Ultrafilter I)
    (κ : Cardinal.{u}) (L : Language.{w,w'}) [L.Structure A]
    (h : IntersectionComplete U κ) (hA : #A ≤ κ) : Embeds U L A :=
  embeds_of_fiberLarge U L ((partitionComplete_iff_intersectionComplete U κ).mpr h A hA)

/-- For a principal filter the arbitrary-signature and arbitrary-carrier
statement is fully universe polymorphic. -/
theorem embeds_of_principal {I : Type u} {A : Type v} (U : Ultrafilter I)
    (L : Language.{w,w'}) [L.Structure A] (h : ∃ i : I, U = pure i) :
    Embeds U L A := by
  obtain ⟨i,rfl⟩ := h
  exact embeds_of_fiberLarge (pure i) L (fiberLarge_pure i)

/-- Every carrier universe at least as large as the index universe gives the
same unbounded criterion. The positive direction separately handles *every*
carrier universe, including smaller ones, in `embeds_of_principal`. -/
def AllEmbedsHigher {I : Type u} (U : Ultrafilter I) : Prop :=
  ∀ (A : Type (max u v)) (L : Language.{w,w'}) (S : L.Structure A), @Embeds I U L A S

theorem allEmbedsHigher_iff_principal {I : Type u} (U : Ultrafilter I) :
    AllEmbedsHigher.{u,v,w,w'} U ↔ ∃ i : I, U = pure i := by
  constructor
  · intro h
    by_contra hn
    have hf : ¬ ∃ a : ULift.{v} I, ∀ᶠ i in (U : Filter I), (ULift.up i : ULift.{v} I) = a := by
      rintro ⟨a, ha⟩
      apply hn
      refine ⟨a.down, Ultrafilter.coe_injective ?_⟩
      rw [Ultrafilter.coe_pure]
      exact (U.neBot.eq_pure_iff).mpr (ha.mono fun _ hi => congrArg ULift.down hi)
    obtain ⟨o, _, hbad⟩ := bad_ordinal.{u,max u v,w,w'} U (fun i => ULift.up i) hf
    exact hbad (h o.ToType strictLanguage.{w,w'} (strictStructure o.ToType))
  · intro h A L S
    let : L.Structure A := S
    exact embeds_of_principal U L h

#print axioms allEmbedsHigher_iff_principal

#print axioms boundedCriterion_complete
#print axioms embeds_of_intersectionComplete
#print axioms embeds_of_principal

#print axioms boundedCriterion
#print axioms partitionComplete_iff_intersectionComplete
#print axioms allEmbeds_iff_principal

end Yago

