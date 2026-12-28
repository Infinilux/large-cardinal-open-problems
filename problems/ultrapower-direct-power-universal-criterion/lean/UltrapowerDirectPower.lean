import Mathlib.ModelTheory.Ultraproducts
import Mathlib.SetTheory.Cardinal.Ordinal

/-! Teixeira Yago, *Embeddings, ultrapowers and direct powers*, v3, Open Problem 2.
Actual ultrapower quotient and actual pointwise direct power structure. -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped Cardinal

namespace UltrapowerDirectPower
universe u v w l₁ l₂
variable {I : Type u} (U : Ultrafilter I)

abbrev UP (A : Type v) := (U : Filter I).Product (fun _ => A)

@[instance_reducible] def DirectStructure (L : Language.{l₁,l₂}) (A : Type*) [L.Structure A] :
    L.Structure (I → A) where
  funMap f x i := funMap f (fun j => x j i)
  RelMap r x := ∀ i, RelMap r (fun j => x j i)

def StrictLanguage : Language.{0,0} :=
  ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

def strictRel : StrictLanguage.Relations 2 := ⟨rfl⟩

@[instance_reducible] def StrictStructure (A : Type*) [LT A] : StrictLanguage.Structure A where
  funMap := fun {_} e => e.elim
  RelMap := fun {n} r x =>
    x ⟨0, by have := r.down; omega⟩ < x ⟨1, by have := r.down; omega⟩

/-- The strict-order relation is interpreted pointwise in direct powers. -/
theorem strict_rel_direct {A : Type v} [LT A] (x : Fin 2 → I → A) :
    @RelMap StrictLanguage (I → A) (letI := StrictStructure A; DirectStructure (I := I) StrictLanguage A) 2 strictRel x ↔
      ∀ i, x 0 i < x 1 i := Iff.rfl

/-- The actual quotient's strict-order relation is eventual strict order. -/
theorem strict_rel_up {A : Type v} [LT A] (f g : I → A) :
    letI := StrictStructure A
    RelMap (M := UP U A) strictRel ![(f : UP U A),(g : UP U A)] ↔ ∀ᶠ i in U, f i < g i := by
  let := StrictStructure A
  have h := relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ : I => A)) strictRel ![f,g]
  have e : (fun i : Fin 2 => (![f,g] i : UP U A)) = ![(f : UP U A),(g : UP U A)] := by
    funext i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have hh : (RelMap (M := UP U A) strictRel (fun i : Fin 2 => (![f,g] i : UP U A))) ↔
      ∀ᶠ i in U, f i < g i := h
  exact (congrArg (fun v : Fin 2 → UP U A => RelMap strictRel v) e).symm ▸ hh

/-- A κ^+-complete ultrafilter, in the equivalent partition/fiber form
of the original paper's Proposition 3.2. -/
def FiberComplete (k : Cardinal.{v}) : Prop :=
  ∀ (A : Type v), #A ≤ k → ∀ f : I → A, ∃ a : A, ∀ᶠ i in U, f i = a

/-- Failure at a type A gives a cofinal ultrapower element over some ordinal
with cardinality at most that of A. The least eventual *ordinal bound* avoids
needing a separately chosen minimal cardinal partition. -/
theorem no_fiber_cofinal {A : Type v} (f : I → A)
    (nf : ∀ a : A, ¬ ∀ᶠ i in U, f i = a) :
    ∃ o : Ordinal.{v}, o ≤ (#A).ord ∧ ∃ g : I → o.ToType,
      ∀ x : o.ToType, ∀ᶠ i in U, x < g i := by
  classical
  let e : A ≃ (#A).ord.ToType := Classical.choice (Cardinal.eq.mp (by simp))
  let F : I → Ordinal.{v} := fun i => (Ordinal.ToType.toOrd (e (f i))).val
  let S : Set Ordinal.{v} := {o | ∀ᶠ i in U, F i < o}
  have hF : (#A).ord ∈ S := Filter.Eventually.of_forall fun i => (Ordinal.ToType.toOrd (e (f i))).property
  have Sne : S.Nonempty := ⟨_,hF⟩
  let o := wellFounded_lt.min S Sne
  have op : o ∈ S := wellFounded_lt.min_mem S Sne
  have ob : ∀ x : Ordinal.{v}, x < o → ¬ x ∈ S := by
    intro x hx hxs
    exact (wellFounded_lt.not_lt_min S hxs) hx
  have nfe (x : Ordinal.{v}) : ¬∀ᶠ i in U, F i = x := by
    intro hx
    obtain ⟨i,hi⟩ := hx.exists
    exact nf (f i) (hx.mono fun j hj =>
      e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext (hj.trans hi.symm))))
  have upper (x : Ordinal.{v}) (hx : x < o) : ∀ᶠ i in U, x < F i := by
    rcases U.em (fun i => x < F i) with h | h
    · exact h
    · exfalso
      have hn : ∀ᶠ i in U, F i ≠ x := Ultrafilter.eventually_not.mpr (nfe x)
      have hh : x ∈ S := (h.and hn).mono fun i hi => lt_of_le_of_ne (le_of_not_gt hi.1) hi.2
      exact ob x hx hh
  have op' : ∀ᶠ i in U, F i < o := op
  obtain ⟨i₀,hi₀⟩ := op'.exists
  let c : o.ToType := Ordinal.ToType.mk ⟨F i₀,hi₀⟩
  let g : I → o.ToType := fun i => if hi : F i < o then
    Ordinal.ToType.mk ⟨F i,hi⟩ else c
  refine ⟨o, ?_, g, ?_⟩
  · exact le_of_not_gt (fun h => ob _ h hF)
  · intro x
    have hx : (Ordinal.ToType.toOrd x).val < o := (Ordinal.ToType.toOrd x).property
    apply (op'.and (upper _ hx)).mono
    intro i hi
    have hgi : Ordinal.ToType.toOrd (g i) = ⟨F i,hi.1⟩ := by simp [g,hi.1]
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change Ordinal.ToType.toOrd x < Ordinal.ToType.toOrd (g i)
    rw [hgi]
    exact hi.2

/-- The diagonal into the actual ultrapower. -/
def diag (A : Type v) (a : A) : UP U A := ((fun _ : I => a) : I → A)

theorem diag_injective (A : Type v) : Function.Injective (diag U A) := by
  intro a b hab
  have h : ∀ᶠ _ : I in U, a = b := Quotient.exact' hab
  exact Filter.Eventually.exists h |>.choose_spec

theorem diag_surj {A : Type v} (hf : ∀ f : I → A, ∃ a, ∀ᶠ i in U, f i = a) :
    Function.Surjective (diag U A) := by
  intro q
  induction q using Quotient.inductionOn with
  | h f =>
    obtain ⟨a,ha⟩ := hf f
    exact ⟨a, (Quotient.sound' ha).symm⟩

/-- Every element is constant for a complete ultrafilter at this cardinal,
and the inverse diagonal followed by the direct diagonal is a genuine
embedding in every finitary language. -/
theorem fiber_embedding (L : Language.{l₁,l₂}) (A : Type v) [L.Structure A]
    (hf : ∀ f : I → A, ∃ a, ∀ᶠ i in U, f i = a) :
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A)) := by
  classical
  let := DirectStructure (I := I) L A
  let e : A ≃ UP U A := Equiv.ofBijective _ ⟨diag_injective U A,diag_surj U hf⟩
  have de : ∀ a : A, e a = diag U A a := fun _ => rfl
  refine ⟨{ toFun := fun q _ => e.symm q
            inj' := fun x y h => e.symm.injective (by
              obtain ⟨i⟩ : Nonempty I := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)).choose⟩
              exact congrFun h i)
            map_fun' := ?_
            map_rel' := ?_ }⟩
  · intro n f x
    have ex : x = fun j => diag U A (e.symm (x j)) := by
      funext j
      exact (e.apply_symm_apply (x j)).symm
    have he : funMap f x = diag U A (funMap f (e.symm ∘ x)) := by
      conv_lhs => rw [ex]
      exact Ultraproduct.funMap_cast f (fun j _ => e.symm (x j))
    funext i
    change e.symm (funMap f x) = funMap f (e.symm ∘ x)
    rw [he, ←de, Equiv.symm_apply_apply]
  · intro n r x
    have ex : x = fun j => diag U A (e.symm (x j)) := by
      funext j; exact (e.apply_symm_apply (x j)).symm
    have he : RelMap r x ↔ RelMap r (e.symm ∘ x) := by
      conv_lhs => rw [ex]
      exact (relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ : I => A)) r
        (fun j _ => e.symm (x j))).trans eventually_const
    change (∀ i : I, RelMap r (e.symm ∘ x)) ↔ RelMap r x
    have ne : Nonempty I := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)).choose⟩
    exact ⟨fun h => he.mpr (h ne.some),fun h _ => he.mp h⟩

/-- No embedding into the direct power exists for an ordinal with a cofinal
ultrapower element. Projecting along one coordinate is strictly increasing
on the diagonal but places its entire image below the extra element. -/
theorem ordinal_obstruction (o : Ordinal.{v}) (g : I → o.ToType)
    (cofinal : ∀ x : o.ToType, ∀ᶠ i in U, x < g i) :
    letI := StrictStructure o.ToType
    letI := DirectStructure (I := I) StrictLanguage o.ToType
    IsEmpty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType)) := by
  let := StrictStructure o.ToType
  let := DirectStructure (I := I) StrictLanguage o.ToType
  classical
  refine ⟨fun e => ?_⟩
  obtain ⟨i₀,_⟩ := Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)
  let h : o.ToType → o.ToType := fun a => e (diag U o.ToType a) i₀
  have mono : StrictMono h := by
    intro a b hab
    have hs := (strict_rel_up U (A := o.ToType) (fun _ => a) (fun _ => b)).mpr (Eventually.of_forall fun _ => hab)
    have he := (e.map_rel strictRel ![diag U o.ToType a,diag U o.ToType b]).mpr hs
    exact (strict_rel_direct _).mp he i₀
  have all (a : o.ToType) : h a < e (g : UP U o.ToType) i₀ := by
    have hs := (strict_rel_up U (A := o.ToType) (fun _ => a) g).mpr (cofinal a)
    have he := (e.map_rel strictRel ![diag U o.ToType a,(g : UP U o.ToType)]).mpr hs
    exact (strict_rel_direct _).mp he i₀
  let x : o.ToType := e (g : UP U o.ToType) i₀
  exact (not_lt_of_ge (mono.le_apply (x := x))) (all x)

/-- Foundation-language embedding property at a fixed cardinality bound. -/
def AllEmbeddings (k : Cardinal.{v}) : Prop :=
  ∀ (L : Language.{0,0}) (A : Type v) [L.Structure A], #A ≤ k →
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A))

/-- Testing only genuine ordinal well-orders in one binary relation
language suffices. -/
def OrdinalEmbeddings (k : Cardinal.{v}) : Prop :=
  ∀ o : Ordinal.{v}, o.card ≤ k →
    letI := StrictStructure o.ToType
    letI := DirectStructure (I := I) StrictLanguage o.ToType
    Nonempty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))

theorem bounded_universal (k : Cardinal.{v}) :
    OrdinalEmbeddings U k ↔ FiberComplete U k := by
  constructor
  · intro h A hA f
    by_contra! hn
    obtain ⟨o,ho,g,hg⟩ := no_fiber_cofinal U f (fun a => Ultrafilter.eventually_not.mp (hn a))
    have hcard : o.card ≤ #A := by simpa using Ordinal.card_le_card ho
    exact (ordinal_obstruction U o g hg).false (Classical.choice (h o (hcard.trans hA)))
  · intro h o ho
    let := StrictStructure o.ToType
    exact fiber_embedding U StrictLanguage o.ToType (h _ (by simpa using ho))

theorem general_universal (k : Cardinal.{v}) :
    AllEmbeddings U k ↔ FiberComplete U k := by
  constructor
  · intro h
    apply (bounded_universal U k).mp
    intro o ho
    let := StrictStructure o.ToType
    exact h StrictLanguage o.ToType (by simpa using ho)
  · intro h L A inst hA
    exact fiber_embedding U L A (h A hA)

/-- Usual κ^+-completeness: intersections of any family of at most κ
members of the ultrafilter are still members. -/
def FamilyComplete (k : Cardinal.{v}) : Prop :=
  ∀ (J : Type v), #J ≤ k → ∀ (p : J → I → Prop),
    (∀ j, ∀ᶠ i in U, p j i) → ∀ᶠ i in U, ∀ j, p j i

theorem complete_iff (k : Cardinal.{v}) :
    FiberComplete U k ↔ FamilyComplete U k := by
  classical
  constructor
  · intro hf J hj p hp
    rcases U.em (fun i => ∀ j, p j i) with h | h
    · exact h
    · exfalso
      have hc : ∀ᶠ i in U, ∃ j, ¬ p j i := h.mono fun _ hh => not_forall.mp hh
      obtain ⟨i₀,h₀⟩ := hc.exists
      obtain ⟨j₀,_⟩ := h₀
      let f : I → J := fun i => if h' : ∃ j, ¬ p j i then Classical.choose h' else j₀
      obtain ⟨j,hj'⟩ := hf J hj f
      have hfalse : ∀ᶠ _ : I in U, False := (hc.and (hj'.and (hp j))).mono fun i hi => by
        have hv : ¬p (f i) i := by
          dsimp [f]; rw [dite_eq_left hi.1]; exact Classical.choose_spec hi.1
        exact hv (hi.2.1.symm ▸ hi.2.2)
      exact hfalse.exists.choose_spec
  · intro h A hA f
    by_contra! hnf
    have hfalse : ∀ᶠ _ : I in U, False :=
      (h A hA (fun a i => f i ≠ a) hnf).mono fun i hi => hi (f i) rfl
    exact hfalse.exists.choose_spec

theorem sharp_completeness (k : Cardinal.{v}) :
    (AllEmbeddings U k ↔ FamilyComplete U k) ∧
    (OrdinalEmbeddings U k ↔ FamilyComplete U k) :=
  ⟨(general_universal U k).trans (complete_iff U k),
    (bounded_universal U k).trans (complete_iff U k)⟩

/-- A nonprincipal ultrafilter already fails on an ordinal of cardinality
at most that of its index set. Principal ultrafilters are handled for
any language and any type, even in independent Lean universes. -/
theorem principal_all (U : Ultrafilter I) (hp : ∃ i, U = pure i)
    (L : Language.{l₁,l₂}) (A : Type v) [L.Structure A] :
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A)) := by
  obtain ⟨i,rfl⟩ := hp
  exact fiber_embedding _ L A (fun f => ⟨f i, by simp⟩)

theorem all_iff_principal :
    (∀ k : Cardinal.{u}, AllEmbeddings U k) ↔ ∃ i, U = pure i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (general_universal U (#I)).mp (h (#I)) I le_rfl id
    exact ⟨i, Ultrafilter.ext (fun s => by
      rw [Ultrafilter.mem_pure]
      constructor
      · intro hs
        have hh : ∀ᶠ x in U, x ∈ s ∧ x = i := (show ∀ᶠ x in U, x ∈ s from hs).and hi
        obtain ⟨x,hx,he⟩ := hh.exists
        exact he ▸ hx
      · intro hs
        exact hi.mono (fun x hx => by have he : x = i := hx; exact he.symm ▸ hs))⟩
  · intro h k L A inst _
    exact principal_all U h L A

/-- The same nonprincipal ultrafilter also embeds its ultrapower of an
otherwise identical binary relational structure, interpreting the sole
binary predicate as empty. -/
@[instance_reducible] def EmptyRelStructure (A : Type*) : StrictLanguage.Structure A where
  funMap := fun {_} e => e.elim
  RelMap := fun {_} _ _ => False

theorem empty_rel_embedding (A : Type v) :
    letI := EmptyRelStructure A
    letI := DirectStructure (I := I) StrictLanguage A
    Nonempty ((UP U A) ↪[StrictLanguage] (I → A)) := by
  let := EmptyRelStructure A
  let := DirectStructure (I := I) StrictLanguage A
  classical
  refine ⟨{ toEmbedding := @Function.Embedding.quotientOut (I → A) ((U : Filter I).productSetoid (fun _ : I => A))
            map_fun' := fun {_} f _ => f.elim
            map_rel' := ?_ }⟩
  intro n r x
  have e : x = (fun j => ((Quotient.out (s := (U : Filter I).productSetoid (fun _ : I => A)) (x j) : I → A) : UP U A)) := by
    funext j
    exact (Quotient.out_eq (x j)).symm
  have hf : ¬RelMap r x := by
    rw [e]
    have hh := relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ : I => A)) r
      (fun j => Quotient.out (x j))
    exact fun h => by
      have hfalse : ∀ᶠ _ : I in U, False := hh.mp h
      exact hfalse.exists.choose_spec
  have ne : Nonempty I := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := (U : Filter I)) fun _ => True.intro)).choose⟩
  have hg : ¬ RelMap (M := I → A) r (@Function.Embedding.quotientOut (I → A) ((U : Filter I).productSetoid (fun _ : I => A)) ∘ x) :=
    fun h => h ne.some
  exact iff_of_false hg hf

/-- Same language and same underlying cardinal, opposite outcomes. -/
theorem nonprincipal_two_outcomes (hn : ¬∃ i, U = pure i) :
    ∃ o : Ordinal.{u}, o.card ≤ #I ∧
        (letI := StrictStructure o.ToType
         letI := DirectStructure (I := I) StrictLanguage o.ToType
         IsEmpty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))) ∧
        (letI := EmptyRelStructure o.ToType
         letI := DirectStructure (I := I) StrictLanguage o.ToType
         Nonempty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))) := by
  have hnid : ∀ i : I, ¬∀ᶠ x in U, id x = i := by
    intro i hi
    apply hn
    exact ⟨i, Ultrafilter.ext (fun s => by
      rw [Ultrafilter.mem_pure]
      constructor
      · intro hs
        obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x in U, x ∈ s from hs).and hi).exists
        exact he ▸ hx
      · intro hs
        exact hi.mono (fun x hx => by have he : x = i := hx; exact he.symm ▸ hs))⟩
  obtain ⟨o,ho,g,hg⟩ := no_fiber_cofinal U id hnid
  exact ⟨o,by simpa using Ordinal.card_le_card ho,ordinal_obstruction U o g hg,empty_rel_embedding U o.ToType⟩

/-- Even restricting to ordinals ≤ the initial ordinal κ is enough, in
the exact literal scope of the paper's stated strengthening. -/
def InitialOrdinalEmbeddings (k : Cardinal.{v}) : Prop :=
  ∀ o : Ordinal.{v}, o ≤ k.ord →
    letI := StrictStructure o.ToType
    letI := DirectStructure (I := I) StrictLanguage o.ToType
    Nonempty ((UP U o.ToType) ↪[StrictLanguage] (I → o.ToType))

theorem initial_ordinals_suffice (k : Cardinal.{v}) :
    InitialOrdinalEmbeddings U k ↔ FamilyComplete U k := by
  rw [← complete_iff]
  constructor
  · intro h A hA f
    by_contra! hn
    obtain ⟨o,ho,g,hg⟩ := no_fiber_cofinal U f (fun a => Ultrafilter.eventually_not.mp (hn a))
    exact (ordinal_obstruction U o g hg).false ((h o (ho.trans (Cardinal.ord_le_ord.mpr hA))).some)
  · intro h o ho
    exact (bounded_universal U k).mpr h o (by simpa using Ordinal.card_le_card ho)

/-- The sufficient half is universe-polymorphic in **both** symbol sorts,
so even very large finitary signatures are allowed. -/
theorem complete_any_language (k : Cardinal.{v}) (h : FamilyComplete U k)
    (L : Language.{l₁,l₂}) (A : Type v) [L.Structure A] (hA : #A ≤ k) :
    letI := DirectStructure (I := I) L A
    Nonempty ((UP U A) ↪[L] (I → A)) :=
  fiber_embedding U L A ((complete_iff U k).mpr h A hA)

#print axioms initial_ordinals_suffice
#print axioms complete_any_language
#print axioms complete_iff
#print axioms sharp_completeness
#print axioms principal_all
#print axioms all_iff_principal
#print axioms empty_rel_embedding
#print axioms nonprincipal_two_outcomes
#print axioms diag_injective
#print axioms diag_surj
#print axioms fiber_embedding
#print axioms ordinal_obstruction
#print axioms bounded_universal
#print axioms general_universal
#print axioms no_fiber_cofinal
end UltrapowerDirectPower
