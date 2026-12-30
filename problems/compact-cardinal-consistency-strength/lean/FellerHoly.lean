module

public import Selector
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# Feller–Holy Question 29, fourth bullet

We stop at the inaccessible-in-L lower bound. The inputs to the
collapse are the source filter-extension argument, the ordinary
elementary-submodel and Łoś calculations, and constructibility facts.
-/
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
namespace LocalCompactness

abbrev O := Ordinal.{0}

/-- U is only tested on sets in the small algebra. Its countable
intersection property quantifies over external sequences. -/
structure LocalPower where
  X : Type
  values : Type
  objects : Type
  mem : values → values → Prop
  foundation : WellFounded mem
  large : Set X → Prop
  countable : ∀ A : ℕ → Set X, (∀ n, large (A n)) → ∃ x, ∀ n, x ∈ A n
  rep : objects → X → values
  rel : objects → objects → Prop
  los : ∀ y z, rel y z → large {x | mem (rep y x) (rep z x)}

/-- No closure under sequences in the domain model is required. -/
theorem genuine (P : LocalPower) : WellFounded P.rel := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,h⟩
  obtain ⟨x,hx⟩ := P.countable (fun n => {x | P.mem (P.rep (f (n+1)) x) (P.rep (f n) x)})
    (fun n => P.los _ _ (h n))
  exact (wellFounded_iff_isEmpty_descending_chain.mp P.foundation).false
    ⟨fun n => P.rep (f n) x,hx⟩

def SmallSubsets (L : Set O → Prop) (a : O) (x : Set O) := x ⊆ Iio a ∧ L x

def Onto (S : Set O → Prop) (b : O) (f : Set O → O) :=
  (∀ x, S x → f x < b) ∧ ∀ y, y < b → ∃ x, S x ∧ f x = y

/-- The constructible strong-limit test is made with *all* ambient
maps on constructible subsets, so in particular rules out maps in L. -/
def InaccessibleInL (L : Set O → Prop) (c : Cardinal.{0}) :=
  ℵ₀ < c ∧ c.IsRegular ∧ ∀ a < c.ord, ¬ ∃ f, Onto (SmallSubsets L a) c.ord f

/-- K is κ.ord. All operations are restricted by their hypotheses.
Cofinal and power-set transfers ask for some reflected source witness
and its image. Arbitrary external functions need not belong to M. -/
structure Lift (K : O) (L : Set O → Prop) where
  j : O → O
  elementary : ∀ a b, a < b → b ≤ K → j a < j b
  small : ∀ a, a ≤ ω → a ≤ K → j a = a
  /-- The seed has order type d and contains j[κ] in order. -/
  seed : ∃ d < j K, ∃ r : O → O, (∀ a < K, r a < d) ∧ ∀ a b, a < b → b < K → r a < r b
  /-- Reflect a cofinal map of the actual cofinality into M.
  In the target the image map is cofinal in the moved ordinal. -/
  cofLift : ∀ b, b ≤ K → b.cof.ord < b →
    ∃ f g : O → O, (∀ i < b.cof.ord, f i < b ∧ g (j i) = j (f i)) ∧
      ∀ y < j b, ∃ i < j b.cof.ord, y ≤ g i
  /-- Levels of the constructible hierarchy on subsets of ordinals. -/
  level : O → Set O → Prop
  sound : ∀ δ x, level δ x → L x
  condensation : ∀ a < K, ∀ x, SmallSubsets L a x → level K x
  image : Set O → Set O
  imageBound : ∀ a < K, ∀ x, SmallSubsets (level K) a x → image x ⊆ Iio (j a)
  imageMem : ∀ a < K, ∀ x, SmallSubsets (level K) a x → ∀ i < a, j i ∈ image x ↔ i ∈ x
  /-- A true surjection on the indicated code is reflected into the
  domain model. Its image is onto in the transitive target. -/
  powerLift : ∀ a b, a < b → b ≤ K → (∃ f, Onto (SmallSubsets (level K) a) b f) →
    ∃ f g, Onto (SmallSubsets (level K) a) b f ∧
      Onto (SmallSubsets (level (j K)) (j a)) (j b) g ∧
      ∀ x, SmallSubsets (level K) a x → g (image x) = j (f x)

variable {K : O} {L : Set O → Prop} (E : Lift K L)

theorem moved : K < E.j K := by
  obtain ⟨d, dj, r, bound, inc⟩ := E.seed
  have step (b : O) (h : b < K) : b ≤ r b := by
    have wf : WellFounded (α := O) (· < ·) := wellFounded_lt
    induction b using wf.induction with
    | h b ih =>
      exact le_of_forall_lt fun a e => lt_of_le_of_lt (ih a e (e.trans h)) (inc a b e h)
  exact lt_of_le_of_lt (le_of_forall_lt fun a e => lt_of_le_of_lt (step a e) (bound a e)) dj

theorem critical : ∃ b ≤ K, ω < b ∧ b < E.j b ∧ ∀ i < b, E.j i = i := by
  let S := {a : O | a ≤ K ∧ a ≠ E.j a}
  obtain ⟨b, ⟨bk, ne⟩, minimal⟩ := wellFounded_lt.has_min S ⟨K,le_rfl,(moved E).ne⟩
  have fixpoint (i : O) (lt : i < b) : E.j i = i := by
    by_contra e
    exact minimal i ⟨lt.le.trans bk, Ne.symm e⟩ lt
  have ge : b ≤ E.j b := le_of_forall_lt fun i hi =>
    lt_of_eq_of_lt (fixpoint i hi).symm (E.elementary i b hi bk)
  exact ⟨b,bk,lt_of_not_ge (fun h => ne (E.small b h bk).symm),lt_of_le_of_ne ge ne,fixpoint⟩

variable {b : O}

theorem regular (bk : b ≤ K) (up : b < E.j b) (fixpoint : ∀ i < b, E.j i = i) :
    b.cof.ord = b := by
  refine le_antisymm (ord_cof_le _) (le_of_not_gt fun short => ?_)
  obtain ⟨f,g,agree,unbd⟩ := E.cofLift b bk short
  obtain ⟨i,hi,hg⟩ := unbd b up
  rw [fixpoint _ short] at hi
  obtain ⟨lt, eq⟩ := agree i hi
  rw [fixpoint i (hi.trans short), fixpoint _ lt] at eq
  exact (not_lt_of_ge hg) (eq.trans_lt lt)

/-- Every constructible subset of the fixed ordinal a already occurs
in the source level. No new subset of a can occur in the target level. -/
theorem strong (bk : b ≤ K) (up : b < E.j b) (fixpoint : ∀ i < b, E.j i = i) :
    ∀ a < b, ¬ ∃ f, Onto (SmallSubsets L a) b f := by
  intro a ab h
  have ak := ab.trans_le bk
  have full : SmallSubsets (E.level K) a = SmallSubsets L a := by
    funext x
    exact propext ⟨fun u => ⟨u.1,E.sound K x u.2⟩,fun u => ⟨u.1,E.condensation _ ak x u⟩⟩
  rw [← full] at h
  obtain ⟨f,g,src,tgt,commute⟩ := E.powerLift a b ab bk h
  obtain ⟨x, hx, gx⟩ := tgt.2 b up
  rw [fixpoint _ ab] at hx
  have xx : SmallSubsets (E.level K) a x := by
    rw [full]
    exact ⟨hx.1,E.sound _ x hx.2⟩
  have fixed : E.image x = x := by
    ext i
    by_cases ia : i < a
    · have e := E.imageMem a ak x xx i ia
      rw [fixpoint i (ia.trans ab)] at e
      exact e
    · have bound := E.imageBound a ak x xx
      rw [fixpoint a ab] at bound
      exact iff_of_false (fun m => ia (bound m)) (fun m => ia (hx.1 m))
  have low := src.1 x xx
  have eq := commute x xx
  rw [fixed, gx, fixpoint _ low] at eq
  exact low.ne eq.symm

theorem lower (κ : Cardinal.{0}) (J : Lift κ.ord L) :
    ∃ c ≤ κ, InaccessibleInL L c := by
  obtain ⟨a,ak,unc,up,fixpoint⟩ := critical J
  have h := regular J ak up fixpoint
  have size : ℵ₀ < a.cof := omega0_lt_ord.mp (by rw [h]; exact unc)
  refine ⟨a.cof, ord_le_ord.mp (h.le.trans ak), size, ⟨size.le, ?_⟩, ?_⟩
  · rw [h]
  · rw [h]
    exact strong J ak up fixpoint

/-- The source filter extension and small-model data, and the
elementarity statements after transitive collapse. The existence of
an actual collapse is established using the external intersection test. -/
structure Preparation (κ : Cardinal.{0}) (L : Set O → Prop) where
  power : LocalPower
  collapse : WellFounded power.rel → Nonempty (Lift κ.ord L)

theorem q29_fourth (D : Logic) (κ : Cardinal.{0}) (h : Compact D κ)
    (setup : Compact D κ → Nonempty (Preparation κ L)) : ∃ c ≤ κ, InaccessibleInL L c := by
  obtain ⟨P⟩ := setup h
  obtain ⟨J⟩ := P.collapse (genuine P.power)
  exact lower κ J

#print axioms genuine
#print axioms critical
#print axioms regular
#print axioms strong
#print axioms q29_fourth
end LocalCompactness
