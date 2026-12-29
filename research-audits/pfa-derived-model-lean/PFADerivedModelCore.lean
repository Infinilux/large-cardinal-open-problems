import Lean

/-!
# Core proof steps for the non-LSA derived-model bound

This module uses Lean 4.36.0 and does not require a second copy of Mathlib.
It verifies the finite-edit symmetry, the orbit-join incidence calculation,
and the final covering-matrix contradiction. The declared hypotheses are
explicit interfaces to the not-yet-formalized forcing and inner-model facts.
It does not formalize PFA, Woodin's derived-model theorem, or the full bound.
-/

namespace PFADerivedModel

universe u v w a b

section FiniteEdits

variable {I : Type u} {Val : I → Type v}

/-- A finite prescription, with genuinely dependent value sets at each coordinate. -/
structure Prescription (I : Type u) (Val : I → Type v) where
  support : List I
  value : (i : I) → Val i

def Fits (p : Prescription I Val) (g : (i : I) → Val i) : Prop :=
  ∀ i, i ∈ p.support → g i = p.value i

/-- Finite edits are expressed using a finite list of possible disagreements. -/
def FiniteEdit (g h : (i : I) → Val i) : Prop :=
  ∃ s : List I, ∀ i, i ∉ s → g i = h i

theorem finiteEdit_refl (g : (i : I) → Val i) : FiniteEdit g g :=
  ⟨[], fun _ _ => rfl⟩

theorem finiteEdit_symm {g h : (i : I) → Val i}
    (e : FiniteEdit g h) : FiniteEdit h g := by
  obtain ⟨s, hs⟩ := e
  exact ⟨s, fun i hi => (hs i hi).symm⟩

theorem finiteEdit_trans {g h k : (i : I) → Val i}
    (e : FiniteEdit g h) (f : FiniteEdit h k) : FiniteEdit g k := by
  obtain ⟨s, hs⟩ := e
  obtain ⟨t, ht⟩ := f
  refine ⟨s ++ t, ?_⟩
  intro i hi
  have hsi : i ∉ s := fun hm => hi (List.mem_append.mpr (Or.inl hm))
  have hti : i ∉ t := fun hm => hi (List.mem_append.mpr (Or.inr hm))
  exact (hs i hsi).trans (ht i hti)

noncomputable def patch (p : Prescription I Val) (g : (i : I) → Val i) :
    (i : I) → Val i := by
  classical
  exact fun i => if i ∈ p.support then p.value i else g i

theorem patch_fits (p : Prescription I Val) (g : (i : I) → Val i) :
    Fits p (patch p g) := by
  classical
  intro i hi
  simp [patch, hi]

theorem patch_is_edit (p : Prescription I Val) (g : (i : I) → Val i) :
    FiniteEdit g (patch p g) := by
  classical
  refine ⟨p.support, ?_⟩
  intro i hi
  simp [patch, hi]

/-- Swap two possible values at one collapse coordinate. -/
noncomputable def swapValue {X : Type u} (x y z : X) : X := by
  classical
  exact if z = x then y else if z = y then x else z

theorem swapValue_twice {X : Type u} (x y z : X) :
    swapValue x y (swapValue x y z) = z := by
  classical
  by_cases e : x = y
  · subst y
    by_cases h : z = x <;> simp [swapValue, h]
  · by_cases h : z = x
    · subst z
      simp [swapValue, Ne.symm e]
    · by_cases h' : z = y
      · subst z
        simp [swapValue, h]
      · simp [swapValue, h, h']

/-- The dependent coordinatewise permutation realizing the patch. -/
noncomputable def editAction (p : Prescription I Val) (g : (i : I) → Val i)
    (i : I) (z : Val i) : Val i := by
  classical
  exact if i ∈ p.support then swapValue (g i) (p.value i) z else z

theorem editAction_twice (p : Prescription I Val) (g : (i : I) → Val i)
    (i : I) (z : Val i) : editAction p g i (editAction p g i z) = z := by
  classical
  by_cases h : i ∈ p.support
  · simp [editAction, h, swapValue_twice]
  · simp [editAction, h]

theorem editAction_on_generic (p : Prescription I Val) (g : (i : I) → Val i) :
    (fun i => editAction p g i (g i)) = patch p g := by
  classical
  funext i
  by_cases h : i ∈ p.support <;> simp [editAction, patch, h, swapValue]

/-- Act on a finite collapse prescription without changing its support. -/
noncomputable def actOnPrescription (p : Prescription I Val)
    (g : (i : I) → Val i) (q : Prescription I Val) : Prescription I Val :=
  ⟨q.support, fun i => editAction p g i (q.value i)⟩

/-- The stronger prescription extends the older finite prescription on its
support, irrespective of irrelevant values off that support. -/
def Extends (q r : Prescription I Val) : Prop :=
  ∀ i, i ∈ r.support → i ∈ q.support ∧ q.value i = r.value i

theorem actOnPrescription_preserves_order (p q r : Prescription I Val)
    (g : (i : I) → Val i) :
    Extends (actOnPrescription p g q) (actOnPrescription p g r) ↔ Extends q r := by
  constructor
  · intro h i hi
    obtain ⟨hs, he⟩ := h i hi
    have hh := congrArg (editAction p g i) he
    exact ⟨hs, by simpa only [actOnPrescription, editAction_twice] using hh⟩
  · intro h i hi
    obtain ⟨hs, he⟩ := h i hi
    exact ⟨hs, congrArg (editAction p g i) he⟩

theorem actOnPrescription_twice (p q : Prescription I Val)
    (g : (i : I) → Val i) :
    actOnPrescription p g (actOnPrescription p g q) = q := by
  cases q
  simp only [actOnPrescription, Prescription.mk.injEq, true_and]
  funext i
  exact editAction_twice p g i _

def Dense (D : Prescription I Val → Prop) : Prop :=
  ∀ q, ∃ r, Extends r q ∧ D r

def Meets (D : Prescription I Val → Prop) (g : (i : I) → Val i) : Prop :=
  ∃ q, D q ∧ Fits q g

def GenericOver (Owned : (Prescription I Val → Prop) → Prop)
    (g : (i : I) → Val i) : Prop :=
  ∀ D, Owned D → Dense D → Meets D g

theorem pullback_dense (p : Prescription I Val) (g : (i : I) → Val i)
    {D : Prescription I Val → Prop} (hd : Dense D) :
    Dense (fun q => D (actOnPrescription p g q)) := by
  intro q
  obtain ⟨r, hr, hd'⟩ := hd (actOnPrescription p g q)
  refine ⟨actOnPrescription p g r, ?_, ?_⟩
  · apply (actOnPrescription_preserves_order p _ _ g).mp
    simpa only [actOnPrescription_twice] using hr
  · simpa only [actOnPrescription_twice] using hd'

/-- All dense sets in the given ground collection are still met after a
finite patch. Only separation/ownership of pullbacks is required here. -/
theorem genericOver_patch (Owned : (Prescription I Val → Prop) → Prop)
    (p : Prescription I Val) (g : (i : I) → Val i)
    (closed : ∀ D, Owned D → Owned (fun q => D (actOnPrescription p g q)))
    (hg : GenericOver Owned g) : GenericOver Owned (patch p g) := by
  intro D howned hd
  obtain ⟨q, hD, hq⟩ := hg _ (closed D howned) (pullback_dense p g hd)
  refine ⟨actOnPrescription p g q, hD, ?_⟩
  intro i hi
  symm
  change editAction p g i (q.value i) = patch p g i
  exact (congrArg (editAction p g i) (hq i hi).symm).trans
    (congrFun (editAction_on_generic p g) i)

/-- For a class of outcomes closed under finite edits, a class-invariant
predicate cannot get opposite answers on two nonempty basic regions. -/
theorem opposite_basic_answers_impossible
    (Good Test : ((i : I) → Val i) → Prop)
    (closed : ∀ {g h}, FiniteEdit g h → Good g → Good h)
    (invariant : ∀ {g h}, FiniteEdit g h → Good g → (Test g ↔ Test h))
    (p q : Prescription I Val)
    (positive : ∀ g, Good g → Fits p g → Test g)
    (negative : ∀ g, Good g → Fits q g → ¬ Test g)
    (g : (i : I) → Val i) (hg : Good g) (hp : Fits p g) : False := by
  have e := patch_is_edit q g
  have htest := (invariant e hg).mp (positive g hg hp)
  exact (negative _ (closed e hg) (patch_fits q g)) htest

/-- Only the first factor has to be fixed when the assertion is unchanged
by finite edits to the other factors. The genericity hypothesis is explicit. -/
theorem pin_first_component
    {J : Type w} {TailVal : J → Type a}
    (Good : ((i : I) → Val i) → ((i : I) → Val i) → ((j : J) → TailVal j) → Prop)
    (Test : ((i : I) → Val i) → ((i : I) → Val i) → ((j : J) → TailVal j) → Prop)
    (closed : ∀ h {k k' t t'}, FiniteEdit k k' → FiniteEdit t t' →
      Good h k t → Good h k' t')
    (invariant : ∀ h {k k' t t'}, FiniteEdit k k' → FiniteEdit t t' →
      Good h k t → (Test h k t ↔ Test h k' t'))
    (p q : Prescription I Val) (r : Prescription J TailVal)
    (basic : ∀ h k t, Good h k t → Fits p h → Fits q k → Fits r t → Test h k t)
    (h k : (i : I) → Val i) (t : (j : J) → TailVal j)
    (ok : Good h k t) (hp : Fits p h) : Test h k t := by
  have ek := patch_is_edit q k
  have et := patch_is_edit r t
  exact (invariant h ek et ok).mpr
    (basic h _ _ (closed h ek et ok) hp (patch_fits q k) (patch_fits r t))

end FiniteEdits

section SynchronizedProduct

variable {I : Type u} {Left : I → Type v} {Right : I → Type w}

/-- Split a synchronized prescription into its two coordinates. -/
def projectLeft (s : Prescription I (fun i => Left i × Right i)) :
    Prescription I Left := ⟨s.support, fun i => (s.value i).1⟩

def projectRight (s : Prescription I (fun i => Left i × Right i)) :
    Prescription I Right := ⟨s.support, fun i => (s.value i).2⟩

/-- Make the domains coincide by taking a common finite support. The total
background values of the input prescriptions already fill unused coordinates. -/
def synchronize (p : Prescription I Left) (q : Prescription I Right) :
    Prescription I (fun i => Left i × Right i) :=
  ⟨p.support ++ q.support, fun i => (p.value i, q.value i)⟩

theorem synchronize_extends_left (p : Prescription I Left) (q : Prescription I Right) :
    Extends (projectLeft (synchronize p q)) p := by
  intro i hi
  exact ⟨List.mem_append.mpr (Or.inl hi), rfl⟩

theorem synchronize_extends_right (p : Prescription I Left) (q : Prescription I Right) :
    Extends (projectRight (synchronize p q)) q := by
  intro i hi
  exact ⟨List.mem_append.mpr (Or.inr hi), rfl⟩

/-- Product-valued prescriptions give the dense synchronized copy of the
pair of finite-function forcings, with order reflected in both directions. -/
theorem synchronized_order_iff
    (s t : Prescription I (fun i => Left i × Right i)) :
    Extends s t ↔
      Extends (projectLeft s) (projectLeft t) ∧ Extends (projectRight s) (projectRight t) := by
  constructor
  · intro ht
    exact ⟨fun i hi => ⟨(ht i hi).1, congrArg Prod.fst (ht i hi).2⟩,
      fun i hi => ⟨(ht i hi).1, congrArg Prod.snd (ht i hi).2⟩⟩
  · rintro ⟨hl, hr⟩ i hi
    exact ⟨(hl i hi).1, Prod.ext (hl i hi).2 (hr i hi).2⟩

/-- Recode the value pairs using any specified coordinate bijections. In the
Levy collapse the remaining input is the ground cardinal equality α×ξ ≃ ξ. -/
def recodePrescription {Out : I → Type a}
    (f : (i : I) → (Left i × Right i) → Out i)
    (s : Prescription I (fun i => Left i × Right i)) : Prescription I Out :=
  ⟨s.support, fun i => f i (s.value i)⟩

theorem recode_preserves_order {Out : I → Type a}
    (f : (i : I) → (Left i × Right i) → Out i)
    (injective : ∀ i {x y}, f i x = f i y → x = y)
    (s t : Prescription I (fun i => Left i × Right i)) :
    Extends (recodePrescription f s) (recodePrescription f t) ↔ Extends s t := by
  constructor
  · intro h i hi
    exact ⟨(h i hi).1, injective i (h i hi).2⟩
  · intro h i hi
    exact ⟨(h i hi).1, congrArg (f i) (h i hi).2⟩

/-- Coordinatewise bijections realize an onto order equivalence, not
just an order embedding, for the dense synchronized forcing. -/
theorem recode_onto {Out : I → Type a}
    (f : (i : I) → (Left i × Right i) → Out i)
    (back : (i : I) → Out i → (Left i × Right i))
    (rightInv : ∀ i y, f i (back i y) = y) (q : Prescription I Out) :
    ∃ p, recodePrescription f p = q := by
  refine ⟨⟨q.support, fun i => back i (q.value i)⟩, ?_⟩
  cases q
  simp only [recodePrescription, Prescription.mk.injEq, true_and]
  funext i
  exact rightInv i _

end SynchronizedProduct

section OrbitJoin

variable {Code : Type v} {R : Type w}
variable {I : Type a} {Val : I → Type b}

def OrbitJoin (g : (i : I) → Val i)
    (Condition : ((i : I) → Val i) → Prop)
    (decodes : Code → ((i : I) → Val i) → Prop)
    (sectionSet : ((i : I) → Val i) → R → Prop) (c : Code) (z : R) : Prop :=
  ∃ h, FiniteEdit g h ∧ Condition h ∧ decodes c h ∧ sectionSet h z

/-- Invariance of the intrinsic definition, not invariance of any reduction name. -/
theorem orbitJoin_invariant {g g' : (i : I) → Val i} (edit : FiniteEdit g g')
    (Condition : ((i : I) → Val i) → Prop)
    (decodes : Code → ((i : I) → Val i) → Prop)
    (sectionSet : ((i : I) → Val i) → R → Prop) (c : Code) (z : R) :
    OrbitJoin g Condition decodes sectionSet c z ↔
      OrbitJoin g' Condition decodes sectionSet c z := by
  constructor
  · rintro ⟨h, hh, hp, hc, hz⟩
    exact ⟨h, finiteEdit_trans (finiteEdit_symm edit) hh, hp, hc, hz⟩
  · rintro ⟨h, hh, hp, hc, hz⟩
    exact ⟨h, finiteEdit_trans edit hh, hp, hc, hz⟩

/-- With a reduction for each edited outcome, one target set represents the
entire join, with no choice among reductions after the table is supplied. -/
theorem orbitJoin_from_table
    (g : (i : I) → Val i)
    (Condition : ((i : I) → Val i) → Prop)
    (decodes : Code → ((i : I) → Val i) → Prop)
    (sectionSet : ((i : I) → Val i) → R → Prop)
    (target : R → Prop) (table : ((i : I) → Val i) → R → R)
    (correct : ∀ h, FiniteEdit g h → Condition h →
      ∀ z, sectionSet h z ↔ target (table h z))
    (c : Code) (z : R) :
    OrbitJoin g Condition decodes sectionSet c z ↔
      ∃ h, FiniteEdit g h ∧ Condition h ∧ decodes c h ∧ target (table h z) := by
  constructor
  · rintro ⟨h, he, hp, hc, hz⟩
    exact ⟨h, he, hp, hc, (correct h he hp z).mp hz⟩
  · rintro ⟨h, he, hp, hc, hz⟩
    exact ⟨h, he, hp, hc, (correct h he hp z).mpr hz⟩

theorem orbitJoin_section
    (g : (i : I) → Val i)
    (Condition : ((i : I) → Val i) → Prop) (p : Condition g)
    (decodes : Code → ((i : I) → Val i) → Prop)
    (sectionSet : ((i : I) → Val i) → R → Prop)
    (c : Code) (dc : decodes c g)
    (unique : ∀ h, decodes c h → h = g) (z : R) :
    OrbitJoin g Condition decodes sectionSet c z ↔ sectionSet g z := by
  constructor
  · rintro ⟨h, _, _, hc, hz⟩
    simpa [unique h hc] using hz
  · intro hz
    exact ⟨g, finiteEdit_refl g, p, dc, hz⟩

/-- Evaluation of a single name in the edited first coordinate suffices.
The hypotheses name the common second and tail coordinates and the one
forcing check; no choice of a different name for each orbit member is used. -/
theorem orbitJoin_one_name
    {Second : Type u} {Tail : Type w}
    (g : (i : I) → Val i)
    (Condition : ((i : I) → Val i) → Prop)
    (decodes : Code → ((i : I) → Val i) → Prop)
    (sectionSet : ((i : I) → Val i) → R → Prop)
    (target : R → Prop)
    (second : Second) (tail : Tail)
    (evaluate : ((i : I) → Val i) → Second → Tail → R → R)
    (forcingCheck : ∀ h, FiniteEdit g h → Condition h →
      ∀ z, sectionSet h z ↔ target (evaluate h second tail z))
    (pick : Nat → (i : I) → Val i)
    (pick_ok : ∀ n, FiniteEdit g (pick n) ∧ Condition (pick n))
    (pick_total : ∀ h, FiniteEdit g h → Condition h → ∃ n, pick n = h)
    (c : Code) (z : R) :
    OrbitJoin g Condition decodes sectionSet c z ↔
      ∃ n, decodes c (pick n) ∧ target (evaluate (pick n) second tail z) := by
  constructor
  · rintro ⟨h, he, hp, hc, hz⟩
    obtain ⟨n, hn⟩ := pick_total h he hp
    exact ⟨n, hn.symm ▸ hc, hn.symm ▸ (forcingCheck h he hp z).mp hz⟩
  · rintro ⟨n, hc, hz⟩
    have h := pick_ok n
    exact ⟨pick n, h.1, h.2, hc, (forcingCheck _ h.1 h.2 _).mpr hz⟩

end OrbitJoin

section CoveringMatrix

variable {Stage : Type u} {Ord : Type v}

/-- The last step of the contradiction needs only forward covering and
backward covering after restriction to a designated column. -/
theorem covering_matrix_contradiction
    (le lt : Ord → Ord → Prop) (tau : Ord) (S : Ord → Prop)
    (K : Stage → Ord → Ord → Prop)
    (hcases : ∀ v, le v tau ∨ lt tau v)
    (forward : ∀ i v, le v tau → ∃ j, ∀ x, K i v x → K j tau x)
    (backward : ∀ i v, lt tau v → ∃ j, ∀ x, lt x tau → K i v x → K j tau x)
    (miss : ∀ i, ∃ x, S x ∧ lt x tau ∧ ¬ K i tau x)
    (range_cover : ∀ f : Stage → Ord,
      (∀ i, S (f i)) → ∃ i v, ∀ j, K i v (f j)) : False := by
  classical
  let f : Stage → Ord := fun i => Classical.choose (miss i)
  have hf (i : Stage) : S (f i) ∧ lt (f i) tau ∧ ¬ K i tau (f i) :=
    Classical.choose_spec (miss i)
  obtain ⟨i, v, covers⟩ := range_cover f (fun j => (hf j).1)
  rcases hcases v with hv | hv
  · obtain ⟨j, hj⟩ := forward i v hv
    exact (hf j).2.2 (hj (f j) (covers j))
  · obtain ⟨j, hj⟩ := backward i v hv
    exact (hf j).2.2 (hj (f j) (hf j).2.1 (covers j))

end CoveringMatrix

section MatrixAssembly

variable {Stage : Type u} {Ord : Type v} {Real : Type w}

/-- The actual proof takes images of the reals of bounded stages. -/
def stageImage (stageReals : Stage → Real → Prop) (F : Ord → Real → Option Ord)
    (i : Stage) (v x : Ord) : Prop :=
  ∃ r, stageReals i r ∧ F v r = some x

theorem stageImage_column (stageReals : Stage → Real → Prop)
    (F : Ord → Real → Option Ord) (lt : Ord → Ord → Prop)
    (surj : ∀ v x, lt x v → ∃ r, F v r = some x)
    (range : ∀ v r x, F v r = some x → lt x v)
    (exhaust : ∀ r, ∃ i, stageReals i r) (v x : Ord) :
    lt x v ↔ ∃ i, stageImage stageReals F i v x := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := surj v x hx
    obtain ⟨i, hi⟩ := exhaust r
    exact ⟨i, r, hi, hr⟩
  · rintro ⟨_, r, _, he⟩
    exact range v r x he

/-- The enumerations and lifted sequences are *internal* to D. The boundedness
hypothesis does not quantify over arbitrary external sequences as if they were
reals of D; this distinction matters when κ has countable cofinality. -/
theorem stageImage_transport (stageReals : Stage → Real → Prop)
    (F : Ord → Real → Option Ord) (lt : Ord → Ord → Prop)
    (ordSequenceInD : (Nat → Ord) → Prop)
    (realSequenceInD : (Nat → Real) → Prop)
    (enumerate : ∀ i v, ∃ d : Nat → Ord, ordSequenceInD d ∧
      ∀ x, stageImage stageReals F i v x → ∃ n, d n = x)
    (liftSequence : ∀ v d, ordSequenceInD d → ∃ a : Nat → Real,
      realSequenceInD a ∧ ∀ n, lt (d n) v → F v (a n) = some (d n))
    (boundSequence : ∀ a, realSequenceInD a → ∃ j, ∀ n, stageReals j (a n))
    (i : Stage) (v target : Ord) :
    ∃ j, ∀ x, lt x target → stageImage stageReals F i v x →
      stageImage stageReals F j target x := by
  obtain ⟨d, hd, hcover⟩ := enumerate i v
  obtain ⟨a, ha, hlift⟩ := liftSequence target d hd
  obtain ⟨j, hj⟩ := boundSequence a ha
  refine ⟨j, ?_⟩
  intro x hlt hx
  obtain ⟨n, hn⟩ := hcover x hx
  have hlt' : lt (d n) target := hn.symm ▸ hlt
  exact ⟨a n, hj n, (hlift n hlt').trans (congrArg some hn)⟩

/-- Rectangle (forward) covering follows from transport and the column range. -/
theorem stageImage_forward (stageReals : Stage → Real → Prop)
    (F : Ord → Real → Option Ord) (lt : Ord → Ord → Prop)
    (range : ∀ v r x, F v r = some x → lt x v)
    (trans : ∀ {x v w}, lt x v → lt v w → lt x w)
    (transport : ∀ i v target, ∃ j, ∀ x, lt x target →
      stageImage stageReals F i v x → stageImage stageReals F j target x)
    (i : Stage) (v target : Ord) (hvt : lt v target) :
    ∃ j, ∀ x, stageImage stageReals F i v x → stageImage stageReals F j target x := by
  obtain ⟨j, hj⟩ := transport i v target
  refine ⟨j, ?_⟩
  intro x hx
  obtain ⟨r, hr, he⟩ := hx
  exact hj x (trans (range v r x he) hvt) ⟨r, hr, he⟩

/-- The source's two column comparison directions fit the same transport
lemma. This is the contradiction at the stage-image interface. -/
theorem stageImage_covering_contradiction
    (stageReals : Stage → Real → Prop) (F : Ord → Real → Option Ord)
    (lt : Ord → Ord → Prop) (tau : Ord) (S : Ord → Prop)
    (cases_at_tau : ∀ v, v = tau ∨ lt v tau ∨ lt tau v)
    (range : ∀ v r x, F v r = some x → lt x v)
    (trans : ∀ {x v w}, lt x v → lt v w → lt x w)
    (transport : ∀ i v target, ∃ j, ∀ x, lt x target →
      stageImage stageReals F i v x → stageImage stageReals F j target x)
    (miss : ∀ i, ∃ x, S x ∧ lt x tau ∧ ¬ stageImage stageReals F i tau x)
    (range_cover : ∀ f : Stage → Ord, (∀ i, S (f i)) →
      ∃ i v, ∀ j, stageImage stageReals F i v (f j)) : False := by
  apply covering_matrix_contradiction (fun x y => x = y ∨ lt x y) lt tau S
    (stageImage stageReals F)
  · intro v
    rcases cases_at_tau v with he | hf | hb
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr hf)
    · exact Or.inr hb
  · intro i v hv
    rcases hv with he | hf
    · subst v
      exact ⟨i, fun _ h => h⟩
    · exact stageImage_forward stageReals F lt range trans transport i v tau hf
  · intro i v _
    exact transport i v tau
  · exact miss
  · exact range_cover

end MatrixAssembly

#print axioms orbitJoin_invariant
#print axioms orbitJoin_from_table
#print axioms orbitJoin_one_name
#print axioms opposite_basic_answers_impossible
#print axioms pin_first_component
#print axioms editAction_on_generic
#print axioms actOnPrescription_preserves_order
#print axioms covering_matrix_contradiction
#print axioms stageImage_column
#print axioms stageImage_transport
#print axioms stageImage_forward
#print axioms stageImage_covering_contradiction
#print axioms synchronize_extends_left
#print axioms synchronize_extends_right
#print axioms synchronized_order_iff
#print axioms recode_preserves_order
#print axioms recode_onto
#print axioms genericOver_patch

end PFADerivedModel
