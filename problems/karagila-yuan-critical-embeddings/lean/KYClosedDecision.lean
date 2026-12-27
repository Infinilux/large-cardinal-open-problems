import Mathlib.SetTheory.Cardinal.Arithmetic

/-! A κ⁺-closed forcing decision argument, stated over an explicit
forcing interface. Smaller conditions are stronger. No actual forcing
name construction or extension model is asserted here. -/

namespace KYClosedDecision
open Cardinal
universe u v w
variable {J : Type u} {P : Type v} {V : Type w} [Preorder P]

/-- Any descending well-ordered chain of size ≤ κ below p has a lower
bound below p. Index types are in the universe of κ. -/
def ClosedThrough (P : Type v) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∀ (I : Type u) [LinearOrder I], WellFounded ((· < ·) : I → I → Prop) →
    #I ≤ κ → ∀ (p : P) (f : I → P), Antitone f → (∀ i, f i ≤ p) →
      ∃ q : P, q ≤ p ∧ ∀ i, q ≤ f i

section Decision

variable [LinearOrder J]

variable (p : P) (D : P → J → V → Prop)

def Ready (i : J) (prev : ∀ j, j < i → P) (q : P) : Prop :=
  q ≤ p ∧ (∀ j hj, q ≤ prev j hj) ∧ ∃ v, D q i v

noncomputable def chain (wf : WellFounded ((· < ·) : J → J → Prop)) : J → P :=
  haveI := Classical.propDecidable
  wf.fix fun i prev => if h : ∃ q, Ready p D i prev q then h.choose else p

theorem chain_eq (wf : WellFounded ((· < ·) : J → J → Prop)) (i : J) :
    chain p D wf i = (haveI := Classical.propDecidable; if h : ∃ q, Ready p D i (fun j _ => chain p D wf j) q
      then h.choose else p) := by
  classical
  unfold chain
  rw [WellFounded.fix_eq]

theorem chain_ready (wf : WellFounded ((· < ·) : J → J → Prop))
    {κ : Cardinal.{u}} (hJ : #J ≤ κ) (closure : ClosedThrough P κ)
    (dense : ∀ (q : P) i, ∃ (r : P) (v : V), r ≤ q ∧ D r i v) :
    ∀ i, Ready p D i (fun j _ => chain p D wf j) (chain p D wf i) := by
  classical
  intro i
  induction i using wf.induction with
  | h i ih =>
    let I := {j : J // j < i}
    let f : I → P := fun j => chain p D wf j.1
    have hI : #I ≤ κ := (Cardinal.mk_le_mk_of_subset (Set.subset_univ {j : J | j < i})).trans
      (by simpa using hJ)
    have hwf : WellFounded ((· < ·) : I → I → Prop) := InvImage.wf Subtype.val wf
    have hanti : Antitone f := by
      intro x y hxy
      rcases lt_or_eq_of_le hxy with hlt | rfl
      · exact (ih y.1 y.2).2.1 x.1 hlt
      · exact le_rfl
    have hbelow (j : I) : f j ≤ p := (ih j.1 j.2).1
    obtain ⟨q,hqp,hq⟩ := closure I hwf hI p f hanti hbelow
    obtain ⟨r,v,hrq,hDv⟩ := dense q i
    have hR : ∃ r, Ready p D i (fun j _ => chain p D wf j) r :=
      ⟨r,hrq.trans hqp,fun j hj => hrq.trans (hq ⟨j,hj⟩),v,hDv⟩
    rw [chain_eq p D wf i, dite_eq_left hR]
    exact hR.choose_spec

/-- Transfinite closure plus decision density makes the conditions which
decide every coordinate of a κ-short ground-indexed sequence dense. -/
theorem decide_all_dense (wf : WellFounded ((· < ·) : J → J → Prop))
    {κ : Cardinal.{u}} (hJ : #J ≤ κ) (closure : ClosedThrough P κ)
    (monotone : ∀ ⦃q r i v⦄, r ≤ q → D q i v → D r i v)
    (dense : ∀ (q : P) i, ∃ (r : P) (v : V), r ≤ q ∧ D r i v) :
    ∃ (q : P) (f : J → V), q ≤ p ∧ ∀ i, D q i (f i) := by
  classical
  have hready := chain_ready p D wf hJ closure dense
  have hanti : Antitone (chain p D wf) := by
    intro i j h
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (hready _).2.1 _ hlt
    · exact le_rfl
  obtain ⟨q,hqp,hq⟩ := closure J wf hJ p (chain p D wf) hanti (fun i => (hready i).1)
  let f : J → V := fun i => (hready i).2.2.choose
  exact ⟨q,f,hqp,fun i => monotone (hq i) ((hready i).2.2.choose_spec)⟩

/-- The bridge from decision density to a generic interpretation. To
conclude genuine ground membership, a concrete ground formalization
must show that a sequence given componentwise by a full decision
condition is represented in the ground. This is the last premise. -/
theorem interpreted_ground_sequence (wf : WellFounded ((· < ·) : J → J → Prop))
    {κ : Cardinal.{u}} (hJ : #J ≤ κ) (closure : ClosedThrough P κ)
    (monotone : ∀ ⦃q r i v⦄, r ≤ q → D q i v → D r i v)
    (dense : ∀ (q : P) i, ∃ (r : P) (v : V), r ≤ q ∧ D r i v)
    (G : Set P) (interpreted : J → V) (ground : Set (J → V))
    (meets : ∀ A : Set P, (∀ r : P, ∃ q ∈ A, q ≤ r) → ∃ q, q ∈ G ∧ q ∈ A)
    (sound : ∀ q ∈ G, ∀ i v, D q i v → interpreted i = v)
    (hasGroundCode : ∀ q f, (∀ i, D q i (f i)) → f ∈ ground) :
    interpreted ∈ ground := by
  let full : Set P := {q | ∃ f : J → V, ∀ i, D q i (f i)}
  have hfull (r : P) : ∃ q ∈ full, q ≤ r := by
    obtain ⟨q,f,hqr,hf⟩ := decide_all_dense r D wf hJ closure monotone dense
    exact ⟨q,⟨f,hf⟩,hqr⟩
  obtain ⟨q,hq,⟨f,hf⟩⟩ := meets full hfull
  have heq : interpreted = f := funext (fun i => sound q hq i (f i) (hf i))
  rw [heq]
  exact hasGroundCode q f hf

end Decision

/-- A subset whose membership agrees with a ground binary decision row
is exactly the subset coded by that row. The same lemma for arbitrary
values is just extensionality of functions. -/
theorem set_eq_of_binary_decisions {S : Set J} {f : J → Bool}
    (h : ∀ j, j ∈ S ↔ f j = true) :
    S = {j | f j = true} := Set.ext h

/-- If a successor-sized carrier cannot be the surjective image of the
ground κ carrier, it also cannot be the surjective image of any smaller
carrier. The ground covering map is required explicitly. -/
theorem not_surjective_of_cover {K C S : Type u} {cover : K → C}
    (hcover : Function.Surjective cover) (f : C → S)
    (hno : ¬ Function.Surjective (f ∘ cover)) : ¬ Function.Surjective f := by
  exact fun hf => hno (hf.comp hcover)

/-- Generic/ground bridge for the successor preservation argument.
The premise says that every relevant κ-indexed extension function with
values in the ground successor carrier agrees with a ground function.
That premise is weaker than "no new subsets of the successor". -/
theorem not_collapse_successor {K C S : Type u} {cover : K → C}
    (hcover : Function.Surjective cover) (groundMaps : Set (K → S))
    (noGroundSurjection : ∀ g ∈ groundMaps, ¬ Function.Surjective g)
    (f : C → S) (same : ∃ g ∈ groundMaps, f ∘ cover = g) : ¬ Function.Surjective f := by
  obtain ⟨g,hg,heq⟩ := same
  exact not_surjective_of_cover hcover f (fun hf => noGroundSurjection g hg (heq ▸ hf))

/-- A ground well-orderable smaller nonempty carrier has a ground cover
by κ. Combined with no new κ-indexed ordinal functions this prevents
any smaller ground carrier from collapsing the ground successor. -/
theorem exists_ground_cover {K C : Type u} [Nonempty C] (hC : #C ≤ #K) :
    ∃ cover : K → C, Function.Surjective cover := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hC
  let cover : K → C := fun x => if h : ∃ c, e c = x then h.choose else Classical.choice inferInstance
  refine ⟨cover,?_⟩
  intro c
  let h : ∃ c', e c' = e c := ⟨c,rfl⟩
  use e c
  change (if h : ∃ c', e c' = e c then h.choose else Classical.choice inferInstance) = c
  rw [dite_eq_left h]
  exact e.injective h.choose_spec

end KYClosedDecision

#print axioms KYClosedDecision.chain_ready
#print axioms KYClosedDecision.decide_all_dense
#print axioms KYClosedDecision.interpreted_ground_sequence
#print axioms KYClosedDecision.not_collapse_successor
#print axioms KYClosedDecision.exists_ground_cover
