import C81Forcing
import Mathlib.Topology.Closure

open FirstOrder FirstOrder.Language Set
open scoped Classical
namespace FraisseForcingSeparation
noncomputable section
variable {I S T X : Type} {pat : S → I → Prop} {pat' : T → I → Prop}

theorem extends_refl (p : Condition pat X) : Extends p p := by
  let _ : (L I).Structure ↥p.dom := p.str
  exact ⟨Language.Embedding.refl _ _,fun _ => rfl⟩

theorem extends_trans {p q r : Condition pat X} (h : Extends r q) (k : Extends q p) : Extends r p := by
  let _ : (L I).Structure ↥p.dom := p.str
  let _ : (L I).Structure ↥q.dom := q.str
  let _ : (L I).Structure ↥r.dom := r.str
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.comp f,fun x => (he (f x)).trans (hf x)⟩

/-- Every color admits a distinct alternative, so these actual source
Cohen posets are separative. -/
theorem separative (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s)
    {p q : Condition pat X} (h : ¬Extends q p) : ∃ r, Extends r q ∧ ¬Compatible r p := by
  rw [extends_iff hp] at h
  push Not at h
  obtain ⟨x,hx,hbad⟩ := h
  by_cases hq : x∈q.dom
  · refine ⟨q,extends_refl q,?_⟩
    intro hcomp
    exact hbad hq ((compatible_iff hp q p).mp hcomp x hq hx)
  · obtain ⟨s,hs⟩ := hs (col p ⟨x,hx⟩)
    let t : Condition pat X := mkCondition {x} (fun _ => s)
    have hqt : Agree q t := by
      intro y hy hyt
      have he : y=x := Finset.mem_singleton.mp hyt
      exact (hq (he ▸ hy)).elim
    obtain ⟨r,hrq,hrt⟩ := (compatible_iff hp q t).mpr hqt
    refine ⟨r,hrq,?_⟩
    intro hcomp
    obtain ⟨hr,hcol⟩ := (extends_iff hp r t).mp hrt x (Finset.mem_singleton_self x)
    have ht : col t ⟨x,Finset.mem_singleton_self x⟩=s := col_mk hp _ _ _
    have hcp := (compatible_iff hp r p).mp hcomp x hr hx
    exact hs (ht.symm.trans (hcol.symm.trans hcp))

/-- The actual downward forcing topology, with basic neighborhoods the
sets of stronger conditions. -/
def Down (A : Set (Condition pat X)) : Prop :=
  ∀ p∈A, ∀ q, Extends q p → q∈A

def cone (p : Condition pat X) : Set (Condition pat X) := {q | Extends q p}

theorem cone_down (p : Condition pat X) : Down (cone p) :=
  fun _ hp _ hq => extends_trans hq hp

@[instance_reducible] def forcingTopology (pat : S → I → Prop) (X : Type) : TopologicalSpace (Condition pat X) where
  IsOpen := Down
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter := fun _ _ hA hB p hp q hq => ⟨hA p hp.1 q hq,hB p hp.2 q hq⟩
  isOpen_sUnion := by
    intro U h p hp q hq
    obtain ⟨A,hA,hp⟩ := hp
    exact ⟨A,hA,h A hA p hp q hq⟩

/-- Topological complement-interior, i.e. the forcing negation of an
open set. This is defined on all sets, not abstract Boolean elements. -/
def neg (A : Set (Condition pat X)) : Set (Condition pat X) :=
  {p | ∀ q, Extends q p → q∉A}

theorem neg_down (A : Set (Condition pat X)) : Down (neg A) :=
  fun _ hp _ hq r hr => hp r (extends_trans hr hq)

/-- In the actual forcing topology, neg is exactly interior-complement. -/
theorem neg_eq_interior_compl (A : Set (Condition pat X)) :
    neg A = @interior _ (forcingTopology pat X) Aᶜ := by
  let _ : TopologicalSpace (Condition pat X) := forcingTopology pat X
  ext p
  constructor
  · intro h
    exact mem_interior.mpr ⟨cone p,fun q hq => h q hq,cone_down p,extends_refl p⟩
  · intro h q hq
    have hi : Down (interior Aᶜ) := by
      change IsOpen (interior Aᶜ)
      exact isOpen_interior
    exact interior_subset (hi p h q hq)

/-- Double negation is exactly interior of closure in that topology. -/
theorem negneg_regular (A : Set (Condition pat X)) :
    neg (neg A) = @interior _ (forcingTopology pat X) (@closure _ (forcingTopology pat X) A) := by
  let _ : TopologicalSpace (Condition pat X) := forcingTopology pat X
  rw [neg_eq_interior_compl,neg_eq_interior_compl,closure_eq_compl_interior_compl]

/-- Actual regular open subsets of the source forcing topology, ordered
by inclusion, as in source RO(P). -/
abbrev RO (pat : S → I → Prop) (X : Type) :=
  {A : Set (Condition pat X) // @interior _ (forcingTopology pat X) (@closure _ (forcingTopology pat X) A) = A}

theorem ro_down (A : RO pat X) : Down A.val := by
  rw [← A.property,← negneg_regular]
  exact neg_down _

instance : OrderBot (RO pat X) where
  bot := ⟨∅,by let _ : TopologicalSpace (Condition pat X) := forcingTopology pat X; simp⟩
  bot_le := fun _ => Set.empty_subset _

theorem ro_nonempty_iff (A : RO pat X) : A.val.Nonempty ↔ A≠⊥ := by
  constructor
  · rintro ⟨p,hp⟩ h
    rw [h] at hp
    exact hp
  · intro h
    by_contra hn
    exact h (Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hn))

/-- In a separative source poset the actual cone is regular open. -/
theorem cone_regular (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s) (p : Condition pat X) :
    neg (neg (cone p)) = cone p := by
  ext q
  constructor
  · intro h
    by_contra hnp
    obtain ⟨r,hrq,hinc⟩ := separative hp hs hnp
    have hneg : r∈neg (cone p) := fun t htr htp => hinc ⟨t,htr,htp⟩
    exact h r hrq hneg
  · intro h r hr hneg
    exact hneg r (extends_refl r) (extends_trans hr h)

def roCone (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s) (p : Condition pat X) : RO pat X :=
  ⟨cone p,(negneg_regular _).symm.trans (cone_regular hp hs p)⟩

theorem roCone_nonempty (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s) (p : Condition pat X) :
    (roCone hp hs p).val.Nonempty := ⟨p,extends_refl p⟩

theorem roCone_le_iff (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s) (p q : Condition pat X) :
    roCone hp hs p ≤ roCone hp hs q ↔ Extends p q := by
  constructor
  · intro h
    exact h (show p∈(roCone hp hs p).val from extends_refl p)
  · intro h t ht
    exact extends_trans ht h

theorem roCone_dense (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s) (U : RO pat X) (hU : U≠⊥) :
    ∃ p, roCone hp hs p ≤ U := by
  obtain ⟨p,hm⟩ := (ro_nonempty_iff U).mpr hU
  exact ⟨p,fun q hq => ro_down U p hm q hq⟩

/-- The actual regular-open poset isomorphism would transfer ccc,
using cones and their genuinely proved density. No abstract completion
presentation is assumed in this theorem. -/
theorem actual_ro_ccc_transfer (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s)
    (hp' : Function.Injective pat') (hs' : ∀ s : T, ∃ t, t≠s)
    (e : RO pat X ≃o RO pat' X) (hccc : CCC pat X) : CCC pat' X := by
  intro A ha
  have hne (a : ↥A) : e.symm (roCone hp' hs' a.val)≠⊥ := by
    intro h
    have h' := congrArg e h
    rw [e.apply_symm_apply,e.map_bot] at h'
    exact (ro_nonempty_iff _).mp (roCone_nonempty hp' hs' a.val) h'
  let f (a : ↥A) := (roCone_dense hp hs _ (hne a)).choose
  have hf (a : ↥A) : e (roCone hp hs (f a)) ≤ roCone hp' hs' a.val := by
    have h := e.monotone (roCone_dense hp hs _ (hne a)).choose_spec
    simpa using h
  have hnon (p : Condition pat X) : (e (roCone hp hs p)).val.Nonempty := by
    apply (ro_nonempty_iff _).mpr
    intro h
    have he := congrArg e.symm h
    rw [e.symm_apply_apply,e.symm.map_bot] at he
    exact (ro_nonempty_iff _).mp (roCone_nonempty hp hs p) he
  have hfi : Function.Injective f := by
    intro a b hab
    by_contra hne'
    obtain ⟨r,hr⟩ := hnon (f a)
    have hra : r ∈ (roCone hp' hs' a.val).val := hf a hr
    have hrb : r ∈ (roCone hp' hs' b.val).val := hf b (hab ▸ hr)
    exact ha a.property b.property (fun h => hne' (Subtype.ext h)) ⟨r,hra,hrb⟩
  have hpair : (Set.range f).Pairwise (fun p q => ¬Compatible p q) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hne' ⟨t,hta,htb⟩
    have hle1 := (e.monotone ((roCone_le_iff hp hs t (f a)).mpr hta)).trans (hf a)
    have hle2 := (e.monotone ((roCone_le_iff hp hs t (f b)).mpr htb)).trans (hf b)
    obtain ⟨r,hr⟩ := hnon t
    exact ha a.property b.property (fun h => hne' (congrArg f (Subtype.ext h))) ⟨r,hle1 hr,hle2 hr⟩
  let _ : Countable ↥(Set.range f) := hccc _ hpair
  have hinj : Function.Injective (fun a => (⟨f a,Set.mem_range_self a⟩ : ↥(Set.range f))) :=
    fun a b h => hfi (congrArg Subtype.val h)
  exact hinj.countable

theorem actual_ro_not_isomorphic (hp : Function.Injective pat) (hs : ∀ s : S, ∃ t, t≠s)
    (hp' : Function.Injective pat') (hs' : ∀ s : T, ∃ t, t≠s)
    (hccc : CCC pat X) (hnc : ¬CCC pat' X) : ¬Nonempty (RO pat X ≃o RO pat' X) := by
  rintro ⟨e⟩
  exact hnc (actual_ro_ccc_transfer hp hs hp' hs' e hccc)

#print axioms negneg_regular
#print axioms roCone_dense
#print axioms actual_ro_not_isomorphic
end
end FraisseForcingSeparation
