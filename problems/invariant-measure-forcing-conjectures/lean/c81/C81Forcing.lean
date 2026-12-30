import C81Class
import C81Delta

open FirstOrder FirstOrder.Language CategoryTheory Set
open scoped Classical
namespace FraisseForcingSeparation
noncomputable section
variable {I S X : Type} {pat : S → I → Prop}

/-- The source conditions are native finite labelled K-structures. -/
structure Condition (pat : S → I → Prop) (X : Type) where
  dom : Finset X
  str : (L I).Structure ↥dom
  mem : @Bundled.of (L I).Structure ↥dom str ∈ K pat

/-- Extract the color from membership in the native age, not as extra
forcing data. Uniqueness follows from injectivity of the pattern. -/
def col (p : Condition pat X) : ↥p.dom → S :=
  ((mem_iff_coloring pat _).mp p.mem).2.choose

theorem col_spec (p : Condition pat X) (i : I) (x : ↥p.dom) :
    @atom I ↥p.dom p.str i x ↔ pat (col p x) i :=
  ((mem_iff_coloring pat _).mp p.mem).2.choose_spec i x

def mkCondition (d : Finset X) (c : ↥d → S) : Condition pat X :=
  ⟨d,coloredStructure pat c,(mem_iff_coloring pat _).mpr
    ⟨inferInstanceAs (Finite ↥d),c,fun i x => atom_of pat c x i⟩⟩

theorem col_mk (hp : Function.Injective pat) (d : Finset X) (c : ↥d → S) (x : ↥d) :
    col (mkCondition (pat:=pat) d c) x=c x := by
  apply hp
  funext i
  apply propext
  exact (col_spec (mkCondition d c) i x).symm.trans (atom_of pat c x i)

/-- Reverse extension of actual finite relational structures, preserving
vertex labels, exactly the source Cohen order. -/
def Extends (q p : Condition pat X) : Prop :=
  ∃ e : @(L I).Embedding ↥p.dom ↥q.dom p.str q.str, ∀ x, (e x).val=x.val

theorem extends_iff (hp : Function.Injective pat) (q p : Condition pat X) : Extends q p ↔
    ∀ (x : X) (hx : x∈p.dom), ∃ hq : x∈q.dom, col q ⟨x,hq⟩=col p ⟨x,hx⟩ := by
  constructor
  · rintro ⟨e,he⟩ x hx
    have hq : x∈q.dom := by
      have h0 := (e ⟨x,hx⟩).property
      simpa only [he] using h0
    refine ⟨hq,?_⟩
    have hval : (e ⟨x,hx⟩) = ⟨x,hq⟩ := Subtype.ext (he ⟨x,hx⟩)
    apply hp
    funext i
    apply propext
    have hh := @embedding_atom I ↥p.dom ↥q.dom p.str q.str e i ⟨x,hx⟩
    rw [hval] at hh
    exact (col_spec q i ⟨x,hq⟩).symm.trans (hh.trans (col_spec p i ⟨x,hx⟩))
  · intro h
    let _ : (L I).Structure ↥p.dom := p.str
    let _ : (L I).Structure ↥q.dom := q.str
    let f : ↥p.dom ↪ ↥q.dom := ⟨fun x => ⟨x.val,(h x.val x.property).choose⟩,
      fun x y he => Subtype.ext (congrArg (fun z : ↥q.dom => z.val) he)⟩
    refine ⟨unaryEmbedding f ?_,fun _ => rfl⟩
    intro i x
    have he : col q (f x) = col p x := (h x.val x.property).choose_spec
    exact (col_spec q i (f x)).trans ((by rw [he] : pat (col q (f x)) i ↔ pat (col p x) i).trans
      (col_spec p i x).symm)

def Agree (p q : Condition pat X) : Prop :=
  ∀ x (hp : x∈p.dom) (hq : x∈q.dom), col p ⟨x,hp⟩=col q ⟨x,hq⟩

def Compatible (p q : Condition pat X) : Prop := ∃ t, Extends t p ∧ Extends t q

/-- Compatibility is exactly agreement on the intersection of finite
supports. If they agree we form the literal union structure. -/
theorem compatible_iff (hp : Function.Injective pat) (p q : Condition pat X) : Compatible p q ↔ Agree p q := by
  constructor
  · rintro ⟨t,htp,htq⟩ x hx hy
    obtain ⟨hx',he⟩ := (extends_iff hp t p).mp htp x hx
    obtain ⟨hy',hf⟩ := (extends_iff hp t q).mp htq x hy
    exact he.symm.trans hf
  · intro h
    let d := p.dom ∪ q.dom
    let c (x : ↥d) : S := if hx : x.val∈p.dom then col p ⟨x.val,hx⟩ else
      col q ⟨x.val,(Finset.mem_union.mp x.property).resolve_left hx⟩
    let t := mkCondition (pat:=pat) d c
    refine ⟨t,(extends_iff hp t p).mpr ?_,(extends_iff hp t q).mpr ?_⟩
    · intro x hx
      refine ⟨Finset.mem_union_left _ hx,?_⟩
      change col (mkCondition d c) ⟨x,Finset.mem_union_left _ hx⟩ = _
      exact (col_mk hp d c ⟨x,Finset.mem_union_left _ hx⟩).trans (by simp [c,hx])
    · intro x hx
      refine ⟨Finset.mem_union_right _ hx,?_⟩
      change col (mkCondition d c) ⟨x,Finset.mem_union_right _ hx⟩ = _
      apply (col_mk hp d c ⟨x,Finset.mem_union_right _ hx⟩).trans
      by_cases hxp : x∈p.dom
      · simp [c,hxp,h x hxp hx]
      · simp [c,hxp]

/-- Countable chain condition, defined on actual labelled structures. -/
def CCC (pat : S → I → Prop) (X : Type) : Prop :=
  ∀ A : Set (Condition pat X), A.Pairwise (fun p q => ¬Compatible p q) → A.Countable

/-- Any countable color set gives a ccc Cohen poset, without countability
of the label set or the language. -/
theorem ccc_of_countable [Countable S] (hp : Function.Injective pat) : CCC pat X := by
  intro A ha
  by_contra hn
  obtain ⟨M,hMA,hMn,R,hR⟩ := delta_system (fun p : Condition pat X => p.dom) A hn
  have hsub := delta_root_subset hMn hR
  let f (p : ↥M) (x : ↥R) : S := col p.val ⟨x.val,hsub p.val p.property x.property⟩
  have hni : ¬Function.Injective f := fun hi => hMn hi.countable
  obtain ⟨p,q,he,hnp⟩ := Function.not_injective_iff.mp hni
  have hne : p.val≠q.val := fun h => hnp (Subtype.ext h)
  apply ha (hMA p.property) (hMA q.property) hne
  apply (compatible_iff hp p.val q.val).mpr
  intro x hx hy
  have hxr : x∈R := by rw [← hR p.property q.property hne]; exact Finset.mem_inter.mpr ⟨hx,hy⟩
  exact congrFun he ⟨x,hxr⟩

/-- Uncountably many colors give an explicit one-point antichain. -/
theorem not_ccc_of_uncountable [Uncountable S] [Nonempty X] (hp : Function.Injective pat) : ¬CCC pat X := by
  intro h
  let x : X := Classical.choice inferInstance
  let f (s : S) : Condition pat X := mkCondition {x} (fun _ => s)
  have hcolor (s : S) : col (f s) ⟨x,Finset.mem_singleton_self x⟩=s := col_mk hp _ _ _
  have hincomp {s t : S} (hne : s≠t) : ¬Compatible (f s) (f t) := by
    intro hc
    have he := (compatible_iff hp (f s) (f t)).mp hc x (Finset.mem_singleton_self x) (Finset.mem_singleton_self x)
    exact hne ((hcolor s).symm.trans (he.trans (hcolor t)))
  have hfi : Function.Injective f := by
    intro s t he
    by_contra hne
    apply hincomp hne
    rw [he]
    exact ⟨f t,(extends_iff hp _ _).mpr (fun y hy => ⟨hy,rfl⟩),(extends_iff hp _ _).mpr (fun y hy => ⟨hy,rfl⟩)⟩
  have hr : (Set.range f).Pairwise (fun p q => ¬Compatible p q) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ hne
    exact hincomp (fun h => hne (congrArg f h))
  have hc := h (Set.range f) hr
  let _ : Countable ↥(Set.range f) := hc
  have hfi' : Function.Injective (fun s => (⟨f s,Set.mem_range_self s⟩ : ↥(Set.range f))) :=
    fun s t he => hfi (congrArg Subtype.val he)
  exact not_countable hfi'.countable

#print axioms compatible_iff
#print axioms ccc_of_countable
#print axioms not_ccc_of_uncountable
end
end FraisseForcingSeparation
