import KYPortableSameHeadImageMove
import KYPortableTailCompose

/-! Bounded ownership of the ambient class map needed to discuss lift
amenability over arbitrary set-coded models. In a class presentation the
first interface records the set-sized restrictions of the class; in a
first-order presentation definable class maps have it by Replacement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def GroundOwnsRestrictions (j : A → A) : Prop :=
  ∀ D, ∃ T, ∀ a b, R (pair R M a b) T ↔ R a D ∧ b=j a

def GroundOwnsExactRestrictions (j : A → A) : Prop :=
  ∀ D, ∃ T, ∀ p, R p T ↔ ∃ a b, R a D ∧ b=j a ∧ p=pair R M a b

/-- The bounded edge interface can always be purified to actual graphs;
no extraneous nonpairs are retained. -/
theorem exact_restrictions_iff_edge_restrictions (j : A → A) :
    GroundOwnsExactRestrictions R M j ↔ GroundOwnsRestrictions R M j := by
  constructor
  · intro h D
    obtain ⟨T,hT⟩ := h D
    refine ⟨T,fun a b => ?_⟩
    constructor
    · intro he
      obtain ⟨x,y,hx,hy,eq⟩ := (hT _).1 he
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨hx,hy⟩
    · rintro ⟨ha,hb⟩
      exact (hT _).2 ⟨a,b,ha,hb,rfl⟩
  · intro h D
    obtain ⟨T,hT⟩ := h D
    let d : Def R (fun p => ∃ a b, p=pair R M a b) :=
      ⟨0,.ex (.ex (pairAt 2 1 0)),Fin.elim0,fun p => by
        simp only [realize,realize_pairAt_any R M]; rfl⟩
    let G := sep R M T d
    refine ⟨G,fun p => (mem_sep R M T d p).trans ?_⟩
    constructor
    · rintro ⟨hp,a,b,rfl⟩
      obtain ⟨ha,hb⟩ := (hT _ _).1 hp
      exact ⟨a,b,ha,hb,rfl⟩
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact ⟨(hT _ _).2 ⟨ha,hb⟩,a,b,rfl⟩

#print axioms exact_restrictions_iff_edge_restrictions

theorem ground_owns_restrictions_of_definition {n : ℕ}
    (φ : Formula (n+2)) (ρ : Fin n → A) (j : A → A)
    (read : ∀ a b, realize R φ (extend b (extend a ρ)) ↔ b=j a) :
    GroundOwnsRestrictions R M j := by
  intro D
  obtain ⟨T,_,hT⟩ := FiniteRowTransfer.exists_exact_function_graph R M φ ρ D j (fun a _ b => read a b)
  exact ⟨T,fun a b => (rawEdge_iff R M T a b).symm.trans (hT a b)⟩

/-- The owned table of sliced image names is formed on the literal direct
children of one root. It does not need a formula defining j or a set of
all names of the source universe. -/
theorem owned_slice_table_of_ground_restriction (srcQ tgtQ root π : A) (j : A → A)
    (jOwned : GroundOwnsRestrictions R M j)
    (labels : ∀ e, R e root → ∃ p, R p srcQ ∧ ∃ a, e=pair R M p a) :
    ∃ T, PortableSlice.OwnedTable R M srcQ root T ∧
      ∀ a s, R (pair R M a s) T ↔ child R M srcQ a root ∧ Slice R M tgtQ π (j a) s := by
  obtain ⟨D,hD⟩ := exists_children R M srcQ root
  obtain ⟨J,hJ⟩ := jOwned D
  have initial (a : A) (ha : R a D) : ∃! b, R (pair R M a b) J :=
    ⟨j a,(hJ a _).2 ⟨ha,rfl⟩,fun b hb => ((hJ a b).1 hb).2⟩
  obtain ⟨T,hT⟩ := exists_composed_table R M tgtQ π J D initial
  have read (a s : A) :
      R (pair R M a s) T ↔ child R M srcQ a root ∧ Slice R M tgtQ π (j a) s := by
    constructor
    · intro h
      obtain ⟨ha,b,hb,hs⟩ := (hT a s).1 h
      exact ⟨(hD a).1 ha,((hJ a b).1 hb).2 ▸ hs⟩
    · rintro ⟨ha,hs⟩
      have haD := (hD a).2 ha
      exact (hT a s).2 ⟨haD,j a,(hJ a _).2 ⟨haD,rfl⟩,hs⟩
  refine ⟨T,⟨labels,?_⟩,read⟩
  intro p a hpa
  obtain ⟨q,hq,y,h⟩ := labels _ hpa
  have hp : R p srcQ := (pair_inj R M h).1.symm ▸ hq
  have ha : child R M srcQ a root := ⟨p,hp,hpa⟩
  obtain ⟨s,hs,unique⟩ := existsUnique_slice R M tgtQ π (j a)
  exact ⟨s,(read a s).2 ⟨ha,hs⟩,fun t ht => unique t ((read a t).1 ht).2⟩

variable {B : Type v} (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (j : A → B) (elem : Elementary R S j)

include elem in
/-- The ambient represented diagonal fixes the code used for empty set.
Only elementary preservation of the empty-set formula is used. -/
theorem represented_diagonal_zero :
    e.map (j (InternalOmega.zero R M))=InternalOmega.zero R M := by
  let z := InternalOmega.zero R M
  have ez : realize R (CriticalSentenceParts.emptyAt (0 : Fin 1)) (fun _ => z) := by
    simp only [CriticalSentenceParts.emptyAt,Axioms.realize_all,realize]
    exact InternalOmega.not_mem_zero R M
  have hs := (elem (CriticalSentenceParts.emptyAt (0 : Fin 1)) (fun _ => z)).2 ez
  have empty : ∀ x, ¬ S x (j z) := by
    simp only [CriticalSentenceParts.emptyAt,Axioms.realize_all,realize] at hs
    intro x
    exact hs x
  apply ext R M
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha,_⟩ := e.lift_member (j z) x hx
    exact (empty a ha).elim
  · intro hz
    exact (InternalOmega.not_mem_zero R M x hz).elim

include N elem in
theorem represented_diagonal_moves (Q Act g a b : A) :
    PortableMove.Moves R M (e.map (j Q)) (e.map (j Act)) (e.map (j g))
      (InternalOmega.zero R M) (e.map (j a)) (e.map (j b)) ↔
        PortableMove.Moves R M Q Act g (InternalOmega.zero R M) a b := by
  have h := ground_image_moves S R N M e j elem Q Act g (InternalOmega.zero R M) a b
  rw [represented_diagonal_zero R M S e j elem] at h
  exact h

include N elem in
theorem represented_diagonal_HS (a Q G I C Act : A)
    (h : ClosedHS R M a Q G I C Act (InternalOmega.zero R M)) :
    ClosedHS R M (e.map (j a)) (e.map (j Q)) (e.map (j G)) (e.map (j I))
      (e.map (j C)) (e.map (j Act)) (InternalOmega.zero R M) := by
  have out := ground_image_HS S R N M e j elem a Q G I C Act (InternalOmega.zero R M) h
  rw [represented_diagonal_zero R M S e j elem] at out
  exact out

#print axioms owned_slice_table_of_ground_restriction
#print axioms represented_diagonal_moves
#print axioms represented_diagonal_HS
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
