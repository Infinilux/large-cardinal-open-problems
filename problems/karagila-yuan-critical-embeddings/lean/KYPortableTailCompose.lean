import KYPortableTailFormation
import KYPortableSliceGraph

/-! Internal Replacement composes a literal model-owned image table with
the verified tail recursion. The domain is exactly the immediate names
under the source root, not a collection of metatheoretically chosen rows. -/

set_option Elab.async false
set_option maxHeartbeats 1750000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundHS GroundDischarge FiniteRowTransfer
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem exists_children (Q root : A) :
    ∃ D, ∀ a, R a D ↔ child R M Q a root := by
  let φ : InternalZF.Def R (fun a => child R M Q a root) :=
    ⟨2,childAt 2 0 1,![Q,root],fun a => realize_childAt_any R M 2 0 1 _⟩
  let D := InternalZF.sep R M (sUnion R M (sUnion R M root)) φ
  refine ⟨D,fun a => (mem_sep R M _ _ _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨p,_,hp⟩ := h
  exact second_mem_doubleUnion R M hp

def composedAt {n : ℕ} (Q L J a s : Fin n) : Formula n :=
  .ex ((pairMemAt J.succ a.succ 0).and (sliceAt Q.succ L.succ 0 s.succ))

theorem realize_composedAt {n : ℕ} (Q L J a s : Fin n) (ρ : Fin n → A) :
    realize R (composedAt Q L J a s) ρ ↔
      ∃ b, R (pair R M (ρ a) b) (ρ J) ∧ Slice R M (ρ Q) (ρ L) b (ρ s) := by
  simp only [composedAt,realize,realize_pairMemAt_any R M,realize_sliceAt R M]
  rfl

theorem exists_composed_table (Q L J D : A)
    (hImage : ∀ a, R a D → ∃! b, R (pair R M a b) J) :
    ∃ T, ∀ a s, R (pair R M a s) T ↔
      R a D ∧ ∃ b, R (pair R M a b) J ∧ Slice R M Q L b s := by
  have val (a : A) (ha : R a D) :
      ∃! s, ∃ b, R (pair R M a b) J ∧ Slice R M Q L b s := by
    obtain ⟨b,hb,hB⟩ := hImage a ha
    obtain ⟨s,hs,hS⟩ := existsUnique_slice R M Q L b
    exact ⟨s,⟨b,hb,hs⟩,fun t ⟨c,hc,ht⟩ => hS t (hB c hc ▸ ht)⟩
  let f (a : A) := if h : R a D then Classical.choose (val a h) else a
  have hF (a : A) (ha : R a D) :
      (∃ b, R (pair R M a b) J ∧ Slice R M Q L b (f a)) ∧
      ∀ s, (∃ b, R (pair R M a b) J ∧ Slice R M Q L b s) → s=f a := by
    simpa only [f,dite_eq_left ha] using Classical.choose_spec (val a ha)
  let ρ : Fin 3 → A := ![Q,L,J]
  have read (a : A) (ha : R a D) (s : A) :
      realize R (composedAt 2 3 4 1 0) (extend s (extend a ρ)) ↔ s=f a :=
    (realize_composedAt R M 2 3 4 1 0 _).trans
      ⟨(hF a ha).2 s,fun he => he.symm ▸ (hF a ha).1⟩
  obtain ⟨T,_,hT⟩ := exists_exact_function_graph R M (composedAt 2 3 4 1 0) ρ D f read
  refine ⟨T,fun a s => ?_⟩
  rw [← rawEdge_iff R M,hT]
  exact ⟨fun ⟨ha,he⟩ => ⟨ha,he.symm ▸ (hF a ha).1⟩,fun ⟨ha,hs⟩ => ⟨ha,(hF a ha).2 s hs⟩⟩

/-- Exact bounded slice table for the root, from a **pure formula** for
the image of each name. Two Replacement instances form the name-image
table and its composition; the caller supplies neither table nor a graph
of the lifted map in the extension. -/
theorem compose_to_owned_table {n : ℕ} (srcQ tgtQ root L : A)
    (labels : ∀ e, R e root → ∃ p, R p srcQ ∧ ∃ a, e=pair R M p a)
    (φ : Formula (n+2)) (ρ : Fin n → A) (j : A → A)
    (imageExact : ∀ a, child R M srcQ a root →
      ∀ b, realize R φ (extend b (extend a ρ)) ↔ b=j a) :
    ∃ T, PortableSlice.OwnedTable R M srcQ root T ∧
      ∀ a s, R (pair R M a s) T ↔ child R M srcQ a root ∧ Slice R M tgtQ L (j a) s := by
  obtain ⟨D,hD⟩ := exists_children R M srcQ root
  obtain ⟨J,_,hJ⟩ := exists_exact_function_graph R M φ ρ D j
    (fun a ha b => imageExact a ((hD a).mp ha) b)
  have exactJ (a b : A) : R (pair R M a b) J ↔ R a D ∧ b=j a :=
    (rawEdge_iff R M J a b).symm.trans (hJ a b)
  have hImage (a : A) (ha : R a D) : ∃! b, R (pair R M a b) J :=
    ⟨j a,(exactJ a _).mpr ⟨ha,rfl⟩,fun b hb => ((exactJ a b).mp hb).2⟩
  obtain ⟨T,hT⟩ := exists_composed_table R M tgtQ L J D hImage
  have e (a s : A) : R (pair R M a s) T ↔ child R M srcQ a root ∧ Slice R M tgtQ L (j a) s := by
    constructor
    · intro h
      obtain ⟨ha,b,hb,hs⟩ := (hT a s).mp h
      exact ⟨(hD a).mp ha,((exactJ a b).mp hb).2 ▸ hs⟩
    · rintro ⟨ha,hs⟩
      have h := (hD a).mpr ha
      exact (hT a s).mpr ⟨h,j a,(exactJ a _).mpr ⟨h,rfl⟩,hs⟩
  refine ⟨T,⟨labels,?_⟩,e⟩
  intro p a hpa
  obtain ⟨q,hq,y,he⟩ := labels _ hpa
  have hp : R p srcQ := (pair_inj R M he).1.symm ▸ hq
  have hc : child R M srcQ a root := ⟨p,hp,hpa⟩
  obtain ⟨s,hs,hu⟩ := existsUnique_slice R M tgtQ L (j a)
  exact ⟨s,(e a s).mpr ⟨hc,hs⟩,fun t ht => hu t ((e a t).mp ht).2⟩

#print axioms exists_composed_table
#print axioms compose_to_owned_table

end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

