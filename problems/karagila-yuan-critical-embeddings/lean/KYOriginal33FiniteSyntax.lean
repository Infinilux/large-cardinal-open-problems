import KYSyntacticSeedMeasure
import KYFiniteOrbitAmenability

/-! Exact first-order countable-closure and rank-movement predicates
for arbitrary membership models. This does not treat Tarski elementarity. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundHS FiniteRowTransfer
open CriticalSentenceParts (arrowAt countablyClosedAt criticalMovementAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 500000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem rankGraph_native_pair (a b : A) : NativePair R (pair R M a b) a b :=
  ⟨single R M a,upair R M a b,mem_single R M a,mem_upair R M a b,
    mem_upair R M (single R M a) (upair R M a b)⟩

theorem rankGraph_pair_iff (p a b : A) : NativePair R p a b ↔ p=pair R M a b :=
  ⟨fun h => NativePair.unique_code R M h (rankGraph_native_pair R M a b),
    fun h => h.symm ▸ rankGraph_native_pair R M a b⟩

theorem rankGraph_edge_iff (g a b : A) :
    FiniteRowTransfer.Edge R g a b ↔ InternalSeed.Edge R M g a b := by
  constructor
  · rintro ⟨p,hp,hPair⟩
    change R (pair R M a b) g
    exact (rankGraph_pair_iff R M p a b).1 hPair ▸ hp
  · intro h
    exact ⟨_,h,rankGraph_native_pair R M a b⟩

theorem rankGraph_function_iff (g ω N : A) :
    FunctionCode R M g ω N ↔ GraphOn R ω g ∧
      (∀ i y, FiniteRowTransfer.Edge R g i y → R y N) := by
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨i,y,hi,_,he⟩ := h.entries p hp
      exact ⟨i,y,hi,(rankGraph_pair_iff R M p i y).2 he⟩
    · intro i hi
      obtain ⟨y,_,hy⟩ := h.total i hi
      exact ⟨y,(rankGraph_edge_iff R M g i y).2 hy⟩
    · intro i a b ha hb
      exact h.single i a b ((rankGraph_edge_iff R M g i a).1 ha)
        ((rankGraph_edge_iff R M g i b).1 hb)
    · intro i a ha
      obtain ⟨p,hp,hPair⟩ := ha
      obtain ⟨i',a',_,hA',he⟩ := h.entries p hp
      have e := (hPair.coordinates ((rankGraph_pair_iff R M p i' a').2 he)).2
      exact e.symm ▸ hA'
  · rintro ⟨h,hN⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨y,hy⟩ := h.total i hi
      exact ⟨y,hN i y hy,(rankGraph_edge_iff R M g i y).1 hy⟩
    · intro p hp
      obtain ⟨i,y,hi,hPair⟩ := h.entries p hp
      exact ⟨i,y,hi,hN i y ⟨p,hp,hPair⟩,(rankGraph_pair_iff R M p i y).1 hPair⟩
    · intro i a b ha hb
      exact h.functional i a b ((rankGraph_edge_iff R M g i a).2 ha)
        ((rankGraph_edge_iff R M g i b).2 hb)

include M in
theorem realize_rankGraph_countablyClosed {n} (ω N : Fin n) (ρ : Fin n → A) :
    realize R (countablyClosedAt ω N) ρ ↔ ClosedAt R (fun x => R x (ρ N)) (ρ ω) := by
  simp only [countablyClosedAt,Axioms.realize_all,Axioms.realize_imp,realize_arrowAt_any R M,
    realize,rankGraph_function_iff R M,ClosedAt,and_imp]
  rfl

theorem realize_rankGraph_movement {n} (κ g : Fin n) (ρ : Fin n → A) :
    realize R (criticalMovementAt κ g) ρ ↔
      (∀ a, R a (ρ κ) → FiniteRowTransfer.Edge R (ρ g) a a) ∧
        ∃ a, NativeOrdinal R a ∧ R (ρ κ) a ∧ FiniteRowTransfer.Edge R (ρ g) (ρ κ) a := by
  simp only [criticalMovementAt,realize,Axioms.realize_all,Axioms.realize_imp,
    FiniteRowTransfer.realize_edge,realize_nativeOrdinal]
  rfl

#print axioms realize_rankGraph_countablyClosed
#print axioms realize_rankGraph_movement
end KaragilaYuan.SyntacticForcingModel.InternalZF
