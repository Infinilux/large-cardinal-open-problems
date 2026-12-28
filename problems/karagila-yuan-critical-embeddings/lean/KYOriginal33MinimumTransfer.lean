import KYOriginal33RankTransfer
import KYSyntacticSeedMeasure

/-! The exact original Cohen row-minimum sentence is bounded over
a set of pairs. Its transfer needs only the candidate rank-segment
embedding, not any lift of that candidate to the whole universe. -/
namespace KYGroundModel.FiniteRowTransfer
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel.InternalSeed ZFSyntax GroundHS
set_option Elab.async false
set_option maxHeartbeats 480000
universe u

def everyRowMinimumAt {n} (C I : Fin n) : Formula n :=
  ba I
    (ba 0
      (.ex ((pairMemAt C.succ.succ.succ 2 0).and ((Formula.mem 1 0).and
        (ba 1 (.not (.mem 0 1)))))))

def EveryRowMinimum {A : Type u} (R : A → A → Prop) (C I : A) : Prop :=
  ∀ a, R a I → ∀ b, R b a →
    ∃ x, Edge R C a x ∧ R b x ∧ ∀ d, R d b → ¬ R d x

theorem realize_everyRowMinimumAt {A : Type u} (R : A → A → Prop) {n} (C I : Fin n)
    (ρ : Fin n → A) :
    realize R (everyRowMinimumAt C I) ρ ↔ EveryRowMinimum R (ρ C) (ρ I) := by
  simp only [everyRowMinimumAt,EveryRowMinimum,realize_ba,
    realize,realize_edge]; rfl

variable {A : Type u} {R : A → A → Prop} {D N : A → Prop}

theorem everyRowMinimum_restricted_iff (tr : Transitive R D) (C I : Subtype D) :
    EveryRowMinimum (On R) C I ↔ EveryRowMinimum R C.val I.val := by
  constructor
  · intro h a ha b hb
    let a' : Subtype D := ⟨a,tr ha I.property⟩
    let b' : Subtype D := ⟨b,tr hb a'.property⟩
    obtain ⟨x,hx,hbX,hmin⟩ := h a' ha b' hb
    exact ⟨x.val,(edge_subtype_iff tr C a' x).1 hx,hbX,
      fun d hd => hmin ⟨d,tr hd b'.property⟩ hd⟩
  · intro h a ha b hb
    obtain ⟨x,hx,hbX,hmin⟩ := h a.val ha b.val hb
    let x' : Subtype D := ⟨x,(edge_mem_coordinates tr C.property hx).2⟩
    exact ⟨x',(edge_subtype_iff tr C a x').2 hx,hbX,fun d hd => hmin d.val hd⟩

theorem everyRowMinimum_rank_transfer (trD : Transitive R D) (trN : Transitive R N)
    (e : Subtype D → Subtype N) (hE : Elementary (On R) (On R) e)
    (C I : Subtype D) (h : EveryRowMinimum R C.val I.val) :
    EveryRowMinimum R (e C).val (e I).val := by
  let v : Fin 2 → Subtype D := ![C,I]
  have h1 := (everyRowMinimum_restricted_iff trD C I).2 h
  have h2 := (realize_everyRowMinimumAt (On R) 0 1 v).2 h1
  have h3 := (hE (everyRowMinimumAt (0 : Fin 2) 1) v).2 h2
  exact (everyRowMinimum_restricted_iff trN (e C) (e I)).1
    ((realize_everyRowMinimumAt (On R) 0 1 (e ∘ v)).1 h3)

#print axioms everyRowMinimum_rank_transfer
end KYGroundModel.FiniteRowTransfer
