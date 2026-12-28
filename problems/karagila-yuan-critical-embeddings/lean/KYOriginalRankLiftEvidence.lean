import KYOriginal33Paired
import KYOriginalSection3Statements

/-! Retain the global elementary lift, end embedding and owned image
graphs. The eventual pure first-order endpoint needs these, not just
external elementarity of the restricted rank graph. -/
namespace KYGroundModel
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed ZFSyntax
set_option Elab.async false
universe u

structure NativeRankLift {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (k : A) where
  B : Type u
  S : B → B → Prop
  N : WModelOfZF S
  endMap : EndExtension S R
  j : A → B
  elem : Elementary R S j
  ordinal : CodedOrdinal R k
  omegaBelow : R (InternalOmega.omega R M) k
  seed : B
  below : S seed (j k)
  cut : ∀ y, S y seed ↔ ∃ x, R x k ∧ y=j x
  images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=endMap.map (j a)

theorem NativeRankLift.rank_graph {A : Type u} {R : A → A → Prop} {M : WModelOfZF R}
    {k : A} (L : NativeRankLift R M k) :
    ∃ D : A, HierarchyStage R M (InternalOmega.succ R M k) D ∧
      ∃ (T G : A) (e : {x : A // R x D} → {x : A // R x T}), Rank33Map R k D T G e := by
  obtain ⟨D,T,G,hD,hT,e,hEl,hG,hEnt,hFix,hMove⟩ :=
    owned_semantic_rank_embedding R M L.S L.N L.endMap L.j L.elem L.ordinal L.below L.cut L.images
  exact ⟨D,hD,T,G,e,hT,hEl,hG,hEnt,hFix,hMove⟩

def Semantic31At {A : Type u} (R : A → A → Prop) (W : WModelOfZF R) (k : A) : Prop :=
  ∃ D : A, HierarchyStage R W (InternalOmega.succ R W k) D ∧
    (∃ (T G : A) (e : {x : A // R x D} → {x : A // R x T}), Rank33Map R k D T G e) ∧
    ¬ realize R (OriginalSection3.someMeasureWithChoiceAt (0 : Fin 1)) (fun _ => k)

theorem NativeRankLift.semantic31 {A : Type u} {R : A → A → Prop} {M : WModelOfZF R} {k : A}
    (L : NativeRankLift R M k)
    (h : ¬ realize R (OriginalSection3.someMeasureWithChoiceAt (0 : Fin 1)) (fun _ => k)) :
    Semantic31At R M k := by
  obtain ⟨D,hD,g⟩ := L.rank_graph
  exact ⟨D,hD,g,h⟩

#print axioms NativeRankLift.rank_graph
end KYGroundModel
