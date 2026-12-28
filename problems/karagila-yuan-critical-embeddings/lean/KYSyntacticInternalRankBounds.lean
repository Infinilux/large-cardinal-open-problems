import KYSyntacticCumulativeHierarchy
import KYSyntacticLeastOwnedOrdinal
import KYSyntacticInternalTransitiveBound
import KYSyntacticSourceOrdinal

/-! Realizing RankBounds from ZF itself. Entering a cumulative layer
is enough as the ordinal rank predicate; the least entering layer
is taken only locally, in order to apply Replacement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open CriticalSentenceParts (ordinalAt)
open GroundOrbit (relabel realize_relabel)
open UltrapowerSentence (boundedAll)
open KYGroundModel.PortableMeasure (replace_range)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def entryRankF : Formula 2 :=
  (ordinalAt 1).and (.ex ((hierarchyStageAt 2 0).and (.mem 1 0)))

def entryRankAt {n} (x r : Fin n) : Formula n :=
  relabel ![x,r] entryRankF

def leastEntryRankF : Formula 2 :=
  (entryRankAt 1 0).and (boundedAll 0 (.not (entryRankAt 2 0)))

theorem realize_entryRankF (x r : A) :
    RankAt R entryRankF x r ↔ CodedOrdinal R r ∧ ∃ X, HierarchyStage R M r X ∧ R x X := by
  simp only [RankAt,entryRankF,realize,realize_ordinalAt_internal R M,realize_hierarchyStageAt R M]
  rfl

theorem realize_entryRankAt {n} (x r : Fin n) (env : Fin n → A) :
    realize R (entryRankAt x r) env ↔ RankAt R entryRankF (env x) (env r) := by
  rw [entryRankAt,realize_relabel,RankAt]
  have e : env ∘ (![x,r] : Fin 2 → Fin n) = ![env x,env r] := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  rw [e]

theorem realize_leastEntryRankF (x r : A) :
    realize R leastEntryRankF (extend r (extend x Fin.elim0)) ↔
      RankAt R entryRankF x r ∧ ∀ s, R s r → ¬ RankAt R entryRankF x s := by
  simp only [leastEntryRankF,realize_model_boundedAll R,realize,realize_entryRankAt R]
  rfl

include M in
theorem unique_least_entryRank {x : A}
    (h : ∃ r, RankAt R entryRankF x r) :
    ∃! r, realize R leastEntryRankF (extend r (extend x Fin.elim0)) := by
  let φ : Def R (fun t => RankAt R entryRankF x t) :=
    ⟨1,entryRankAt 1 0,![x],fun t => realize_entryRankAt R 1 0 (extend t ![x])⟩
  obtain ⟨s,hs,hu⟩ := unique_least_owned_ordinal R M φ
    (fun s hs => ((realize_entryRankF R M x s).1 hs).1) h
  exact ⟨s,(realize_leastEntryRankF R x s).2 hs,
    fun t ht => hu t ((realize_leastEntryRankF R x t).1 ht)⟩

include M in
theorem entryRank_of_bounded_members (x : A)
    (h : ∀ y, R y x → ∃ r, RankAt R entryRankF y r) :
    ∃ r, RankAt R entryRankF x r := by
  obtain ⟨S,hS⟩ := replace_range R M x leastEntryRankF Fin.elim0 (by
    intro y hy
    obtain ⟨r,hr,hu⟩ := unique_least_entryRank R M (h y hy)
    exact ⟨r,hr,hu⟩)
  have hsOrd (s : A) (hs : R s S) : CodedOrdinal R s := by
    obtain ⟨y,_,hy⟩ := (hS s).1 hs
    exact ((realize_entryRankF R M y s).1 ((realize_leastEntryRankF R y s).1 hy).1).1
  let β := InternalOmega.succ R M (sUnion R M S)
  have hU := CodedOrdinal.union_of_ordinals R M hsOrd
  have hβ : CodedOrdinal R β := CodedOrdinal.succ R M hU
  have hIn (s : A) (hs : R s S) : R s β := by
    have hSub : sub R s (sUnion R M S) :=
      fun y hy => (mem_sUnion R M _ _).2 ⟨s,hs,hy⟩
    exact (InternalOmega.mem_succ R M _ _).2
      (CodedOrdinal.eq_or_mem_of_sub R M (hsOrd s hs) hU hSub)
  obtain ⟨B,hB⟩ := hierarchy_stage_exists R M hβ
  obtain ⟨C,hC⟩ := hierarchy_stage_exists R M (CodedOrdinal.succ R M hβ)
  have hSub : sub R x B := by
    intro y hy
    obtain ⟨s,hs,_⟩ := unique_least_entryRank R M (h y hy)
    have hsS := (hS s).2 ⟨y,hy,hs⟩
    obtain ⟨_,D,hD,hyD⟩ := (realize_entryRankF R M y s).1
      ((realize_leastEntryRankF R y s).1 hs).1
    exact hierarchy_stage_monotone R M hβ (hIn s hsS) hD hB y hyD
  exact ⟨_,(realize_entryRankF R M _ _).2 ⟨CodedOrdinal.succ R M hβ,C,hC,
    hierarchy_stage_succ_contains_subset R M hβ hB hC hSub⟩⟩

include M in
theorem entryRank_total (x : A) : ∃ r, RankAt R entryRankF x r := by
  obtain ⟨T,hx,hTrans⟩ := InternalOmega.exists_transitive_bound R M x
  let P y := ∃ r, RankAt R entryRankF y r
  have bad : Def R (fun y => ¬ P y) :=
    ⟨0,.not (.ex (entryRankAt 1 0)),Fin.elim0,by
      intro y
      simp only [P,realize,realize_entryRankAt R]
      rfl⟩
  have hT : ∀ y, R y T → P y := by
    apply inductionOn_def R M (membership_setWF R M T) bad
    intro y hy IH
    exact entryRank_of_bounded_members R M y (fun z hz => IH z (hTrans hz hy) hz)
  exact hT x hx

include M in
theorem actual_internal_rank_bounds : RankBounds R entryRankF := by
  refine ⟨entryRank_total R M,fun x r h => ((realize_entryRankF R M x r).1 h).1,?_⟩
  intro γ hγ
  obtain ⟨D,hD⟩ := hierarchy_stage_exists R M hγ
  refine ⟨D,fun x r hr hrank => ?_⟩
  obtain ⟨_,X,hX,hx⟩ := (realize_entryRankF R M x r).1 hrank
  exact hierarchy_stage_monotone R M hγ hr hX hD x hx

include M in
theorem internal_ZF_formula_collection {n : ℕ} (φ : Formula (n+2)) (ρ : Fin n → A) (a : A) :
    ∃ D, ∀ x, R x a → (∃ y, realize R φ (extend y (extend x ρ))) →
      ∃ y, R y D ∧ realize R φ (extend y (extend x ρ)) :=
  collection_of_rank_bounds R M (actual_internal_rank_bounds R M) φ ρ a

#print axioms entryRank_total
#print axioms actual_internal_rank_bounds
#print axioms internal_ZF_formula_collection
end KaragilaYuan.SyntacticForcingModel.InternalZF
