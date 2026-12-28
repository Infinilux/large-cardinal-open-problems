import KYPortableGroundUltraChoice
import KYSyntacticRankedCollection

/-! The literal arbitrary-model reduced power. All pointwise truth and
witness predicates are compiled as finite membership formulas. The
model's Collection bounds witnesses before its own Choice builds the
graph. The general Łoś induction is the existing InternalLos theorem. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax Q42Theory
open KYGroundModel.WBaseClosure (traceAt witnessAt traceF witnessF familyF)
open KYGroundModel.PortableMeasure (CompleteMeasure NamedChoice realize_namedChoice)
open KYGroundModel.PriorGroundWellOrderTransfer (groundWellOrderingSentence)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1750000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) (K : A)

theorem source_separation {n} (φ : Formula n) (ρ : Fin n → Representative R M K) :
    (data R M K).SetOK (evSet R φ ρ) := by
  obtain ⟨gs,hgs⟩ := graph_reads R M K ρ
  let ψ : Def R (fun x => realize R (traceF φ) (extend x gs)) :=
    ⟨n,traceF φ,gs,fun _ => Iff.rfl⟩
  let b := sep R M K ψ
  have read (x : A) : R x b ↔ R x K ∧ realize R (traceF φ) (extend x gs) := mem_sep R M K ψ x
  refine ⟨b,fun z hz => ((read z).1 hz).1,fun i => ?_⟩
  exact (read i.val).trans ⟨fun h =>
    (owned_traceAt_correct R M φ 0 Fin.succ (extend i.val gs) (atIndex ρ i)
      (fun j y => hgs j i y)).1 h.2,
    fun h => ⟨i.property,
      (owned_traceAt_correct R M φ 0 Fin.succ (extend i.val gs) (atIndex ρ i)
        (fun j y => hgs j i y)).2 h⟩⟩

theorem source_collection {rank : Formula 2} (H : RankBounds R rank) {n}
    (φ : Formula (n+1)) (ρ : Fin n → Representative R M K) :
    ∃ X : Index R K → A → Prop, (data R M K).GraphOK X ∧ (∀ i, ∃ y, X i y) ∧
      ∀ i y, X i y → evSet R (.ex φ) ρ i → realize R φ (extend y (atIndex ρ i)) := by
  obtain ⟨gs,hgs⟩ := graph_reads R M K ρ
  obtain ⟨D,hD⟩ := collection_of_rank_bounds R M H (witnessF φ) gs K
  let a₀ := InternalOmega.zero R M
  let B := union R M D (single R M a₀)
  have hB₀ : R a₀ B := (mem_union R M _ _ _).2 (.inr ((mem_single R M _ _).2 rfl))
  have hBD (a : A) (ha : R a D) : R a B := (mem_union R M _ _ _).2 (.inl ha)
  let ψ : Def R (fun z => realize R (familyF φ) (extend z (extend a₀ gs))) :=
    ⟨n+1,familyF φ,extend a₀ gs,fun _ => Iff.rfl⟩
  let F := sep R M (product R M K B) ψ
  have read (z : A) : R z F ↔ R z (product R M K B) ∧
      realize R (familyF φ) (extend z (extend a₀ gs)) := mem_sep R M _ ψ z
  let X (i : Index R K) (y : A) := R y B ∧
    (realize R φ (extend y (atIndex ρ i)) ∨ (¬ evSet R (.ex φ) ρ i) ∧ y=a₀)
  refine ⟨X,⟨F,?_⟩,?_,?_⟩
  · intro z
    refine (read z).trans ⟨?_,?_⟩
    · rintro ⟨hp,hp'⟩
      obtain ⟨i,y,hi,hy,rfl⟩ := (mem_product R M K B z).1 hp
      let i' : Index R K := ⟨i,hi⟩
      exact ⟨i',y,rfl,hy,(owned_familyF_correct R M φ i y a₀ gs (atIndex ρ i')
        (fun j y => hgs j i' y)).1 hp'⟩
    · rintro ⟨i,y,rfl,hy,hφ⟩
      exact ⟨(pair_mem_product R M K B i.val y).2 ⟨i.property,hy⟩,
        (owned_familyF_correct R M φ i.val y a₀ gs (atIndex ρ i)
          (fun j y => hgs j i y)).2 hφ⟩
  · intro i
    by_cases hE : evSet R (.ex φ) ρ i
    · have corr (y : A) : realize R (witnessF φ) (extend y (extend i.val gs)) ↔
          realize R φ (extend y (atIndex ρ i)) :=
        owned_witnessAt_correct R M φ 1 0 (fun j => j.succ.succ)
          (extend y (extend i.val gs)) (atIndex ρ i) (fun j y => hgs j i y)
      obtain ⟨y,hy,hφ⟩ := hD i.val i.property (hE.imp fun y hy => (corr y).2 hy)
      exact ⟨y,hBD y hy,.inl ((corr y).1 hφ)⟩
    · exact ⟨a₀,hB₀,.inr ⟨hE,rfl⟩⟩
  · rintro i y ⟨_,h|⟨hn,_⟩⟩ hE
    · exact h
    · exact (hn hE).elim

theorem sourceClosure {rank : Formula 2} (H : RankBounds R rank) :
    BaseClosure (data R M K) R :=
  ⟨source_separation R M K,source_collection R M K H⟩

variable {rank : Formula 2} (H : RankBounds R rank) {U : A} (hU : CompleteMeasure R M K U)

abbrev Reduced := InternalUltrapower (sourceClosure R M K H) (measure R M K hU)

def reducedMem : Reduced R M K H hU → Reduced R M K H hU → Prop :=
  ultraMem (sourceClosure R M K H) (measure R M K hU)

def reducedClass (f : Representative R M K) : Reduced R M K H hU :=
  InternalLos.classOf (sourceClosure R M K H) (measure R M K hU) f

def diagonal (a : A) : Reduced R M K H hU :=
  reducedClass R M K H hU (IFun.constant (data R M K) a)

theorem literal_ground_los (AC : NamedChoice R M) {n}
    (φ : Formula n) (ρ : Fin n → Representative R M K) :
    realize (reducedMem R M K H hU) φ (reducedClass R M K H hU ∘ ρ) ↔
      LargeTrace R K U (evSet R φ ρ) :=
  los (sourceClosure R M K H) (measure R M K hU)
    (source_uChoice R M K AC hU) (InternalOmega.zero R M) φ ρ

theorem literal_ground_diagonal_elementary (AC : NamedChoice R M) {n}
    (φ : Formula n) (ρ : Fin n → A) :
    realize (reducedMem R M K H hU) φ (diagonal R M K H hU ∘ ρ) ↔ realize R φ ρ :=
  diagonal_elementary (sourceClosure R M K H) (measure R M K hU)
    (source_uChoice R M K AC hU) (InternalOmega.zero R M) φ ρ

theorem literal_ground_reduced_models_theory (AC : NamedChoice R M)
    {T : StandardTheory} (hT : RealizesTheory R T) :
    RealizesTheory (reducedMem R M K H hU) T := by
  intro φ hφ
  have h := (literal_ground_diagonal_elementary R M K H hU AC φ Axioms.emptyEnv).2 (hT φ hφ)
  have he : diagonal R M K H hU ∘ Axioms.emptyEnv = Axioms.emptyEnv :=
    funext (fun i => i.elim0)
  exact he ▸ h

theorem literal_ground_reduced_ZFC (AC : NamedChoice R M) :
    WModelOfZF (reducedMem R M K H hU) ∧
    realize (reducedMem R M K H hU) groundWellOrderingSentence Axioms.emptyEnv := by
  have hBase : RealizesTheory R zfcTheory := (realizes_insert R zfTheory groundWellOrderingSentence).2
    ⟨M,(realize_namedChoice R M).2 AC⟩
  exact (realizes_insert _ zfTheory groundWellOrderingSentence).1
    (literal_ground_reduced_models_theory R M K H hU AC hBase)

#print axioms source_collection
#print axioms literal_ground_los
#print axioms literal_ground_diagonal_elementary
#print axioms literal_ground_reduced_ZFC
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

