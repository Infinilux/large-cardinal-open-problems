import KYPortableBucketMeasure

/-! If every internal relation can be covered by the actual support
buckets, the original first-order U-choice sentence follows. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableBucket
open InternalLos KYGroundModel GroundHS GroundDischarge ZFSyntax
open CriticalSentenceParts (arrowAt subsetAt ordinalAt)
open UltrapowerSentence (boundedAll boundedEx)
open UltrapowerChoiceSentence (choiceAt relationTotalAt partialChoiceAt)
open KYGroundModel.PortableMeasure
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

structure Enumeration (X O E : A) : Prop where
  ordinal : CodedOrdinal R O
  hits : ∀ y, R y X ↔ ∃ a, R a O ∧ edge R M E a y
  single : ∀ a, R a O → ∀ y z, edge R M E a y → edge R M E a z → y=z

def eligible (L E O i a : A) : Prop :=
  R a O ∧ ∃ y, edge R M E a y ∧ edge R M L i y

def eligibleAt {n} (L E O i a : Fin n) : Formula n :=
  (Formula.mem a O).and (.ex ((pairMemAt E.succ a.succ 0).and (pairMemAt L.succ i.succ 0)))

theorem realize_eligibleAt {n} (L E O i a : Fin n) (ρ : Fin n → A) :
    realize R (eligibleAt L E O i a) ρ ↔ eligible R M (ρ L) (ρ E) (ρ O) (ρ i) (ρ a) := by
  simp only [eligibleAt,eligible,realize,realize_pairMemAt_any R M,edge]
  rfl

def firstChoice (L E O i y : A) : Prop :=
  ∃ a, R a O ∧ edge R M E a y ∧ edge R M L i y ∧
    ∀ b, R b a → ¬ eligible R M L E O i b

def firstChoiceAt {n} (L E O i y : Fin n) : Formula n :=
  .ex ((Formula.mem 0 O.succ).and ((pairMemAt E.succ 0 y.succ).and
    ((pairMemAt L.succ i.succ y.succ).and
      (boundedAll 0 (.not (eligibleAt L.succ.succ E.succ.succ O.succ.succ i.succ.succ 0))))))

theorem realize_firstChoiceAt {n} (L E O i y : Fin n) (ρ : Fin n → A) :
    realize R (firstChoiceAt L E O i y) ρ ↔ firstChoice R M (ρ L) (ρ E) (ρ O) (ρ i) (ρ y) := by
  simp only [firstChoiceAt,firstChoice,realize,realize_bAll R,realize_eligibleAt R M,
    realize_pairMemAt_any R M,edge]
  rfl

theorem exists_owned_partial_selection {L X O E s : A} (en : Enumeration R M X O E)
    (hs : ∀ i, R i s → hits R M L X i) :
    ∃ f, Graph R M f s X ∧ sub R f L := by
  have hdef : Def R (fun p => ∃ i y, p=pair R M i y ∧ firstChoice R M L E O i y) := by
    refine ⟨3,.ex (.ex ((pairAt 2 1 0).and (firstChoiceAt 3 4 5 1 0))),![L,E,O], ?_⟩
    intro p
    simp only [realize,realize_firstChoiceAt R M,realize_pairAt_any R M]
    rfl
  obtain ⟨f,hf,he⟩ := owned_graph_trace R M s X (firstChoice R M L E O) hdef
  refine ⟨f,⟨?_,he,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,hy,hL⟩ := hs i hi
    obtain ⟨a,ha,hE⟩ := (en.hits y).1 hy
    let d : Def R (eligible R M L E O i) :=
      ⟨4,eligibleAt 1 2 3 4 0,![L,E,O,i],fun _ => realize_eligibleAt R M _ _ _ _ _ _⟩
    obtain ⟨b,⟨⟨hb,⟨z,hz,hLz⟩⟩,hmin⟩,_⟩ := unique_least_owned_ordinal R M d
      (fun t ht => CodedOrdinal.member R M en.ordinal ht.1) ⟨a,ha,y,hE,hL⟩
    have hzX := (en.hits z).2 ⟨b,hb,hz⟩
    exact ⟨z,hzX,(hf i z).2 ⟨hi,hzX,b,hb,hz,hLz,hmin⟩⟩
  · intro i y z hy hz
    obtain ⟨_,_,a,ha,hay,hyL,hmin⟩ := (hf i y).1 hy
    obtain ⟨_,_,b,hb,hbz,hzL,hmin'⟩ := (hf i z).1 hz
    rcases CodedOrdinal.compare R M (CodedOrdinal.member R M en.ordinal ha)
      (CodedOrdinal.member R M en.ordinal hb) with h|h|h
    · exact en.single a ha y z hay (h.symm ▸ hbz)
    · exact (hmin' a h ⟨ha,y,hay,hyL⟩).elim
    · exact (hmin b h ⟨hb,z,hbz,hzL⟩).elim
  · intro p hp
    obtain ⟨i,y,_,_,rfl⟩ := he p hp
    obtain ⟨_,_,_,_,_,hL,_⟩ := (hf i y).1 hp
    exact hL

structure RelationBuckets (K ω L : A) where
  seq : A
  cover : ∀ i, R i K → ∃ j, R j ω ∧ seqHits R M L seq j i
  bucket : ∀ j, R j ω → ∃ X O E, edge R M seq j X ∧ Enumeration R M X O E
  single : ∀ j X Y, edge R M seq j X → edge R M seq j Y → X=Y

theorem realizable_choice_of_internal_buckets {K U ω : A} (measure : CompleteMeasure R M K U)
    (hω : R ω K)
    (buckets : ∀ L, (∀ i, R i K → ∃ y, edge R M L i y) → Nonempty (RelationBuckets R M K ω L)) :
    realize R (choiceAt 0 1) (![K,U] : Fin 2 → A) := by
  simp only [choiceAt,relationTotalAt,partialChoiceAt,Axioms.realize_all,Axioms.realize_imp,
    realize_bAll R,realize_bEx R,realize,realize_pairMemAt_any R M,realize_arrow R M,subsetAt]
  intro L ht
  obtain ⟨B⟩ := buckets L ht
  obtain ⟨j,s,hj,hs,htrace⟩ := exists_large_bucket R M measure hω B.cover
  obtain ⟨X,O,E,hX,hE⟩ := B.bucket j hj
  obtain ⟨f,hf,hsub⟩ := exists_owned_partial_selection R M hE (fun i hi => by
    obtain ⟨Y,hY,hHit⟩ := ((htrace i).1 hi).2
    exact B.single j Y X hY hX ▸ hHit)
  exact ⟨s,hs,X,f,hf,hsub⟩

#print axioms exists_owned_partial_selection
#print axioms realizable_choice_of_internal_buckets
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableBucket
