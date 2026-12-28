import KYPortableOwnedTailGeneric
import KYSyntacticEndExtension

/-! Product genericity with the very same model-owned tail filter.
The target is supplied by its literal end inclusion in the source.
Both sections of a dense set are genuine Separation objects. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx)
open InternalSeed (FunctionCode Edge)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1250000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S)
variable (e : EndExtension S R)

def codedDenseAt {n} (Q D : Fin n) : Formula n :=
  (subAt D Q).and (boundedAll Q (boundedEx D.succ (subAt 1 0)))

theorem realize_codedDenseAt {n} (Q D : Fin n) (ρ : Fin n → B) :
    realize S (codedDenseAt Q D) ρ ↔ CodedDenseSubset S (ρ Q) (ρ D) := by
  simp only [codedDenseAt,realize,realize_subAt S,realize_model_boundedAll S,
    realize_model_boundedEx S,CodedDenseSubset]
  constructor
  · rintro ⟨typed,h⟩
    refine ⟨typed,fun p hp => ?_⟩
    obtain ⟨q,hq,hpq⟩ := h p hp
    exact ⟨q,typed q hq,hq,hpq⟩
  · rintro ⟨typed,h⟩
    refine ⟨typed,fun p hp => ?_⟩
    obtain ⟨q,_,hq,hpq⟩ := h p hp
    exact ⟨q,hq,hpq⟩

include N in
theorem exists_all_coded_dense_subsets (T : B) :
    ∃ D, ∀ d, S d D ↔ CodedDenseSubset S T d := by
  obtain ⟨D,hD⟩ := sepExists S N (power S N T)
    ⟨1,codedDenseAt 1 0,fun _ => T,fun d => realize_codedDenseAt S 1 0 (extend d (fun _ => T))⟩
  exact ⟨D,fun d => (hD d).trans ⟨And.right,fun hd => ⟨(mem_power S N T d).2 hd.1,hd⟩⟩⟩

theorem end_dense_iff (T d : B) :
    CodedDenseSubset R (e.map T) (e.map d) ↔ CodedDenseSubset S T d := by
  constructor
  · rintro ⟨ht,hd⟩
    refine ⟨(e.sub_iff S R d T).1 ht,?_⟩
    intro p hp
    obtain ⟨q,hq,hdq,hpq⟩ := hd (e.map p) ((e.mem_iff p T).2 hp)
    obtain ⟨q',hq',rfl⟩ := e.lift_member T q hq
    exact ⟨q',hq',(e.mem_iff q' d).1 hdq,(e.sub_iff S R p q').1 hpq⟩
  · rintro ⟨ht,hd⟩
    refine ⟨(e.sub_iff S R d T).2 ht,?_⟩
    intro p hp
    obtain ⟨p',hp',rfl⟩ := e.lift_member T p hp
    obtain ⟨q,hq,hdq,hpq⟩ := hd p' hp'
    exact ⟨e.map q,(e.mem_iff q T).2 hq,(e.mem_iff q d).2 hdq,(e.sub_iff S R p' q).2 hpq⟩

/-- The old-model recursion meets all target dense sets once its
enumeration covers the actual internal target dense pool. -/
theorem source_owned_H_meets_target {T D : B} (pool : ∀ d, S d D ↔ CodedDenseSubset S T d)
    {Θ W E anchor : A} (hΘ : CodedOrdinal R Θ) (nonempty : ∃ i, R i Θ)
    (hAnchor : R anchor (e.map T))
    (hW : SetWF R (e.map T) (ordEdge R M W)) (hLin : OrderLinear R M (e.map T) W)
    (closed : CodedPrefixClosure R M Θ (e.map T))
    (enumeration : FunctionCode R M E Θ (e.map D))
    (cover : ∀ d, R d (e.map D) → ∃ i, R i Θ ∧ Edge R M E i d) :
    ∃ H, OwnedForcingFilter R (e.map T) H ∧ R anchor H ∧
      ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t (e.map d) := by
  have dense (d : A) (hd : R d (e.map D)) : CodedDenseSubset R (e.map T) d := by
    obtain ⟨d',hd',rfl⟩ := e.lift_member D d hd
    exact (end_dense_iff R S e T d').2 ((pool d').1 hd')
  obtain ⟨H,hH,ha,hMeet⟩ := exists_source_owned_high_generic R M hΘ
    nonempty hAnchor hW hLin closed enumeration cover dense
  exact ⟨H,hH,ha,fun d hd => hMeet (e.map d) ((e.mem_iff d D).2 ((pool d).2 hd))⟩

structure CodedProductDense (P T D : B) : Prop where
  typed : sub S D (product S N P T)
  dense : ∀ p t, S p P → S t T → ∃ q u, S q P ∧ S u T ∧
    S (pair S N q u) D ∧ sub S p q ∧ sub S t u

private def tailSectionF : Formula 4 :=
  boundedEx 1 ((subAt 3 0).and (pairMemAt 4 0 1))

private theorem realize_tailSectionF (P p D t : B) :
    realize S tailSectionF (extend t ![P,p,D]) ↔
      ∃ q, S q P ∧ sub S p q ∧ S (pair S N q t) D := by
  simp only [tailSectionF,realize_model_boundedEx S,realize,realize_subAt S,realize_pairMemAt_any S N]
  rfl

theorem target_dense_tail_section {P T D : B} (hD : CodedProductDense S N P T D)
    {p : B} (hp : S p P) :
    ∃ E, CodedDenseSubset S T E ∧
      ∀ t, S t E ↔ S t T ∧ ∃ q, S q P ∧ sub S p q ∧ S (pair S N q t) D := by
  obtain ⟨E,hE⟩ := sepExists S N T ⟨3,tailSectionF,![P,p,D],realize_tailSectionF S N P p D⟩
  refine ⟨E,⟨fun t ht => ((hE t).1 ht).1,?_⟩,hE⟩
  intro t ht
  obtain ⟨q,u,hq,hu,hqu,hpq,htu⟩ := hD.dense p t hp ht
  exact ⟨u,hu,(hE u).2 ⟨hu,q,hq,hpq,hqu⟩,htu⟩

private def headSectionF : Formula 3 := boundedEx 1 (pairMemAt 3 1 0)

private theorem realize_headSectionF (H D p : A) :
    realize R headSectionF (extend p ![H,D]) ↔ ∃ t, R t H ∧ R (pair R M p t) D := by
  simp only [headSectionF,realize_model_boundedEx R,realize_pairMemAt_any R M]
  rfl

/-- Every actual target product dense set is met by the very same
given head filter and H. No external product generic is chosen. -/
theorem head_tail_meet_target_dense {P T D : B} (hD : CodedProductDense S N P T D)
    (H : A) (hH : OwnedForcingFilter R (e.map T) H)
    (highMeet : ∀ d, CodedDenseSubset S T d → ∃ t, R t H ∧ R t (e.map d))
    (G : Set A)
    (headMeet : ∀ d, CodedDenseSubset R (e.map P) d → ∃ p, p∈G ∧ R p d) :
    ∃ p∈G, ∃ t, R p (e.map P) ∧ R t H ∧ R t (e.map T) ∧ R (pair R M p t) (e.map D) := by
  obtain ⟨X,hX⟩ := sepExists R M (e.map P)
    ⟨2,headSectionF,![H,e.map D],realize_headSectionF R M H (e.map D)⟩
  have dense : CodedDenseSubset R (e.map P) X := by
    refine ⟨fun p hp => ((hX p).1 hp).1,?_⟩
    intro x hx
    obtain ⟨p,hp,rfl⟩ := e.lift_member P x hx
    obtain ⟨E,hE,read⟩ := target_dense_tail_section S N hD hp
    obtain ⟨t,ht,hTE⟩ := highMeet E hE
    obtain ⟨t',ht',rfl⟩ := e.lift_member E t hTE
    obtain ⟨_,q,hq,hpq,hd⟩ := (read t').1 ht'
    have hq' := (e.mem_iff q P).2 hq
    have hd' : R (pair R M (e.map q) (e.map t')) (e.map D) := by
      rw [← e.pair_map S R N M]
      exact (e.mem_iff _ _).2 hd
    exact ⟨e.map q,hq',(hX _).2 ⟨hq',e.map t',ht,hd'⟩,(e.sub_iff S R p q).2 hpq⟩
  obtain ⟨p,hp,hpX⟩ := headMeet X dense
  obtain ⟨hpP,t,ht,hPT⟩ := (hX p).1 hpX
  exact ⟨p,hp,t,hpP,ht,hH.typed t ht,hPT⟩

#print axioms exists_all_coded_dense_subsets
#print axioms source_owned_H_meets_target
#print axioms target_dense_tail_section
#print axioms head_tail_meet_target_dense
end KaragilaYuan.SyntacticForcingModel.InternalZF
