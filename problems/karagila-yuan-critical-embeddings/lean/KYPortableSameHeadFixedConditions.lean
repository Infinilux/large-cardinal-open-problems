import KYSyntacticLiteralEastonSystem
import KYSyntacticSeedMeasure
import KYSyntacticEndExtension
import KYSyntacticRankedCollection

/-! Every source Easton condition is fixed by the actual ground image.
Only pointwise fixation of ordinals below κ is needed: internally bounded
support bounds all five ordinal fields in every member of a condition. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax FiniteRowTransfer
open UltrapowerSentence (boundedAll boundedEx)
open InternalSeed

set_option Elab.async false
set_option maxHeartbeats 1500000

universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def TupleBound (p β : A) : Prop :=
  ∀ x, R x p → ∃ a n i δ b, R a β ∧ R n β ∧ R i β ∧ R δ β ∧ R b β ∧
    x=PortableCohen.tuple R M a n i δ b

def tupleBoundAt {k : ℕ} (p β : Fin k) : Formula k :=
  boundedAll p (boundedEx β.succ (boundedEx β.succ.succ
    (boundedEx β.succ.succ.succ (boundedEx β.succ.succ.succ.succ
      (boundedEx β.succ.succ.succ.succ.succ
        (PriorEastonConditions.tupleAt 5 4 3 2 1 0))))))

theorem realize_tupleBoundAt {k : ℕ} (p β : Fin k) (ρ : Fin k → A) :
    realize R (tupleBoundAt p β) ρ ↔ TupleBound R M (ρ p) (ρ β) := by
  simp only [tupleBoundAt, TupleBound, realize_model_boundedAll R, realize_model_boundedEx R,
    PortableCohen.realize_tupleAt R M]
  constructor
  · intro h x hx
    obtain ⟨a,ha,n,hn,i,hi,δ,hδ,b,hb,e⟩ := h x hx
    exact ⟨a,n,i,δ,b,ha,hn,hi,hδ,hb,e⟩
  · intro h x hx
    obtain ⟨a,n,i,δ,b,ha,hn,hi,hδ,hb,e⟩ := h x hx
    exact ⟨a,ha,n,hn,i,hi,δ,hδ,b,hb,e⟩

theorem ActualSource.condition_tupleBound {D C Cuts κ p : A} (T : ActualSource R M D C Cuts κ)
    (hp : R p T.Q) : ∃ β, R β κ ∧ TupleBound R M p β := by
  have pCond := (T.conditions p).1 hp
  obtain ⟨s,hsκ,hS⟩ := pCond.support κ T.geometry.kappaCut
  let t := InternalOmega.succ R M s
  have htκ : R t κ := PortableCohen.internal_initial_succ_closed R M T.geometry.kappaInitial
    T.geometry.omegaKappa hsκ
  obtain ⟨β,hβD,htβ⟩ := T.geometry.cofinal t htκ
  have hβκ := T.geometry.below β hβD
  have βOrd := CodedOrdinal.member R M T.geometry.kappaInitial.1 hβκ
  have hsβ : R s β :=
    htβ.elim (fun h => βOrd.1 s t ((InternalOmega.mem_succ R M s s).2 (.inl rfl)) h)
      (fun e => e ▸ (InternalOmega.mem_succ R M s s).2 (.inl rfl))
  obtain ⟨B,hB⟩ := T.geometry.cutoffs.total β hβD
  obtain ⟨_,hΩβ,hβCard,_,_⟩ := T.geometry.stage β B hB
  refine ⟨β,hβκ,fun x hx => ?_⟩
  obtain ⟨a,n,i,δ,b,ex,haD,hn,hbit,L,hL,hi,hδ⟩ := pCond.valid x hx
  have hAct : Active R M p a := ⟨_,ex ▸ hx⟩
  have haβ := (hS a haD (T.geometry.below a haD) hAct).elim
    (fun h => βOrd.1 a s h hsβ) (fun e => e.symm ▸ hsβ)
  obtain ⟨_,_,_,_,hLC⟩ := T.geometry.stage a L hL
  have belowL (z : A) (hz : R z L) : R z β := by
    rcases CodedOrdinal.compare R M hLC.2.1.1 βOrd with eq|lt|bad
    · exact eq ▸ hz
    · exact βOrd.1 z L hz lt
    · exact (hLC.2.2.2 β bad ⟨hβCard,haβ⟩).elim
  have hbΩ : R b (InternalOmega.omega R M) := by
    let z := InternalOmega.zero R M
    let o := InternalOmega.succ R M z
    rcases (mem_upair R M z o b).1 hbit with e|e
    · exact e.symm ▸ (InternalOmega.omega_inductive R M).1
    · exact e.symm ▸ (InternalOmega.omega_inductive R M).2 _ (InternalOmega.omega_inductive R M).1
  exact ⟨a,n,i,δ,b,haβ,βOrd.1 n _ hn hΩβ,belowL i hi,belowL δ hδ,βOrd.1 b _ hbΩ hΩβ,ex⟩

variable {B : Type v} (S : B → B → Prop) (N : WModelOfZF S)
variable (E : EndExtension R S) (J : B → A) (ele : InternalSeed.Elementary S R J)

include M ele in
theorem composite_tuple (a n i δ b : B) :
    E.map (J (PortableCohen.tuple S N a n i δ b)) =
      PortableCohen.tuple S N (E.map (J a)) (E.map (J n)) (E.map (J i)) (E.map (J δ)) (E.map (J b)) := by
  let φ : Formula 6 := PriorEastonConditions.tupleAt 0 1 2 3 4 5
  let ρ : Fin 6 → B := ![PortableCohen.tuple S N a n i δ b,a,n,i,δ,b]
  have h := (PortableCohen.realize_tupleAt R M 0 1 2 3 4 5 (J ∘ ρ)).1
    ((ele φ ρ).2 ((PortableCohen.realize_tupleAt S N 0 1 2 3 4 5 ρ).2 rfl))
  change J (PortableCohen.tuple S N a n i δ b) = PortableCohen.tuple R M (J a) (J n) (J i) (J δ) (J b) at h
  rw [h]
  simp only [PortableCohen.tuple,E.pair_map R S M N]

include M ele in
theorem composite_fixes_bounded_tuple_set {p β : B} (hp : TupleBound S N p β)
    (fixβ : E.map (J β)=β) (fix : ∀ x, S x β → E.map (J x)=x) :
    E.map (J p)=p := by
  have m (x : B) : S (E.map (J x)) (E.map (J p)) ↔ S x p :=
    (E.mem_iff _ _).trans (by
      have h := ele (.mem 0 1) (![x,p] : Fin 2 → B)
      change (R (J x) (J p) ↔ S x p) at h
      exact h)
  have per (a n i δ b : B) (ha : S a β) (hn : S n β) (hi : S i β) (hδ : S δ β) (hb : S b β) :
      E.map (J (PortableCohen.tuple S N a n i δ b))=PortableCohen.tuple S N a n i δ b := by
    rw [composite_tuple R M S N E J ele,fix a ha,fix n hn,fix i hi,fix δ hδ,fix b hb]
  have liftBound : TupleBound R M (J p) (J β) :=
    (realize_tupleBoundAt R M 0 1 (J ∘ (![p,β] : Fin 2 → B))).1
      ((ele (tupleBoundAt 0 1) ![p,β]).2 ((realize_tupleBoundAt S N 0 1 _).2 hp))
  apply ext S N
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,ex⟩ := E.lift_member (J p) x hx
    obtain ⟨a,n,i,δ,b,ha,hn,hi,hδ,hb,ey⟩ := liftBound y hy
    have bound (u : A) (hu : R u (J β)) : S (E.map u) β :=
      fixβ ▸ (E.mem_iff _ _).2 hu
    have read : x=PortableCohen.tuple S N (E.map a) (E.map n) (E.map i) (E.map δ) (E.map b) := by
      rw [← ex,ey]
      simp only [PortableCohen.tuple,E.pair_map R S M N]
    have hfix : E.map (J x)=x := by
      rw [read]
      exact per _ _ _ _ _ (bound a ha) (bound n hn) (bound i hi) (bound δ hδ) (bound b hb)
    exact (m x).1 (hfix.symm ▸ hx)
  · intro hx
    obtain ⟨a,n,i,δ,b,ha,hn,hi,hδ,hb,rfl⟩ := hp x hx
    exact per a n i δ b ha hn hi hδ hb ▸ (m _).2 hx

include M ele in
theorem ActualSource.ground_image_fixes_conditions {D C Cuts κ : B}
    (T : ActualSource S N D C Cuts κ) (fix : ∀ b, S b κ → E.map (J b)=b) :
    ∀ p, S p T.Q → E.map (J p)=p := by
  intro p hp
  obtain ⟨β,hβ,hP⟩ := ActualSource.condition_tupleBound S N T hp
  exact composite_fixes_bounded_tuple_set R M S N E J ele hP (fix β hβ)
    (fun x hx => fix x (T.geometry.kappaInitial.1.1 x β hx hβ))

#print axioms ActualSource.condition_tupleBound
#print axioms ActualSource.ground_image_fixes_conditions
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
