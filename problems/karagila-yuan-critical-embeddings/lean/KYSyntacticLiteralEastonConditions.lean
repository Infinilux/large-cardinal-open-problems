import KYPortableCohenNames
import KYSyntacticOwnedInjection

set_option Elab.async false
set_option maxHeartbeats 3050000

/-! The original literal Easton condition formula interpreted in an
arbitrary ZF membership model, with its actual internally owned
condition pool. No use of a transitive presentation or ambient
cardinals. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open UltrapowerSentence (boundedAll boundedEx traceAt oneToOneAt)
open CriticalSentenceParts (arrowAt)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "entry" => PortableCohen.tuple R M

def Key (D Ω C Bit a n i δ b : A) : Prop :=
  R a D ∧ R n Ω ∧ R b Bit ∧ ∃ L, Edge R C a L ∧ R i L ∧ R δ L

def Valid (p D Ω C Bit : A) : Prop :=
  ∀ z, R z p → ∃ a n i δ b, z=entry a n i δ b ∧ Key R D Ω C Bit a n i δ b

def Partial (p : A) : Prop :=
  ∀ a n i δ b b', R (entry a n i δ b) p → R (entry a n i δ b') p → b=b'

def Active (p a : A) : Prop := ∃ t, R (pair R M a t) p

def Bounded (p D Cuts : A) : Prop :=
  ∀ δ, R δ Cuts → ∃ β, R β δ ∧
    ∀ a, R a D → R a δ → Active R M p a → R a β ∨ a=β

def CoordinateSlice (p a E : A) : Prop := ∀ z, R z E ↔
  R z p ∧ ∃ t, z=pair R M a t

def LocalSmall (p D C : A) : Prop :=
  ∀ a, R a D → ∃ L E J β, R β L ∧ Edge R C a L ∧ CoordinateSlice R M p a E ∧
    CodedInjection R M E β J

structure Condition (p D Ω C Bit Cuts : A) : Prop where
  valid : Valid R M p D Ω C Bit
  single : Partial R M p
  support : Bounded R M p D Cuts
  small : LocalSmall R M p D C

theorem realize_key {k} (D Ω C Bit a n i δ b : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.keyAt D Ω C Bit a n i δ b) ρ ↔
      Key R (ρ D) (ρ Ω) (ρ C) (ρ Bit) (ρ a) (ρ n) (ρ i) (ρ δ) (ρ b) := by
  simp only [PriorEastonConditions.keyAt,Key,realize,realize_edge]
  rfl

theorem realize_valid {k} (p D Ω C Bit : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.validAt p D Ω C Bit) ρ ↔
      Valid R M (ρ p) (ρ D) (ρ Ω) (ρ C) (ρ Bit) := by
  simp only [PriorEastonConditions.validAt,Valid,realize_model_boundedAll R,realize,
    PortableCohen.realize_tupleAt R M,realize_key R,PriorEastonConditions.up6]
  rfl

theorem realize_partial {k} (p : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.finiteFunctionAt p) ρ ↔ Partial R M (ρ p) := by
  simp only [PriorEastonConditions.finiteFunctionAt,Partial,Axioms.realize_all,Axioms.realize_imp,
    realize,PortableCohen.realize_hasTupleAt R M,PriorEastonConditions.up6]
  exact ⟨fun h a n i δ b b' h₁ h₂ => h a n i δ b b' ⟨h₁,h₂⟩,
    fun h a n i δ b b' hs => h a n i δ b b' hs.1 hs.2⟩

theorem realize_bounded {k} (p D Cuts : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.supportAt p D Cuts) ρ ↔ Bounded R M (ρ p) (ρ D) (ρ Cuts) := by
  simp only [PriorEastonConditions.supportAt,PriorEastonConditions.activeAt,Bounded,Active,
    realize_model_boundedAll R,realize_model_boundedEx R,
    Axioms.realize_imp,Axioms.realize_disj,realize,realize_pairMemAt_any R M]
  exact ⟨fun h δ hδ => by
      obtain ⟨β,hβ,h⟩ := h δ hδ
      exact ⟨β,hβ,fun a ha hδ hP => h a ha ⟨hδ,hP⟩⟩,
    fun h δ hδ => by
      obtain ⟨β,hβ,h⟩ := h δ hδ
      exact ⟨β,hβ,fun a ha hA => h a ha hA.1 hA.2⟩⟩

theorem realize_slice {k} (p a E : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.coordSliceAt p a E) ρ ↔ CoordinateSlice R M (ρ p) (ρ a) (ρ E) := by
  simp only [PriorEastonConditions.coordSliceAt,CoordinateSlice,traceAt,Axioms.realize_all,
    Axioms.realize_equiv,realize,realize_pairAt_any R M]
  rfl

private theorem read_bounded_injection {k} (J E β : Fin k) (ρ : Fin k → A) :
    (realize R (arrowAt J E β) ρ ∧ realize R (oneToOneAt J E β) ρ) ↔
      CodedInjection R M (ρ E) (ρ β) (ρ J) := by
  simp only [oneToOneAt,arrowAt,realize_model_boundedAll R,Axioms.realize_all,Axioms.realize_imp,
    realize,realize_pairMemAt_any R M,realize_pairAt_any R M]
  constructor
  · rintro ⟨⟨ht,he,hs⟩,hI⟩
    have read (x z : A) (h : ordEdge R M (ρ J) x z) : R x (ρ E) ∧ R z (ρ β) := by
      obtain ⟨a,b,ha,hb,eq⟩ := he _ h
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨ha,hb⟩
    exact ⟨ht,he,fun x y z h h' => hs x y z ⟨h,h'⟩,fun x y z hx hy =>
      hI x (read x z hx).1 y (read y z hy).1 z (read x z hx).2 ⟨hx,hy⟩⟩
  · intro hF
    exact ⟨⟨hF.total,hF.entries,fun x y z h => hF.single x y z h.1 h.2⟩,
      fun x _ y _ z _ h => hF.one x y z h.1 h.2⟩

theorem realize_small {k} (p D C : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.localSmallAt p D C) ρ ↔ LocalSmall R M (ρ p) (ρ D) (ρ C) := by
  simp only [PriorEastonConditions.localSmallAt,LocalSmall,realize_model_boundedAll R,realize_model_boundedEx R,
    realize,PriorEastonConditions.up5]
  apply forall_congr'; intro a
  apply imp_congr_right; intro ha
  apply exists_congr; intro L
  apply exists_congr; intro E
  apply exists_congr; intro J
  apply exists_congr; intro β
  let env := extend β (extend J (extend E (extend L (extend a ρ))))
  exact Iff.rfl.and ((realize_edge R C.succ.succ.succ.succ.succ 4 3 env).and
    ((realize_slice R M p.succ.succ.succ.succ.succ 4 2 env).and (read_bounded_injection R M 1 2 0 env)))

theorem realize_condition {k} (p D Ω C Bit Cuts : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.conditionAt p D Ω C Bit Cuts) ρ ↔
      Condition R M (ρ p) (ρ D) (ρ Ω) (ρ C) (ρ Bit) (ρ Cuts) := by
  simp only [PriorEastonConditions.conditionAt,realize,realize_valid R M,realize_partial R M,
    realize_bounded R M,realize_small R M]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.valid,h.single,h.support,h.small⟩⟩

def Pool (Q D Ω C Bit Cuts : A) : Prop :=
  ∀ p, R p Q ↔ Condition R M p D Ω C Bit Cuts

theorem realize_pool {k} (Q D Ω C Bit Cuts : Fin k) (ρ : Fin k → A) :
    realize R (PriorEastonConditions.poolAt Q D Ω C Bit Cuts) ρ ↔
      Pool R M (ρ Q) (ρ D) (ρ Ω) (ρ C) (ρ Bit) (ρ Cuts) := by
  simp only [PriorEastonConditions.poolAt,Pool,Axioms.realize_all,Axioms.realize_equiv,
    realize,realize_condition R M]
  rfl

theorem exists_pool (D Ω C Bit Cuts : A) : ∃ Q, Pool R M Q D Ω C Bit Cuts := by
  obtain ⟨B,hCB,hB⟩ := InternalOmega.exists_transitive_bound R M C
  have hUpper {a L x : A} (hL : Edge R C a L) (hx : R x L) : R x B := by
    obtain ⟨p,hp,he⟩ := hL
    have hp' : R (pair R M a L) C := (PortableCheck.nativePair_iff_pair R M p a L).mp he ▸ hp
    exact hB hx (hB ((mem_upair R M a L L).mpr (.inr rfl))
      (hB ((mem_upair R M _ _ _).mpr (.inr rfl) : R (upair R M a L) (pair R M a L))
        (hB hp' hCB)))
  let U := product R M D (product R M Ω (product R M B (product R M B Bit)))
  let φ : Def R (fun p => Condition R M p D Ω C Bit Cuts) :=
    ⟨5,PriorEastonConditions.conditionAt 0 1 2 3 4 5,![D,Ω,C,Bit,Cuts],fun p =>
      realize_condition R M 0 1 2 3 4 5 (extend p ![D,Ω,C,Bit,Cuts])⟩
  let Q := InternalZF.sep R M (power R M U) φ
  refine ⟨Q,fun p => (mem_sep R M (power R M U) φ p).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩⟩
  apply (mem_power R M U p).mpr
  intro z hz
  obtain ⟨a,n,i,δ,b,rfl,ha,hn,hb,L,hL,hi,hδ⟩ := hp.valid z hz
  exact (pair_mem_product R M _ _ _ _).mpr ⟨ha,
    (pair_mem_product R M _ _ _ _).mpr ⟨hn,
      (pair_mem_product R M _ _ _ _).mpr ⟨hUpper hL hi,
        (pair_mem_product R M _ _ _ _).mpr ⟨hUpper hL hδ,hb⟩⟩⟩⟩

theorem pool_top {Q D Ω C Bit Cuts : A} (S : Pool R M Q D Ω C Bit Cuts)
    (cutNonempty : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ)
    (cutoff : ∀ a, R a D → ∃ L, Edge R C a L ∧ R (InternalOmega.zero R M) L) :
    R (InternalOmega.zero R M) Q ∧
      ∀ p, R p Q → le R p (InternalOmega.zero R M) := by
  let z := InternalOmega.zero R M
  have empty := InternalOmega.not_mem_zero R M
  refine ⟨(S z).mpr ⟨?_,?_,?_,?_⟩,fun p _ x hx => (empty x hx).elim⟩
  · exact fun x hx => (empty x hx).elim
  · exact fun a n i d b b' h _ => (empty _ h).elim
  · refine fun δ hδ => ⟨z,cutNonempty δ hδ,fun a _ _ hA => ?_⟩
    obtain ⟨t,ht⟩ := hA
    exact (empty _ ht).elim
  · intro a ha
    obtain ⟨L,hL,hz⟩ := cutoff a ha
    exact ⟨L,z,z,z,hz,hL,fun x => ⟨fun h => (empty x h).elim,fun h => (empty x h.1).elim⟩,
      ⟨fun x hx => (empty x hx).elim,fun x hx => (empty x hx).elim,
        fun x y u h _ => (empty _ h).elim,fun x y u h _ => (empty _ h).elim⟩⟩

#print axioms exists_pool
#print axioms pool_top
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
