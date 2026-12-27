import KYPriorCollapseNative
import KYPriorEastonSmallStratum

set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Literal domain/range density and true κ⁺-closure for every chain
whose graph is in the actual prior ground. External chains are not
silently assumed to be owned. -/
namespace KYGroundModel.PriorCollapseNative
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorInternalInjection
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.PriorHighFamily (UnionRows actual_union choose_actual_injections union_injection_product)
open KYGroundModel.PriorEastonSize (productGround injection_product_left)
open KYGroundModel.PriorCollapseTransfer (Product)
open KYGroundModel.CriticalSentenceParts (GraphFunction)
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def projectWitnessF : Formula 1 :=
  .ex (.ex ((pairAt 2 1 0).and (.ex (pairAt 1 2 0))))

def DomainWitness (a b : T) : Prop :=
  ∃ x : T, b.val=ZFSet.pair a.val x.val

include M in
theorem realize_projectWitnessF (z a b : T) (hz : z.val=ZFSet.pair a.val b.val) :
    realize GroundMem projectWitnessF (extend z Axioms.emptyEnv) ↔ DomainWitness a b := by
  simp only [projectWitnessF,DomainWitness,realize,ground_realize_pairAt C M]
  change (∃ a' b' : T, z.val=ZFSet.pair a'.val b'.val ∧ ∃ x : T, b'.val=ZFSet.pair a'.val x.val) ↔ _
  constructor
  · rintro ⟨a',b',he,w,hw⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (he.symm.trans hz)
    exact ⟨w,e₂.symm.trans (e₁.symm ▸ hw)⟩
  · rintro ⟨w,hw⟩
    exact ⟨a,b,hz,w,hw⟩

include M in
theorem all_domain_injection {K S B p : T} (hp : IsCollapse K S B p)
    (all : ∀ a : T, a.val∈S.val → Domain p a) : ∃ F : T, Injection C F S p := by
  obtain ⟨F,hF,_⟩ := injection_of_bounded_formula C M S p projectWitnessF Axioms.emptyEnv
    DomainWitness (fun z a b hz => realize_projectWitnessF M z a b hz) (by
      intro a ha
      obtain ⟨x,hx⟩ := all a ha
      exact ⟨⟨_,rawPair_ground C M a.property x.property⟩,hx,x,rfl⟩) (by
      rintro a _ b c hb hc ⟨x,hx⟩ ⟨y,hy⟩
      have hxy := hp.functional a x y (hx ▸ hb) (hy ▸ hc)
      exact Subtype.ext (hx.trans (hxy ▸ hy.symm))) (by
      rintro a b _ _ c _ ⟨x,hx⟩ ⟨y,hy⟩
      exact Subtype.ext (ZFSet.pair_inj.1 (hx.symm.trans hy)).1)
  exact ⟨F,hF⟩

include M in
theorem fresh_domain {K S B p : T} (hS : Cardinal C S) (hKS : K.val∈S.val)
    (hp : IsCollapse K S B p) : ∃ a : T, a.val∈S.val ∧ ¬ Domain p a := by
  by_contra! h
  obtain ⟨F,hF⟩ := all_domain_injection M hp h
  obtain ⟨I,hI⟩ := hp.small
  obtain ⟨J,hJ⟩ := injection_compose C M hF hI
  exact no_injection_to_member C M hS hKS hJ

theorem domain_dense {Ω K S B p Sq a : T}
    (hΩ : Ω.val=ωSet) (hΩK : Ω.val∈K.val) (hK : K.val.IsOrdinal)
    (hSq : Injection C Sq (Product M K K) K)
    (hp : IsCollapse K S B p) (ha : a.val∈S.val) (ne : ∃ b : T, b.val∈B.val) :
    ∃ q : T, IsCollapse K S B q ∧ p.val⊆q.val ∧ Domain q a := by
  by_cases h : Domain p a
  · exact ⟨p,hp,fun _ hx => hx,h⟩
  · obtain ⟨x,hx⟩ := ne
    let q := added M p a x
    exact ⟨q,add_condition M hΩ hΩK hK hSq hp ha hx h,
      fun y hy => ZFSet.mem_insert_iff.2 (Or.inr hy),x,ZFSet.mem_insert_iff.2 (Or.inl rfl)⟩

theorem range_dense {Ω K S B p Sq x : T}
    (hΩ : Ω.val=ωSet) (hΩK : Ω.val∈K.val) (hK : K.val.IsOrdinal)
    (hSq : Injection C Sq (Product M K K) K)
    (hS : Cardinal C S) (hKS : K.val∈S.val)
    (hp : IsCollapse K S B p) (hx : x.val∈B.val) :
    ∃ q : T, IsCollapse K S B q ∧ p.val⊆q.val ∧ ∃ a : T, GoesTo q a x := by
  obtain ⟨a,ha,hf⟩ := fresh_domain M hS hKS hp
  let q := added M p a x
  exact ⟨q,add_condition M hΩ hΩK hK hSq hp ha hx hf,
    fun y hy => ZFSet.mem_insert_iff.2 (Or.inr hy),a,ZFSet.mem_insert_iff.2 (Or.inl rfl)⟩

def swapPairF : Formula 1 :=
  .ex (.ex (.ex (.ex ((pairAt 4 3 2).and ((pairAt 3 1 0).and (pairAt 2 0 1))))))

def SwapPair (x y : T) : Prop :=
  ∃ a b : T, x.val=ZFSet.pair a.val b.val ∧ y.val=ZFSet.pair b.val a.val

include M in
theorem realize_swapPairF (p x y : T) (hp : p.val=ZFSet.pair x.val y.val) :
    realize GroundMem swapPairF (extend p Axioms.emptyEnv) ↔ SwapPair x y := by
  simp only [swapPairF,SwapPair,realize,ground_realize_pairAt C M]
  change (∃ x' y' a b : T, p.val=ZFSet.pair x'.val y'.val ∧
    x'.val=ZFSet.pair a.val b.val ∧ y'.val=ZFSet.pair b.val a.val) ↔ _
  constructor
  · rintro ⟨x',y',a,b,he,hx,hy⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 (he.symm.trans hp)
    exact ⟨a,b,e₁.symm.trans hx,e₂.symm.trans hy⟩
  · exact fun ⟨a,b,hx,hy⟩ => ⟨x,y,a,b,hp,hx,hy⟩

theorem injection_swap_pair (A B : T) :
    ∃ F : T, Injection C F (Product M A B) (Product M B A) := by
  have det {x y z : T} (h : SwapPair x y) (h' : SwapPair x z) : y=z := by
    obtain ⟨a,b,hx,hy⟩ := h
    obtain ⟨a',b',hx',hz⟩ := h'
    obtain ⟨ea,eb⟩ := ZFSet.pair_inj.1 (hx.symm.trans hx')
    exact Subtype.ext (by rw [hy,hz,ea,eb])
  have symm {x y : T} (h : SwapPair x y) : SwapPair y x := by
    obtain ⟨a,b,hx,hy⟩ := h
    exact ⟨b,a,hy,hx⟩
  obtain ⟨F,hF,_⟩ := injection_of_bounded_formula C M (Product M A B) (Product M B A)
    swapPairF Axioms.emptyEnv SwapPair (realize_swapPairF M) (by
      intro x hx
      obtain ⟨a,ha,b,hb,he⟩ := ZFSet.mem_prod.1 hx
      let a' : T := ⟨a,C.transitive ha A.property⟩
      let b' : T := ⟨b,C.transitive hb B.property⟩
      exact ⟨⟨_,rawPair_ground C M b'.property a'.property⟩,ZFSet.pair_mem_prod.2 ⟨hb,ha⟩,
        a',b',he,rfl⟩)
    (fun _ _ _ _ _ _ h₁ h₂ => det h₁ h₂)
    (fun _ _ _ _ _ _ h₁ h₂ => det (symm h₁) (symm h₂))
  exact ⟨F,hF⟩

def Descending (α Q f : T) : Prop :=
  ∀ i j p q : T, i.val∈α.val → j.val∈α.val → i.val∈j.val →
    p.val∈Q.val → q.val∈Q.val → GoesTo f i p → GoesTo f j q → p.val⊆q.val

include M in
theorem actual_collapse_closed_chain (AC : GroundWellOrdering C)
    {K S B Q α f Sq Iα : T}
    (pool : ExactPool K S B Q)
    (hSq : Injection C Sq (Product M K K) K)
    (hα : α.val.IsOrdinal) (size : Injection C Iα α K)
    (hF : GraphFunction f.val α.val Q.val)
    (desc : Descending α Q f) :
    ∃ q : T, q.val∈Q.val ∧
      (∀ z : ZFSet.{u}, z∈q.val ↔ UnionRows C α f Q z) ∧
      ∀ i p : T, i.val∈α.val → p.val∈Q.val → GoesTo f i p → p.val⊆q.val := by
  obtain ⟨q,hq⟩ := actual_union C M α f Q
  have small : ∃ I : T, Injection C I q K := by
    obtain ⟨G,hG⟩ := choose_actual_injections C M AC hF
      (fun _ p _ hp _ => ((pool p).1 hp).small)
    obtain ⟨I,hI⟩ := union_injection_product C M hα hF hG hq
    obtain ⟨J,hJ⟩ := injection_swap_pair M α K
    obtain ⟨J',hJ'⟩ := injection_product_left M K size
    obtain ⟨L,hL⟩ := injection_compose C M hI hJ
    obtain ⟨H,hH⟩ := injection_compose C M hL hJ'
    exact injection_compose C M hH hSq
  refine ⟨q,(pool q).2 ⟨?_,?_,small⟩,hq,?_⟩
  · intro z hz
    obtain ⟨i,p,hi,hp,he,hz⟩ := (hq z).1 hz
    exact ((pool p).1 hp).sub hz
  · intro a x y hx hy
    obtain ⟨i,p,hi,hp,hfp,hxp⟩ := (hq _).1 hx
    obtain ⟨j,q,hj,hq',hfq,hyq⟩ := (hq _).1 hy
    rcases ZFSet.IsOrdinal.mem_trichotomous (hα.mem hi) (hα.mem hj) with h|h|h
    · exact ((pool q).1 hq').functional a x y (desc i j p q hi hj h hp hq' hfp hfq hxp) hyq
    · have he : i=j := Subtype.ext h
      have ep : p=q := Subtype.ext (hF.single _ _ _ hfp (he.symm ▸ hfq))
      exact ((pool p).1 hp).functional a x y hxp (ep.symm ▸ hyq)
    · exact ((pool p).1 hp).functional a x y hxp (desc j i q p hj hi h hq' hp hfq hfp hyq)
  · intro i p hi hp he z hz
    exact (hq z).2 ⟨i,p,hi,hp,he,hz⟩

theorem actual_collapse_closed_below_successor (AC : GroundWellOrdering C)
    {W K S B Q α f Sq : T}
    (pool : ExactPool K S B Q)
    (hK : K.val.IsOrdinal) (hS : SuccCard C W K S)
    (hSq : Injection C Sq (Product M K K) K)
    (hα : α.val∈S.val) (hF : GraphFunction f.val α.val Q.val)
    (desc : Descending α Q f) :
    ∃ q : T, q.val∈Q.val ∧
      (∀ z : ZFSet.{u}, z∈q.val ↔ UnionRows C α f Q z) ∧
      ∀ i p : T, i.val∈α.val → p.val∈Q.val → GoesTo f i p → p.val⊆q.val := by
  obtain ⟨I,hI⟩ := inject_ordinal_below_successor C M hK hS hα
  exact actual_collapse_closed_chain M AC pool hSq (hS.2.1.1.mem hα) hI hF desc

#print axioms domain_dense
#print axioms range_dense
#print axioms actual_collapse_closed_below_successor

end KYGroundModel.PriorCollapseNative
