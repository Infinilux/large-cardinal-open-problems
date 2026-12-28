import KYRemark32SelectTable
import KYRemark32LocalEval
import KYOriginal33GroundDecider

/-! Ground recovery of a short ordinary function into any checked set.
Only the domain ordinal is short. The codomain of raw child codes need
not be small, so the recursion decides one value at a time. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalSeed InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS PortableMove PortableCheck
open PortableTrivial
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q top : A) (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
local notation "z" => InternalOmega.zero R M
local notation "G" => unitGroup R M
local notation "I" => unitIndex R M
local notation "Inc" => unitIncidence R M
local notation "Act" => identityAction R M Q
local notation "d" => nativeValues R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "laws" => native_code_laws R M Q (unitGroup R M) (unitIndex R M) (unitIncidence R M) (identityAction R M Q)
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d laws
local instance : Preorder P₀ := codePreorder R nativeLanguage d laws
local instance : Fact (CodeLaws R nativeLanguage d) := ⟨laws⟩
local notation "fixTop" => (fun g hg => identityAction_fixed R M Q g hg top ht)
local notation "ckn" => (literalCheck R M Q G I Inc Act top ht z (unitIndex_nonempty R M) fixTop)
local notation "checkEdge" => (pairMemAt (0 : Fin 3) 1 2)

def selectorDecisionAt : Formula 4 :=
  .ex ((pairAt 0 2 3).and (pairMemAt 4 0 1))

theorem realize_selectorDecisionAt (D i q b : A) :
    ValueDecision R selectorDecisionAt (fun _ => D) i q b ↔
      Edge R M D (pair R M q i) b := by
  simp only [ValueDecision,selectorDecisionAt,realize,realize_pairAt_any R M,
    realize_pairMemAt_any R M,Edge]
  change (∃ v, v=pair R M q i ∧ R (pair R M v b) D) ↔ _
  exact ⟨by rintro ⟨v,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩


include htop in
theorem exists_ground_short_ordinary_graph
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (through : ∀ p : P₀, ∃ E : Set P₀, p∈E ∧
      ∃ g : GenericOver (obligations B₀) E,
      WModelOfZF (genericMem B₀ E g) ∧
      ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈E, R q.val y)
    {μ C T : A} (hμ : CodedOrdinal R μ)
    (hW : SetWF R Q (ordEdge R M T)) (hT : OrderLinear R M Q T)
    (closed : CodedClosedThrough R M μ Q)
    (f : A₀) (fn : FunctionCode (genericMem B₀ F hF) W (classOf B₀ F hF f) (ordinaryCheckedCode R M Q top ht F hF μ) (ordinaryCheckedCode R M Q top ht F hF C)) :
    ∃ J : A, FunctionCode R M J μ C ∧
      ∀ i b, Edge R M J i b ↔ Edge (genericMem B₀ F hF) W (classOf B₀ F hF f) (ordinaryCheckedCode R M Q top ht F hF i) (ordinaryCheckedCode R M Q top ht F hF b) := by
  let funFormula := KYGroundModel.CriticalSentenceParts.arrowAt (0 : Fin 3) 1 2
  let names : Fin 3 → A₀ := ![f,ckn μ,ckn C]
  let env (i b : A) : Fin 3 → A₀ := ![f,ckn i,ckn b]
  have ol (q p : P₀) : q≤p ↔ sub R p.val q.val := realize_subAt R 1 0 _
  obtain ⟨p₀,hp₀,hpForce⟩ := (truth B₀ F hF funFormula names).2
    ((realize_arrowAt_any (genericMem B₀ F hF) W 0 1 2 _).2 fn)
  obtain ⟨D,hD,_⟩ := exists_ground_decision_graph R M Q G I Inc Act top ht z
    (unitIndex_nonempty R M) fixTop μ C p₀ f
  let ρ : Fin 1 → A := fun _ => D
  have read (q : P₀) (i b : A) :
      ValueDecision R selectorDecisionAt ρ i q.val b ↔
      R i μ ∧ R b C ∧ q≤p₀ ∧ Force B₀ checkEdge q (env i b) :=
    (realize_selectorDecisionAt R M D i q.val b).trans (hD q i b)
  have forceFn {E : Set P₀} (g : GenericOver (obligations B₀) E)
      (Z : WModelOfZF (genericMem B₀ E g)) (q : P₀) (hq : q∈E) (hqp : q≤p₀) :
      FunctionCode (genericMem B₀ E g) Z (classOf B₀ E g f)
        (classOf B₀ E g (ckn μ)) (classOf B₀ E g (ckn C)) :=
    (realize_arrowAt_any _ Z 0 1 2 _).1
      ((truth B₀ E g funFormula names).1 ⟨q,hq,force_mono B₀ funFormula names hqp hpForce⟩)
  have forward {E : Set P₀} (g : GenericOver (obligations B₀) E)
      (Z : WModelOfZF (genericMem B₀ E g)) (q : P₀) (hq : q∈E) (i b : A)
      (hf : Force B₀ checkEdge q (env i b)) :
      Edge (genericMem B₀ E g) Z (classOf B₀ E g f)
        (classOf B₀ E g (ckn i)) (classOf B₀ E g (ckn b)) :=
    (realize_pairMemAt_any _ Z 0 1 2 _).1 ((truth B₀ E g checkEdge (env i b)).1 ⟨q,hq,hf⟩)
  have density (i : A) (r : P₀) (hi : R i μ) (hr : r≤p₀) :
      ∃ q : P₀, ∃ b, q≤r ∧ ValueDecision R selectorDecisionAt ρ i q.val b := by
    obtain ⟨E,hrE,g,Z,mE⟩ := through r
    let zV := genericMem B₀ E g
    let v := classOf B₀ E g
    have cover := literalCheck_eval_members R M Q G I Inc Act top ht htop z
      (unitIndex_nonempty R M) fixTop E g mE
    obtain ⟨y,hy,he⟩ := (forceFn g Z r hrE hr).total (v (ckn i))
      ((cover μ _).2 ⟨i,hi,rfl⟩)
    obtain ⟨b,hb,rfl⟩ := (cover C y).1 hy
    obtain ⟨q,hq,hqF⟩ := (truth B₀ E g checkEdge (env i b)).2
      ((realize_pairMemAt_any zV Z 0 1 2 _).2 he)
    obtain ⟨s,_,hsr,hsq⟩ := g.directed hrE hq
    exact ⟨s,b,hsr,(read s i b).2 ⟨hi,hb,hsr.trans hr,force_mono B₀ checkEdge _ hsq hqF⟩⟩
  have mono (i r q b : A) (_ : R i μ) (hr : R r Q) (hq : R q Q) (le : sub R r q)
      (h : ValueDecision R selectorDecisionAt ρ i r b) :
      ValueDecision R selectorDecisionAt ρ i q b := by
    let r' : P₀ := ⟨r,hr⟩
    let q' : P₀ := ⟨q,hq⟩
    have l := (ol q' r').2 le
    obtain ⟨hi,hb,hp,hf⟩ := (read r' i b).1 h
    exact (read q' i b).2 ⟨hi,hb,l.trans hp,force_mono B₀ checkEdge _ l hf⟩
  have unique (i q b c : A) (_ : R i μ) (hq : R q Q)
      (hb : ValueDecision R selectorDecisionAt ρ i q b)
      (hc : ValueDecision R selectorDecisionAt ρ i q c) : b=c := by
    let r : P₀ := ⟨q,hq⟩
    obtain ⟨E,hr,g,Z,mE⟩ := through r
    obtain ⟨_,_,hLe,hbF⟩ := (read r i b).1 hb
    have hcF := ((read r i c).1 hc).2.2.2
    exact literalCheck_eval_injective R M Q G I Inc Act top ht htop z
      (unitIndex_nonempty R M) fixTop E g
      ((forceFn g Z r hr hLe).single _ _ _ (forward g Z r hr i b hbF) (forward g Z r hr i c hcF))
  let all : Def R (fun q => ∀ i, R i μ → ∃ b, ValueDecision R selectorDecisionAt ρ i q b) :=
    ⟨2,allDecidedAt selectorDecisionAt 1 0 (fun _ => 2),![μ,D],fun q =>
      realize_allDecidedAt R selectorDecisionAt 1 0 (fun _ => 2) (extend q ![μ,D])⟩
  obtain ⟨P,hP⟩ := sepExists R M Q all
  have denseBelow (r : P₀) (hr : r≤p₀) : ∃ q≤r, R q.val P := by
    have localDecide (i t : A) (hi : R i μ) (htq : R t Q) (h : sub R r.val t) :
        ∃ q b, R q Q ∧ sub R t q ∧ ValueDecision R selectorDecisionAt ρ i q b := by
      let t' : P₀ := ⟨t,htq⟩
      obtain ⟨q,b,hqt,hdec⟩ := density i t' hi (((ol t' r).2 h).trans hr)
      exact ⟨q.val,b,q.property,(ol q t').1 hqt,hdec⟩
    obtain ⟨q,L,hq,hqr,graph,readL⟩ := owned_short_decisionTable_dense_below R M
      selectorDecisionAt ρ hμ r.property hW hT closed localDecide mono unique
    exact ⟨⟨q,hq⟩,(ol ⟨q,hq⟩ r).2 hqr,(hP q).2 ⟨hq,fun i hi => by
      obtain ⟨b,_,hb⟩ := graph.total i hi
      exact ⟨b,((readL i b).1 hb).2⟩⟩⟩
  obtain ⟨q,hq,hqa,hqP⟩ := meet_below_owned_anchor R M Q G I Inc Act F hF meet hp₀ P denseBelow
  have total (i : A) (hi : R i μ) :
      ∃! b, ValueDecision R selectorDecisionAt ρ i q.val b := by
    obtain ⟨b,hb⟩ := ((hP q.val).1 hqP).2 i hi
    exact ⟨b,hb,fun c hc => unique i q.val c b hi q.property hc hb⟩
  obtain ⟨J,hJ⟩ := exists_owned_decisionTable R M selectorDecisionAt ρ total
  have edge (i b : A) : Edge R M J i b ↔ R i μ ∧ ValueDecision R selectorDecisionAt ρ i q.val b := by
    change R (pair R M i b) J ↔ _
    rw [hJ]
    constructor
    · rintro ⟨i',b',hi,hb,eq⟩
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨hi,hb⟩
    · exact fun ⟨hi,hb⟩ => ⟨i,b,hi,hb,rfl⟩
  have hGraph : FunctionCode R M J μ C := by
    constructor
    · intro i hi
      obtain ⟨b,hb,_⟩ := total i hi
      exact ⟨b,((read q i b).1 hb).2.1,(edge i b).2 ⟨hi,hb⟩⟩
    · intro s hs
      obtain ⟨i,b,hi,hb,eq⟩ := (hJ s).1 hs
      exact ⟨i,b,hi,((read q i b).1 hb).2.1,eq⟩
    · intro i b c hb hc
      exact unique i q.val b c ((edge i b).1 hb).1 q.property ((edge i b).1 hb).2 ((edge i c).1 hc).2
  refine ⟨J,hGraph,fun i b => ⟨fun he => ?_,fun he => ?_⟩⟩
  · exact forward hF W q hq i b (((read q i b).1 ((edge i b).1 he).2).2.2.2)
  · obtain ⟨i',b',hi',_,e⟩ := fn.entries _ he
    obtain ⟨ei,_⟩ := pair_inj (genericMem B₀ F hF) W e
    have cover := ordinaryCheckedCode_members R M Q top ht htop F hF meet
    obtain ⟨i₀,hi,hEq⟩ := (cover μ (ordinaryCheckedCode R M Q top ht F hF i)).1 (ei.symm ▸ hi')
    have ei₀ := ordinaryCheckedCode_injective R M Q top ht htop F hF hEq
    subst i₀
    obtain ⟨c,_,hc⟩ := hGraph.total i hi
    have hcForce := ((read q i c).1 ((edge i c).1 hc).2).2.2.2
    have ec := ordinaryCheckedCode_injective R M Q top ht htop F hF
      (fn.single _ _ _ he (forward hF W q hq i c hcForce))
    exact ec.symm ▸ hc

#print axioms realize_selectorDecisionAt
#print axioms exists_ground_short_ordinary_graph
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
