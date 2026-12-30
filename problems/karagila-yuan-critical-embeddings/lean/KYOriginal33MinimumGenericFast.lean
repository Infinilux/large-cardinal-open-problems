import KYOriginal33MinimumGenericRead
import KYOriginal33MinimumCondition
import KYOriginalExactSystem

/-! Each internal β below an original active stage is the minimum
of one actual Cohen row in the same finite-support symmetric model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalOmega
open KYGroundModel ZFSyntax
open PortableCohen PortableCohen.Original31 PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
universe u
noncomputable section
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => zero R M
local notation "z₁" => succ R M z₀
local notation "entry" => PortableCohen.tuple R M

private def minimumAt {n} (p a β z o : Fin n) : Formula n :=
  .ex ((Formula.mem 0 a.succ).and
    ((PriorEastonConditions.hasTupleAt p.succ a.succ z.succ 0 β.succ o.succ).and
      (UltrapowerSentence.boundedAll β.succ
        (PriorEastonConditions.hasTupleAt p.succ.succ a.succ.succ z.succ.succ 1 0 z.succ.succ))))

private theorem realize_minimumAt {n} (p a β z o : Fin n) (ρ : Fin n → A) :
    realize R (minimumAt p a β z o) ρ ↔ ∃ i, R i (ρ a) ∧
      R (entry (ρ a) (ρ z) i (ρ β) (ρ o)) (ρ p) ∧
      ∀ d, R d (ρ β) → R (entry (ρ a) (ρ z) i d (ρ z)) (ρ p) := by
  simp only [minimumAt,realize,realize_hasTupleAt R M,UltrapowerSentence.boundedAll,
    Axioms.realize_all,Axioms.realize_imp]
  rfl

variable {D Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "Af" => HSCode R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Y.action.Q (canonicalTags R M) ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀])) :=
  ⟨native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act⟩
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "ActS" => Y.action.stageActions R M Y.keyRead Y.supportRead Y.incidenceRead orb
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed
local notation "rows" => singleRow R M Y.action.Q D Y.action.G Y.I Y.Inc Y.action.Act z₀ z₀ z₁ ActS

theorem ExactSystem.minimum_of_actual_row
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (a β : A) (ha : R a D) (hβ : R β a) :
    let V := genericMem BP F f
    let val := classOf BP F f
    ∃ ξ : {i : A // R i a}, V (val (ck β)) (val (rows a ha ξ)) ∧
      ∀ u, V u (val (ck β)) → ¬ V u (val (rows a ha ξ)) := by
  let V := genericMem BP F f
  let val := classOf BP F f
  let test (p : A) := ∃ i, R i a ∧ R (entry a z₀ i β z₁) p ∧
    ∀ b, R b β → R (entry a z₀ i b z₀) p
  let ψ : Def R test :=
    ⟨4,minimumAt 0 1 2 3 4,![a,β,z₀,z₁],fun p =>
      realize_minimumAt R M 0 1 2 3 4 (extend p ![a,β,z₀,z₁])⟩
  let E := sep R M Y.action.Q ψ
  have Eread (p : A) : R p E ↔ R p Y.action.Q ∧ test p := mem_sep R M Y.action.Q ψ p
  have dense (p : P) : ∃ q≤p, R q.val E := by
    obtain ⟨q,i,hq,hsub,hi,hOne,hZero⟩ :=
      Y.action.dense_minimum_row R M Y.active Y.cut Y.cutPos p.property ha hβ
    let qq : P := ⟨q,hq⟩
    exact ⟨qq,(code_below R nativeHSGuard Y.action.Q (canonicalTags R M)
      ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] qq p).2 hsub,(Eread q).2 ⟨hq,i,hi,hOne,hZero⟩⟩
  obtain ⟨q,hq,hqE⟩ := meet E dense
  obtain ⟨_,i,hi,hOne,hZero⟩ := (Eread q.val).1 hqE
  let ξ : {i : A // R i a} := ⟨i,hi⟩
  have readRow := Y.actual_row_members R M F f meet a ha ξ
  refine ⟨ξ,(readRow _).2 ⟨β,hβ,⟨q,hq,hOne⟩,rfl⟩,?_⟩
  have cover := literalCheck_eval_members R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  have inj := literalCheck_eval_injective R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f
  have funbit := actual_pool_functional R M (Y.action.pool R M)
  intro u hu huRow
  obtain ⟨b,hb,eb⟩ := (cover β u).1 hu
  obtain ⟨b',_,⟨p,hp,bit⟩,eb'⟩ := (readRow u).1 huRow
  obtain rfl : b=b' := inj (eb.symm.trans eb')
  obtain ⟨r,_,hrp,hrq⟩ := f.directed hp hq
  have subP := (code_below R nativeHSGuard Y.action.Q (canonicalTags R M)
    ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] r p).1 hrp
  have subQ := (code_below R nativeHSGuard Y.action.Q (canonicalTags R M)
    ![Y.action.G,Y.I,Y.Inc,Y.action.Act,z₀] r q).1 hrq
  exact zero_ne_one R M (funbit r.val r.property a z₀ i b z₀ z₁ (subQ _ (hZero b hb)) (subP _ bit))

#print axioms ExactSystem.minimum_of_actual_row
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
