import KY.FiniteTransfer
import KY.SplitLift

/-! Two directions of the finite-fragment reduction. The generic
extensions for a fixed finite fragment need only be available densely.
The selected head can meet extra tests, for example for a fixed tail. -/
namespace KY.Guarded
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal FirstOrderSemantics
universe u
variable {M : Structure.{u}} {P : Order M} {K : Guard} (A : Pool K P)
  (Z : M.Models ZF) (p : P.Pos) (L : List Sentence)

include A Z in
theorem encode (h : ∀ s ∈ L, forcesSentence K P s p.val) :
    M.SatisfiesSentence (request K L) := by
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  obtain ⟨t,ht⟩ := A.inhabited
  change Formula.satisfies ρ (request K L).formula
  simp only [request,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    cond_order_sat_l Z.1,below_sat_l M Z.1]
  refine ⟨P.B,P.R,P.z,p.val,P.laws,below_refl_l P.laws p.property.1 p.property.2,
    ⟨t,(testRead K M Z.1 P.B P.R P.z ρ p.val t).mpr ht⟩,
    (hereditaryRead K P Z.1 ρ p.val).mpr (fun _ ht _ _ sb => A.child ht sb),?_⟩
  exact (Formula.closed_env_l _ (blockClosed K L)
    (ρ := fenv_l (⟨Fin.elim0,fun _ => P.z⟩ : Env M 0) P.B P.R P.z p.val)
    (η := fenv_l ρ P.B P.R P.z p.val) rfl).mp ((blockRead K P p.val L).mpr h)

def DenseModels (A : Pool K P) (p : P.Pos) (L : List Sentence) : Prop :=
  ∀ q : P.Pos, P.pre.le q p → ∃ G, Generic_d M P.B P.R P.z G ∧ G q.val ∧
    (model A G).Models (fun s => s ∈ L)

include Z in
theorem forceOfDense (h : DenseModels A p L) :
    ∀ s ∈ L, forcesSentence K P s p.val := by
  intro s hs
  obtain ⟨_,gen,_⟩ := h p (P.pre.le_refl p)
  apply (truth A Z gen s).1.2 p.val p.property.1 p.property.2
  intro q hq
  obtain ⟨G,g,gq,v⟩ := h ⟨q,hq.1,hq.2.1⟩ hq.2.2
  obtain ⟨r,gr,hr⟩ := (truth A Z g s).2.mpr (v.2 s hs)
  obtain ⟨t,gt,tq,tr⟩ := g.directed _ _ gq gr
  have ht := g.proper _ gt
  exact ⟨t,⟨ht.1,ht.2,tq⟩,(truth A Z g s).1.1 r t (g.proper _ gr).1
    ⟨ht.1,ht.2,tr⟩ hr⟩

def CountableTests (K : Guard) (L : List Sentence) : Prop :=
  ∀ M : Structure.{0}, M.Models Source → ∀ e : Nat → M.Domain, Function.Surjective e →
    ∃ (P : Order M) (A : Pool K P) (p : P.Pos), DenseModels A p L

theorem sourceExt : Derives Source Axioms.extensionality := by
  have h := Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory Source)
    (show fo_theory Source (fo_sentence Axioms.extensionality) from
      ⟨_,.inl (.zf .extensionality),rfl⟩)
  simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using! h

theorem requestIff (K : Guard) :
    Derives Source (request K L) ↔ CountableTests K L := by
  constructor
  · intro proof N src e he
    obtain ⟨C,_⟩ := sourceIff.mp src
    have z := ZFC.models_zf_l C
    obtain ⟨P,A,p,forced⟩ := decode z K L (sound_l src proof)
    refine ⟨P,A,p,fun q qp => ?_⟩
    obtain ⟨G,g,hq⟩ := P.through e he q
    exact ⟨G,g,hq,realizes A z g (g.upward _ _ hq p.property.1 qp) forced⟩
  intro tests
  apply complete_l sourceExt
  intro M src f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  obtain ⟨N,_,tr,η,el,e,he⟩ := countable_env_l M src.1 ρ
  have hN := (tr Source).mpr src
  obtain ⟨P,A,p,h⟩ := tests N hN e he
  obtain ⟨C,_⟩ := sourceIff.mp hN
  have z := ZFC.models_zf_l C
  have ok := encode A z p L (forceOfDense A z p L h)
  apply (el _ (request K L).freeClosed).mpr
  exact (Formula.closed_env_l _ (request K L).freeClosed
    (ρ := ⟨Fin.elim0,η.free⟩) (η := η) (funext fun i => Fin.elim0 i)).mp (ok _)

theorem denseUpper
    (tests : ∀ F : List Sentence, (∀ s ∈ F, Plus constructionSentence s) →
      ∃ K, CountableTests K F)
    (con : Consistent Source) : Consistent Target := by
  apply upperReduction _ con
  intro F sub
  obtain ⟨k,h⟩ := tests F sub
  exact ⟨k,(requestIff F k).mpr h⟩
end KY.Guarded
