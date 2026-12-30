import KYRemark32DecisionEval

/-! A model-owned test dense below an active anchor is met by the
same generic, using an owned global dense set. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
open InternalLos InternalZF InternalFoundation
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYGroundModel.UltrapowerSentence (boundedEx)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def locallyDenseF : Formula 4 :=
  Axioms.disj ((subAt 1 0).and (.mem 0 2))
    (.not (boundedEx 3 ((subAt 1 0).and (subAt 2 0))))

theorem realize_locallyDenseF (p c D Q : A) :
    realize R locallyDenseF (![p,c,D,Q] : Fin 4 → A) ↔
      (sub R c p ∧ R p D) ∨ ¬∃ q, R q Q ∧ sub R p q ∧ sub R c q := by
  simp only [locallyDenseF,realize,Axioms.realize_disj,realize_model_boundedEx R,realize_subAt R]
  rfl

noncomputable section
variable (Q G I Inc Act : A)
local notation "z" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

theorem meet_below_owned_anchor
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    {c : P₀} (hc : c ∈ F) (D : A)
    (dense : ∀ p : P₀, p≤c → ∃ q≤p, R q.val D) :
    ∃ q∈F, q≤c ∧ R q.val D := by
  classical
  let H : Def R (fun p => (sub R c.val p ∧ R p D) ∨
      ¬∃ q, R q Q ∧ sub R p q ∧ sub R c.val q) :=
    ⟨3,locallyDenseF,![c.val,D,Q],fun p => realize_locallyDenseF R p c.val D Q⟩
  obtain ⟨B,hB⟩ := sepExists R M Q H
  have ord (p q : P₀) : p≤q ↔ sub R q.val p.val :=
    code_below R nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z] p q
  have den (p : P₀) : ∃ q≤p, R q.val B := by
    by_cases comp : ∃ q, R q Q ∧ sub R p.val q ∧ sub R c.val q
    · obtain ⟨q,hq,hpq,hcq⟩ := comp
      let q' : P₀ := ⟨q,hq⟩
      obtain ⟨s,hs,hD⟩ := dense q' ((ord q' c).2 hcq)
      exact ⟨s,hs.trans ((ord q' p).2 hpq),(hB s.val).2
        ⟨s.property,.inl ⟨(ord s c).1 (hs.trans ((ord q' c).2 hcq)),hD⟩⟩⟩
    · exact ⟨p,le_rfl,(hB p.val).2 ⟨p.property,.inr comp⟩⟩
  obtain ⟨q,hq,hqB⟩ := meet B den
  rcases ((hB q.val).1 hqB).2 with ⟨hqc,hD⟩|bad
  · exact ⟨q,hq,(ord q c).2 hqc,hD⟩
  · obtain ⟨r,_,hrq,hrc⟩ := hF.directed hq hc
    exact (bad ⟨r.val,r.property,(ord r q).1 hrq,(ord r c).1 hrc⟩).elim

#print axioms meet_below_owned_anchor
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.Remark32
