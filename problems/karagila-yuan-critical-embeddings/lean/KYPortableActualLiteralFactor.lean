import KYPortableLiteralFactorLowHead
import KYPortableActualHighClosure
import KYPortableTailNativeSyntax

/-! The actual target product uses the old head pool and the same
preconstructed high forcing. Product conditions are joined by literal
union; the output is its genuine native forcing order. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF KYGroundModel ZFSyntax GroundDischarge
open PortableCohen (tuple tuple_inj CompatibleMerge)
open PortableTail
open InternalSeed
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1450000

noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (J : B → A) (ele : Elementary S R J) (E : EndExtension R S)

theorem high_pool_is_side {Q T D Ω C Bit Cuts k bound : A}
    (P : Pool R M Q D Ω C Bit Cuts) (H : HighPool R M Q T D k)
    (hO : CodedOrdinal R bound) (hk : R k bound) (hD : sub R D bound) (hd : ¬ R k D) :
    SidePool R M false k Q T := by
  intro p
  refine (H p).trans ⟨fun ⟨hp,hi⟩ => ⟨hp,?_⟩,fun ⟨hp,hs⟩ => ⟨hp,?_⟩⟩
  · intro x hx
    obtain ⟨a,n,i,δ,b,e,ha,_⟩ := ((P p).1 hp).valid x hx
    have hka := hi a ha ⟨_,e ▸ hx⟩
    have aOrd := CodedOrdinal.member R M hO (hD a ha)
    exact ⟨a,_,e,fun hak => InternalOmega.not_self R M a (aOrd.1 a k hak hka)⟩
  · intro a ha hActive
    obtain ⟨u,hU⟩ := hActive
    obtain ⟨b,v,e,hb⟩ := hs _ hU
    have eq : a=b := (pair_inj R M e).1
    have nka : ¬ R a k := eq.symm ▸ hb
    rcases hO.2 k a hk (hD a ha) with h|h|h
    · exact (hd (h.symm ▸ ha)).elim
    · exact h
    · exact (nka h).elim

variable {D C Cuts κ : B} (src : ActualSource S N D C Cuts κ)
variable (P T k groups indices incidence action : A)
local notation "Q" => J src.Q
local notation "d" => nativeValues R M Q groups indices incidence action
local instance : Preorder (Cond R nativeLanguage d) :=
  codePreorder R nativeLanguage d (native_code_laws R M Q groups indices incidence action)

include ele in
theorem ActualSource.exact_image_order_factor
    (hk : E.map k=κ) (hP : E.map P=src.Q)
    (fix : ∀ x, S x κ → E.map (J x)=x)
    (fixHead : ∀ p, S p src.Q → E.map (J p)=p)
    (cutLift : ∀ δ, S δ Cuts → ∃ d₀, R d₀ (J Cuts) ∧ E.map d₀=δ)
    (tail : HighPool R M Q T (J D) k)
    (hOrd : CodedOrdinal R (J κ)) (hkk : R k (J κ))
    (hStages : sub R (J D) (J κ)) (inactive : ¬R k (J D))
    (merge : CompatibleMerge R M Q) :
    ∃ i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d,
      (∀ p t, (i (p,t)).val=union R M p.val t.val) ∧
      ∀ t, R t T → ∀ x, R x t → ∃ a n i δ b, x=tuple R M a n i δ b ∧ ¬ R a k := by
  have hPool := image_literal_condition_pool R M S N J ele src.conditions
  have head := ActualSource.image_low_conditions R M S N J ele E src hk hP fix fixHead cutLift
  have high := high_pool_is_side R M hPool tail hOrd hkk hStages inactive
  obtain ⟨F,eq,order⟩ := exists_literal_union_factor R M hPool merge head high
  let i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d := {
    toEquiv := F
    map_rel_iff' := by
      rintro ⟨p,t⟩ ⟨p',t'⟩
      change Extends R nativeLanguage d (F (p,t)) (F (p',t')) ↔
        sub R p'.val p.val ∧ sub R t'.val t.val
      have e : Extends R nativeLanguage d (F (p,t)) (F (p',t')) ↔
          sub R (F (p',t')).val (F (p,t)).val := realize_subAt R 1 0 _
      exact e.trans (order p' t' p t) }
  exact ⟨i,eq,fun t ht x hx => by
    obtain ⟨htQ,hs⟩ := (high t).1 ht
    obtain ⟨a,n,u,δ,b,e,_⟩ := ((hPool t).1 htQ).valid x hx
    exact ⟨a,n,u,δ,b,e,tuple_side R M hs (e ▸ hx)⟩⟩

#print axioms ActualSource.exact_image_order_factor
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
