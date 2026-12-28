import KYOriginalLowHead

/-! Literal original Add(α,α) low-high factor and its genuine native order. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge FiniteRowTransfer
open PortableCohen (tuple CompatibleMerge)
open PortableTail
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 1700000
noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S)
variable (J : B → A) (ele : Elementary S R J) (E : EndExtension R S)
variable {D Cuts κ : B} (src : OriginalAction S N D Cuts)
variable (P T k groups indices incidence action : A)
local notation "Q" => J src.Q
local notation "d" => nativeValues R M Q groups indices incidence action
local instance : Preorder (Cond R nativeLanguage d) :=
  codePreorder R nativeLanguage d (native_code_laws R M Q groups indices incidence action)

include ele in
theorem OriginalAction.exact_image_order_factor
    (hk : E.map k=κ) (hP : E.map P=src.Q)
    (hκ : CodedOrdinal S κ) (hω : S (InternalOmega.omega S N) κ) (below : sub S D κ)
    (fix : ∀ x, S x κ → E.map (J x)=x)
    (fixHead : ∀ p, S p src.Q → E.map (J p)=p)
    (cutLift : ∀ δ, S δ Cuts → ∃ d₀, R d₀ (J Cuts) ∧ E.map d₀=δ)
    (tail : HighPool R M Q T (J D) k)
    (hOrd : CodedOrdinal R (J κ)) (hkk : R k (J κ))
    (hStages : sub R (J D) (J κ)) (inactive : ¬R k (J D))
    (active : ∀ a, R a (J D) → R (InternalOmega.omega R M) a ∧
      CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ (J Cuts) → CodedOrdinal R δ) :
    ∃ i : LiteralCond R P × LiteralCond R T ≃o Cond R nativeLanguage d,
      (∀ p t, (i (p,t)).val=union R M p.val t.val) ∧
      ∀ t, R t T → ∀ x, R x t → ∃ a n i δ b, x=tuple R M a n i δ b ∧ ¬ R a k := by
  have hPool := image_literal_condition_pool R M S N J ele (src.pool S N)
  have head := src.image_low_conditions R M S N J ele E hk hP hκ hω below fix fixHead cutLift
  have width := image_widthIdentity R S J ele src.width
  have hC := image_literal_graphOn R S N J ele src.widths
  have hOrdinal (a b : A) (he : Edge R (J src.L) a b) : CodedOrdinal R b := by
    obtain ⟨ha,e⟩ := (width a b).1 he
    subst b
    exact (active a ha).2.1.1
  have merge := pool_compatible_merge R M hPool hC hOrdinal cut (original_stage_packs R M width active)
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

#print axioms OriginalAction.exact_image_order_factor
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

