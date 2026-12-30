import KYSyntacticLiteralEastonSparse

set_option Elab.async false
set_option maxHeartbeats 3400000

/-! Exact actual Easton compatible union in arbitrary models. The
cardinal arithmetic input is isolated to the internal, set-coded
packing of two tagged copies of a proper stage bound. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCohen (Agrees CompatibleMerge)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "z₂" => InternalOmega.succ R M z₁
local notation "entry" => PortableCohen.tuple R M

def TagBranch (right : Bool) (E J tag x z : A) : Prop :=
  (if right then ¬ R x E else R x E) ∧ ∃ b, ordEdge R M J x b ∧ z=pair R M tag b

def tagBranchAt {k} (right : Bool) (E J tag x z : Fin k) : Formula k :=
  let side : Formula k := if right then .not (.mem x E) else .mem x E
  side.and (.ex ((pairMemAt J.succ x.succ 0).and (pairAt z.succ tag.succ 0)))

theorem realize_tagBranchAt {k} (right : Bool) (E J tag x z : Fin k) (ρ : Fin k → A) :
    realize R (tagBranchAt right E J tag x z) ρ ↔
      TagBranch R M right (ρ E) (ρ J) (ρ tag) (ρ x) (ρ z) := by
  cases right <;> simp only [tagBranchAt,TagBranch,realize,realize_pairMemAt_any R M,
    realize_pairAt_any R M,ordEdge,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem tag_union {E E₁ E₂ β J₁ J₂ : A}
    (unionExact : ∀ x, R x E ↔ R x E₁ ∨ R x E₂)
    (h₁ : CodedInjection R M E₁ β J₁) (h₂ : CodedInjection R M E₂ β J₂) :
    ∃ F, CodedInjection R M E (product R M z₂ β) F := by
  let P (x z : A) := TagBranch R M false E₁ J₁ z₀ x z ∨ TagBranch R M true E₁ J₂ z₁ x z
  let φ : Formula 6 := .ex (.ex ((pairAt 2 1 0).and
    (Axioms.disj (tagBranchAt false 3 4 5 1 0) (tagBranchAt true 3 6 7 1 0))))
  have hφ : Def R (fun p => ∃ x y, p=pair R M x y ∧ P x y) :=
    ⟨5,φ,![E₁,J₁,z₀,J₂,z₁],fun p => by
      simp only [φ,P,Axioms.realize_disj,realize,realize_pairAt_any R M,realize_tagBranchAt R M]
      rfl⟩
  obtain ⟨F,hF,hEnt⟩ := owned_graph_trace R M E (product R M z₂ β) P hφ
  refine ⟨F,CodedInjection.of_trace R M hF hEnt ?_ ?_ ?_⟩
  · intro x hx
    by_cases hLeft : R x E₁
    · obtain ⟨u,hu,ex⟩ := h₁.total x hLeft
      exact ⟨pair R M z₀ u,(pair_mem_product R M _ _ _ _).mpr ⟨zero_two R M,hu⟩,
        .inl ⟨hLeft,u,ex,rfl⟩⟩
    · have hRight := ((unionExact x).mp hx).resolve_left hLeft
      obtain ⟨u,hu,ex⟩ := h₂.total x hRight
      exact ⟨pair R M z₁ u,(pair_mem_product R M _ _ _ _).mpr ⟨one_two R M,hu⟩,
        .inr ⟨hLeft,u,ex,rfl⟩⟩
  · intro x y z _ _ _ hy hz
    rcases hy with ⟨hx,b,hb,ey⟩|⟨hx,b,hb,ey⟩ <;>
      rcases hz with ⟨hx',c,hc,ez⟩|⟨hx',c,hc,ez⟩
    · exact ey.trans ((congrArg (pair R M z₀) (h₁.single x b c hb hc)).trans ez.symm)
    · exact (hx' hx).elim
    · exact (hx hx').elim
    · exact ey.trans ((congrArg (pair R M z₁) (h₂.single x b c hb hc)).trans ez.symm)
  · intro x y z _ _ _ hx hy
    rcases hx with ⟨hx,b,hb,ex⟩|⟨hx,b,hb,ex⟩ <;>
      rcases hy with ⟨hy,c,hc,ey⟩|⟨hy,c,hc,ey⟩
    · exact h₁.one x y b hb ((pair_inj R M (ex.symm.trans ey)).2.symm ▸ hc)
    · exact (zero_ne_one R M (pair_inj R M (ex.symm.trans ey)).1).elim
    · exact (zero_ne_one R M (pair_inj R M (ey.symm.trans ex)).1).elim
    · exact h₂.one x y b hb ((pair_inj R M (ex.symm.trans ey)).2.symm ▸ hc)

def StagePacks (C : A) : Prop :=
  ∀ a L, Edge R C a L → ∀ β, R β L →
    ∃ γ J, R γ L ∧ CodedInjection R M (product R M z₂ β) γ J

theorem pool_compatible_merge {Q D Ω C Bit Cuts : A}
    (P : Pool R M Q D Ω C Bit Cuts) (hC : GraphOn R D C)
    (hLOrdinal : ∀ a L, Edge R C a L → CodedOrdinal R L)
    (hCuts : ∀ δ, R δ Cuts → CodedOrdinal R δ)
    (pack : StagePacks R M C) : CompatibleMerge R M Q := by
  intro p q hp hq agrees
  have hP := (P p).mp hp
  have hQ := (P q).mp hq
  apply (P _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    exact ((mem_union R M p q z).mp hz).elim (hP.valid z) (hQ.valid z)
  · intro a n i d b c hb hc
    rcases (mem_union R M p q _).mp hb with hb|hb <;> rcases (mem_union R M p q _).mp hc with hc|hc
    · exact hP.single a n i d b c hb hc
    · exact agrees a n i d b c hb hc
    · exact (agrees a n i d c b hc hb).symm
    · exact hQ.single a n i d b c hb hc
  · intro δ hδ
    obtain ⟨β,bδ,bp⟩ := hP.support δ hδ
    obtain ⟨γ,gδ,bq⟩ := hQ.support δ hδ
    have maxBound : ∃ t, R t δ ∧ (β=t ∨ R β t) ∧ (γ=t ∨ R γ t) := by
      rcases (hCuts δ hδ).2 β γ bδ gδ with e|h|h
      · exact ⟨γ,gδ,.inl e,.inl rfl⟩
      · exact ⟨γ,gδ,.inr h,.inl rfl⟩
      · exact ⟨β,bδ,.inl rfl,.inr h⟩
    obtain ⟨t,tδ,bt,gt⟩ := maxBound
    have toBound (a u : A) (hu : u=t ∨ R u t) (ha : R a u ∨ a=u) : R a t ∨ a=t := by
      rcases hu with e|h
      · exact e ▸ ha
      · rcases ha with h'|e
        · exact .inl ((CodedOrdinal.member R M (hCuts δ hδ) tδ).1 a u h' h)
        · exact .inl (e.symm ▸ h)
    refine ⟨t,tδ,fun a ha hA hAct => ?_⟩
    obtain ⟨z,hz⟩ := hAct
    rcases (mem_union R M p q _).mp hz with hz|hz
    · exact toBound a β bt (bp a ha hA ⟨z,hz⟩)
    · exact toBound a γ gt (bq a ha hA ⟨z,hz⟩)
  · intro a ha
    obtain ⟨L,E₁,J₁,β₁,hβ₁,hL,hE₁,hJ₁⟩ := hP.small a ha
    obtain ⟨L',E₂,J₂,β₂,hβ₂,hL',hE₂,hJ₂⟩ := hQ.small a ha
    have e := hC.functional a L' L hL' hL
    subst L'
    let K := hLOrdinal a L hL
    have maxBound : ∃ β, R β L ∧ sub R β₁ β ∧ sub R β₂ β := by
      rcases K.2 β₁ β₂ hβ₁ hβ₂ with e|h|h
      · exact ⟨β₂,hβ₂,fun x hx => e ▸ hx,fun _ h => h⟩
      · exact ⟨β₂,hβ₂,fun x hx => (CodedOrdinal.member R M K hβ₂).1 x β₁ hx h,fun _ h => h⟩
      · exact ⟨β₁,hβ₁,fun _ h => h,fun x hx => (CodedOrdinal.member R M K hβ₁).1 x β₂ hx h⟩
    obtain ⟨β,hβ,hb₁,hb₂⟩ := maxBound
    obtain ⟨γ,J',hγ,hJ'⟩ := pack a L hL β hβ
    obtain ⟨E,hE⟩ := exists_coordinateSlice R M (union R M p q) a
    have e (x : A) : R x E ↔ R x E₁ ∨ R x E₂ := by
      rw [hE x,hE₁ x,hE₂ x,mem_union R M p q x]
      tauto
    obtain ⟨F,hF⟩ := tag_union R M e (hJ₁.sub_codomain R M hb₁) (hJ₂.sub_codomain R M hb₂)
    obtain ⟨J,hJ⟩ := coded_compose R M hF hJ'
    exact ⟨L,E,J,γ,hγ,hL,hE,hJ⟩

#print axioms pool_compatible_merge
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
