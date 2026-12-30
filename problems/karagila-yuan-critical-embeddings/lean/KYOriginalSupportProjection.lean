import KYOriginalPairSupport
import KYOriginalSupportIncidence
import KYPortableTailAction

/-! Pull arbitrary target finite supports back to the literal old head,
without requiring that the whole set of supports is fixed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableTail
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1700000
noncomputable section
universe u v
variable {A : Type u} {T : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : T → T → Prop) (N : WModelOfZF S) (E : EndExtension S R)
variable (j : A → T) (elem : Elementary R S j)
local notation "z" => InternalOmega.zero R M
local notation "z'" => InternalOmega.zero S N

include elem in
theorem original_image_supportProjection
    (D B Q G I C Act L κ : A) (σ : T)
    (hσ : CodedOrdinal S σ) (σne : ∃ x, S x σ)
    (σsucc : ∀ b, S b σ → S (InternalOmega.succ S N b) σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (fixZero : j z=z')
    (keys : RowKeyPool S N (j D) (j B))
    (supports : ∀ e, R e I ↔ FiniteSupport R M B e)
    (supports' : ∀ e, S e (j I) ↔ FiniteSupport S N (j B) e)
    (inc' : OriginalIncidence S N (j I) (j G) (j C))
    (oldMove : ∀ g, R g G → ∀ a k ℓ,
      S (PortableCohen.tuple S N a z' k ℓ z') (j g) → S a σ)
    (diagonal : ∀ g, R g G → DiagonalProjection R M (E.map (j Q)) Q
      L (E.map (j Act)) Act (E.map (j g)) g) :
    SupportProjection R M (E.map (j Q)) Q L (E.map (j G))
      (E.map (j I)) (E.map (j C)) (E.map (j Act)) G I C Act := by
  intro m hm
  obtain ⟨t,ht,rfl⟩ := E.lift_member (j I) m hm
  obtain ⟨D₀,hD⟩ := exists_owned_intersection S N (j D) σ
  obtain ⟨B₀,hB⟩ := exists_rowKeyPool S N D₀
  obtain ⟨p,hp⟩ := exists_owned_intersection S N t B₀
  have hf := (supports' t).1 ht
  have hp₀ := finite_support_intersection_from_right S N hf hp
  have hp' := finite_support_intersection S N hf hp
  have key₀ (x : T) (hx : S x B₀) : ∃ a i, x=pair S N a i ∧ S a σ := by
    obtain ⟨a,i,ha,_,e⟩ := (hB x).1 hx
    exact ⟨a,i,e,((hD a).1 ha).2⟩
  obtain ⟨b,hb,hBound⟩ := finite_support_bounded S N hσ σne key₀ hp₀
  let b' := InternalOmega.succ S N b
  have hb' := σsucc b hb
  have hbOrd := CodedOrdinal.member S N hσ hb'
  obtain ⟨β,hβ,eβ⟩ := (cut b').1 hb'
  have hPair : PairBound R M (E.map p) β := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := E.lift_member p x hx
    obtain ⟨a,i,ey,hab⟩ := hBound y hy
    obtain ⟨a',i',_,hi,ey'⟩ := (hB y).1 (((hp y).1 hy).2)
    obtain ⟨ea,ei⟩ := pair_inj S N (ey.symm.trans ey')
    have hi' : S i a := ea.symm ▸ ei.symm ▸ hi
    have ha : S a b' := (InternalOmega.mem_succ S N b a).2 hab
    have h (u : T) (hu : S u b') : R (E.map u) β := by
      have := (E.mem_iff u b').2 hu
      rwa [eβ,fix β hβ] at this
    exact ⟨E.map a,E.map i,h a ha,h i (hbOrd.1 _ _ hi' ha),
      (congrArg E.map ey).trans (E.pair_map S R N M _ _)⟩
  have hfix := composite_fixes_bounded_pair_set R M S N E j elem hPair (fix β hβ)
    (fun a ha => fix a (by
      have hj : S (j a) (j β) := (elem (Formula.mem (0 : Fin 2) 1) ![a,β]).2 ha
      obtain ⟨q,hq,eq⟩ := (cut (j a)).1 (hσ.1 _ _ hj (eβ ▸ hb'))
      have hEq := (elem (Formula.eq (0 : Fin 2) 1) ![a,q]).1 eq
      change a=q at hEq
      exact hEq.symm ▸ hq))
  have ej : j (E.map p)=p := E.map.injective hfix
  have hpSrc := (finite_support_transport R M S N j elem fixZero B (E.map p)).1
    (ej.symm ▸ hp')
  have hpI := (supports _).2 hpSrc
  refine ⟨E.map p,hpI,fun g hg hgC => ?_⟩
  have hg' : S (j g) (j G) := (elem (Formula.mem (0 : Fin 2) 1) ![g,G]).2 hg
  refine ⟨E.map (j g),(E.mem_iff _ _).2 hg',?_,diagonal g hg⟩
  have hFix : FixKeys S N t (j g) := by
    intro a k ℓ htk move
    have haσ := oldMove g hg a k ℓ move
    obtain ⟨a₀,k₀,haD,hk,eq⟩ := (keys _).1 (hf.1 _ htk)
    obtain ⟨rfl,rfl⟩ := pair_inj S N eq
    have hKey : S (pair S N a k) B₀ :=
      (hB _).2 ⟨a,k,(hD _).2 ⟨haD,haσ⟩,hk,rfl⟩
    have hTok := (hp _).2 ⟨htk,hKey⟩
    have hs : S (pair S N p (j g)) (j C) := by
      let ρ : Fin 3 → A := ![C,E.map p,g]
      have h := (realize_pairMemAt_any S N 0 1 2 (j ∘ ρ)).1
        ((elem (pairMemAt (0 : Fin 3) 1 2) ρ).2
          ((realize_pairMemAt_any R M 0 1 2 ρ).2 hgC))
      change S (pair S N (j (E.map p)) (j g)) (j C) at h
      exact ej ▸ h
    exact ((inc' _ _).1 hs).2.2 a k ℓ hTok move
  have hgt : S (pair S N t (j g)) (j C) := (inc' t (j g)).2 ⟨ht,hg',hFix⟩
  rw [← E.pair_map S R N M]
  exact (E.mem_iff _ _).2 hgt

#print axioms original_image_supportProjection
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

