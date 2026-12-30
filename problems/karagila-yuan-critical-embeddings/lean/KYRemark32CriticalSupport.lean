import KYRemark32LabelSelection
import KYOriginalSupportProjection
import KYOriginalSupportTransport

/-! The original low-head support pullback works with short row-key
supports.  Unlike the finite argument, the boundedness of the clipped
target support uses regularity of the literal target cut σ. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open PortableTail
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1650000
universe u v
variable {A : Type u} {T : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : T → T → Prop) (N : WModelOfZF S) (E : EndExtension S R)
variable (j : A → T) (elem : Elementary R S j)
local notation "z" => InternalOmega.zero R M
local notation "z'" => InternalOmega.zero S N

def shortLabelPoolAt {n} (B I lam : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 I.succ) (shortRowKeysAt B.succ lam.succ 0))

theorem realize_shortLabelPoolAt {n} (B I lam : Fin n) (ρ : Fin n → A) :
    realize R (shortLabelPoolAt B I lam) ρ ↔
      ∀ e, R e (ρ I) ↔ ShortRowKeys R M (ρ B) (ρ lam) e := by
  simp only [shortLabelPoolAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_shortRowKeysAt R M]
  rfl

include elem in
theorem original_short_key_support_incidence_image (D B I G C lam : A) (fixZero : j z=z')
    (keys : RowKeyPool R M D B) (short : ∀ e, R e I ↔ ShortRowKeys R M B lam e)
    (inc : OriginalIncidence R M I G C) :
    RowKeyPool S N (j D) (j B) ∧
      (∀ e, S e (j I) ↔ ShortRowKeys S N (j B) (j lam) e) ∧
      OriginalIncidence S N (j I) (j G) (j C) := by
  let ρ : Fin 2 → A := ![D,B]
  let τ : Fin 3 → A := ![B,I,lam]
  let η : Fin 4 → A := ![I,G,C,z]
  exact ⟨(realize_rowKeyPoolAt S N 0 1 (j ∘ ρ)).1
      ((elem (rowKeyPoolAt 0 1) ρ).2 ((realize_rowKeyPoolAt R M 0 1 ρ).2 keys)),
    (realize_shortLabelPoolAt S N 0 1 2 (j ∘ τ)).1
      ((elem (shortLabelPoolAt 0 1 2) τ).2 ((realize_shortLabelPoolAt R M 0 1 2 τ).2 short)),
    (realize_originalIncidenceAt S N 0 1 2 3 (j ∘ η) fixZero).1
      ((elem (originalIncidenceAt 0 1 2 3) η).2
        ((realize_originalIncidenceAt R M 0 1 2 3 η rfl).2 inc))⟩

include elem in
theorem original_image_short_supportProjection
    (D B Q G I C Act L κ lam : A) (σ : T)
    (hκ : CodedOrdinal R κ) (hLam : R lam κ) (reg : LiteralRegular S N σ)
    (cut : ∀ y, S y σ ↔ ∃ a, R a κ ∧ y=j a)
    (fix : ∀ a, R a κ → E.map (j a)=a)
    (keys : RowKeyPool S N (j D) (j B))
    (supports : ∀ e, R e I ↔ ShortRowKeys R M B lam e)
    (supports' : ∀ e, S e (j I) ↔ ShortRowKeys S N (j B) (j lam) e)
    (inc' : OriginalIncidence S N (j I) (j G) (j C))
    (oldMove : ∀ g, R g G → ∀ a k ℓ,
      S (PortableCohen.tuple S N a z' k ℓ z') (j g) → S a σ)
    (diagonal : ∀ g, R g G → DiagonalProjection R M (E.map (j Q)) Q
      L (E.map (j Act)) Act (E.map (j g)) g) :
    SupportProjection R M (E.map (j Q)) Q L (E.map (j G))
      (E.map (j I)) (E.map (j C)) (E.map (j Act)) G I C Act := by
  have hσ := reg.1.1
  have lamσ : S (j lam) σ := (cut _).2 ⟨lam,hLam,rfl⟩
  intro m hm
  obtain ⟨t,ht,rfl⟩ := E.lift_member (j I) m hm
  obtain ⟨D₀,hD⟩ := exists_owned_intersection S N (j D) σ
  obtain ⟨B₀,hB⟩ := exists_rowKeyPool S N D₀
  obtain ⟨p,hp⟩ := exists_owned_intersection S N t B₀
  have hf := (supports' t).1 ht
  obtain ⟨δ,J,hδ,hJ⟩ := hf.2
  obtain ⟨I₀,hI₀⟩ := coded_inclusion S N (fun x hx => ((hp x).1 hx).1)
  obtain ⟨Y,hY⟩ := coded_compose S N hI₀ hJ
  have hp' : ShortRowKeys S N (j B) (j lam) p :=
    ⟨fun x hx => hf.1 x ((hp x).1 hx).1,δ,Y,hδ,hY⟩
  have key₀ (x : T) (hx : S x p) : ∃ a i, S a σ ∧ x=pair S N a i := by
    obtain ⟨a,i,ha,_,e⟩ := (hB x).1 ((hp x).1 hx).2
    exact ⟨a,i,((hD a).1 ha).2,e⟩
  obtain ⟨b,hb,hBound⟩ := short_support_bounded_by_regular S N reg ⟨j lam,lamσ⟩
    (hσ.1 δ (j lam) hδ lamσ) hY key₀
  have hbOrd := CodedOrdinal.member S N hσ hb
  obtain ⟨β,hβ,eβ⟩ := (cut b).1 hb
  have hPair : PairBound R M (E.map p) β := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := E.lift_member p x hx
    obtain ⟨a,i,ey,hab⟩ := hBound y hy
    obtain ⟨a',i',_,hi,ey'⟩ := (hB y).1 (((hp y).1 hy).2)
    obtain ⟨ea,ei⟩ := pair_inj S N (ey.symm.trans ey')
    have hi' : S i a := ea.symm ▸ ei.symm ▸ hi
    have h (u : T) (hu : S u b) : R (E.map u) β := by
      have e := (E.mem_iff u b).2 hu
      rwa [eβ,fix β hβ] at e
    exact ⟨E.map a,E.map i,h a hab,h i (hbOrd.1 _ _ hi' hab),
      (congrArg E.map ey).trans (E.pair_map S R N M _ _)⟩
  have hfix := composite_fixes_bounded_pair_set R M S N E j elem hPair (fix β hβ)
    (fun a ha => fix a (hκ.1 a β ha hβ))
  have ej : j (E.map p)=p := E.map.injective hfix
  let ρ : Fin 3 → A := ![B,lam,E.map p]
  have hpSrc : ShortRowKeys R M B lam (E.map p) := by
    apply (realize_shortRowKeysAt R M 0 1 2 ρ).1
    apply (elem (shortRowKeysAt (0 : Fin 3) 1 2) ρ).1
    apply (realize_shortRowKeysAt S N 0 1 2 (j ∘ ρ)).2
    change ShortRowKeys S N (j B) (j lam) (j (E.map p))
    exact ej.symm ▸ hp'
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

#print axioms original_short_key_support_incidence_image
#print axioms original_image_short_supportProjection
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
