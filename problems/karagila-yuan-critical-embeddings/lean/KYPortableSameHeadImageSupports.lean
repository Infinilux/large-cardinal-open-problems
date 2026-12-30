import KYPortableSameHeadActualDiagonal

/-! The old uniform support incidence pulls back along the actual
ground image when its indices are fixed. Together with the literal
condition diagonal this supplies the name-level image action and
the hereditary symmetry of the actual slices. -/

set_option Elab.async false
set_option maxHeartbeats 1750000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax GroundHS
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

include M in
theorem ground_image_pair_membership (J : B → A) (ele : InternalSeed.Elementary S R J)
    (C i g : B) :
    S (pair S N (e (J i)) (e (J g))) (e (J C)) ↔ S (pair S N i g) C := by
  let φ : Formula 3 := pairMemAt 0 1 2
  let ρ : Fin 3 → B := ![C,i,g]
  exact (j.edge_iff R S M N (J C) (J i) (J g)).trans
    ((realize_pairMemAt_any R M 0 1 2 (J ∘ ρ)).symm.trans
      ((ele φ ρ).trans (realize_pairMemAt_any S N 0 1 2 ρ)))

include M in
theorem actual_image_supportProjection
    (J : B → A) (ele : InternalSeed.Elementary S R J) (Q G I C Act projection : B)
    (indexSet : e (J I)=I) (fixedIndex : ∀ i, S i I → e (J i)=i)
    (diagonal : ∀ g, S g G → DiagonalProjection S N (e (J Q)) Q projection (e (J Act)) Act (e (J g)) g) :
    SupportProjection S N (e (J Q)) Q projection (e (J G)) (e (J I)) (e (J C)) (e (J Act)) G I C Act := by
  intro i hi
  have hi₀ : S i I := indexSet ▸ hi
  refine ⟨i,hi₀,fun g hg hInc => ⟨e (J g),?_,?_,diagonal g hg⟩⟩
  · let ρg : Fin 2 → B := ![g,G]
    have hgSrc : realize S (.mem 0 1) ρg := by change S g G; exact hg
    exact (j.mem_iff _ _).mpr ((ele (.mem 0 1) ρg).mpr hgSrc)
  · rw [← fixedIndex i hi₀]
    exact (ground_image_pair_membership R S M N j J ele C i g).mpr hInc

include M in
theorem actual_image_slice_HS
    (J : B → A) (ele : InternalSeed.Elementary S R J) (Q G I C Act z projection a s : B)
    (indexSet : e (J I)=I) (fixedIndex : ∀ i, S i I → e (J i)=i) (fixedZero : e (J z)=z)
    (diagonal : ∀ g, S g G → DiagonalProjection S N (e (J Q)) Q projection (e (J Act)) Act (e (J g)) g)
    (typed : TypedProjection S N (e (J Q)) Q projection)
    (ha : ClosedHS S N a Q G I C Act z) (hs : Slice S N (e (J Q)) projection (e (J a)) s) :
    ClosedHS S N s Q G I C Act z := by
  have hi := ground_image_HS R S M N j J ele a Q G I C Act z ha
  rw [fixedZero] at hi
  exact slice_closedHS S N (e (J Q)) Q projection (e (J G)) (e (J I)) (e (J C))
    (e (J Act)) G I C Act z (e (J a)) typed
    (actual_image_supportProjection R S M N j J ele Q G I C Act projection indexSet fixedIndex diagonal) hi s hs

include M in
theorem named_lift_imageMove_of_diagonal
    (J : B → A) (ele : InternalSeed.Elementary S R J) (Q G Act z projection root : B)
    (fixedZero : e (J z)=z)
    (diagonal : ∀ g, S g G → DiagonalProjection S N (e (J Q)) Q projection (e (J Act)) Act (e (J g)) g) :
    ∀ g, S g G → ∃ h,
      DiagonalProjection S N (e (J Q)) Q projection (e (J Act)) Act h g ∧
        ∀ a a', child S N Q a root → child S N Q a' root →
          PortableMove.Moves S N Q Act g z a a' →
            PortableMove.Moves S N (e (J Q)) (e (J Act)) h z (e (J a)) (e (J a')) := by
  intro g hg
  refine ⟨e (J g),diagonal g hg,fun a a' _ _ hm => ?_⟩
  exact fixedZero ▸ (ground_image_moves R S M N j J ele Q Act g z a a').mpr hm

#print axioms actual_image_slice_HS
#print axioms named_lift_imageMove_of_diagonal

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

