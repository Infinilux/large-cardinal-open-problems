import KYOriginal33BucketName

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax GroundDischarge GroundHS
open GroundNameAction PortableSlice
open UltrapowerSentence (boundedAll)
open KYGroundModel.PortableMeasure (replace_range)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1650000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def supportedChildAt {n} (Q G Inc Act z x i a : Fin n) : Formula n :=
  (GroundHS.childAt x a Q).and (boundedAll G
    (Axioms.imp (pairMemAt Inc.succ i.succ 0)
      (moveQueryAt a.succ a.succ Q.succ Act.succ 0 z.succ)))

theorem realize_supportedChildAt {n} (Q G Inc Act z x i a : Fin n) (env : Fin n → A) :
    realize R (supportedChildAt Q G Inc Act z x i a) env ↔
      ChildSupported R M (env Q) (env G) (env Inc) (env Act) (env z) (env x) (env i) (env a) := by
  simp only [supportedChildAt,ChildSupported,realize,realize_childAt_any R M,
    InternalSeed.realize_boundedAll_any,Axioms.realize_imp,realize_pairMemAt_any R M,
    PortableMove.realize_moveQuery R M]
  rfl

def topBucketAt {n} (Q G Inc Act z x i top b : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (Formula.mem 0 b.succ)
    (.ex ((supportedChildAt Q.succ.succ G.succ.succ Inc.succ.succ Act.succ.succ
      z.succ.succ x.succ.succ i.succ.succ 0).and (pairAt 1 top.succ.succ 0))))

theorem realize_topBucketAt {n} (Q G Inc Act z x i top b : Fin n) (env : Fin n → A) :
    realize R (topBucketAt Q G Inc Act z x i top b) env ↔
      TopBucket R M (env Q) (env G) (env Inc) (env Act) (env z) (env x) (env i) (env top) (env b) := by
  simp only [topBucketAt,TopBucket,Axioms.realize_all,Axioms.realize_equiv,realize,
    realize_supportedChildAt R M,realize_pairAt_any R M]
  rfl

/-- All temporary top-labelled buckets have one ground-owned table,
without a choice family in the symmetric extension. -/
theorem exists_owned_topBucket_table (Q G Inc Act z x top I : A) :
    ∃ H, (∀ e, R e I → ∃ b, ordEdge R M H e b) ∧
      (∀ e b, ordEdge R M H e b ↔
        R e I ∧ TopBucket R M Q G Inc Act z x e top b) := by
  let φ : Formula 9 := .ex ((topBucketAt 3 4 5 6 7 8 2 9 0).and (pairAt 1 2 0))
  let env : Fin 7 → A := ![Q,G,Inc,Act,z,x,top]
  have read (e u : A) : realize R φ (extend u (extend e env)) ↔
      ∃ b, TopBucket R M Q G Inc Act z x e top b ∧ u=pair R M e b := by
    simp only [φ,realize,realize_topBucketAt R M,realize_pairAt_any R M]; rfl
  obtain ⟨H,hH⟩ := replace_range R M I φ env (by
    intro e _
    obtain ⟨b,hb⟩ := exists_supported_bucket R M Q G Inc Act z x e top
    refine ⟨pair R M e b,(read e _).2 ⟨b,hb,rfl⟩,?_⟩
    intro w hw
    obtain ⟨b',hb',rfl⟩ := (read e w).1 hw
    congr 1
    exact ext R M b' b (fun p => (hb' p).trans (hb p).symm))
  refine ⟨H,?_,?_⟩
  · intro e he
    obtain ⟨b,hb⟩ := exists_supported_bucket R M Q G Inc Act z x e top
    exact ⟨b,(hH _).2 ⟨e,he,(read e _).2 ⟨b,hb,rfl⟩⟩⟩
  · intro e b
    constructor
    · intro h
      obtain ⟨e',he',hw⟩ := (hH _).1 h
      obtain ⟨b',hb',eq⟩ := (read e' _).1 hw
      obtain ⟨rfl,rfl⟩ := pair_inj R M eq
      exact ⟨he',hb'⟩
    · rintro ⟨he,hb⟩
      exact (hH _).2 ⟨e,he,(read e _).2 ⟨b,hb,rfl⟩⟩

#print axioms exists_owned_topBucket_table
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCheck
