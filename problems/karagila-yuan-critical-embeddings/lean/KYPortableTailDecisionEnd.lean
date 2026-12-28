import KYPortableTailDecisionSyntax

/-! The four target decision predicates agree with their source
interpretations along an end embedding, and actual target genericity
meets the translated decisions. The high trace itself may be newly
owned by the source; it is never used as a target definition parameter. -/

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalTables KYGroundModel ZFSyntax
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

theorem end_rawNeg_iff (Q p : A) (U : A → Prop) (V : B → Prop)
    (agree : ∀ q, R q Q → (V (e q) ↔ U q)) :
    RawNeg S (e Q) V (e p) ↔ RawNeg R Q U p := by
  constructor
  · intro h q hq hqp hU
    exact h (e q) ((j.mem_iff _ _).mpr hq) ((j.sub_iff R S _ _).mpr hqp) ((agree q hq).mpr hU)
  · intro h q hq hqp hV
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    exact h q hq₀ ((j.sub_iff R S _ _).mp hqp) ((agree q hq₀).mp hV)

theorem end_goodEdge_iff (Q a b p : A) (Z : Tags (A:=A)) (hp : R p Q) :
    GoodEdge S N (e Q) (endTags R S j Z) (e a) (e b) (e p) ↔ GoodEdge R M Q Z a b p := by
  have eTag : R Z.eq (tagSet R M Z) := (mem_tagSet R M Z _).mpr (.inl rfl)
  constructor
  · rintro ⟨r,y,hr,hy,hpr,hA⟩
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    obtain ⟨_,y,_,rfl,_⟩ := end_pair_children R S M N j b hy
    exact ⟨r,y,hr₀,(j.edge_iff R S M N _ _ _).mp hy,(j.sub_iff R S _ _).mp hpr,
      (end_atom_iff R S M N j Z Q p a y Z.eq hp eTag).mp hA⟩
  · rintro ⟨r,y,hr,hy,hpr,hA⟩
    exact ⟨e r,e y,(j.mem_iff _ _).mpr hr,(j.edge_iff R S M N _ _ _).mpr hy,(j.sub_iff R S _ _).mpr hpr,
      (end_atom_iff R S M N j Z Q p a y Z.eq hp eTag).mpr hA⟩

theorem end_badEdge_iff (Q a b p : A) (Z : Tags (A:=A)) :
    BadEdge S N (e Q) (endTags R S j Z) (e a) (e b) (e p) ↔ BadEdge R M Q Z a b p := by
  have mTag : R Z.mem (tagSet R M Z) := (mem_tagSet R M Z _).mpr (.inr (.inl rfl))
  have neg (y : A) :
      RawNeg S (e Q) (fun s => Atom S N (e Q) (endTags R S j Z) s (e y) (e b) (e Z.mem)) (e p) ↔
        RawNeg R Q (fun s => Atom R M Q Z s y b Z.mem) p :=
    end_rawNeg_iff R S j Q p _ _ (fun q hq => end_atom_iff R S M N j Z Q q y b Z.mem hq mTag)
  constructor
  · rintro ⟨r,y,hr,hy,hpr,hE⟩
    obtain ⟨r,hr₀,rfl⟩ := j.lift_member _ _ hr
    obtain ⟨_,y,_,rfl,_⟩ := end_pair_children R S M N j a hy
    exact ⟨r,y,hr₀,(j.edge_iff R S M N _ _ _).mp hy,(j.sub_iff R S _ _).mp hpr,(neg y).mp hE⟩
  · rintro ⟨r,y,hr,hy,hpr,hE⟩
    exact ⟨e r,e y,(j.mem_iff _ _).mpr hr,(j.edge_iff R S M N _ _ _).mpr hy,(j.sub_iff R S _ _).mpr hpr,
      (neg y).mpr hE⟩

theorem end_test_iff (K : TestKind) (Q a b p : A) (Z : Tags (A:=A)) (hp : R p Q) :
    Test S N K (e Q) (endTags R S j Z) (e a) (e b) (e p) ↔ Test R M K Q Z a b p := by
  cases K
  · exact end_goodEdge_iff R S M N j Q a b p Z hp
  · exact end_rawNeg_iff R S j Q p _ _ (fun q hq => end_goodEdge_iff R S M N j Q a b q Z hq)
  · exact (end_badEdge_iff R S M N j Q a b p Z).or (end_badEdge_iff R S M N j Q b a p Z)
  · exact end_atom_iff R S M N j Z Q p a b Z.mem hp ((mem_tagSet R M Z _).mpr (.inr (.inl rfl)))

theorem end_offer_iff (K : TestKind) (P Q p t a b : A) (Z : Tags (A:=A))
    (typed : ∀ q, R q P → R (union R M q t) Q) :
    TailOffer S N K (e P) (e Q) (endTags R S j Z) (e p) (e t) (e a) (e b) ↔
      TailOffer R M K P Q Z p t a b := by
  constructor
  · rintro ⟨q,hq,hqp,hE⟩
    obtain ⟨q,hq₀,rfl⟩ := j.lift_member _ _ hq
    refine ⟨q,hq₀,(j.sub_iff R S _ _).mp hqp,(end_test_iff R S M N j K Q a b _ Z (typed q hq₀)).mp ?_⟩
    rw [end_union_map R S M N j]
    exact hE
  · rintro ⟨q,hq,hqp,hE⟩
    refine ⟨e q,(j.mem_iff _ _).mpr hq,(j.sub_iff R S _ _).mpr hqp,?_⟩
    rw [← end_union_map R S M N j]
    exact (end_test_iff R S M N j K Q a b _ Z (typed q hq)).mpr hE

theorem end_tailDec_iff (K : TestKind) (P Q T p t a b : A) (Z : Tags (A:=A))
    (typed : ∀ q s, R q P → R s T → R (union R M q s) Q) (ht : R t T) :
    TailDec S N K (e P) (e Q) (e T) (endTags R S j Z) (e p) (e t) (e a) (e b) ↔
      TailDec R M K P Q T Z p t a b :=
  (end_offer_iff R S M N j K P Q p t a b Z (fun q hq => typed q t hq ht)).or
    (end_rawNeg_iff R S j T t _ _ (fun s hs =>
      end_offer_iff R S M N j K P Q p s a b Z (fun q hq => typed q s hq hs)))

/-- The actual high trace reads the decisions about the *old* names;
ordinary genericity is required only for the true target model's
owned subsets of its high forcing. -/
theorem target_ordinary_meets_tailDec (P Q T : A) (H : B)
    (typed : ∀ q s, R q P → R s T → R (union R M q s) Q)
    (generic : ∀ D : A, (∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ R s D) →
      ∃ h, R h T ∧ S (e h) H ∧ R h D)
    (K : TestKind) (Z : Tags (A:=A)) (p a b : A) :
    ∃ t, R t T ∧ S (e t) H ∧
      TailDec S N K (e P) (e Q) (e T) (endTags R S j Z) (e p) (e t) (e a) (e b) := by
  obtain ⟨D,hD⟩ := owns_tail_decision R M K P Q T p a b Z
  have dense (t : A) (ht : R t T) : ∃ s, R s T ∧ le R s t ∧ R s D := by
    obtain ⟨s,hs,hst,hdec⟩ := native_tail_decision_dense R M K P Q T p a b Z t ht
    exact ⟨s,hs,hst,(hD s).mpr ⟨hs,hdec⟩⟩
  obtain ⟨h,hh,hhH,hhD⟩ := generic D dense
  exact ⟨h,hh,hhH,(end_tailDec_iff R S M N j K P Q T p h a b Z typed hh).mpr ((hD h).mp hhD).2⟩

#print axioms end_test_iff
#print axioms target_ordinary_meets_tailDec

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

