import KYOriginal33TarskiEndRules
import KYPortableEndLiteralOrder

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (e : EndExtension R S)

variable (hω : e.map (omega R M)=omega S N)
include hω

theorem end_shift_iff (r a i x : A) :
    Shift S N (e.map r) (e.map a) (e.map i) (e.map x) ↔ Shift R M r a i x := by
  have hz := InternalAtomic.PortableTail.end_maps_zero R S M N e
  have hs := InternalAtomic.PortableTail.end_maps_succ R S M N e
  constructor
  · rintro (⟨hi,hx⟩|⟨j,hj,hi,hx⟩)
    · exact .inl ⟨e.map.injective (hi.trans hz.symm),e.map.injective hx⟩
    · obtain ⟨k,hk,rfl⟩ := e.lift_member _ _ (hω.symm ▸ hj)
      exact .inr ⟨k,hk,e.map.injective (hi.trans (hs k).symm),(e.edge_iff R S M N _ _ _).1 hx⟩
  · rintro (⟨hi,hx⟩|⟨j,hj,hi,hx⟩)
    · exact .inl ⟨(congrArg e.map hi).trans hz,congrArg e.map hx⟩
    · exact .inr ⟨e.map j,hω ▸ (e.mem_iff _ _).2 hj,
        (congrArg e.map hi).trans (hs j),(e.edge_iff R S M N _ _ _).2 hx⟩

theorem prepend_end_image {D r a t : A} (h : RawPrepend R M D r a t) :
    RawPrepend S N (e.map D) (e.map r) (e.map a) (e.map t) := by
  intro i hi x hx
  obtain ⟨j,hj,rfl⟩ := e.lift_member _ _ (hω.symm ▸ hi)
  obtain ⟨y,hy,rfl⟩ := e.lift_member _ _ hx
  exact (e.edge_iff R S M N _ _ _).trans ((h j hj y hy).trans (end_shift_iff R S M N e hω _ _ _ _).symm)

omit hω in
theorem lookup_all_iff {D E L P r i x : A} (B₀ : Assignment R M D E L P) (hr : R r E) :
    Triple R M L r i x ↔ R i (omega R M) ∧ R x D ∧ Edge R M r i x := by
  change R (pair R M r (pair R M i x)) L ↔ _
  rw [B₀.lookup]
  constructor
  · rintro ⟨r',_,j,hj,y,hy,he,hed⟩
    obtain ⟨rfl,h⟩ := pair_inj R M he
    obtain ⟨rfl,rfl⟩ := pair_inj R M h
    exact ⟨hj,hy,hed⟩
  · rintro ⟨hi,hx,he⟩
    exact ⟨r,hr,i,hi,x,hx,rfl,he⟩

theorem assignments_end_subpool {D E₀ L₀ P₀ : A} {E₁ L₁ P₁ : B}
    (B₀ : Assignment R M D E₀ L₀ P₀)
    (B₁ : Assignment S N (e.map D) E₁ L₁ P₁) :
    sub S (e.map E₀) E₁ := by
  intro r hr
  obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
  exact (B₁.pool _).2 (hω ▸
    function_end_image R S M N e ((B₀.pool _).1 hr'))

theorem assignment_lookups_end_agree {D E₀ L₀ P₀ : A} {E₁ L₁ P₁ : B}
    (B₀ : Assignment R M D E₀ L₀ P₀)
    (B₁ : Assignment S N (e.map D) E₁ L₁ P₁) :
    ∀ r, S r (e.map E₀) → ∀ i x, Triple S N (e.map L₀) r i x ↔ Triple S N L₁ r i x := by
  intro r hr i x
  have hr₁ := assignments_end_subpool R S M N e hω B₀ B₁ r hr
  obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
  constructor
  · intro h
    obtain ⟨r'',i',x',er,rfl,rfl,he⟩ := triple_end_lifts R S M N e h
    have er' := e.map.injective er
    subst r''
    obtain ⟨hi,hx,hed⟩ := (lookup_all_iff R M B₀ hr').1 he
    exact (lookup_all_iff S N B₁ hr₁).2 ⟨hω ▸ (e.mem_iff _ _).2 hi,
      (e.mem_iff _ _).2 hx,(e.edge_iff R S M N _ _ _).2 hed⟩
  · intro h
    obtain ⟨hi,hx,he⟩ := (lookup_all_iff S N B₁ hr₁).1 h
    obtain ⟨i',hi',rfl⟩ := e.lift_member _ _ (hω.symm ▸ hi)
    obtain ⟨x',hx',rfl⟩ := e.lift_member _ _ hx
    exact (triple_end_iff R S M N e _ _ _ _).2
      ((lookup_all_iff R M B₀ hr').2 ⟨hi',hx',(e.edge_iff R S M N _ _ _).1 he⟩)

theorem assignment_pushes_end_agree {D E₀ L₀ P₀ : A} {E₁ L₁ P₁ : B}
    (B₀ : Assignment R M D E₀ L₀ P₀) (B₁ : Assignment S N (e.map D) E₁ L₁ P₁) :
    ∀ r, S r (e.map E₀) → ∀ x, S x (e.map D) → ∃ t, S t (e.map E₀) ∧
      (∀ u, S u (e.map E₀) → (Triple S N (e.map P₀) r x u ↔ u=t)) ∧
      (∀ u, S u E₁ → (Triple S N P₁ r x u ↔ u=t)) := by
  intro r hr x hx
  have hr₁ := assignments_end_subpool R S M N e hω B₀ B₁ r hr
  obtain ⟨r',hr',rfl⟩ := e.lift_member _ _ hr
  obtain ⟨x',hx',rfl⟩ := e.lift_member _ _ hx
  let t := push R M B₀ ⟨x',hx'⟩ ⟨r',hr'⟩
  have ht : S (e.map t.val) (e.map E₀) := (e.mem_iff _ _).2 t.property
  have ht₁ := assignments_end_subpool R S M N e hω B₀ B₁ _ ht
  have htSpec : RawPrepend S N (e.map D) (e.map r') (e.map x') (e.map t.val) :=
    prepend_end_image R S M N e hω (push_spec R M B₀ ⟨x',hx'⟩ ⟨r',hr'⟩)
  have hpushEq : (⟨e.map t.val,ht₁⟩ : Env S E₁) =
      push S N B₁ ⟨e.map x',hx⟩ ⟨e.map r',hr₁⟩ := by
    apply Subtype.ext
    exact function_ext S N ((B₁.pool _).1 ht₁)
      ((B₁.pool _).1 (push S N B₁ ⟨e.map x',hx⟩ ⟨e.map r',hr₁⟩).property)
      (fun i a hi ha => (htSpec i hi a ha).trans
        ((push_spec S N B₁ ⟨e.map x',hx⟩ ⟨e.map r',hr₁⟩ i hi a ha).symm))
  refine ⟨e.map t.val,ht,?_,?_⟩
  · intro u hu
    obtain ⟨u',hu',rfl⟩ := e.lift_member _ _ hu
    exact (triple_end_iff R S M N e _ _ _ _).trans
      ((push_of_assignment R M B₀ ⟨r',hr'⟩ ⟨x',hx'⟩ ⟨u',hu'⟩).trans
        ⟨fun h => congrArg (fun v : Env R E₀ => e.map v.val) h,
          fun h => Subtype.ext (e.map.injective h)⟩)
  · intro u hu
    exact (push_of_assignment S N B₁ ⟨e.map r',hr₁⟩ ⟨e.map x',hx⟩ ⟨u,hu⟩).trans
      ⟨fun h => congrArg Subtype.val (h.trans hpushEq.symm),
        fun h => (Subtype.ext h).trans hpushEq⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
