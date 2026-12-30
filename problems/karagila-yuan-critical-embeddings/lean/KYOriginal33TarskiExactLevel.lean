import KYOriginal33TarskiInternalInduction
import KYSyntacticCodedOrdinal

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def ExactLevel (F a i : A) : Prop :=
  ∃ v w, Edge R M F i v ∧ Edge R M F (succ R M i) w ∧ ¬ R a v ∧ R a w

private noncomputable def levelBadDef (F a : A) :
    Def R (fun i => ∃ w, Edge R M F (succ R M i) w ∧ R a w) :=
  ⟨2,.ex (.ex (.and (successorAt 2 1) (.and (pairMemAt 3 1 0) (.mem 4 0)))),
    ![F,a],fun i => by
      simp only [realize,realize_successorAt R M,realize_pairMemAt_any R M]
      change (∃ j w, j=succ R M i ∧ Edge R M F j w ∧ R a w) ↔ _
      exact ⟨fun ⟨j,w,hj,he,ha⟩ => ⟨w,hj ▸ he,ha⟩,fun ⟨w,he,ha⟩ => ⟨_,w,rfl,he,ha⟩⟩⟩

theorem exists_exact_level {F H a : A} (hf : LiteralHistory R M (omega R M) F)
    (hH : Edge R M F (omega R M) H) (ha : R a H) :
    ∃ i, R i (omega R M) ∧ ExactLevel R M F a i := by
  let b := sep R M (omega R M) (levelBadDef R M F a)
  obtain ⟨j,v,hj,hv,hsub⟩ := (hf.roll _ _ hH a).1 ha
  obtain ⟨w,hw⟩ := hf.total _ (.inl ((omega_inductive R M).2 j hj))
  have hb : R j b := (mem_sep R M _ _ _).2 ⟨hj,w,hw,history_successor_sub R M hf hv hw hsub⟩
  have subb : sub R b (omega R M) := fun k hk => ((mem_sep R M _ _ _).1 hk).1
  obtain ⟨i,hi,hmin⟩ := membership_setWF R M (omega R M) b subb ⟨j,hb⟩
  obtain ⟨hiω,w',hw',haw⟩ := (mem_sep R M _ (levelBadDef R M F a) i).1 hi
  obtain ⟨v',hv'⟩ := hf.total i (.inl hiω)
  refine ⟨i,hiω,v',w',hv',hw',?_,haw⟩
  intro hav
  rcases omega_zero_or_succ R M hiω with hi'|⟨k,hk,hi'⟩
  · subst i
    obtain ⟨l,_,hl,_,_⟩ := (hf.roll _ _ hv' a).1 hav
    exact not_mem_zero R M l hl
  · subst i
    exact hmin k ((mem_sep R M _ _ _).2 ⟨hk,v',hv',hav⟩) ((mem_succ R M _ _).2 (.inl rfl))

theorem exact_level_unique {F a i j : A} (hω : CodedOrdinal R (omega R M))
    (hf : LiteralHistory R M (omega R M) F)
    (hi : R i (omega R M)) (hj : R j (omega R M))
    (h₁ : ExactLevel R M F a i) (h₂ : ExactLevel R M F a j) :
    i=j := by
  obtain ⟨v,w,hv,hw,hn,h₁⟩ := h₁
  obtain ⟨v',w',hv',hw',hn',h₂⟩ := h₂
  rcases hω.2 i j hi hj with e|hij|hji
  · exact e
  · have hs : sub R (succ R M i) j := fun x hx => ((mem_succ R M i x).1 hx).elim
        (fun e => e.symm ▸ hij) (fun h => omega_element_transitive R M hj x i h hij)
    exact (hn' (history_mono R M hf hw hv' hs a h₁)).elim
  · have hs : sub R (succ R M j) i := fun x hx => ((mem_succ R M j x).1 hx).elim
        (fun e => e.symm ▸ hji) (fun h => omega_element_transitive R M hi x j h hji)
    exact (hn (history_mono R M hf hw' hv hs a h₂)).elim

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
