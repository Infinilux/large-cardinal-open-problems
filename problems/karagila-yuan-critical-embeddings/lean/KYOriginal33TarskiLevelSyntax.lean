import KYOriginal33TarskiExactLevel

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

def exactLevelAt {n} (F a i : Fin n) : Formula n :=
  .ex (.ex (.ex (.and (successorAt i.succ.succ.succ 2)
    (.and (pairMemAt F.succ.succ.succ i.succ.succ.succ 1)
      (.and (pairMemAt F.succ.succ.succ 2 0)
        (.and (.not (.mem a.succ.succ.succ 1)) (.mem a.succ.succ.succ 0)))))))

theorem realize_exactLevelAt {n} (F a i : Fin n) (ρ : Fin n → A) :
    realize R (exactLevelAt F a i) ρ ↔ ExactLevel R M (ρ F) (ρ a) (ρ i) := by
  simp only [exactLevelAt,realize,realize_successorAt R M,realize_pairMemAt_any R M]
  change (∃ j v w, j=succ R M (ρ i) ∧ Edge R M (ρ F) (ρ i) v ∧ Edge R M (ρ F) j w ∧
    ¬ R (ρ a) v ∧ R (ρ a) w) ↔ _
  constructor
  · rintro ⟨j,v,w,he,hv,hw,hn,ha⟩
    subst j
    exact ⟨v,w,hv,hw,hn,ha⟩
  · rintro ⟨v,w,hv,hw,hn,ha⟩
    exact ⟨succ R M (ρ i),v,w,rfl,hv,hw,hn,ha⟩

theorem exact_level_of_mem_stage {F a i j v : A} (hω : CodedOrdinal R (omega R M))
    (hf : LiteralHistory R M (omega R M) F)
    (hi : R i (omega R M)) (hj : R j (omega R M))
    (hv : Edge R M F i v) (ha : R a v) (hlev : ExactLevel R M F a j) : R j i := by
  obtain ⟨u,w,hu,_,hn,_⟩ := hlev
  rcases hω.2 i j hi hj with e|h|h
  · subst j
    exact (hn (history_mono R M hf hv hu (fun _ h' => h') _ ha)).elim
  · have hsub : sub R i j := fun x hx => omega_element_transitive R M hj x i hx h
    exact (hn (history_mono R M hf hv hu hsub _ ha)).elim
  · exact h

theorem pair_children_mem_predecessor_stage {F i v w a b : A}
    (hf : LiteralHistory R M (omega R M) F) (hi : R i (omega R M))
    (hv : Edge R M F i v) (hw : Edge R M F (succ R M i) w) (hp : R (pair R M a b) w) :
    R a v ∧ R b v := by
  obtain ⟨⟨j,u,hj,hu,ha⟩,⟨k,t,hk,ht,hb⟩⟩ :=
    stage_pair_child R M hf ((omega_inductive R M).2 i hi) hw hp
  have inc {l : A} (hl : R l (succ R M i)) : sub R l i := by
    rcases (mem_succ R M i l).1 hl with rfl|hl
    · exact fun _ hh => hh
    · exact fun x hx => omega_element_transitive R M hi x l hx hl
  exact ⟨history_mono R M hf hu hv (inc hj) _ ha,
    history_mono R M hf ht hv (inc hk) _ hb⟩

theorem exact_level_pair_decrease {F p i j a b : A} (hω : CodedOrdinal R (omega R M))
    (hf : LiteralHistory R M (omega R M) F) (hi : R i (omega R M)) (hj : R j (omega R M))
    (he : p=pair R M a b) (hParent : ExactLevel R M F p i) (hChild : ExactLevel R M F b j) :
    R j i := by
  obtain ⟨v,w,hv,hw,_,hp⟩ := hParent
  exact exact_level_of_mem_stage R M hω hf hi hj hv
    (pair_children_mem_predecessor_stage R M hf hi hv hw (he ▸ hp)).2 hChild

theorem exact_level_double_decrease {F p i j a b c : A}
    (hω : CodedOrdinal R (omega R M))
    (hf : LiteralHistory R M (omega R M) F) (hi : R i (omega R M)) (hj : R j (omega R M))
    (he : p=pair R M a (pair R M b c))
    (hParent : ExactLevel R M F p i)
    (hChild : ExactLevel R M F b j ∨ ExactLevel R M F c j) : R j i := by
  obtain ⟨v,w,hv,hw,_,hp⟩ := hParent
  have hin : R (pair R M b c) v :=
    (pair_children_mem_predecessor_stage R M hf hi hv hw (he ▸ hp)).2
  have hin' : R (pair R M b c) w :=
    history_mono R M hf hv hw (fun x hx => (mem_succ R M i x).2 (.inr hx)) _ hin
  have ⟨hb,hc⟩ := pair_children_mem_predecessor_stage R M hf hi hv hw hin'
  exact hChild.elim (exact_level_of_mem_stage R M hω hf hi hj hv hb)
    (exact_level_of_mem_stage R M hω hf hi hj hv hc)

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
