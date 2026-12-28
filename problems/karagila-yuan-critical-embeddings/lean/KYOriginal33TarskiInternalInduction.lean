import KYOriginal33TarskiHierarchy

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open KYGroundModel GroundHS ZFSyntax InternalSeed InternalLos InternalOmega
open GroundOrbit (relabel realize_relabel)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem omega_element_transitive {i : A} (hi : R i (omega R M)) :
    ∀ x y, R x y → R y i → R x i := by
  let F : A → Prop := fun i => ∀ x y, R x y → R y i → R x i
  have hF : Def R F := ⟨0,
    Axioms.all (Axioms.all (Axioms.imp (Formula.mem 1 0)
      (Axioms.imp (Formula.mem 0 2) (Formula.mem 1 2)))),
    Fin.elim0,fun i => by simp only [Axioms.realize_all,Axioms.realize_imp,realize]; rfl⟩
  refine induction_def R M hF (fun _ y _ h => (not_mem_zero R M y h).elim) ?_ i hi
  intro b _ hb x y hxy hy
  rcases (mem_succ R M b y).1 hy with hy|hy
  · exact (mem_succ R M b x).2 (.inr (hy ▸ hxy))
  · exact (mem_succ R M b x).2 (.inr (hb x y hxy hy))

private noncomputable def badStageDef {P : A → Prop} (d : Def R P) (f : A) :
    Def R (fun i => ∃ v, Edge R M f i v ∧ ∃ x, R x v ∧ ¬ P x) := by
  let map : Fin (d.n+1) → Fin (d.n+4) :=
    Fin.cases 0 (fun j => j.succ.succ.succ.succ)
  refine ⟨d.n+1,
    .ex (.and (pairMemAt 2 1 0) (.ex (.and (.mem 0 1) (.not (relabel map d.formula))))),
    extend f d.env,fun i => ?_⟩
  simp only [realize,realize_pairMemAt_any R M,realize_relabel]
  refine exists_congr (fun v => and_congr_right (fun _ => exists_congr (fun x =>
    and_congr_right (fun _ => not_congr ?_))))
  have he : extend x (extend v (extend i (extend f d.env))) ∘ map = extend x d.env := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he]
  exact d.exact x

/-- Internal induction by levels of the model's own ω hierarchy. The bad
levels are separated inside the model, so no external well-foundedness
or standardness of its natural numbers is assumed. -/
theorem induction_on_omega_history {P : A → Prop} (d : Def R P) {f H : A}
    (h : LiteralHistory R M (omega R M) f)
    (hH : Edge R M f (omega R M) H)
    (step : ∀ i v x, R i (omega R M) → Edge R M f i v → R x v →
      (∀ j u y, R j i → Edge R M f j u → R y u → P y) → P x) :
    ∀ x, R x H → P x := by
  intro x hx
  by_contra hbad
  obtain ⟨i,v,hi,hv,hxv⟩ := (h.roll _ _ hH x).1 hx
  obtain ⟨V,hV⟩ := h.total (succ R M i) (.inl ((omega_inductive R M).2 i hi))
  have hxV := history_successor_sub R M h hv hV hxv
  let b := sep R M (omega R M) (badStageDef R M d f)
  have hb : R (succ R M i) b := (mem_sep R M _ _ _).2
    ⟨(omega_inductive R M).2 i hi,V,hV,x,hxV,hbad⟩
  have hsub : sub R b (omega R M) := fun t ht => ((mem_sep R M _ _ t).1 ht).1
  obtain ⟨j,hj,hmin⟩ := membership_setWF R M (omega R M) b hsub ⟨_,hb⟩
  obtain ⟨hjω,u,hu,y,hy,hn⟩ := (mem_sep R M _ (badStageDef R M d f) j).1 hj
  apply hn
  apply step j u y hjω hu hy
  intro k w z hk hw hz
  by_contra hP
  exact hmin k ((mem_sep R M _ (badStageDef R M d f) k).2
    ⟨omega_trans R M k j hk hjω,w,hw,z,hz,hP⟩) hk

theorem stage_member_down {f i v x y : A}
    (h : LiteralHistory R M (omega R M) f) (hv : Edge R M f i v)
    (hx : R x v) (hy : R y x) :
    ∃ j u, R j i ∧ Edge R M f j u ∧ R y u := by
  obtain ⟨j,u,hj,hu,hs⟩ := (h.roll i v hv x).1 hx
  exact ⟨j,u,hj,hu,hs y hy⟩

theorem stage_pair_child {f i v a b : A}
    (h : LiteralHistory R M (omega R M) f) (hi : R i (omega R M))
    (hv : Edge R M f i v) (hp : R (pair R M a b) v) :
    (∃ j u, R j i ∧ Edge R M f j u ∧ R a u) ∧
      (∃ j u, R j i ∧ Edge R M f j u ∧ R b u) := by
  have hleft : R (single R M a) (pair R M a b) := (mem_upair R M _ _ _).2 (.inl rfl)
  have hright : R (upair R M a b) (pair R M a b) := (mem_upair R M _ _ _).2 (.inr rfl)
  constructor
  · obtain ⟨k,t,hk,ht,hx⟩ := stage_member_down R M h hv hp hleft
    obtain ⟨j,u,hj,hu,ha⟩ := stage_member_down R M h ht hx ((mem_single R M a a).2 rfl)
    exact ⟨j,u,omega_element_transitive R M hi j k hj hk,hu,ha⟩
  · obtain ⟨k,t,hk,ht,hx⟩ := stage_member_down R M h hv hp hright
    obtain ⟨j,u,hj,hu,hb⟩ := stage_member_down R M h ht hx ((mem_upair R M a b b).2 (.inr rfl))
    exact ⟨j,u,omega_element_transitive R M hi j k hj hk,hu,hb⟩

end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
