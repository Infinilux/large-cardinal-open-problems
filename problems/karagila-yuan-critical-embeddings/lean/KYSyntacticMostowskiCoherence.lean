import KYSyntacticMostowskiCollapse

/-! Coherence of actual internal collapses along a model-owned
downward relation map, and uniqueness of old collapse witnesses. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (Graph edge_read)
open PortableCandidate (CollapseFor)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem partialMostowski_of_collapseFor {D rel F T : A}
    (h : CollapseFor R M F D T rel) : PartialMostowski R M D rel D F := by
  refine ⟨fun _ e => e,fun _ _ _ e _ => e,?_,?_,h.graph.single,?_⟩
  · intro x hx
    obtain ⟨y,_,ey⟩ := h.graph.total x hx
    exact ⟨y,ey⟩
  · intro p hp
    obtain ⟨x,y,hx,_,e⟩ := h.graph.entries p hp
    exact ⟨x,y,hx,e⟩
  · intro x v hv b
    obtain ⟨hx,hvT⟩ := edge_read R M h.graph hv
    constructor
    · intro hb
      have hbT := h.transitive b v hb hvT
      obtain ⟨y,hy,ey⟩ := h.onto b hbT
      exact ⟨y,hy,(h.iso y hy x hx b hbT v hvT ⟨ey,hv⟩).2 hb,ey⟩
    · rintro ⟨y,hy,hyx,ey⟩
      exact (h.iso y hy x hx b (edge_read R M h.graph ey).2 v hvT ⟨ey,hv⟩).1 hyx

structure DownwardRelationMap (D rel D' rel' J : A) : Prop where
  graph : Graph R M J D D'
  order : ∀ x y u v, ordEdge R M J x u → ordEdge R M J y v →
    (ordEdge R M rel x y ↔ ordEdge R M rel' u v)
  onto_predecessors : ∀ x u v, ordEdge R M J x u → R v D' → ordEdge R M rel' v u →
    ∃ y, R y D ∧ ordEdge R M J y v

private def throughDisagreesAt {n} (F G J x : Fin n) : Formula n :=
  .ex (.ex (.ex ((pairMemAt J.succ.succ.succ x.succ.succ.succ 2).and
    ((pairMemAt F.succ.succ.succ x.succ.succ.succ 1).and
    ((pairMemAt G.succ.succ.succ 2 0).and (.not (.eq 1 0)))))))

private theorem realize_throughDisagreesAt {n} (F G J x : Fin n) (env : Fin n → A) :
    realize R (throughDisagreesAt F G J x) env ↔
      ∃ w u v, ordEdge R M (env J) (env x) w ∧ ordEdge R M (env F) (env x) u ∧
        ordEdge R M (env G) w v ∧ u≠v := by
  simp only [throughDisagreesAt,ordEdge,realize,realize_pairMemAt_any R M]
  rfl

/-- An owned map whose image contains every predecessor preserves
the actual collapse values, even for an externally ill-founded model. -/
theorem coded_mostowski_agree_through {D rel D' rel' J F T G U : A}
    (hw : SetWF R D (ordEdge R M rel)) (hJ : DownwardRelationMap R M D rel D' rel' J)
    (hF : CollapseFor R M F D T rel) (hG : CollapseFor R M G D' U rel') :
    ∀ x w u v, ordEdge R M J x w → ordEdge R M F x u → ordEdge R M G w v → u=v := by
  classical
  let P x := ∀ w u v, ordEdge R M J x w → ordEdge R M F x u → ordEdge R M G w v → u=v
  have bad : Def R (fun x => ¬ P x) :=
    ⟨3,throughDisagreesAt 1 2 3 0,![F,G,J],by
      intro x
      refine (realize_throughDisagreesAt R M 1 2 3 0 (extend x ![F,G,J])).trans ⟨?_,?_⟩
      · rintro ⟨w,u,v,hj,hf,hg,hn⟩ h
        exact hn (h w u v hj hf hg)
      · intro hn
        by_contra h
        exact hn (fun w u v hj hf hg => by
          by_contra e
          exact h ⟨w,u,v,hj,hf,hg,e⟩)⟩
  have hF' := partialMostowski_of_collapseFor R M hF
  have hG' := partialMostowski_of_collapseFor R M hG
  have allP : ∀ x, R x D → P x := by
    apply inductionOn_def R M hw bad
    intro x _ IH w u v hJx hFx hGx
    apply ext R M
    intro b
    constructor
    · intro hb
      obtain ⟨y,hy,hyx,hFb⟩ := (hF'.recursion x u hFx b).1 hb
      obtain ⟨z,hz,hJy⟩ := hJ.graph.total y hy
      have hzw := (hJ.order y x z w hJy hJx).1 hyx
      obtain ⟨c,hGc⟩ := hG'.total z hz
      have e := IH y hy hyx z b c hJy hFb hGc
      exact (hG'.recursion w v hGx b).2 ⟨z,hz,hzw,e.symm ▸ hGc⟩
    · intro hb
      obtain ⟨z,hz,hzw,hGb⟩ := (hG'.recursion w v hGx b).1 hb
      obtain ⟨y,hy,hJy⟩ := hJ.onto_predecessors x w z hJx hz hzw
      have hyx := (hJ.order y x z w hJy hJx).2 hzw
      obtain ⟨c,hFc⟩ := hF'.total y hy
      have e := IH y hy hyx z c b hJy hFc hGb
      exact (hF'.recursion x u hFx b).2 ⟨y,hy,hyx,e ▸ hFc⟩
  exact fun x w u v hj hf hg => allP x (edge_read R M hJ.graph hj).1 w u v hj hf hg

theorem coded_mostowski_range_sub_through {D rel D' rel' J F T G U : A}
    (hw : SetWF R D (ordEdge R M rel)) (hJ : DownwardRelationMap R M D rel D' rel' J)
    (hF : CollapseFor R M F D T rel) (hG : CollapseFor R M G D' U rel') :
    sub R T U := by
  intro u hu
  obtain ⟨x,hx,hFx⟩ := hF.onto u hu
  obtain ⟨y,hy,hJy⟩ := hJ.graph.total x hx
  obtain ⟨v,hv,hGy⟩ := hG.graph.total y hy
  exact (coded_mostowski_agree_through R M hw hJ hF hG x y u v hJy hFx hGy).symm ▸ hv

theorem coded_mostowski_unique {D rel F T G U : A}
    (hw : SetWF R D (ordEdge R M rel))
    (hF : CollapseFor R M F D T rel) (hG : CollapseFor R M G D U rel) :
    F=G ∧ T=U := by
  have hF' := partialMostowski_of_collapseFor R M hF
  have hG' := partialMostowski_of_collapseFor R M hG
  have side {F₀ T₀ F₁ T₁ : A} (h₀ : CollapseFor R M F₀ D T₀ rel)
      (h₁ : CollapseFor R M F₁ D T₁ rel)
      (agree : ∀ x, R x D → ∀ u v,
        ordEdge R M F₀ x u → ordEdge R M F₁ x v → u=v) :
      sub R F₀ F₁ ∧ sub R T₀ T₁ := by
    constructor
    · intro p hp
      obtain ⟨x,u,hx,_,rfl⟩ := h₀.graph.entries p hp
      obtain ⟨v,_,ev⟩ := h₁.graph.total x hx
      exact (agree x hx u v hp ev).symm ▸ ev
    · intro u hu
      obtain ⟨x,hx,eu⟩ := h₀.onto u hu
      obtain ⟨v,hv,ev⟩ := h₁.graph.total x hx
      exact (agree x hx u v eu ev).symm ▸ hv
  obtain ⟨hFG,hTU⟩ := side hF hG (partialMostowski_agree R M hw hF' hG')
  obtain ⟨hGF,hUT⟩ := side hG hF (partialMostowski_agree R M hw hG' hF')
  exact ⟨ext R M F G (fun p => ⟨hFG p,hGF p⟩),ext R M T U (fun p => ⟨hTU p,hUT p⟩)⟩

#print axioms coded_mostowski_agree_through
#print axioms coded_mostowski_range_sub_through
#print axioms coded_mostowski_unique
end KaragilaYuan.SyntacticForcingModel.InternalZF
