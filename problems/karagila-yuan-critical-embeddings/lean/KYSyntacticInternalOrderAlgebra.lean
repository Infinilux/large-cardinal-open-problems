import KYSyntacticInternalOrderSyntax

/-! Uniqueness and restriction for model-owned order maps. Disagreement
is minimized using an internal Separation set, not external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 950000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

private def isoAgreeAt {n} (x f g : Fin n) : Formula n :=
  Axioms.all (Axioms.all (Axioms.imp
    ((pairMemAt f.succ.succ x.succ.succ 1).and (pairMemAt g.succ.succ x.succ.succ 0))
    (.eq 1 0)))

private theorem realize_isoAgreeAt {n} (x f g : Fin n) (ρ : Fin n → A) :
    realize R (isoAgreeAt x f g) ρ ↔
      ∀ a b, ordEdge R M (ρ f) (ρ x) a → ordEdge R M (ρ g) (ρ x) b → a=b := by
  simp only [isoAgreeAt,ordEdge,realize,Axioms.realize_all,Axioms.realize_imp,realize_pairMemAt_any R M]
  exact ⟨fun h a b e₁ e₂ => h a b ⟨e₁,e₂⟩,fun h a b e => h a b e.1 e.2⟩

theorem setWF_subset {d q : A} {l : A → A → Prop} (hWF : SetWF R d l) (hqd : sub R q d) :
    SetWF R q l :=
  fun s hs hne => hWF s (fun z hz => hqd z (hs z hz)) hne

theorem internal_isos_agree {q rel b c f g : A} (hw : SetWF R q (ordEdge R M rel))
    (hf : InternalOrderIso R M q rel b f) (hg : InternalOrderIso R M q rel c g) :
    ∀ x, R x q → ∀ a z, ordEdge R M f x a → ordEdge R M g x z → a=z := by
  let p (x : A) := ∀ a z, ordEdge R M f x a → ordEdge R M g x z → a=z
  have defn : Def R (fun x => ¬ p x) :=
    ⟨2,.not (isoAgreeAt 0 1 2),![f,g],by
      intro x
      exact not_congr (realize_isoAgreeAt R M 0 1 2 (extend x ![f,g]))⟩
  apply inductionOn_def R M hw defn
  intro x hx ih a z ha hz
  apply ext R M
  intro v
  constructor
  · intro h
    obtain ⟨w,hwq,hwF⟩ := hf.onto v
      (hf.target_transitive _ _ h (InternalOrderIso.edge_read R M hf ha).2)
    have hlt := (hf.order w x v a hwF ha).1 h
    obtain ⟨u,_,hwG⟩ := hg.total w hwq
    have eq := ih w hwq hlt v u hwF hwG
    exact eq.symm ▸ (hg.order w x u z hwG hz).2 hlt
  · intro h
    obtain ⟨w,hwq,hwG⟩ := hg.onto v
      (hg.target_transitive _ _ h (InternalOrderIso.edge_read R M hg hz).2)
    have hlt := (hg.order w x v z hwG hz).1 h
    obtain ⟨u,_,hwF⟩ := hf.total w hwq
    have eq := ih w hwq hlt u v hwF hwG
    exact eq ▸ (hf.order w x u a hwF ha).2 hlt

theorem internal_iso_target_unique {q rel b c f g : A} (hw : SetWF R q (ordEdge R M rel))
    (hf : InternalOrderIso R M q rel b f) (hg : InternalOrderIso R M q rel c g) : b=c := by
  apply ext R M
  intro v
  constructor
  · intro hv
    obtain ⟨x,hx,hex⟩ := hf.onto v hv
    obtain ⟨z,hz,he⟩ := hg.total x hx
    exact (internal_isos_agree R M hw hf hg x hx v z hex he).symm ▸ hz
  · intro hv
    obtain ⟨x,hx,hex⟩ := hg.onto v hv
    obtain ⟨z,hz,he⟩ := hf.total x hx
    exact (internal_isos_agree R M hw hf hg x hx z v he hex) ▸ hz

theorem local_type_unique {d rel x b c : A} (hw : SetWF R d (ordEdge R M rel))
    (hf : LocalType R M d rel x b) (hg : LocalType R M d rel x c) : b=c := by
  obtain ⟨q,f,hq,hf⟩ := hf
  obtain ⟨p,g,hp,hg⟩ := hg
  have es := predecessor_unique R M hq hp
  subst p
  exact internal_iso_target_unique R M
    (setWF_subset R hw (fun z hz => ((hq z).1 hz).1)) hf hg

def RestrictsOrderGraph (f q g : A) : Prop :=
  ∀ z, R z g ↔ R z f ∧ ∃ x y, R x q ∧ z=pair R M x y

private def restrictGraphAt : Formula 2 :=
  .ex (.ex ((Formula.mem 1 3).and (pairAt 2 1 0)))

theorem exists_restrictOrderGraph (f q : A) : ∃ g, RestrictsOrderGraph R M f q g := by
  exact sepExists R M f
    ⟨1,restrictGraphAt,fun _ => q,by
      intro z
      simp only [restrictGraphAt,realize,realize_pairAt_any R M]
      rfl⟩

theorem restrictOrderGraph_edge {f q g : A} (hg : RestrictsOrderGraph R M f q g)
    (x y : A) : ordEdge R M g x y ↔ R x q ∧ ordEdge R M f x y := by
  refine (hg _).trans ⟨?_,?_⟩
  · rintro ⟨hf,a,b,ha,he⟩
    exact ⟨(pair_inj R M he).1.symm ▸ ha,hf⟩
  · exact fun ⟨hx,hf⟩ => ⟨hf,x,y,hx,rfl⟩

/-- Restrict to a strict predecessor set and to the image of its cut. -/
theorem internal_iso_restrict {d rel b f y v q : A}
    (hf : InternalOrderIso R M d rel b f) (hy : ordEdge R M f y v)
    (htrans : ∀ x y z, R x d → R y d → R z d →
      ordEdge R M rel x y → ordEdge R M rel y z → ordEdge R M rel x z)
    (hq : PredecessorSet R M d rel y q) :
    ∃ g, InternalOrderIso R M q rel v g := by
  obtain ⟨g,hg⟩ := exists_restrictOrderGraph R M f q
  have he (x w : A) := restrictOrderGraph_edge R M hg x w
  have hy' := InternalOrderIso.edge_read R M hf hy
  refine ⟨g,?_,?_,?_,?_,?_,?_⟩
  · intro x a hxa hav
    have hab := hf.target_transitive _ _ hav hy'.2
    have hxb := hf.target_transitive _ _ hxa hab
    obtain ⟨u,hu,heU⟩ := hf.onto x hxb
    obtain ⟨w,hw,heW⟩ := hf.onto a hab
    exact (hf.order u y x v heU hy).2
      (htrans u w y hu hw hy'.1 ((hf.order u w x a heU heW).1 hxa)
        ((hf.order w y a v heW hy).1 hav))
  · intro x hx
    obtain ⟨hd,hl⟩ := (hq x).1 hx
    obtain ⟨w,_,hfw⟩ := hf.total x hd
    exact ⟨w,(hf.order x y w v hfw hy).2 hl,(he x w).2 ⟨hx,hfw⟩⟩
  · intro x hx
    obtain ⟨hfx,u,w,hu,ep⟩ := (hg x).1 hx
    have hfu : ordEdge R M f u w := by
      change R (pair R M u w) f
      rwa [← ep]
    exact ⟨u,w,hu,(hf.order u y w v hfu hy).2 ((hq u).1 hu).2,ep⟩
  · intro x a z ha hz
    exact hf.single x a z ((he x a).1 ha).2 ((he x z).1 hz).2
  · intro w hw
    obtain ⟨x,hxd,hx⟩ := hf.onto w (hf.target_transitive _ _ hw hy'.2)
    have hxq := (hq x).2 ⟨hxd,(hf.order x y w v hx hy).1 hw⟩
    exact ⟨x,hxq,(he x w).2 ⟨hxq,hx⟩⟩
  · intro x z a w ha hw
    exact hf.order x z a w ((he x a).1 ha).2 ((he z w).1 hw).2

#print axioms internal_isos_agree
#print axioms local_type_unique
#print axioms internal_iso_restrict
end KaragilaYuan.SyntacticForcingModel.InternalZF
