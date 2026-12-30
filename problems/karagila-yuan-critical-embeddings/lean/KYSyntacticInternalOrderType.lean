import KYSyntacticInternalOrderAlgebra

/-! Existence of a model-owned order graph for an internal well-order.
Both graph and ordinal range are obtained by standard Replacement. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF
open InternalLos KYGroundModel GroundDischarge GroundHS ZFSyntax
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1450000

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

include M in
theorem setWF_noSelf {d : A} {l : A → A → Prop} (hw : SetWF R d l)
    {x : A} (hx : R x d) : ¬ l x x := by
  intro h
  let s := single R M x
  have spec := mem_single R M x
  obtain ⟨y,hy,hmin⟩ := hw s (fun z hz => ((spec z).1 hz).symm ▸ hx)
    ⟨x,(spec x).2 rfl⟩
  have e := (spec y).1 hy
  exact hmin x ((spec x).2 rfl) (e.symm ▸ h)

include M in
theorem setWF_noSwap {d : A} {l : A → A → Prop} (hw : SetWF R d l)
    {x y : A} (hx : R x d) (hy : R y d) (hxy : l x y) (hyx : l y x) : False := by
  let s := upair R M x y
  have spec := mem_upair R M x y
  have hs : sub R s d := by
    intro z hz
    rcases (spec z).1 hz with e|e
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy
  obtain ⟨z,hz,hmin⟩ := hw s hs ⟨x,(spec x).2 (.inl rfl)⟩
  rcases (spec z).1 hz with e|e
  · exact hmin y ((spec y).2 (.inr rfl)) (e.symm ▸ hyx)
  · exact hmin x ((spec x).2 (.inl rfl)) (e.symm ▸ hxy)

include M in
theorem setWF_linear_trans {d : A} {l : A → A → Prop} (hw : SetWF R d l)
    (lin : ∀ x y, R x d → R y d → x=y ∨ l x y ∨ l y x) :
    ∀ x y z, R x d → R y d → R z d → l x y → l y z → l x z := by
  intro x y z hx hy hz hxy hyz
  rcases lin x z hx hz with e|h|hzx
  · exact (setWF_noSwap R M hw hx hy hxy (e.symm ▸ hyz)).elim
  · exact h
  let s := union R M (upair R M x y) (single R M z)
  have spec (w : A) : R w s ↔ (w=x ∨ w=y) ∨ w=z := by
    rw [show s=union R M (upair R M x y) (single R M z) from rfl,
      mem_union R M,mem_upair R M,mem_single R M]
  have hs : sub R s d := by
    intro w hw'
    rcases (spec w).1 hw' with (e|e)|e
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy
    · exact e.symm ▸ hz
  obtain ⟨w,hw',hmin⟩ := hw s hs ⟨x,(spec x).2 (.inl (.inl rfl))⟩
  rcases (spec w).1 hw' with (e|e)|e
  · exact (hmin z ((spec z).2 (.inr rfl)) (e.symm ▸ hzx)).elim
  · exact (hmin x ((spec x).2 (.inl (.inl rfl))) (e.symm ▸ hxy)).elim
  · exact (hmin y ((spec y).2 (.inl (.inr rfl))) (e.symm ▸ hyz)).elim

include M in
theorem membership_setWF (q : A) : SetWF R q R := by
  intro s _ hne
  obtain ⟨x,hx,hmin⟩ := (Axioms.realize_axFoundation R).1 (M _ .foundation) s hne
  exact ⟨x,hx,fun y hs hy => hmin y hy hs⟩

include M in
private theorem replace_exact (X : A) {n : ℕ} (φ : Formula (n+2)) (env : Fin n → A)
    (h : ∀ x, R x X → ∃ y, realize R φ (extend y (extend x env)) ∧
      ∀ z, realize R φ (extend z (extend x env)) → z=y) :
    ∃ Y, ∀ y, R y Y ↔ ∃ x, R x X ∧ realize R φ (extend y (extend x env)) :=
  (realize_axReplacement R φ env).1
    ((realize_allClose R (axReplacement φ)).1 (M _ (.replacement φ)) env) X h

private def localPairF : Formula 4 :=
  .ex ((pairAt 1 2 0).and (localTypeAt 3 4 2 0))

private theorem localPair_realize (p x d rel : A) :
    realize R localPairF (extend p (extend x ![d,rel])) ↔
      ∃ b, p=pair R M x b ∧ LocalType R M d rel x b := by
  simp only [localPairF,realize,realize_pairAt_any R M,realize_localTypeAt R M]
  rfl

theorem collect_localTypes {d q rel : A} (hw : SetWF R d (ordEdge R M rel))
    (allLocal : ∀ x, R x q → ∃ b, LocalType R M d rel x b) :
    ∃ b F, (∀ c, R c b ↔ ∃ x, R x q ∧ LocalType R M d rel x c) ∧
      (∀ p, R p F ↔ ∃ x c, R x q ∧ p=pair R M x c ∧ LocalType R M d rel x c) := by
  have repv (x : A) : ∀ b, realize R (localTypeAt (n:=4) 2 3 1 0)
        (extend b (extend x ![d,rel])) ↔ LocalType R M d rel x b :=
    fun b => realize_localTypeAt R M 2 3 1 0 (extend b (extend x ![d,rel]))
  obtain ⟨b,hb⟩ := replace_exact R M q (localTypeAt (n:=4) 2 3 1 0) ![d,rel] (by
    intro x hx
    obtain ⟨v,hv⟩ := allLocal x hx
    exact ⟨v,(repv x v).2 hv,fun z hz => local_type_unique R M hw ((repv x z).1 hz) hv⟩)
  obtain ⟨F,hF⟩ := replace_exact R M q localPairF ![d,rel] (by
    intro x hx
    obtain ⟨v,hv⟩ := allLocal x hx
    refine ⟨pair R M x v,(localPair_realize R M _ x d rel).2 ⟨v,rfl,hv⟩,?_⟩
    intro z hz
    obtain ⟨a,he,ha⟩ := (localPair_realize R M z x d rel).1 hz
    exact he.trans (congrArg (pair R M x) (local_type_unique R M hw ha hv)))
  refine ⟨b,F,fun c => (hb c).trans ?_,fun p => (hF p).trans ?_⟩
  · exact exists_congr fun x => Iff.rfl.and (repv x c)
  · constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨c,hp,hc⟩ := (localPair_realize R M p x d rel).1 h
      exact ⟨x,c,hx,hp,hc⟩
    · rintro ⟨x,c,hx,hp,hc⟩
      exact ⟨x,hx,(localPair_realize R M p x d rel).2 ⟨c,hp,hc⟩⟩

abbrev OrderTrans (d rel : A) : Prop :=
  ∀ x y z, R x d → R y d → R z d →
    ordEdge R M rel x y → ordEdge R M rel y z → ordEdge R M rel x z

abbrev OrderLinear (d rel : A) : Prop :=
  ∀ x y, R x d → R y d → x=y ∨ ordEdge R M rel x y ∨ ordEdge R M rel y x

theorem local_type_of_predecessor_image {d rel y c q f x b : A}
    (ht : OrderTrans R M d rel) (hyd : R y d) (hq : PredecessorSet R M d rel y q)
    (hf : InternalOrderIso R M q rel c f) (h : ordEdge R M f x b) :
    LocalType R M d rel x b := by
  have hx := (InternalOrderIso.edge_read R M hf h).1
  obtain ⟨hxd,hxy⟩ := (hq x).1 hx
  obtain ⟨p,hp⟩ := exists_predecessorSet R M d rel x
  have hpq : PredecessorSet R M q rel x p := by
    intro z
    constructor
    · intro hz
      obtain ⟨hzd,hzx⟩ := (hp z).1 hz
      exact ⟨(hq z).2 ⟨hzd,ht z x y hzd hxd hyd hzx hxy⟩,hzx⟩
    · rintro ⟨hz,hzx⟩
      exact (hp z).2 ⟨((hq z).1 hz).1,hzx⟩
  obtain ⟨g,hg⟩ := internal_iso_restrict R M hf h
      (fun u v w hu hv hw => ht u v w ((hq u).1 hu).1 ((hq v).1 hv).1 ((hq w).1 hw).1) hpq
  exact ⟨p,g,hp,hg⟩

def DownwardClosed (d rel q : A) : Prop :=
  ∀ x y, R x d → R y q → ordEdge R M rel x y → R x q

/-- If all strict predecessor intervals on this downward-closed domain
already have a type, collect their types, and a graph of the collection,
by two fixed Replacement instances. -/
theorem assemble_internal_orderType {d rel q : A}
    (hw : SetWF R d (ordEdge R M rel)) (ht : OrderTrans R M d rel) (hl : OrderLinear R M d rel)
    (hq : sub R q d) (down : DownwardClosed R M d rel q)
    (allLocal : ∀ x, R x q → ∃ b, LocalType R M d rel x b) :
    ∃ b F, InternalOrderIso R M q rel b F := by
  obtain ⟨b,F,hb,hF⟩ := collect_localTypes R M hw allLocal
  have edge (x v : A) : ordEdge R M F x v ↔ R x q ∧ LocalType R M d rel x v := by
    constructor
    · intro h
      obtain ⟨y,c,hy,he,hc⟩ := (hF _).1 h
      obtain ⟨ex,ec⟩ := pair_inj R M he
      exact ⟨ex.symm ▸ hy,ex.symm ▸ ec.symm ▸ hc⟩
    · rintro ⟨hx,hv⟩
      exact (hF _).2 ⟨x,v,hx,rfl,hv⟩
  have forward (x y v w : A) (hx : R x q) (hy : R y q)
      (hxy : ordEdge R M rel x y) (hv : LocalType R M d rel x v)
      (hw' : LocalType R M d rel y w) : R v w := by
    obtain ⟨p,g,hp,hg⟩ := hw'
    obtain ⟨z,hzw,hgz⟩ := hg.total x ((hp x).2 ⟨hq x hx,hxy⟩)
    have hz := local_type_of_predecessor_image R M ht (hq y hy) hp hg hgz
    exact (local_type_unique R M hw hv hz).symm ▸ hzw
  refine ⟨b,F,?_,?_,?_,?_,?_,?_⟩
  · intro v w hvw hwb
    obtain ⟨x,hx,p,g,hp,hg⟩ := (hb w).1 hwb
    obtain ⟨z,hzp,hgv⟩ := hg.onto v hvw
    obtain ⟨hzd,hzx⟩ := (hp z).1 hzp
    exact (hb v).2 ⟨z,down z x hzd hx hzx,
      local_type_of_predecessor_image R M ht (hq x hx) hp hg hgv⟩
  · intro x hx
    obtain ⟨v,hv⟩ := allLocal x hx
    exact ⟨v,(hb v).2 ⟨x,hx,hv⟩,(edge x v).2 ⟨hx,hv⟩⟩
  · intro p hp
    obtain ⟨x,v,hx,he,hv⟩ := (hF p).1 hp
    exact ⟨x,v,hx,(hb v).2 ⟨x,hx,hv⟩,he⟩
  · intro x v w hv hw'
    exact local_type_unique R M hw ((edge x v).1 hv).2 ((edge x w).1 hw').2
  · intro v hv
    obtain ⟨x,hx,he⟩ := (hb v).1 hv
    exact ⟨x,hx,(edge x v).2 ⟨hx,he⟩⟩
  · intro x y v w hv hw'
    obtain ⟨hx,hvx⟩ := (edge x v).1 hv
    obtain ⟨hy,hwy⟩ := (edge y w).1 hw'
    refine ⟨?_,fun h => forward x y v w hx hy h hvx hwy⟩
    intro hvw
    have hvb := (hb v).2 ⟨x,hx,hvx⟩
    have hwb := (hb w).2 ⟨y,hy,hwy⟩
    rcases hl x y (hq x hx) (hq y hy) with e|h|hyx
    · have evw := local_type_unique R M hw hvx (e.symm ▸ hwy)
      exact (setWF_noSelf R M (membership_setWF R M b) hvb (evw.symm ▸ hvw)).elim
    · exact h
    · exact (setWF_noSwap R M (membership_setWF R M b) hvb hwb hvw
        (forward y x w v hy hx hyx hwy hvx)).elim

/-- Every model-owned internally well-founded linear order has a
model-owned ordinal order type. No external well-foundedness is used. -/
theorem internal_orderType_exists {d rel : A}
    (hw : SetWF R d (ordEdge R M rel)) (hl : OrderLinear R M d rel) :
    ∃ b F, InternalOrderIso R M d rel b F := by
  have ht : OrderTrans R M d rel := setWF_linear_trans R M hw hl
  have bad : Def R (fun x => ¬ ∃ b, LocalType R M d rel x b) :=
    ⟨2,.not (.ex (localTypeAt (n:=4) 2 3 1 0)),![d,rel],by
      intro x
      simp only [realize,realize_localTypeAt R M]
      rfl⟩
  have allLocal : ∀ x, R x d → ∃ b, LocalType R M d rel x b := by
    apply inductionOn_def R M hw bad
    intro y hy ih
    obtain ⟨q,hq⟩ := exists_predecessorSet R M d rel y
    have qs : sub R q d := fun x hx => ((hq x).1 hx).1
    have down : DownwardClosed R M d rel q := by
      intro x z hx hz hxz
      obtain ⟨hzd,hzy⟩ := (hq z).1 hz
      exact (hq x).2 ⟨hx,ht x z y hx hzd hy hxz hzy⟩
    obtain ⟨b,F,hF⟩ := assemble_internal_orderType R M hw ht hl qs down
      (fun x hx => ih x (qs x hx) ((hq x).1 hx).2)
    exact ⟨b,q,F,hq,hF⟩
  exact assemble_internal_orderType R M hw ht hl (fun _ hx => hx)
    (fun _ _ hx _ _ => hx) allLocal

/-- The resulting ordinal is internally transitive and membership-linear. -/
theorem internal_orderType_target_linear {d rel b F : A}
    (hl : OrderLinear R M d rel) (h : InternalOrderIso R M d rel b F) :
    ∀ v w, R v b → R w b → v=w ∨ R v w ∨ R w v := by
  intro v w hv hw
  obtain ⟨x,hx,ex⟩ := h.onto v hv
  obtain ⟨y,hy,ey⟩ := h.onto w hw
  rcases hl x y hx hy with e|hxy|hyx
  · exact .inl (h.single x v w ex (e.symm ▸ ey))
  · exact .inr (.inl ((h.order x y v w ex ey).2 hxy))
  · exact .inr (.inr ((h.order y x w v ey ex).2 hyx))

/-- Value-function view, with exactly the data of the cardinal
preservation interface; the graph named in the conclusion is owned. -/
theorem internal_orderType_functional {d rel : A}
    (hw : SetWF R d (ordEdge R M rel)) (hl : OrderLinear R M d rel) :
    ∃ b F : A, ∃ f : A → A,
      InternalTransitive R b ∧
      (∀ x, R x d → R (f x) b) ∧
      (∀ x y, R x d → R y d → f x=f y → x=y) ∧
      (∀ y, R y b → ∃ x, R x d ∧ f x=y) ∧
      (∀ x y, R x d → (ordEdge R M F x y ↔ y=f x)) ∧
      (∀ x y, ordEdge R M F x y → R x d) ∧
      (∀ x y, R x d → R y d → (R (f x) (f y) ↔ ordEdge R M rel x y)) := by
  obtain ⟨b,F,h⟩ := internal_orderType_exists R M hw hl
  let f (x : A) := if hx : R x d then (h.total x hx).choose else b
  have hx (x : A) (hx' : R x d) : R (f x) b ∧ ordEdge R M F x (f x) := by
    unfold f
    rw [dite_eq_left hx']
    exact (h.total x hx').choose_spec
  refine ⟨b,F,f,h.target_transitive,fun x h' => (hx x h').1,?_,?_,?_,?_,?_⟩
  · intro x y hd he e
    rcases hl x y hd he with eq|hlt|hgt
    · exact eq
    · have hbad := (h.order x y (f x) (f y) (hx x hd).2 (hx y he).2).2 hlt
      exact (setWF_noSelf R M (membership_setWF R M b) (hx y he).1 (e ▸ hbad)).elim
    · have hbad := (h.order y x (f y) (f x) (hx y he).2 (hx x hd).2).2 hgt
      exact (setWF_noSelf R M (membership_setWF R M b) (hx y he).1 (e ▸ hbad)).elim
  · intro y hy
    obtain ⟨x,hd,he⟩ := h.onto y hy
    exact ⟨x,hd,h.single x (f x) y (hx x hd).2 he⟩
  · intro x y hd
    exact ⟨fun he => h.single x y (f x) he (hx x hd).2,fun e => e.symm ▸ (hx x hd).2⟩
  · intro x y he
    exact (InternalOrderIso.edge_read R M h he).1
  · intro x y hd he
    exact h.order x y (f x) (f y) (hx x hd).2 (hx y he).2

#print axioms setWF_linear_trans
#print axioms collect_localTypes
#print axioms internal_orderType_exists
#print axioms internal_orderType_target_linear
#print axioms internal_orderType_functional
end KaragilaYuan.SyntacticForcingModel.InternalZF
